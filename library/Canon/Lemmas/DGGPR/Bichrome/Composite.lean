import Canon.DGGPR.StateSpace
import Canon.Lemmas.DGGPR.Operations.Gluing
import Canon.Lemmas.RibbonGraph.ColouredLegs

/-!
# Composites of bichrome cobordisms

The graphs of two bichrome cobordisms with a common decorated surface are joined to a bichrome
graph, since red edges end at bichrome coupons only. So bichrome cobordisms have bichrome
composites, and composites of admissible ones are admissible.

## Main results

* `DGGPR.IsBichrome.of_coupons`: whether a graph is bichrome depends on the legs of its coupons.
* `DGGPR.BichromeCobordism.exists_isGluing`
* `DGGPR.BichromeCobordism.IsAdmissible.of_isGluing`
-/

open scoped Manifold ContDiff
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

open BichromeColour CGP.GluingExists

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] {F : C}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}

section Diagram

variable {A B A' B' : Boundary (BichromeColour C)} {D : Diagram A B} {D' : Diagram A' B'}

/-- The boundary points of a bichrome graph are blue. -/
theorem IsBichrome.exists_blue (hD : IsBichrome i D) (top : Bool)
    {a : (ℝ × ℝ) × (ℝ × ℝ) × BichromeColour C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ V, a.2.2.1 = blue V := by
  obtain ⟨b, hb, e⟩ := D.boundary_covered top a ha
  obtain ⟨top', a', ha', hcol, -, hv, -⟩ := D.free_end b hb
  have h := hv.symm.trans e
  simp only [Prod.mk.injEq] at h
  obtain rfl := Diagram.level_inj h.2.2
  obtain rfl : a' = a := (if top' then B else A).position_injective a' ha' a ha
    (Prod.ext h.1 h.2.1)
  exact hcol ▸ hD.boundary b hb

/-- A coupon with the colour and the legs of a coupon of a bichrome graph is blue or bichrome. -/
theorem IsBichrome.coupon_congr (hD : IsBichrome i D) {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons}
    (hf : Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c))
    (hl : ∀ top, (D'.graph.legs c' top).map
        (fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) =
      (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)) :
    ((∀ top, ∀ b ∈ D'.graph.legs c' top, ∃ V, D'.colouring.ribbon b.1 = blue V) ∧
      ∃ f : Arrow C, ∀ X, Arrow.mk ((D'.colouring.coupon c').app X) = f) ∨
    IsCoupon D' c' [(red C, false), (red C, true)] [(blue F, true)]
      (Arrow.mk (X := ((red C)ᘁ : BichromeColour C) ⊗ red C) (Y := blue F)
        (Discrete.natTrans fun X => TensorCat.toRightCoendLeg i X.as)) ∨
    IsCoupon D' c' [(blue (Fᘁ : C), true)] [(red C, true), (red C, false)]
      (Arrow.mk (X := blue (Fᘁ : C)) (Y := red C ⊗ ((red C)ᘁ : BichromeColour C))
        (Discrete.natTrans fun X => endLeg i X.as)) := by
  rcases hD.coupon c with ⟨hblue, f, hf'⟩ | h | h
  · refine Or.inl ⟨fun top b' hb' => ?_, f, fun X => ?_⟩
    · have hm := List.mem_map_of_mem
        (f := fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) hb'
      rw [hl top] at hm
      obtain ⟨b, hb, e⟩ := List.mem_map.1 hm
      obtain ⟨V, hV⟩ := hblue top b hb
      exact ⟨V, (congrArg Prod.fst e).symm.trans hV⟩
    · exact (congrArg (fun w : Arrow (BichromeColour C) => Arrow.mk (w.hom.app X)) hf).trans (hf' X)
  · exact Or.inr (Or.inl ⟨(hl false).trans h.1, (hl true).trans h.2.1, hf.trans h.2.2⟩)
  · exact Or.inr (Or.inr ⟨(hl false).trans h.1, (hl true).trans h.2.1, hf.trans h.2.2⟩)

/-- **Bichrome graphs from their coupons.** -/
theorem IsBichrome.of_coupons
    (hr : ∀ r, D'.colouring.ribbon r = red C ∨ ∃ V, D'.colouring.ribbon r = blue V)
    (hb : ∀ b, D'.graph.IsFree b → ∃ V, D'.colouring.ribbon b.1 = blue V)
    (hc : ∀ c', ∃ (A B : Boundary (BichromeColour C)) (D : Diagram A B) (_ : IsBichrome i D)
      (c : Fin D.graph.coupons),
      Arrow.mk (D'.colouring.coupon c') = Arrow.mk (D.colouring.coupon c) ∧
        ∀ top, (D'.graph.legs c' top).map
            (fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) =
          (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top)) :
    IsBichrome i D' where
  ribbon := hr
  boundary := hb
  coupon c' :=
    have ⟨_, _, _, hD, _, hf, hl⟩ := hc c'
    hD.coupon_congr hf hl

end Diagram

variable {R S T : DecoratedSurface (BichromeColour C)}
  {W₁ : BordismB R.surface S.surface} {W₂ : BordismB S.surface T.surface}
  {X : BordismB R.surface T.surface} {j₁ : W₁.carrier → X.carrier}
  {j₂ : W₂.carrier → X.carrier} {P : CobordismGraph (S := R) (S' := S) W₁}
  {Q : CobordismGraph (S := S) (S' := T) W₂}

/-- The legs of a coupon which is retracted together with the figure near it. -/
theorem map_legs_eq_of_retract {A B A' B' : Boundary (BichromeColour C)} {D : Diagram A B}
    {D' : Diagram A' B'} {k b : ℝ} (hk : k ≠ 0) {c : Fin D.graph.coupons}
    {c' : Fin D'.graph.coupons} (hκ : ∀ q ∈ unitSquare, D'.plaque c' q = retract k b (D.plaque c q))
    {O : Set (ℝ × ℝ × ℝ)} (hO : ∀ q ∈ unitSquare, D.plaque c q ∈ O)
    (hfig : ∀ y ∈ O, {z ∈ D'.figure.1 | z.1 = retract k b y} =
      retractPoint k b '' {w ∈ D.figure.1 | w.1 = y}) (top : Bool) :
    (D'.graph.legs c' top).map (fun b => (D'.colouring.ribbon b.1, D'.graph.upward b !top)) =
      (D.graph.legs c top).map fun b => (D.colouring.ribbon b.1, D.graph.upward b !top) := by
  have hd : ∀ x v, fderiv ℝ (retract k b) x v = retract k 0 v := fun x v => by
    obtain ⟨L, hL, hv⟩ := hasFDerivAt_retract k b x
    rw [hL.fderiv, hv]
  refine Diagram.map_legs_eq_of_image_near (g := id) (fun x => ?_) hκ hO
    (Function.Injective.injOn fun x y h => ?_) (Set.ext fun z => ⟨?_, ?_⟩) top
  · obtain ⟨L, hL, -⟩ := hasFDerivAt_retract k b x
    exact hL.differentiableAt
  · rw [← retract_retract hk b x, h, retract_retract hk]
  · rintro ⟨hz, y, hy, e⟩
    obtain ⟨w, ⟨hw, rfl⟩, rfl⟩ := (hfig y hy).subset ⟨hz, e.symm⟩
    exact ⟨w, ⟨hw, hy⟩, by simp [retractPoint, hd]⟩
  · rintro ⟨w, ⟨hw, hO⟩, rfl⟩
    have h := (hfig w.1 hO).superset ⟨w, ⟨hw, rfl⟩, rfl⟩
    simp only [hd]
    exact ⟨h.1, w.1, hO, rfl⟩

/-- The colours of the figure of a bichrome graph. -/
theorem IsBichrome.colour (hD : IsBichrome i P.diagram)
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × BichromeColour C}
    (hz : z ∈ P.diagram.figure.1) : z.2.2.2 = red C ∨ ∃ V, z.2.2.2 = blue V := by
  obtain ⟨r, s, -, a, -, b, -, c, rfl⟩ := hz
  exact hD.ribbon r

/-- **The joined drawing of two bichrome graphs is bichrome.** -/
theorem IsBichrome.drawing (A : Gluing.Seams j₁ j₂ P Q) (hP : IsBichrome i P.diagram)
    (hQ : IsBichrome i Q.diagram) : IsBichrome i A.drawing := by
  refine IsBichrome.of_coupons (fun r => ?_) (fun b hb => ?_) fun c' => ?_
  · have h : (A.drawing.strand r 0, (1 * outward (A.drawing.graph.dir r)) •
        deriv (A.drawing.strand r) 0, (1 : ℝ) • A.drawing.framing r 0 +
        (0 : ℝ) • deriv (A.drawing.strand r) 0, A.drawing.colouring.ribbon r) ∈
        A.drawing.figure.1 := ⟨r, 0, ⟨le_rfl, zero_le_one⟩, 1, one_pos, 1, one_pos, 0, rfl⟩
    rw [A.figure_fst] at h
    rcases h with (⟨w, hw, e⟩ | ⟨i, t, -, a, -, b, -, c, e⟩) | ⟨w, hw, e⟩
    · have e' : w.2.2.2 = A.drawing.colouring.ribbon r := congrArg (fun z => z.2.2.2) e
      exact e' ▸ hP.colour hw
    · have e' : A.drawing.colouring.ribbon r = (A.lowEnd i).2.2.1 := congrArg (fun z => z.2.2.2) e
      obtain ⟨V, hV⟩ := hP.exists_blue true (a := A.lowEnd i)
        (show _ ∈ P.top.pts from A.range_lowEnd ▸ mem_range_self i)
      exact Or.inr ⟨V, e'.trans hV⟩
    · have e' : w.2.2.2 = A.drawing.colouring.ribbon r := congrArg (fun z => z.2.2.2) e
      exact e' ▸ hQ.colour hw
  · obtain ⟨top, a, ha, hcol, -⟩ := A.drawing.free_end b hb
    rw [hcol]
    cases top
    · exact hP.exists_blue false ha
    · exact hQ.exists_blue true ha
  · have h : (unitSquare.domRestrict (A.drawing.plaque c'),
        Arrow.mk (A.drawing.colouring.coupon c')) ∈ A.drawing.figure.2 := ⟨c', rfl⟩
    rw [A.figure_snd] at h
    rcases h with ⟨_, ⟨c, rfl⟩, e⟩ | ⟨_, ⟨c, rfl⟩, e⟩
    · refine ⟨_, _, P.diagram, hP, c, (congrArg Prod.snd e).symm, fun top => ?_⟩
      refine map_legs_eq_of_retract (k := 1 / 4) (b := 0) (by norm_num) (fun q hq => ?_)
        (O := {y | y.2.2 < 1}) (fun q hq => (P.diagram.plaque_mem_openCube c q hq).2.2)
        (fun y hy => ?_) top
      · rw [← quarter_eq_retract]
        exact (congrFun (congrArg Prod.fst e) ⟨q, hq⟩).symm
      · rw [← quarter_eq_retract]
        exact A.figure_at_low hy
    · refine ⟨_, _, Q.diagram, hQ, c, (congrArg Prod.snd e).symm, fun top => ?_⟩
      refine map_legs_eq_of_retract (k := 1 / 2) (b := 1 / 2) (by norm_num) (fun q hq => ?_)
        (O := {y | 0 < y.2.2}) (fun q hq => (Q.diagram.plaque_mem_openCube c q hq).2.1)
        (fun y hy => ?_) top
      · rw [← squeeze_eq_retract]
        exact (congrFun (congrArg Prod.fst e) ⟨q, hq⟩).symm
      · rw [← squeeze_eq_retract]
        exact A.figure_at_high hy

namespace BichromeCobordism

variable {R S T U : DecoratedSurface C}

/-- **Every two composable bichrome cobordisms have a bichrome composite.** -/
theorem exists_isGluing (M : BichromeCobordism i R S) (N : BichromeCobordism i S T) :
    ∃ X : BichromeCobordism i R T, M.toDecorated.IsGluing N.toDecorated X.toDecorated := by
  obtain ⟨W, j₁, j₂, hg⟩ :=
    BordismB.exists_isGluing M.toDecorated.toBordismB N.toDecorated.toBordismB
  obtain ⟨A⟩ := Gluing.exists_seams hg M.toDecorated.graph N.toDecorated.graph
  obtain ⟨β, hβ, -⟩ := S.blue.isLagrangian
  exact ⟨⟨⟨W, A.graph hg, M.toDecorated.weight + N.toDecorated.weight -
      β.maslovIndexB (M.toDecorated.toBordismB.pushLagrangian R.blue.lagrangian) S.blue.lagrangian
        (N.toDecorated.toBordismB.pullLagrangian T.blue.lagrangian)⟩,
    M.isBichrome.drawing A N.isBichrome⟩,
    j₁, j₂, hg, A.support_graph hg, A.figure_graph_fst hg, A.figure_graph_snd hg, β, hβ, rfl⟩

/-- An admissible piece which reaches a component, but not with its incoming end, brings a blue
edge of a projective colour into the component. -/
theorem IsAdmissible.exists_of_piece {M : BichromeCobordism i R S} (hM : M.IsAdmissible)
    {Y : Type*} [TopologicalSpace Y] {j : M.toDecorated.toBordismB.carrier → Y} (hj : Continuous j)
    {x : Y} {w : M.toDecorated.toBordismB.carrier} (hw : j w ∈ connectedComponent x)
    (hin : ∀ y, j (M.toDecorated.toBordismB.inEnd y) ∉ connectedComponent x) :
    ∃ z ∈ M.toDecorated.graph.figure.1, j z.1 ∈ connectedComponent x ∧
      ∃ V : C, Projective V ∧ z.2.2.2 = blue V := by
  have hsub : j '' connectedComponent w ⊆ connectedComponent x :=
    connectedComponent_eq hw ▸ hj.image_connectedComponent_subset w
  obtain ⟨z, hz, hc, hP⟩ := hM w
    (Set.disjoint_right.2 fun _ ⟨y, hy⟩ h => hin y (hy.symm ▸ hsub (mem_image_of_mem j h)))
  exact ⟨z, hz, hsub (mem_image_of_mem j hc), hP⟩

/-- **A composite of admissible bichrome cobordisms is admissible.** -/
theorem IsAdmissible.of_isGluing {M : BichromeCobordism i R S} {N : BichromeCobordism i S T}
    {X : BichromeCobordism i R T} (hM : M.IsAdmissible) (hN : N.IsAdmissible)
    (h : M.toDecorated.IsGluing N.toDecorated X.toDecorated) : X.IsAdmissible := by
  obtain ⟨j₁, j₂, hg, -, hfig, -⟩ := h
  intro x hx
  by_cases hw : ∃ w, j₁ w ∈ connectedComponent x
  · obtain ⟨w, hw⟩ := hw
    obtain ⟨z, hz, hc, hP⟩ := hM.exists_of_piece hg.continuous_left hw fun y hy =>
      Set.disjoint_left.1 hx hy ⟨y, (hg.apply_inEnd y).symm⟩
    exact ⟨_, (hfig.ge (Or.inl ⟨z, hz, rfl⟩)).1, hc, hP⟩
  · obtain ⟨w', hw'⟩ := (hg.range_union ▸ mem_univ x : x ∈ range j₁ ∪ range j₂).resolve_left
      fun ⟨w, e⟩ => hw ⟨w, e.symm ▸ mem_connectedComponent⟩
    obtain ⟨z, hz, hc, hP⟩ := hN.exists_of_piece hg.continuous_right
      (show j₂ w' ∈ connectedComponent x by rw [hw']; exact mem_connectedComponent)
      fun y hy => hw ⟨_, ((hg.eq_iff (M.toDecorated.toBordismB.outEnd y)
        (N.toDecorated.toBordismB.inEnd y)).2 ⟨y, rfl, rfl⟩).symm ▸ hy⟩
    exact ⟨_, (hfig.ge (Or.inr ⟨z, hz, rfl⟩)).1, hc, hP⟩

end BichromeCobordism

end DGGPR

end
