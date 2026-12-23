/-
The loops of slides from one slice compose as the classes of their paths.
-/
import Canon.FiniteGauge.Holonomy
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.SharedLoops
import Canon.Lemmas.FiniteGauge.CylinderModel
import Canon.Lemmas.HigherCat.ExtendedSingularFiller

/-!
# Triangles of slides

Over a bundle with weakly contractible total space, loops of colours whose holonomies compose
bound a singular triangle: their lifts close up and the total space fills them.  So three slides
from one slice, before the slab and off the axis, bound a triangle of lines over one point
without colours, and their circles, read through one filler, compose in the order of the paths:
the holonomy of the composite is the product with the second one first.

## Main results

* `FusionFieldTheory.Handles.exists_triangle_of_holonomy`: **a triangle of colours.**
* `FusionFieldTheory.Handles.Tower.IsSlideFrom.exists_triangle`: **a triangle of slides.**
* `FusionFieldTheory.CosliceTwo.SquareValues.circleLoop_comp_of_readings`: **circles compose as
  their loops.**
* `FusionFieldTheory.Handles.Tower.IsSlabCut.points_firstSlice`: the slice at the start of a slab.
* `FusionFieldTheory.Handles.Tower.LevelChains.circleLoop_comp_of_isSlideFrom`: **the circles of
  slides compose as the classes of their paths.**
-/

open Bundle Set CategoryTheory MonoidalCategory Opposite Simplicial Limits HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace FiniteGauge
open HigherCat.Bridge
open Surface.StandardModel (centre radius)
open CobordismLow.DimensionTwo.DualPart
open scoped Manifold CategoryTheory.Bicategory unitInterval

noncomputable section

namespace FusionFieldTheory.Handles

variable {G B : Type} [Group G] [TopologicalSpace B] {b : B}

/-- **A triangle of colours.** Over a bundle with weakly contractible total space, three loops
whose holonomies compose are the edges of a singular triangle. -/
theorem exists_triangle_of_holonomy (W₀ : PrincipalBundleB G B)
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (e₀ : W₀.proj ⁻¹' {b}) {p p' p'' : Path b b}
    (h : W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'')) =
      W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) *
        W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))) :
    ∃ c : C(ExtSimplex 2, B), ∀ t : ExtSimplex 1,
      c (ExtSimplex.map (0 : Fin 3).succAbove t) = p'.extend (t.1 1) ∧
      c (ExtSimplex.map (1 : Fin 3).succAbove t) = p''.extend (t.1 1) ∧
      c (ExtSimplex.map (2 : Fin 3).succAbove t) = p.extend (t.1 1) := by
  have hcov := W₀.isQuotientCoveringMap.isCoveringMap
  have hend : ∀ (γ : Path b b) (w : W₀.proj ⁻¹' {b}), ∃ L : Path (w : W₀.TotalSpace)
      (hcov.monodromy (Path.Homotopic.Quotient.mk γ) w), ∀ t, W₀.proj (L t) = γ t := fun γ w => by
    obtain ⟨L, hL, hL0⟩ : ∃ L : C(I, W₀.TotalSpace), W₀.proj ∘ L = γ ∧ L 0 = w :=
      ⟨hcov.liftPath γ.toContinuousMap w (γ.source.trans w.2.symm), hcov.liftPath_lifts _ _ _,
        hcov.liftPath_zero _ _ _⟩
    exact ⟨⟨L, hL0, (hcov.monodromy_mk_eq_of_lift γ w L.continuous (congrFun hL) hL0).symm⟩,
      congrFun hL⟩
  obtain ⟨L, hL⟩ := hend p e₀
  obtain ⟨L', hL'⟩ := hend p' (hcov.monodromy (Path.Homotopic.Quotient.mk p) e₀)
  obtain ⟨L'', hL''⟩ := hend p'' e₀
  have hcomp : (hcov.monodromy (Path.Homotopic.Quotient.mk p'') e₀ : W₀.TotalSpace) =
      hcov.monodromy (Path.Homotopic.Quotient.mk p')
        (hcov.monodromy (Path.Homotopic.Quotient.mk p) e₀) := by
    have hlift : ∀ t, W₀.proj (L.trans L' t) = p.trans p' t := fun t => by
      simp only [Path.trans_apply]
      split_ifs
      exacts [hL _, hL' _]
    rw [← hcov.monodromy_mk_eq_of_lift (p.trans p') e₀ (L.trans L').continuous hlift
      (L.trans L').source |>.trans (L.trans L').target]
    rw [← W₀.op_holonomy_smul, ← W₀.op_holonomy_smul, h, ← map_mul]
    rfl
  let T : ∀ {x y : W₀.TotalSpace}, Path x y → C(ExtSimplex 1, W₀.TotalSpace) := fun γ =>
    ⟨fun t => γ.extend (t.1 1), γ.continuous_extend.comp
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hcorner : ∀ (j k : Fin 3) (w : ExtSimplex 2), j < k → w.1 j = 0 → w.1 k = 0 →
      ![T L', T L'', T L] j (ExtSimplex.faceProj j w) =
        ![T L', T L'', T L] k (ExtSimplex.faceProj k w) := by
    have hp : ∀ (j : Fin 3) (i : Fin 2) (a : Fin 3), j.succAbove i = a →
        ExtSimplex.faceProj j (ExtSimplex.vertex a) = ExtSimplex.vertex i := fun j i a ha => by
      rw [← ha, ← ExtSimplex.map_vertex, ExtSimplex.faceProj_map]
    intro j k w hjk hj hk
    have hs : w.1 0 + w.1 1 + w.1 2 = 1 := (Fin.sum_univ_three _).symm.trans w.2
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        j = 0 ∧ k = 1 ∨ j = 0 ∧ k = 2 ∨ j = 1 ∧ k = 2 := by
      simp only [Fin.lt_def] at hjk
      simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two]
      omega
    · obtain rfl : w = ExtSimplex.vertex 2 := ExtSimplex.ext (funext fun b => by
        fin_cases b <;> simp_all [ExtSimplex.vertex])
      rw [hp 0 1 2 rfl, hp 1 1 2 rfl]
      simp [T, ExtSimplex.vertex, hcomp]
    · obtain rfl : w = ExtSimplex.vertex 1 := ExtSimplex.ext (funext fun b => by
        fin_cases b <;> simp_all [ExtSimplex.vertex])
      rw [hp 0 0 1 rfl, hp 2 1 1 rfl]
      simp [T, ExtSimplex.vertex]
    · obtain rfl : w = ExtSimplex.vertex 0 := ExtSimplex.ext (funext fun b => by
        fin_cases b <;> simp_all [ExtSimplex.vertex])
      rw [hp 1 0 0 rfl, hp 2 0 0 rfl]
      simp [T, ExtSimplex.vertex]
  obtain ⟨τ, hτ⟩ := ExtSimplex.exists_boundary_filler hW₀ ![T L', T L'', T L]
    fun j k w hj hk => by
      rcases lt_trichotomy j k with h | h | h
      · exact hcorner j k w h hj hk
      · rw [h]
      · exact (hcorner k j w h hk hj).symm
  refine ⟨⟨W₀.proj ∘ τ, hcov.continuous.comp τ.continuous⟩, fun t => ⟨?_, ?_, ?_⟩⟩
  · exact (congrArg W₀.proj (hτ 0 t)).trans (hL' _)
  · exact (congrArg W₀.proj (hτ 1 t)).trans (hL'' _)
  · exact (congrArg W₀.proj (hτ 2 t)).trans (hL _)

end FusionFieldTheory.Handles

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo Stabilise

variable {g : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {G B : Type} [Group G] [TopologicalSpace B] {b₀ : B} {a : ℝ} {i : Fin g}

/-- **The triangle of three slides.**  Slides from one slice, before the slab and off the axis, of
loops whose holonomies compose are the edges of a triangle of cells with unit faces, constant
without colours. -/
theorem IsSlideFrom.exists_triangle (W₀ : PrincipalBundleB G B)
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (e₀ : W₀.proj ⁻¹' {b₀}) {R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌}
    (hR : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 0),
      (planePoint y).im ≠ 0 ∧ slabTime a i (planePoint y) ≤ 0)
    (havoid : AvoidsIntervals (k := 1) (m := 1) R) {p p' p'' m m' m'' : Path b₀ b₀}
    (hp : W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'')) =
      W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) *
        W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
    (hm : W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m'')) =
      W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')) *
        W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)))
    {γ γ' γ'' : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌} (h : IsSlideFrom a i p m R γ)
    (h' : IsSlideFrom a i p' m' R γ') (h'' : IsSlideFrom a i p'' m'' R γ'') :
    ∃ s₂ : Δ[2] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌,
      HasUnitFaceFamily 1 (n := 1) (colouredPlanar E B) (lineLevel ⦋0⦌) s₂ ∧
      SSet.stdSimplex.δ (2 : Fin 3) ≫ s₂ = γ ∧ SSet.stdSimplex.δ (0 : Fin 3) ≫ s₂ = γ' ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ s₂ = γ'' ∧
      ∃ r, s₂ ≫ ((planarForget E B).app (1 : ℕ)).app _ = SSet.const r := by
  obtain ⟨cp, hcp⟩ := exists_triangle_of_holonomy W₀ hW₀ e₀ hp
  obtain ⟨cm, hcm⟩ := exists_triangle_of_holonomy W₀ hW₀ e₀ hm
  let pl : TotalInf 2 2 → ℂ := fun y => planePoint (TotalInf.map (fun _ => (0 : Fin 1)) y)
  let c : TotalInf 2 2 → B := fun y => if 0 < (pl y).im then cp y.2.2 else cm y.2.2
  let R₂ := StableStrTuple.spatial (fun _ : Fin 3 => 0) R
  have hpl : ∀ {l : ℕ} (f : Fin (l + 1) → Fin 1) (β : Fin 1),
      ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E
          ((StableStrTuple.spatial f R).1.2 β),
      (planePoint (TotalInf.map (fun _ => (0 : Fin 1)) y)).im ≠ 0 ∧
        slabTime a i (planePoint (TotalInf.map (fun _ => (0 : Fin 1)) y)) ≤ 0 := by
    rintro l f β _ ⟨z, hz, rfl⟩
    obtain rfl : f = fun _ => 0 := funext fun _ => Subsingleton.elim (α := Fin 1) _ _
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hR _ ⟨_, hz, rfl⟩
  have hc : ∀ β, ContinuousOn c (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R₂.1.2 β)) := by
    intro β
    refine ContinuousOn.mono ?_ fun y hy => (hpl _ β y hy).1
    have hpc : Continuous pl := continuous_planePoint.comp (continuous_fst.prodMk
      ((continuous_fst.comp continuous_snd).prodMk ((ExtSimplex.continuous_map _).comp
        (continuous_snd.comp continuous_snd))))
    have hs : Continuous fun y : TotalInf 2 2 => y.2.2 := continuous_snd.comp continuous_snd
    refine continuousOn_of_forall_continuousAt fun y hy => ?_
    rcases lt_or_gt_of_ne (show (pl y).im ≠ 0 from hy) with hlt | hgt
    · refine (cm.continuous.comp hs).continuousAt.congr ?_
      filter_upwards [(isOpen_lt (Complex.continuous_im.comp hpc) continuous_const).mem_nhds hlt]
        with u hu
      exact (if_neg (not_lt.2 (le_of_lt hu))).symm
    · refine (cp.continuous.comp hs).continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const (Complex.continuous_im.comp hpc)).mem_nhds hgt]
        with u hu
      exact (if_pos hu).symm
  let τ : (lengthCells (colouredPlanar E B) ⦋0⦌) _⦋2⦌ := R₂.colour c hc
  have hτ : AvoidsIntervals (k := 1) (m := 1) τ := by
    intro y hy k hk j
    obtain ⟨z, hz, rfl⟩ : y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R₂.1.2 0) :=
      (GraphInf.support_image_colour _ _).le hy
    exact havoid _ ⟨_, hz, rfl⟩ k hk _
  have hface : ∀ (k : Fin 3) {u w : Path b₀ b₀} {δ : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌},
      IsSlideFrom a i u w R δ →
      (∀ t, cp (ExtSimplex.map k.succAbove t) = u.extend (t.1 1)) →
      (∀ t, cm (ExtSimplex.map k.succAbove t) = w.extend (t.1 1)) →
      SSet.stdSimplex.δ k ≫ SSet.yonedaEquiv.symm τ = δ := by
    rintro k u w δ ⟨hcδ, rfl⟩ hu hw
    rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
    refine congrArg SSet.yonedaEquiv.symm ?_
    change StableStrTuple.spatial k.succAbove τ = _
    have hsp : R₂.spatial k.succAbove = StableStrTuple.spatial (fun _ : Fin 2 => 0) R :=
      (StableStrTuple.spatial_comp _ _ _).symm
    have he : ∀ β, EqOn (fun y => c (TotalInf.map k.succAbove y)) (slideTime a i u w)
        (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((R₂.spatial k.succAbove).1.2 β)) := by
      intro β y hy
      rw [hsp] at hy
      obtain ⟨hne, hle⟩ := hpl _ β y hy
      have hmap : pl (TotalInf.map k.succAbove y) =
          planePoint (TotalInf.map (fun _ => (0 : Fin 1)) y) := rfl
      have hext : ∀ q : Path b₀ b₀, q.extend (max (y.2.2.1 1)
          (slabTime a i (planePoint (TotalInf.map (fun _ => (0 : Fin 1)) y)))) =
            q.extend (y.2.2.1 1) := fun q => by
        rcases le_total 0 (y.2.2.1 1) with h0 | h0
        · rw [max_eq_left (hle.trans h0)]
        · rw [q.extend_of_le_zero h0, q.extend_of_le_zero (max_le h0 hle)]
      simp only [c, hmap, slideTime, slideColour]
      rw [hext, hext, ← hu, ← hw]
      rfl
    have hc' : ∀ β, ContinuousOn (fun y => c (TotalInf.map k.succAbove y))
        (GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((R₂.spatial k.succAbove).1.2 β)) :=
      fun β => by
        refine ContinuousOn.congr ?_ (he β)
        rw [hsp]
        exact hcδ β
    rw [show τ = R₂.colour c hc from rfl, StableStrTuple.spatial_colour _ _ _ _ hc']
    refine (StableStrTuple.colour_congr _ _ (fun β => by rw [hsp]; exact hcδ β) he).trans ?_
    congr
  refine ⟨SSet.yonedaEquiv.symm τ, hτ.hasUnitFaceFamily,
    hface 2 h (fun t => (hcp t).2.2) fun t => (hcm t).2.2,
    hface 0 h' (fun t => (hcp t).1) fun t => (hcm t).1,
    hface 1 h'' (fun t => (hcp t).2.1) fun t => (hcm t).2.1, R, ?_⟩
  rw [SSet.yonedaEquiv_symm_comp]
  refine (congrArg SSet.yonedaEquiv.symm (StableStrTuple.forgetColour_colour R₂ c hc)).trans ?_
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  exact congrArg (fun f => StableStrTuple.spatial f R) (funext fun _ =>
    Subsingleton.elim (α := Fin 1) _ _)

end FusionFieldTheory.Handles.Tower

namespace FusionFieldTheory.CosliceTwo.SquareValues

variable {Z : Canon.GammaSpace.{0} 3} {m : ℕ} {z : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z m (totalPoint Z m z)) Y)
  {L L' : SimplexCategoryᵒᵖ ⥤ SSet.{0}} {g : L ⟶ surfaces Z m z} {φ : L ⟶ L} {g' : L' ⟶ L}
  {q : L ⟶ Canon.pathDiagram (values Y)}

/-- The loop of a slide at its first vertex, with the clause of readings of `exists_sliceLoop`. -/
def IsReadAt (g : L ⟶ surfaces Z m z) (q : L ⟶ Canon.pathDiagram (values Y))
    (x₀ : Δ[1] ⟶ L.obj (op ⦋0⦌))
    {P : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
    (hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _)))
    (S : V.SlidePins P) : Prop :=
  ∀ {W : SSet.{0}} (u : W ⟶ L.obj (op ⦋0⦌)) {w₀ : W _⦋0⦌} {δ : Δ[1] ⟶ W},
    δ ≫ u = x₀ → (∀ j, pathEnd δ j = w₀) →
    ∀ {K : (Δ[1] ⊗ W) ⊗ Δ[1] ⟶ ((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌)}
      [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
      (C : V.IsCircleFiller (u ≫ g.app (op ⦋0⦌)) w₀
        (MonoidalCategoryStruct.whiskerRight u (Δ[1] : SSet.{0}) ≫ vertexJoin q) K),
      S.IsReadBy hfix (δ ≫ C.reading)

/-- **Circles compose as their loops.**  When the loops of three slides at their first vertex are
the edges of one triangle of lines over one point without colours, at one line without colours,
the first two circles compose to the third. -/
theorem circleLoop_comp_of_readings [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hq₀ : q ≫ Canon.pathDiagram.eval _ 0 = g ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hq₁ : q ≫ Canon.pathDiagram.eval _ 1 = (φ ≫ g) ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hqι : g' ≫ q = (g' ≫ g ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    (s₂ : Δ[2] ⟶ L.obj (op ⦋0⦌)) {v : (L.obj (op ⦋0⦌)) _⦋0⦌}
    (hv : s₂ ≫ φ.app (op ⦋0⦌) = SSet.const v) {η₀ : (L'.obj (op ⦋0⦌)) _⦋0⦌}
    (hη : ∀ (k : Fin 3) (j : Fin 2), pathEnd (SSet.stdSimplex.δ k ≫ s₂) j =
      (g'.app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    {P P' P'' : RectanglePath (endsDomain Z m (totalPoint Z m z)) ⦋1⦌}
    {hfix : P.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point secondVertex secondVertex (isBelow_self _))}
    {hfix' : P'.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P'.at_ 0).point secondVertex secondVertex (isBelow_self _))}
    {hfix'' : P''.path secondVertex secondVertex (isBelow_self _) =
      SSet.const ((P''.at_ 0).point secondVertex secondVertex (isBelow_self _))}
    {S : V.SlidePins P} {S' : V.SlidePins P'} {S'' : V.SlidePins P''}
    (hS : V.IsReadAt g q (SSet.stdSimplex.δ 2 ≫ s₂) hfix S)
    (hS' : V.IsReadAt g q (SSet.stdSimplex.δ 0 ≫ s₂) hfix' S')
    (hS'' : V.IsReadAt g q (SSet.stdSimplex.δ 1 ≫ s₂) hfix'' S'')
    {hW : IsMarked (pinnedMark (stepSpace Y))} {a o : MarkedBicat hW} {fi : a ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : fi.edge = (V.circleArr (hW := hW) (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : fi.edge = (V.circleArr (hW := hW) (P'.at_ 1) 0 0 le_rfl).edge)
    (hk : fi.edge = (V.circleArr (hW := hW) (P''.at_ 0) 0 0 le_rfl).edge)
    (hk' : fi.edge = (V.circleArr (hW := hW) (P''.at_ 1) 0 0 le_rfl).edge) :
    S.circleLoop hfix hi hi' ≫ S'.circleLoop hfix' hj hj' = S''.circleLoop hfix'' hk hk' := by
  let pt : Δ[0] ⟶ L.obj (op ⦋0⦌) := SSet.const v
  let u : pullback (φ.app (op ⦋0⦌)) pt ⟶ L.obj (op ⦋0⦌) := pullback.fst _ _
  let t₂ : Δ[2] ⟶ pullback (φ.app (op ⦋0⦌)) pt :=
    pullback.lift s₂ (SSet.stdSimplex.isTerminalObj₀.from _) (hv.trans (SSet.comp_const _ _).symm)
  have ht : t₂ ≫ u = s₂ := pullback.lift_fst _ _ _
  let w₀ := pathEnd (SSet.stdSimplex.δ (2 : Fin 3) ≫ t₂) 0
  have hpt : ∀ (k : Fin 3) (j : Fin 2),
      intervalVertex j ≫ SSet.stdSimplex.δ k ≫ t₂ =
        intervalVertex 0 ≫ SSet.stdSimplex.δ (2 : Fin 3) ≫ t₂ := fun k j => by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    simp only [Category.assoc, t₂, pullback.lift_fst]
    exact SSet.yonedaEquiv.injective ((hη k j).trans (hη 2 0).symm)
  have hl : ∀ (k : Fin 3) (j : Fin 2), pathEnd (SSet.stdSimplex.δ k ≫ t₂) j = w₀ := fun k j =>
    congrArg SSet.yonedaEquiv (hpt k j)
  have hw : u.app (op ⦋0⦌) w₀ = pathEnd (SSet.stdSimplex.δ (2 : Fin 3) ≫ s₂) 0 := by
    rw [← ht]
    rfl
  have hu : u ≫ φ.app (op ⦋0⦌) =
      SSet.const ((φ.app (op ⦋0⦌)).app (op ⦋0⦌) (u.app (op ⦋0⦌) w₀)) := by
    refine pullback.condition.trans ((SSet.comp_const _ _).trans (congrArg SSet.const ?_))
    rw [hw]
    exact ((congrArg (fun t => pathEnd t 0) ((Category.assoc _ _ _).trans
      ((congrArg (SSet.stdSimplex.δ (2 : Fin 3) ≫ ·) hv).trans (SSet.comp_const _ _)))).trans
      (pathEnd_eq_of_comp_eq (SSet.comp_const _ _))).symm
  obtain ⟨K, C⟩ := V.exists_sliceFiller hq₀ hq₁ hqι u (hw.trans (hη 2 0)) hu
  obtain ⟨a₀, a₁, e⟩ := hS u (by rw [Category.assoc, ht]) (hl 2) C hi hi'
  obtain ⟨b₀, b₁, e'⟩ := hS' u (by rw [Category.assoc, ht]) (hl 0) C hj hj'
  obtain ⟨c₀, c₁, e''⟩ := hS'' u (by rw [Category.assoc, ht]) (hl 1) C hk hk'
  rw [e, e', e'']
  refine HoPoint.comp_eq_of_pathTriangle (t₂ ≫ C.reading) _ _ _ ?_ ?_ ?_ <;>
    rw [HoPoint.arrow_pathCell, Category.assoc]

end FusionFieldTheory.CosliceTwo.SquareValues

namespace FusionFieldTheory.Handles.Tower

open CosliceTwo Stabilise
open LevelChains (middleEdge)

variable {g : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  {G B : Type} [Group G] [TopologicalSpace B] {b₀ : B} {a : ℝ} {i : Fin g}

/-- The points of the slice at the start of a slab lie before the slab, off the axis, and outside
the intervals of the direction of the loops. -/
theorem IsSlabCut.points_firstSlice {r : ℝ}
    {P : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌}
    {q : (lengthCells (planar E) ⦋3⦌) _⦋0⦌} (h : IsSlabCut i r P q) (ha : 0 < a)
    (hε : a + r ≤ halfWidth g) :
    (∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((firstSlice q).1.2 0),
      (planePoint y).im ≠ 0 ∧ slabTime a i (planePoint y) ≤ 0) ∧
      AvoidsIntervals (k := 1) (m := 1) (firstSlice q) := by
  have hr : 0 < radius g := Surface.StandardModel.radius_pos i
  have hw2 : halfWidth g = radius g / 2 := rfl
  have hpos := h.pos
  obtain ⟨_, hab, h₀, h₁, hI⟩ := h.intervals
  have hmem : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E ((firstSlice q).1.2 0),
      y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (q.1.2 0) := by
    rintro _ ⟨z, ⟨⟨hz, -⟩, -⟩, rfl⟩
    exact ⟨z, hz, rfl⟩
  refine ⟨?_, fun y hy k hk j => h.avoids y (hmem y hy) k hk _⟩
  rintro _ ⟨z, ⟨⟨hz, -⟩, hbox⟩, rfl⟩
  obtain ⟨hlo, hhi⟩ := hbox 1
  change (((q.1.1 1).reindex _).reindex _).a _ _ < _ at hlo
  change _ < (((q.1.1 1).reindex _).reindex _).b _ _ at hhi
  rw [hI] at hlo hhi
  have hlo' : centre g i - halfWidth g - r < (planePoint z.1.1).re := hlo
  have hhi' : (planePoint z.1.1).re < centre g i - halfWidth g + r := hhi
  refine ⟨planarDomain_subset_slitPlane (a := halfWidth g + r) (by linarith)
    (h.inDomain (?_ : z.1.1 ∈ _)) i (abs_le.2 ⟨by linarith, by linarith⟩), ?_⟩
  · exact h.graph ▸ ⟨z, hz, rfl⟩
  · exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

namespace LevelChains

variable {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} {α : colouredPlanar E B ⟶ A}
  {F : A ⟶ A'} {s : A' ⟶ A} {β₀ : planar E ⟶ A'}
  {Z : Canon.GammaSpace.{0} 3} {n : ℕ} {z : ((levelsTotal Z n ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  {Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}}
  (V : SquareValues (endsDomain Z n (totalPoint Z n z)) Y)
  {G' : lineDiagram (gammaUnit A) ⟶ surfaces Z n z}
  {w : lineDiagram (gammaUnit A) ⟶ Canon.pathDiagram (values Y)}

/-- **The loops of the slides of one slice compose as the classes of their paths.**  The
hypotheses on each slide are those which `exists_cutLoops` gives. -/
theorem circleLoop_comp_of_isSlideFrom [SSet.KanComplex (((stepSpace Y) _⦋0⦌).obj (op ⦋0⦌))]
    (hF : α ≫ F = planarForget E B ≫ β₀)
    (hw₀ : w ≫ Canon.pathDiagram.eval _ 0 = G' ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hw₁ : w ≫ Canon.pathDiagram.eval _ 1 =
      (gammaLines (F ≫ s) ≫ G') ≫ surfaceValues (atChain 0 _ ≫ V.value))
    (hws : gammaLines s ≫ w =
      (gammaLines s ≫ G' ≫ surfaceValues (atChain 0 _ ≫ V.value)) ≫ constPaths _)
    (W₀ : PrincipalBundleB G B)
    (hW₀ : ∀ (m : ℕ) (w : W₀.TotalSpace), Subsingleton (HomotopyGroup.Pi m W₀.TotalSpace w))
    (e₀ : W₀.proj ⁻¹' {b₀}) {R : (lengthCells (planar E) ⦋0⦌) _⦋0⦌}
    (hR : ∀ y ∈ GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (R.1.2 0),
      (planePoint y).im ≠ 0 ∧ slabTime a i (planePoint y) ≤ 0)
    (havoid : AvoidsIntervals (k := 1) (m := 1) R) {p p' p'' m m' m'' : Path b₀ b₀}
    (hp : W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p'')) =
      W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p')) *
        W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
    (hm : W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m'')) =
      W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m')) *
        W₀.holonomy e₀ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m)))
    {x x' x'' : Δ[1] ⟶ (lineDiagram (gammaUnit A)).obj (op ⦋0⦌)}
    (hx : ∃ γ₁ hγ₁, IsSlideFrom a i p m R γ₁ ∧ x = cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁)
    (hx' : ∃ γ₁ hγ₁, IsSlideFrom a i p' m' R γ₁ ∧
      x' = cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁)
    (hx'' : ∃ γ₁ hγ₁, IsSlideFrom a i p'' m'' R γ₁ ∧
      x'' = cellLines (γ₁ ≫ (α.app (1 : ℕ)).app _) hγ₁)
    {η₀ : ((lineDiagram (gammaUnit A')).obj (op ⦋0⦌)) _⦋0⦌}
    (hη : ∀ j, pathEnd x j = ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    (hη' : ∀ j, pathEnd x' j = ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    (hη'' : ∀ j, pathEnd x'' j = ((gammaLines s).app (op ⦋0⦌)).app (op ⦋0⦌) η₀)
    {P P' P'' : RectanglePath (endsDomain Z n (totalPoint Z n z)) ⦋1⦌}
    {hfix : P.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
      SSet.const ((P.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _))}
    {hfix' : P'.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
      SSet.const ((P'.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _))}
    {hfix'' : P''.path SquareValues.secondVertex SquareValues.secondVertex (isBelow_self _) =
      SSet.const ((P''.at_ 0).point SquareValues.secondVertex SquareValues.secondVertex
        (isBelow_self _))}
    {S : V.SlidePins P} {S' : V.SlidePins P'} {S'' : V.SlidePins P''}
    (hS : V.IsReadAt G' w x hfix S) (hS' : V.IsReadAt G' w x' hfix' S')
    (hS'' : V.IsReadAt G' w x'' hfix'' S'')
    {hW : IsMarked (pinnedMark (stepSpace Y))} {a₁ o : MarkedBicat hW} {fi : a₁ ⟶ o}
    (hi : fi.edge = (V.circleArr (hW := hW) (P.at_ 0) 0 0 le_rfl).edge)
    (hi' : fi.edge = (V.circleArr (hW := hW) (P.at_ 1) 0 0 le_rfl).edge)
    (hj : fi.edge = (V.circleArr (hW := hW) (P'.at_ 0) 0 0 le_rfl).edge)
    (hj' : fi.edge = (V.circleArr (hW := hW) (P'.at_ 1) 0 0 le_rfl).edge)
    (hk : fi.edge = (V.circleArr (hW := hW) (P''.at_ 0) 0 0 le_rfl).edge)
    (hk' : fi.edge = (V.circleArr (hW := hW) (P''.at_ 1) 0 0 le_rfl).edge) :
    S.circleLoop hfix hi hi' ≫ S'.circleLoop hfix' hj hj' = S''.circleLoop hfix'' hk hk' := by
  obtain ⟨γ, hγ, hγR, rfl⟩ := hx
  obtain ⟨γ', hγ', hγR', rfl⟩ := hx'
  obtain ⟨γ'', hγ'', hγR'', rfl⟩ := hx''
  obtain ⟨s₂, hs₂, h₂, h₀, h₁, r, hr⟩ :=
    IsSlideFrom.exists_triangle W₀ hW₀ e₀ hR havoid hp hm hγR hγR' hγR''
  have hα : HasUnitFaceFamily 1 (n := 1) A (lineLevel ⦋0⦌) (s₂ ≫ (α.app (1 : ℕ)).app _) :=
    hs₂.map α
  have hedge : ∀ (k : Fin 3) {δ : Δ[1] ⟶ lengthCells (colouredPlanar E B) ⦋0⦌}
      (hδ : HasUnitFaceFamily 1 (n := 1) A (lineLevel ⦋0⦌) (δ ≫ (α.app (1 : ℕ)).app _)),
      SSet.stdSimplex.δ k ≫ s₂ = δ →
      SSet.stdSimplex.δ k ≫ cellLines (s₂ ≫ (α.app (1 : ℕ)).app _) hα =
        cellLines (δ ≫ (α.app (1 : ℕ)).app _) hδ := by
    rintro k δ hδ rfl
    rw [comp_cellLines]
    exact cellLines_congr (Category.assoc _ _ _).symm _ _
  obtain ⟨v, hv⟩ : ∃ v, cellLines (s₂ ≫ (α.app (1 : ℕ)).app _) hα ≫
      (gammaLines (F ≫ s)).app (op ⦋0⦌) = SSet.const v := by
    have hFs : α ≫ (F ≫ s) = planarForget E B ≫ (β₀ ≫ s) := by
      rw [← Category.assoc, hF, Category.assoc]
    let r' := (((β₀ ≫ s).app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋0⦌)))).app
      (op ⦋0⦌) r
    have hc : (s₂ ≫ (α.app (1 : ℕ)).app _) ≫ ((F ≫ s).app (1 : ℕ)).app _ = SSet.const r' :=
      (Category.assoc _ _ _).trans ((congrArg (s₂ ≫ ·) (congrArg
        (fun t : colouredPlanar E B ⟶ A =>
        (t.app (1 : ℕ)).app (op (loopIndex 1 (n := 1) (lineLevel ⦋0⦌)))) hFs)).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ ((β₀ ≫ s).app (1 : ℕ)).app _)
            hr).trans (SSet.const_comp _ _))))
    have hf' := hα.map (F ≫ s)
    have hr' : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋0⦌) r' := by
      refine (hasUnitFaceFamily_const_iff 1 A _ _).1 ?_
      have := hf'.comp (intervalVertex 0 ≫ SSet.stdSimplex.δ (2 : Fin 3))
      rwa [show (intervalVertex 0 ≫ SSet.stdSimplex.δ (2 : Fin 3)) ≫ (s₂ ≫ (α.app (1 : ℕ)).app _) ≫
        ((F ≫ s).app (1 : ℕ)).app _ = SSet.const r' from
          (congrArg ((intervalVertex 0 ≫ SSet.stdSimplex.δ (2 : Fin 3)) ≫ ·) hc).trans
            (SSet.comp_const _ _)] at this
    exact ⟨lineCell A r' hr', (cellLines_comp_relHomMap (F ≫ s) _ rfl hf').trans
      ((Category.id_comp _).symm.trans
        (comp_cellLines_eq_const (𝟙 _) _ ((Category.id_comp _).trans hc) hr'))⟩
  refine V.circleLoop_comp_of_readings hw₀ hw₁ hws _ hv (η₀ := η₀) (fun k j => ?_) ?_ ?_ ?_
    hi hi' hj hj' hk hk'
  · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
    · rw [hedge _ hγ' h₀]; exact hη' j
    · rw [hedge _ hγ'' h₁]; exact hη'' j
    · rw [hedge _ hγ h₂]; exact hη j
  · rw [hedge _ hγ h₂]; exact hS
  · rw [hedge _ hγ' h₀]; exact hS'
  · rw [hedge _ hγ'' h₁]; exact hS''

end LevelChains

end FusionFieldTheory.Handles.Tower

