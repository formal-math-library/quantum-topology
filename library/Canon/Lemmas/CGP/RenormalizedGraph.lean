/-
Lemmas on the renormalised invariant of ribbon graphs of the cube coloured by weight modules.
-/
import Canon.CGP.RenormalizedGraph
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.Lemmas.RibbonDiagram.ClosureFigure
import Canon.Lemmas.RibbonDiagram.ClosureTrace
import Canon.Lemmas.RibbonDiagram.Colours
import Canon.Lemmas.RibbonDiagram.Eval
import Canon.Lemmas.CGP.KirbyColor
import Canon.Lemmas.RibbonGraph.Deformation

/-!
# Lemmas on the renormalised invariant of ribbon graphs of the cube

* `RibbonGraphB.Diagram.isRecolouring_zero_iff`, `RibbonGraphB.Diagram.isRecolouring_of_paint`,
  `RibbonGraphB.Diagram.exists_isRecolouring_of_annular`: recolouring no ribbon, the only ribbon,
  and closed ribbons.
* `RibbonDiagramB.openHopf`: the open Hopf link as an expression in elementary graphs, with its
  image under the Reshetikhin–Turaev functor.
* `CGP.exists_isModifiedTrace`, `CGP.IsModifiedTrace.eq`: the modified trace on the projective
  weight modules exists and is unique.
* `CGP.isRenormalizedValue_iff_deformable`, `CGP.isColouredValue_zero_iff`: the values of `F'`
  through the expressions presenting a graph, and the values with no ribbon recoloured.
* `CGP.isRenormalizedValue_of_figure_eq_closure_typical`: the value `d(α) ⟨T⟩` of a graph cut on
  an edge coloured `V_α`.
* `CGP.not_isRenormalizedValue_of_forall_not_isProjective`: a graph without a projective colour
  has no value.
* `CGP.isKirbyColouredValue_of_values`: the value of a graph with a closed ribbon coloured by a
  Kirby colour.
-/

open CategoryTheory MonoidalCategory Set

noncomputable section

namespace RibbonGraphB.Diagram

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {A B : Boundary C}

/-- Recolouring no ribbon keeps the figure: a diagram is a recolouring of `Λ` along the empty
family exactly when it has the figure of `Λ`. -/
theorem isRecolouring_zero_iff (Λ Λ' : Diagram A B) (κ : Fin 0 → Fin Λ.graph.ribbons)
    (V : Fin 0 → C) : Λ.IsRecolouring κ V Λ' ↔ Λ'.figure = Λ.figure := by
  have hset : {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C |
      ∃ X : C, (z.1, z.2.1, z.2.2.1, X) ∈ Λ.figure.1 ∧
        ((∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s) ∧ z.2.2.2 = X ∨
          ∃ i, ∃ s ∈ Icc (0 : ℝ) 1, z.1 = Λ.strand (κ i) s ∧ z.2.2.2 = V i)} = Λ.figure.1 := by
    ext z
    constructor
    · rintro ⟨X, hX, (⟨-, rfl⟩ | ⟨i, -⟩)⟩
      · exact hX
      · exact i.elim0
    · intro hz
      exact ⟨z.2.2.2, hz, Or.inl ⟨fun i => i.elim0, rfl⟩⟩
  unfold IsRecolouring
  rw [hset]
  exact ⟨fun h => Prod.ext h.2 h.1, fun h => ⟨congrArg Prod.snd h, congrArg Prod.fst h⟩⟩

/-- On a diagram with at most one ribbon, a diagram whose figure is the figure of `Λ` with all
points coloured `V` is the recolouring of `Λ` by `V` along any family with one member. -/
theorem isRecolouring_of_paint {Λ Λ' : Diagram A B} [Subsingleton (Fin Λ.graph.ribbons)]
    (κ : Fin 1 → Fin Λ.graph.ribbons) (V : C) (h : Λ'.figure = Figure.paint V Λ.figure) :
    Λ.IsRecolouring κ (fun _ => V) Λ' := by
  have h2 : Λ'.figure.2 = (Figure.paint V Λ.figure).2 := congrArg Prod.snd h
  have h1 : Λ'.figure.1 = (Figure.paint V Λ.figure).1 := congrArg Prod.fst h
  refine ⟨h2, ?_⟩
  rw [h1]
  ext z
  constructor
  · rintro ⟨X, hX, hV⟩
    refine ⟨X, hX, Or.inr ⟨0, ?_⟩⟩
    obtain ⟨ρ, s, hs, a, -, b, -, c, e⟩ := hX
    refine ⟨s, hs, ?_, hV⟩
    rw [Subsingleton.elim (κ 0) ρ]
    exact congrArg Prod.fst e
  · rintro ⟨X, hX, (⟨hno, -⟩ | ⟨i, s, hs, -, hV⟩)⟩
    · exfalso
      obtain ⟨ρ, s, hs, a, -, b, -, c, e⟩ := hX
      apply hno 0 s hs
      rw [Subsingleton.elim (κ 0) ρ]
      exact congrArg Prod.fst e
    · exact ⟨X, hX, hV⟩

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A morphism with its source and its target transported along equalities of objects is the
same arrow. -/
theorem arrow_mk_eqToHom_comp {X X' Y Y' : C} (h₁ : X' = X) (h₂ : Y = Y') (f : X ⟶ Y) :
    Arrow.mk (eqToHom h₁ ≫ f ≫ eqToHom h₂) = Arrow.mk f := by
  subst h₁ h₂
  simp

/-- Closed ribbons can be recoloured: for distinct closed ribbons `κ i` of a diagram and
objects `V i` there is a diagram which is the given one with each ribbon `κ i` recoloured by
`V i`. -/
theorem exists_isRecolouring_of_annular {n : ℕ} (Λ : Diagram A B)
    (κ : Fin n → Fin Λ.graph.ribbons) (hκ : Function.Injective κ)
    (hann : ∀ i, Λ.graph.annular (κ i) = true) (V : Fin n → C) :
    ∃ Λ' : Diagram A B, Λ.IsRecolouring κ V Λ' := by
  classical
  let col : Fin Λ.graph.ribbons → C := fun ρ =>
    if h : ∃ i, κ i = ρ then V h.choose else Λ.colouring.ribbon ρ
  have hcol_κ : ∀ i, col (κ i) = V i := by
    intro i
    have h : ∃ j, κ j = κ i := ⟨i, rfl⟩
    simp only [col, dif_pos h]
    rw [hκ h.choose_spec]
  have hcol_ne : ∀ ρ, (∀ i, κ i ≠ ρ) → col ρ = Λ.colouring.ribbon ρ := by
    intro ρ h
    have h' : ¬ ∃ i, κ i = ρ := fun ⟨i, hi⟩ => h i hi
    simp only [col, dif_neg h']
  have hcol_na : ∀ ρ, Λ.graph.annular ρ = false → col ρ = Λ.colouring.ribbon ρ := by
    intro ρ h
    refine hcol_ne ρ fun i hi => ?_
    rw [← hi, hann i] at h
    exact Bool.noConfusion h
  have hbase : ∀ c top,
      Λ.graph.baseColour col c top = Λ.graph.baseColour Λ.colouring.ribbon c top := by
    intro c top
    unfold RibbonGraphB.baseColour
    congr 1
    refine List.map_congr_left fun b hb => ?_
    unfold RibbonGraphB.legColour
    rw [hcol_ne b.1 fun i hi => Λ.graph.annular_not_leg b.1 b.2 c top (hi ▸ hann i) hb]
  let Λ' : Diagram A B :=
    { Λ with
      colouring := ⟨col, fun c =>
        eqToHom (hbase c false) ≫ Λ.colouring.coupon c ≫ eqToHom (hbase c true).symm⟩
      free_end := fun b hb => by
        obtain ⟨top, a, ha, h1, h2⟩ := Λ.free_end b hb
        exact ⟨top, a, ha, (hcol_na b.1 hb.1).trans h1, h2⟩ }
  refine ⟨Λ', ?_, ?_⟩
  · change Λ'.couponFigure = Λ.couponFigure
    unfold Diagram.couponFigure
    congr 1
    funext c
    exact Prod.ext rfl (arrow_mk_eqToHom_comp _ _ _)
  · ext z
    constructor
    · rintro ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨Λ.colouring.ribbon ρ, ⟨ρ, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      by_cases h : ∃ i, κ i = ρ
      · obtain ⟨i, rfl⟩ := h
        exact Or.inr ⟨i, s, hs, rfl, hcol_κ i⟩
      · refine Or.inl ⟨fun i s' hs' hz => h ⟨i, ?_⟩, hcol_ne ρ fun i hi => h ⟨i, hi⟩⟩
        exact (Λ.strand_injective ρ (κ i) s s' hs hs' hz).1.symm
    · rintro ⟨X, ⟨ρ, s, hs, a, ha, b, hb, c, e⟩, hX⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, e4⟩ := e
      refine ⟨ρ, s, hs, a, ha, b, hb, c, ?_⟩
      have hcolz : z.2.2.2 = col ρ := by
        rcases hX with ⟨hno, hzX⟩ | ⟨i, s', hs', hz, hzV⟩
        · rw [hzX, e4, hcol_ne ρ fun i hi => hno i s hs (by rw [e1, hi])]
        · have hρ := (Λ.strand_injective ρ (κ i) s s' hs hs' (e1.symm.trans hz)).1
          rw [hzV, hρ, hcol_κ]
      exact Prod.ext e1 (Prod.ext e2 (Prod.ext e3 hcolz))

end RibbonGraphB.Diagram

namespace RibbonDiagramB

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- The open Hopf link: a strand coloured `V`, directed upwards, encircled by a closed ribbon
coloured `W`.  In elementary graphs: a cup creates the strands `(W, +)` and `(W, -)` on the
right of the strand `(V, +)`; the strand `(V, +)` crosses in front of `(W, +)`, which crosses
back in front of it; then the two strands of colour `W` are joined by the cap of the other
side, which is the full twist of `(W, +)`, the crossing of `(W, +)` in front of `(W, -)` and
the cap. -/
def openHopf (V W : C) :
    RibbonDiagramB C (FreeMonoidalCategory.of (V, true)) (FreeMonoidalCategory.of (V, true)) :=
  (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).inv).comp
    (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor (RibbonDiagramB.cup W)).comp
      ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
          (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (W, false))).inv).comp
        ((((RibbonDiagramB.crossing (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (W, true))).comp
            (RibbonDiagramB.crossing (FreeMonoidalCategory.of (W, true))
              (FreeMonoidalCategory.of (V, true)))).tensor
          (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))).comp
          ((RibbonDiagramB.struct (α_ (FreeMonoidalCategory.of (V, true))
              (FreeMonoidalCategory.of (W, true)) (FreeMonoidalCategory.of (W, false))).hom).comp
            (((RibbonDiagramB.id (FreeMonoidalCategory.of (V, true))).tensor
                (((RibbonDiagramB.twist (FreeMonoidalCategory.of (W, true))).tensor
                    (RibbonDiagramB.id (FreeMonoidalCategory.of (W, false)))).comp
                  ((RibbonDiagramB.crossing (FreeMonoidalCategory.of (W, true))
                      (FreeMonoidalCategory.of (W, false))).comp (RibbonDiagramB.cap W)))).comp
              (RibbonDiagramB.struct (ρ_ (FreeMonoidalCategory.of (V, true))).hom))))))

/-- The open Hopf link is drawn by a ribbon diagram of the cube. -/
theorem isDrawn_openHopf (V W : C) : (openHopf V W).IsDrawn :=
  isDrawn_of_couponsDrawn _ (by simp only [openHopf, CouponsDrawn, and_self])

variable [BraidedCategory C]

/-- The image of the open Hopf link under the Reshetikhin–Turaev functor is the right partial
trace over `W` of the double braiding of `V ⊗ W`. -/
theorem eval_openHopf (θ : 𝟭 C ≅ 𝟭 C) (V W : C) :
    eval θ (openHopf V W) =
      ModifiedTrace.rightPartialTrace θ W ((β_ V W).hom ≫ (β_ W V).hom) := by
  simp only [openHopf, eval_comp, eval_tensor, eval_struct, eval_id, eval_cup, eval_cap,
    eval_crossing, eval_twist, ModifiedTrace.rightPartialTrace, ModifiedTrace.twistedEvaluation,
    project_map_associator_hom, project_map_associator_inv, project_map_rightUnitor_hom,
    project_map_rightUnitor_inv, id_tensorHom, tensorHom_id]
  erw [id_tensorHom]
  rfl

end RibbonDiagramB

namespace CGP

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

/-- The modified trace on the projective weight modules exists. -/
theorem exists_isModifiedTrace (r : ℕ) [NeZero r] : ∃ t, IsModifiedTrace r t :=
  exists_isRightTrace_modifiedDim r

/-- The modified trace on the projective weight modules is unique: a right trace on the ideal
generated by the simple ambidextrous module `V_0` is determined by its value on the identity of
`V_0`. -/
theorem IsModifiedTrace.eq
    {t t' : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (ht' : IsModifiedTrace r t') : t = t' := by
  have h0 : (∀ a : ℤ, (0 : ℂ) ≠ a) ∨ ∃ a : ℤ, (0 : ℂ) = a * r := Or.inr ⟨0, by simp⟩
  have hamb : ModifiedTrace.IsAmbidextrous ℂ (WeightModuleB.twist r) (typicalModule r 0) :=
    isAmbidextrous_typicalModule _ (isRibbon_of_ribbonSum _ ribbonSum_twist) h0
  suffices H : ∀ (I : ObjectProperty (WeightModuleB r)),
      I = ModifiedTrace.rightIdealOf (typicalModule r 0) →
      ∀ (s s' : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ) (hP : I (typicalModule r 0)),
        ModifiedTrace.IsRightTrace (WeightModuleB.twist r) I s →
        ModifiedTrace.IsRightTrace (WeightModuleB.twist r) I s' →
        s ⟨_, hP⟩ (𝟙 _) = s' ⟨_, hP⟩ (𝟙 _) → s = s' from
    H _ (isProjective_eq_rightIdealOf h0) t t' (projective_typicalModule h0) ht.1 ht'.1
      (by rw [ht.2 0 _ h0, ht'.2 0 _ h0])
  rintro I rfl s s' hP hs hs' heq
  obtain ⟨u, hu, hu1⟩ := ModifiedTrace.exists_isRightTrace_rightIdealOf
    (WeightModuleB.twist r) hs.1 (typicalModule r 0) hamb
  have h1 : u ⟨typicalModule r 0, ModifiedTrace.rightIdealOf_self _⟩ (𝟙 _) = 1 := by
    simpa using hu1 1
  rw [hu.eq_smul_of_isAmbidextrous hamb h1 hs, hu.eq_smul_of_isAmbidextrous hamb h1 hs', heq]

/-- A sum over the families with one member is the sum over the members. -/
theorem sum_piFinset_fin_one {M β : Type*} [AddCommMonoid M] (s : Fin 1 → Finset β)
    (f : (Fin 1 → β) → M) : ∑ V ∈ Fintype.piFinset s, f V = ∑ U ∈ s 0, f fun _ => U := by
  refine Finset.sum_nbij' (fun V => V 0) (fun U _ => U) ?_ ?_ ?_ ?_ ?_
  · intro V hV
    exact Fintype.mem_piFinset.1 hV 0
  · intro U hU
    exact Fintype.mem_piFinset.2 fun i => by rw [Subsingleton.elim i 0]; exact hU
  · intro V _
    funext i
    rw [Subsingleton.elim i 0]
  · intro U _
    rfl
  · intro V _
    congr 1
    funext i
    rw [Subsingleton.elim i 0]

/-- The abbreviation for closed ribbon diagrams of the cube coloured by weight modules. -/
abbrev ClosedDiagram (r : ℕ) [NeZero r] : Type _ :=
  RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary (WeightModuleB r))
    RibbonGraphB.Boundary.empty

/-- For `r ≥ 2` the values of `F'` on `Λ` are the values of the renormalised invariant of the
modified trace on the expressions that present `Λ` up to isotopy. -/
theorem isRenormalizedValue_iff_deformable (hr : 2 ≤ r) {Λ : ClosedDiagram r} (x : ℂ) :
    IsRenormalizedValue r Λ x ↔ ∃ t, IsModifiedTrace r t ∧
      ∃ (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
        (D : ClosedDiagram r), D.figure = E.figure ∧ D.IsDeformableTo Λ ∧
          RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
            (isProjective (WeightModuleB r)) t E x :=
  ⟨fun ⟨_, t, ht, E, ⟨D, hD, hiso⟩, hval⟩ => ⟨t, ht, E, D, hD, hiso, hval⟩,
    fun ⟨t, ht, E, D, hD, hiso, hval⟩ => ⟨hr, t, ht, E, ⟨D, hD, hiso⟩, hval⟩⟩

/-- Graphs deformable into each other have the same values of `F'`. -/
theorem IsRenormalizedValue.of_isDeformableTo {Λ Λ₂ : ClosedDiagram r} {x : ℂ}
    (hx : IsRenormalizedValue r Λ x) (h : Λ.IsDeformableTo Λ₂) : IsRenormalizedValue r Λ₂ x := by
  obtain ⟨hr, t, ht, E, ⟨D, hD, hiso⟩, hval⟩ := hx
  exact ⟨hr, t, ht, E, ⟨D, hD, hiso.trans h⟩, hval⟩

/-- Colouring no ribbon by combinations: the values are those of `F'` on the graph. -/
theorem isColouredValue_zero_iff {Λ : ClosedDiagram r} (κ : Fin 0 → Fin Λ.graph.ribbons)
    (c : Fin 0 → WeightModuleB r →₀ ℂ) (x : ℂ) :
    IsColouredValue r Λ κ c x ↔ IsRenormalizedValue r Λ x := by
  have hpi : (Fintype.piFinset fun i => (c i).support) = {fun i => i.elim0} := by
    rw [Fintype.piFinset_of_isEmpty]
    ext V
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subsingleton.elim _ _
  constructor
  · rintro ⟨-, v, hv, rfl⟩
    obtain ⟨Λ', hrec, hval⟩ := hv (fun i => i.elim0) (by rw [hpi]; exact Finset.mem_singleton_self _)
    rw [hpi, Finset.sum_singleton]
    simpa using hval.of_isDeformableTo (RibbonGraphB.Diagram.isDeformableTo_of_figure_eq
      ((RibbonGraphB.Diagram.isRecolouring_zero_iff Λ Λ' κ _).1 hrec))
  · intro h
    refine ⟨h.1, fun _ => x, fun V _ =>
      ⟨Λ, (RibbonGraphB.Diagram.isRecolouring_zero_iff Λ Λ κ V).2 rfl, h⟩, ?_⟩
    rw [hpi, Finset.sum_singleton]
    simp

/-- The values on the recoloured graphs may be computed with one modified trace. -/
theorem IsColouredValue.exists_trace {n : ℕ} {Λ : ClosedDiagram r}
    {κ : Fin n → Fin Λ.graph.ribbons} {c : Fin n → WeightModuleB r →₀ ℂ} {x : ℂ}
    (h : IsColouredValue r Λ κ c x) :
    ∃ t, IsModifiedTrace r t ∧ ∃ v : (Fin n → WeightModuleB r) → ℂ,
      (∀ V ∈ Fintype.piFinset fun i => (c i).support,
        ∃ (Λ' : ClosedDiagram r) (E : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit
            FreeMonoidalCategory.unit),
          Λ.IsRecolouring κ V Λ' ∧ Λ'.IsPresentedBy E ∧
            RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
              (isProjective (WeightModuleB r)) t E (v V)) ∧
        x = ∑ V ∈ Fintype.piFinset fun i => (c i).support, (∏ i, c i (V i)) * v V := by
  obtain ⟨-, v, hv, rfl⟩ := h
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  refine ⟨t, ht, v, fun V hV => ?_, rfl⟩
  obtain ⟨Λ', hrec, -, t', ht', E, hpres, hval⟩ := hv V hV
  rw [ht'.eq ht] at hval
  exact ⟨Λ', E, hrec, hpres, hval⟩

/-- `F'` is not defined on a graph none of whose ribbons has a projective colour: such a graph
has no value. -/
theorem not_isRenormalizedValue_of_forall_not_isProjective {Λ : ClosedDiagram r}
    (h : ∀ V ∈ Λ.figure.colours, ¬ isProjective (WeightModuleB r) V) (x : ℂ) :
    ¬ IsRenormalizedValue r Λ x := by
  rintro ⟨-, t, ht, E, ⟨D, hD, hiso⟩, -, P, hP, T, hT, -⟩
  exact h P (RibbonDiagramB.mem_colours_figure_of_deformable_closure hT hD hiso) hP

/-- Two expressions in elementary graphs related by the moves of `RibbonDiagramB.IsotopicB` have
the same renormalised values for the modified trace: the value depends neither on the modified
trace, nor on the edge that is cut, nor on the point of the cut. -/
theorem eq_of_isRenormalizedValue_of_isotopic
    {t t' : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (ht' : IsModifiedTrace r t')
    {E E' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (hE : RibbonDiagramB.IsotopicB E E') {x x' : ℂ}
    (hx : RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
      (isProjective (WeightModuleB r)) t E x)
    (hx' : RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r)
      (isProjective (WeightModuleB r)) t' E' x') : x = x' := by
  rw [ht'.eq ht] at hx'
  obtain ⟨-, V, hV, T, hT, rfl⟩ := hx
  obtain ⟨-, V', hV', T', hT', rfl⟩ := hx'
  obtain ⟨φ, hφ, e⟩ := RibbonDiagramB.exists_mem_marks_closure ht.1 ⟨V, hV⟩ T
  obtain ⟨φ', hφ', e'⟩ := RibbonDiagramB.exists_mem_marks_closure ht.1 ⟨V', hV'⟩ T'
  have h := RibbonDiagramB.equiv_of_isotopic ht.1.1 (hT.trans (hE.trans hT'.symm)) φ hφ φ' hφ'
  rw [← e, ← e']
  exact h.val_eq ht.1 _

/-- The value of `F'` on a graph with the figure of the closure of an expression `T` cut on an
edge coloured by a projective module `P`: the modified trace of the image of `T` under the
Reshetikhin–Turaev functor. -/
theorem isRenormalizedValue_of_figure_eq_closure (hr : 2 ≤ r) {Λ : ClosedDiagram r}
    {P : WeightModuleB r} (hP : isProjective (WeightModuleB r) P)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (P, true))
      (FreeMonoidalCategory.of (P, true))}
    (hΛ : Λ.figure = T.closure.figure)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) :
    IsRenormalizedValue r Λ (t ⟨P, hP⟩ (RibbonDiagramB.eval (WeightModuleB.twist r) T)) :=
  ⟨hr, t, ht, T.closure, ⟨Λ, hΛ, Relation.EqvGen.refl _⟩, ht.1,
    P, hP, T, RibbonDiagramB.IsotopicB.refl _, rfl⟩

/-- The value `d(α) ⟨T⟩` of `F'` on a graph with the figure of the closure of an expression `T`
cut on an edge coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`. -/
theorem isRenormalizedValue_of_figure_eq_closure_typical (hr : 2 ≤ r) {Λ : ClosedDiagram r}
    {α : ℂ} (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))}
    (hΛ : Λ.figure = T.closure.figure) {a : ℂ}
    (hT : RibbonDiagramB.eval (WeightModuleB.twist r) T = a • 𝟙 (typicalModule r α)) :
    IsRenormalizedValue r Λ (modifiedDim r α * a) := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have h := isRenormalizedValue_of_figure_eq_closure hr (projective_typicalModule hα) hΛ ht
  rw [hT, map_smul, ht.2 α _ hα, smul_eq_mul, mul_comm] at h
  exact h

/-- A family of expressions `T U`, one for each colour `U` of their two ends, which differ only
by the colour, have no coupon and no point with a horizontal tangent, and are drawn in the cube.
Let `Λ` be a ribbon diagram with the figure of the closure of `T X`, and colour its ribbon by
the formal linear combination `c` of projective modules.  Then the linear combination of the
modified traces of the images of the `T U` is a value of `F'`. -/
theorem isColouredValue_closure_family (hr : 2 ≤ r)
    (T : ∀ U : WeightModuleB r, RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (U, true))
      (FreeMonoidalCategory.of (U, true)))
    (hT2 : ∀ U, (T U).figure.2 = ∅) (hTh : ∀ U, RibbonGraphB.Figure.horizontal (T U).figure = ∅)
    (hTp : ∀ U X, (T U).figure = RibbonGraphB.Figure.paint U (T X).figure)
    (hTd : ∀ U, (T U).IsDrawn) {X : WeightModuleB r} {Λ : ClosedDiagram r}
    (hΛ : Λ.figure = (T X).closure.figure) (κ : Fin 1 → Fin Λ.graph.ribbons)
    (c : WeightModuleB r →₀ ℂ)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) (y : WeightModuleB r → ℂ)
    (hy : ∀ U ∈ c.support, ∃ hP : isProjective (WeightModuleB r) U,
      t ⟨U, hP⟩ (RibbonDiagramB.eval (WeightModuleB.twist r) (T U)) = y U) :
    IsColouredValue r Λ κ (fun _ => c) (c.sum fun U a => a * y U) := by
  have := RibbonDiagramB.subsingleton_ribbons_of_figure_eq_closure (T X) (hT2 X) (hTh X) Λ hΛ
  refine ⟨hr, fun V => y (V 0), fun V hV => ?_, ?_⟩
  · have hU : V 0 ∈ c.support := Fintype.mem_piFinset.1 hV 0
    obtain ⟨hP, hval⟩ := hy _ hU
    obtain ⟨Λ', hΛ'⟩ : ∃ Λ' : ClosedDiagram r, Λ'.figure = (T (V 0)).closure.figure :=
      (hTd (V 0)).closure
    refine ⟨Λ', ?_, ?_⟩
    · have hV' : V = fun _ => V 0 := funext fun i => by rw [Subsingleton.elim i 0]
      rw [hV']
      apply RibbonGraphB.Diagram.isRecolouring_of_paint
      rw [hΛ', hΛ]
      exact RibbonDiagramB.paint_figure_closure _ _ (hTp _ _)
    · have h := isRenormalizedValue_of_figure_eq_closure hr hP hΛ' ht
      rwa [hval] at h
  · rw [sum_piFinset_fin_one]
    simp [Finsupp.sum]

/-- One ribbon coloured by a formal linear combination `c`: if for every module `U` of the
support of `c` the graph with the ribbon recoloured by `U` has the value `y U`, then the graph
has the value `∑_U c(U) y(U)`. -/
theorem isColouredValue_of_values (hr : 2 ≤ r) {Λ : ClosedDiagram r}
    (ρ : Fin Λ.graph.ribbons) (c : WeightModuleB r →₀ ℂ) (y : WeightModuleB r → ℂ)
    (hy : ∀ U ∈ c.support, ∃ Λ' : ClosedDiagram r,
      Λ.IsRecolouring (fun _ : Fin 1 => ρ) (fun _ => U) Λ' ∧
        IsRenormalizedValue r Λ' (y U)) :
    IsColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => c) (c.sum fun U a => a * y U) := by
  refine ⟨hr, fun V => y (V 0), fun V hV => ?_, ?_⟩
  · have hU : V 0 ∈ c.support := Fintype.mem_piFinset.1 hV 0
    obtain ⟨Λ', hrec, hval⟩ := hy _ hU
    have hV' : V = fun _ => V 0 := funext fun i => by rw [Subsingleton.elim i 0]
    exact ⟨Λ', by rw [hV']; exact hrec, hval⟩
  · rw [sum_piFinset_fin_one]
    simp [Finsupp.sum]

omit [NeZero r] in
/-- The modules of a Kirby colour `Ω_α` are the modules `V_{α + k}`, `k ∈ H_r`. -/
theorem exists_of_mem_support_kirbyColor {α : ℂ} {U : WeightModuleB r}
    (hU : U ∈ (kirbyColor r α).support) : ∃ k ∈ weightSet r, U = typicalModule r (α + k) := by
  by_contra h
  rw [Finsupp.mem_support_iff] at hU
  apply hU
  unfold kirbyColor
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_eq_zero fun k hk => Finsupp.single_eq_of_ne fun e => h ⟨k, hk, e⟩

/-- The coefficient of `V_{α + k}`, `k ∈ H_r`, in the Kirby colour `Ω_α` is `d(α + k)`. -/
theorem kirbyColor_apply_typicalModule_add (α : ℂ) {k : ℤ} (hk : k ∈ weightSet r) :
    kirbyColor r α (typicalModule r (α + k)) = modifiedDim r (α + k) := by
  unfold kirbyColor
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem k hk fun k' _ hne =>
    Finsupp.single_eq_of_ne fun e => hne ?_, Finsupp.single_eq_same]
  have h := add_left_cancel (typicalModule_injective (NeZero.ne r) e)
  exact_mod_cast h.symm

/-- The open Hopf link of `V_β` around `V_α` is the scalar `∑_{j < r} q^(α (β + r - 1 - 2 j))`. -/
theorem eval_openHopf_typicalModule (α β : ℂ) :
    RibbonDiagramB.eval (WeightModuleB.twist r)
        (RibbonDiagramB.openHopf (typicalModule r α) (typicalModule r β)) =
      (∑ j : Fin r, qPow r (α * (β + r - 1 - 2 * (j : ℕ)))) • 𝟙 (typicalModule r α) := by
  rw [RibbonDiagramB.eval_openHopf]
  exact rightPartialTrace_monodromy_typicalModule _ ribbonSum_twist α β

/-- `d(α) ∑_{j < r} q^(α (β + r - 1 - 2 j)) = (-1)^(r - 1) r q^(α β)` for `α` not an integer. -/
theorem modifiedDim_mul_sum_qPow {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) (β : ℂ) :
    modifiedDim r α * ∑ j : Fin r, qPow r (α * (β + r - 1 - 2 * (j : ℕ))) =
      (-1) ^ (r - 1) * r * qPow r (α * β) := by
  have hr : r ≠ 0 := NeZero.ne r
  have h1 : ∑ j : Fin r, qPow r (α * (β + r - 1 - 2 * (j : ℕ))) =
      qPow r (α * β) * ∑ j ∈ Finset.range r, qPow r (α * (r - 1 - 2 * j)) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => qPow r (α * (β + r - 1 - 2 * (j : ℕ)))) r,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← QPow.add]
    exact QPow.congr r (by ring)
  have h2 := sum_qPow_mul_qBrace (r := r) α
  have h3 : qBrace r (r * α) ≠ 0 := by
    rw [Ne, QBrace.eq_zero_iff hr]
    rintro ⟨n, hn⟩
    exact hα n (mul_left_cancel₀ (Nat.cast_ne_zero.2 hr) (by rw [hn]; ring))
  have h4 : modifiedDim r α = (-1) ^ (r - 1) * r * qBrace r α / qBrace r (r * α) :=
    ModifiedDim.eq_of_not_int hr hα
  rw [h1, h4]
  field_simp
  linear_combination qPow r (α * β) * h2

/-- A closed ribbon coloured by the Kirby colour `Ω_α`: if the graph with the ribbon recoloured
by `V_{α + k}` has the value `y k`, for each `k ∈ H_r`, then the graph has the value
`∑_{k ∈ H_r} d(α + k) y(k)`. -/
theorem isKirbyColouredValue_of_values (hr : 2 ≤ r) {α : ℂ} {Λ : ClosedDiagram r}
    (ρ : Fin Λ.graph.ribbons) (Λ' : ℤ → ClosedDiagram r)
    (hΛ' : ∀ k ∈ weightSet r,
      Λ.IsRecolouring (fun _ : Fin 1 => ρ) (fun _ => typicalModule r (α + k)) (Λ' k))
    (y : ℤ → ℂ)
    (hy : ∀ k ∈ weightSet r, IsRenormalizedValue r (Λ' k) (y k)) :
    IsKirbyColouredValue r Λ (fun _ : Fin 1 => ρ) (fun _ => α)
      (∑ k ∈ weightSet r, modifiedDim r (α + k) * y k) := by
  classical
  have hinj : ∀ k k' : ℤ, typicalModule r (α + k) = typicalModule r (α + k') → k = k' := by
    intro k k' h
    have h1 := typicalModule_injective (NeZero.ne r) h
    exact_mod_cast add_left_cancel h1
  let y' : WeightModuleB r → ℂ := fun U =>
    if h : ∃ k : ℤ, U = typicalModule r (α + k) then y h.choose else 0
  have hy' : ∀ k : ℤ, y' (typicalModule r (α + k)) = y k := by
    intro k
    have h : ∃ k' : ℤ, typicalModule r (α + k) = typicalModule r (α + k') := ⟨k, rfl⟩
    simp only [y', dif_pos h]
    rw [← hinj _ _ h.choose_spec]
  have h := isColouredValue_of_values hr ρ (kirbyColor r α) y' (by
    intro U hU
    obtain ⟨k, hk, rfl⟩ := exists_of_mem_support_kirbyColor hU
    exact ⟨Λ' k, hΛ' k hk, by rw [hy']; exact hy k hk⟩)
  rw [kirbyColor_sum (r := r) α (fun U a => a * y' U) (fun U => zero_mul _)
    (fun U c₁ c₂ => add_mul _ _ _)] at h
  unfold IsKirbyColouredValue
  convert h using 1
  exact Finset.sum_congr rfl fun k _ => by rw [hy']

end CGP

end
