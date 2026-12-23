/-
The renormalised invariant of a ribbon graph all of whose ribbons are reversed.
-/
import Canon.Lemmas.CGP.RenormalizedUnique
import Canon.Lemmas.CGP.ReversedRibbons.Drawn
import Canon.Lemmas.CGP.ReversedRibbons.Trace
import Canon.Lemmas.Checks.RibbonDiagram.RowCut
import Canon.Lemmas.Checks.UnrolledSl2.TwistUnique
import Canon.Lemmas.ModifiedTrace.ProjectiveTrace
import Canon.Lemmas.QuantumGroup.SemiRestricted.Simples
import Canon.Lemmas.RibbonDiagram.AdmissibleCut
import Canon.Lemmas.RibbonGraph.LegsOnCoupon

/-!
# The renormalised invariant of a ribbon graph with reversed ribbons

The functor `cartan r` of the weight modules of the unrolled quantum group of `sl(2)` to themselves
is braided and respects the twists.  Reversing all ribbons of a closed ribbon graph, and replacing
each colour `V` by a module whose dual is the image of `V`, does not change the renormalised
invariant.  The colours `V_α`, `α` not an integer, need not be replaced.

## Main definitions

* `CGP.ReversedRibbons.IsSelfDual`: the colours that need not be replaced.

## Main results

* `CGP.ReversedRibbons.isRenormalizedValue_reverse`: the values on a reversed graph.
* `CGP.ReversedRibbons.isKirbyColouredValue_reverse`: the values on a reversed graph, some ribbons of
  which are coloured by Kirby colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open scoped Manifold

noncomputable section

namespace CGP.ReversedRibbons

section Legs

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]

/-- Coupons on one square have the same legs when the ribbons of the two diagrams have the same
points, with their colours, on the square. -/
theorem legEnds_eq_of_plaque_eq {T T' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
    {k : Fin T.graph.coupons} {k' : Fin T'.graph.coupons}
    (hk : unitSquare.domRestrict (T.plaque k) = unitSquare.domRestrict (T'.plaque k'))
    (h : ∀ z, (∃ q ∈ unitSquare, T.plaque k q = z.1) → (z ∈ T.figure.1 ↔ z ∈ T'.figure.1))
    (top : Bool) :
    legEnds T'.graph T'.colouring.ribbon k' top = legEnds T.graph T.colouring.ribbon k top := by
  have hk' : ∀ q ∈ unitSquare, T'.plaque k' q = T.plaque k q := fun q hq =>
    (congrFun hk ⟨q, hq⟩).symm
  refine Diagram.map_legs_eq_of_isSameCoupon (M := ℝ × ℝ × ℝ) (I := 𝓘(ℝ, ℝ × ℝ × ℝ))
    (D := T) (D' := T') (g := id) (ψ := id) (ψ' := id) ?_ (N := univ) (N' := univ)
    (fun _ _ => mem_univ _) (injOn_id _) (fun _ _ => mem_univ _) (injOn_id _) ?_ ?_ ?_ ?_ top
  · exact ⟨Homeomorph.refl _, fun q => (congrFun hk q).symm, fun q => ⟨Iff.rfl, Iff.rfl⟩,
      fun q q' _ _ h => h⟩
  · intro q hq
    exact ⟨mdifferentiableAt_id, by rw [mfderiv_id]; exact Function.injective_id⟩
  · exact fun q hq => mdifferentiableAt_id
  · rintro z hz - ⟨q, hq, e⟩
    exact ⟨z, (h z ⟨q, hq, (hk' q hq).symm.trans e⟩).1 hz, mem_univ _, rfl⟩
  · rintro z hz - ⟨q, hq, e⟩
    exact ⟨z, (h z ⟨q, hq, e⟩).2 hz, mem_univ _, rfl, rfl, rfl⟩

variable {D : Type*} [Category D] [MonoidalCategory D] [RightRigidCategory D] [BraidedCategory D]
  {θD : 𝟭 D ≅ 𝟭 D} (hθD : TensorCat.IsRibbon θD) (F : C ⥤ D) [F.Monoidal] {c : C → D}
  (ι : ∀ V, F.obj V ≅ (c V)ᘁ) {Λ Λ' : Diagram (Boundary.empty : Boundary C) Boundary.empty}
  {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons}

/-- A recoloured diagram has the same ribbons on the coupons, when annuli are recoloured. -/
theorem mem_figure_iff_of_isRecolouring (hκ : ∀ i, Λ.graph.annular (κ i) = true) {V : Fin n → C}
    (h : Λ.IsRecolouring κ V Λ') {k : Fin Λ.graph.coupons}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : ∃ q ∈ unitSquare, Λ.plaque k q = z.1) : z ∈ Λ.figure.1 ↔ z ∈ Λ'.figure.1 := by
  obtain ⟨q, hq, e⟩ := hz
  have hn : ∀ i, ∀ s ∈ Icc (0 : ℝ) 1, z.1 ≠ Λ.strand (κ i) s := fun i s hs hi => by
    obtain ⟨_, _, hl, -⟩ := Λ.strand_plaque _ k s q hs hq (hi.symm.trans e.symm)
    exact absurd ((hκ i).symm.trans (Λ.annular_eq_false_of_mem_legs hl)) (by decide)
  rw [h.2]
  exact ⟨fun hz => ⟨_, hz, Or.inl ⟨hn, rfl⟩⟩, fun ⟨X, hX, hz⟩ => hz.elim
    (fun hz => by rw [← hz.2] at hX; exact hX) fun ⟨i, s, hs, hi, _⟩ => absurd hi (hn i s hs)⟩

/-- Reversing the ribbons of a diagram commutes with recolouring annuli. -/
theorem isRecolouring_reverse (hκ : ∀ i, Λ.graph.annular (κ i) = true) {V : Fin n → C}
    (h : Λ.IsRecolouring κ V Λ') :
    (reverse hθD F ι Λ).IsRecolouring κ (fun i => c (V i)) (reverse hθD F ι Λ') := by
  have key {k : Fin Λ.graph.coupons} {k' : Fin Λ'.graph.coupons}
      (e : (unitSquare.domRestrict (Λ.plaque k), Arrow.mk (Λ.colouring.coupon k)) =
        (unitSquare.domRestrict (Λ'.plaque k'), Arrow.mk (Λ'.colouring.coupon k'))) :
      (unitSquare.domRestrict (Λ.plaque k), Arrow.mk ((reverse hθD F ι Λ).colouring.coupon k)) =
        (unitSquare.domRestrict (Λ'.plaque k'),
          Arrow.mk ((reverse hθD F ι Λ').colouring.coupon k')) := by
    have e' : unitSquare.domRestrict (Λ.plaque k) = unitSquare.domRestrict (Λ'.plaque k') :=
      congrArg Prod.fst e
    have hl := legEnds_eq_of_plaque_eq e' fun z hz => mem_figure_iff_of_isRecolouring hκ h hz
    refine Prod.ext e' ((arrow_reverseColouring hθD F ι _ _ _).trans (Eq.trans ?_
      (arrow_reverseColouring hθD F ι _ _ _).symm))
    exact arrow_turnHom_congr hθD F ι (hl false).symm (hl true).symm
      ((arrow_eqToHom_conj _ _ _).trans ((congrArg Prod.snd e).trans
        (arrow_eqToHom_conj _ _ _).symm))
  refine ⟨Subset.antisymm ?_ ?_, Set.ext fun z => ?_⟩
  · rintro _ ⟨k', rfl⟩
    obtain ⟨k, hk⟩ := h.1.le ⟨k', rfl⟩
    exact ⟨k, key hk⟩
  · rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := h.1.ge ⟨k, rfl⟩
    exact ⟨k', (key hk'.symm).symm⟩
  · have hs (Λ : Diagram (Boundary.empty : Boundary C) Boundary.empty) :
        (reverse hθD F ι Λ).figure.1 =
          (fun z => (z.1, -z.2.1, z.2.2.1, c z.2.2.2)) '' Λ.figure.1 := strandFigure_reverse hθD F ι
    have hκ' (i : Fin n) (s : ℝ) :
        (reverse hθD F ι Λ).strand (κ i) s = Λ.strand (κ i) (1 - s) := by
      change Λ.strand (κ i) (flipParam (Λ.graph.annular (κ i)) s) = _
      rw [hκ i, flipParam_true]
    simp only [hκ']
    rw [hs, hs, h.2]
    constructor
    · rintro ⟨y, ⟨X, hX, hy⟩, rfl⟩
      refine ⟨c X, ⟨_, hX, rfl⟩, hy.imp (fun hy => ⟨fun i s hs => hy.1 i _ (Icc.one_sub_mem hs),
        congrArg c hy.2⟩) fun ⟨i, s, hs, e, hy⟩ => ⟨i, 1 - s, Icc.one_sub_mem hs,
          e.trans (congrArg (Λ.strand (κ i)) (sub_sub_cancel 1 s).symm), congrArg c hy⟩⟩
    · obtain ⟨p, τ, ν, W⟩ := z
      rintro ⟨X, ⟨y, hy, e⟩, hz⟩
      obtain ⟨rfl, rfl, rfl, rfl⟩ : y.1 = p ∧ -y.2.1 = τ ∧ y.2.2.1 = ν ∧ c y.2.2.2 = X := by
        simpa only [Prod.mk.injEq] using e
      obtain ⟨hn, rfl⟩ | ⟨i, s, hs, hi, rfl⟩ := hz
      · exact ⟨y, ⟨y.2.2.2, hy, Or.inl ⟨fun i s hs hi => hn i _ (Icc.one_sub_mem hs)
          (hi.trans (congrArg (Λ.strand (κ i)) (sub_sub_cancel 1 s).symm)), rfl⟩⟩, rfl⟩
      · exact ⟨(y.1, y.2.1, y.2.2.1, V i), ⟨y.2.2.2, hy, Or.inr ⟨i, 1 - s, Icc.one_sub_mem hs, hi,
          rfl⟩⟩, rfl⟩

omit [MonoidalCategory C] [RightRigidCategory C] [MonoidalCategory D] [RightRigidCategory D]
  [BraidedCategory D] in
/-- A row has a colour with a property when the turned row has one with a corresponding property. -/
theorem adm_of_adm_turnRow {I : ObjectProperty D} {J : ObjectProperty C} (h : ∀ V, I (c V) → J V) :
    ∀ {X : FreeMonoidalCategory (C × Bool)}, Adm I ((turnRow c).obj X) → Adm J X
  | .of a, hX => h a.1 hX
  | .unit, hX => hX
  | .tensor _ _, hX => hX.imp (adm_of_adm_turnRow h) (adm_of_adm_turnRow h)

/-- An expression has a colour with a property when the expression with reversed ribbons has one with
a corresponding property. -/
theorem hasAdm_of_hasAdm_turnExpr {I : ObjectProperty D} {J : ObjectProperty C}
    (h : ∀ V, I (c V) → J V) {X Y : FreeMonoidalCategory (C × Bool)} {f : RibbonDiagramB C X Y}
    (hf : HasAdm I (turnExpr hθD F ι f)) : HasAdm J f := by
  induction f with
  | comp f g ihf ihg => exact hf.imp ihf ihg
  | tensor f g ihf ihg => exact hf.imp ihf ihg
  | cup V =>
    have hf : ((False ∨ (I (c V) ∨ I (c V))) ∨ ((I (c V) ∨ I (c V)) ∨ (I (c V) ∨ I (c V)))) ∨
      ((I (c V) ∨ I (c V)) ∨ (I (c V) ∨ I (c V))) := hf
    exact Or.inr (Or.inl (h V (by simpa only [or_self, false_or] using hf)))
  | cap V =>
    have hf : ((I (c V) ∨ I (c V)) ∨ (I (c V) ∨ I (c V))) ∨ (((I (c V) ∨ I (c V)) ∨
      (I (c V) ∨ I (c V))) ∨ ((I (c V) ∨ I (c V)) ∨ False)) := hf
    exact Or.inl (Or.inl (h V (by simpa only [or_self, or_false] using hf)))
  | _ => exact hf.imp (adm_of_adm_turnRow h) (adm_of_adm_turnRow h)

end Legs

open QuantumGroup UnrolledSl2 WeightModuleB

variable {r : ℕ} [NeZero r]

variable (r) in
/-- The twist of the weight modules is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon (WeightModuleB.twist r) :=
  (Checks.UnrolledSl2.isRibbon_iff_eq_twist _).2 rfl

variable {c : WeightModuleB r → WeightModuleB r} (ι : ∀ V, (cartan r).obj V ≅ (c V)ᘁ)

/-- **The renormalised invariant has the same values on a closed ribbon graph and on the graph with
all its ribbons reversed**, when each colour `V` is replaced by a colour `c V` whose dual is the
twist of `V` by the Cartan involution. -/
theorem isRenormalizedValue_reverse {Λ : ClosedDiagram r} {x : ℂ} (h : IsRenormalizedValue r Λ x) :
    IsRenormalizedValue r (reverse (isRibbon_twist r) (cartan r) ι Λ) x := by
  obtain ⟨hr, t, ht, E, hE, hrt, V, hV, T, hT, rfl⟩ := h
  obtain ⟨E', hE', hiso⟩ := exists_isPresentedBy_reverse (isRibbon_twist r) (cartan r) ι
    (isRibbon_twist r) hE
  refine ⟨hr, t, ht, E', hE', ?_⟩
  have hV' : isProjective (WeightModuleB r) (c V)ᘁ :=
    Projective.of_iso (ι V) (projective_cartan hV)
  obtain ⟨-, W, hW, S, hS, e⟩ := (Checks.RibbonDiagram.isRenormalizedValue_closure_row_iff ht.1
    (X := FreeMonoidalCategory.of (c V, false))
    (Checks.RibbonDiagram.mem_of_rightDual_mem ht.1.2.1 hV')
    (turnExpr (isRibbon_twist r) (cartan r) ι T) (t ⟨V, hV⟩ (RibbonDiagramB.eval _ T))).2
    ((trace_cartan_map ht hV _).symm.trans (trace_conj ht (projective_cartan hV) hV' (ι V)
      (map_eval_comp_rowIso (isRibbon_twist r) (cartan r) ι cartan_map_twist T)).symm)
  exact ⟨hrt, W, hW, S, hS.trans ((isotopicB_turnExpr (isRibbon_twist r) (cartan r) ι hT).trans
    hiso.symm), e⟩

/-- The colour `V` is projective when `c V` is. -/
theorem projective_of_colour {V W : WeightModuleB r} (i : (cartan r).obj V ≅ Wᘁ)
    (hW : Projective W) : Projective V := by
  have h : Projective (Wᘁ : WeightModuleB r) :=
    Checks.RibbonDiagram.mem_of_rightDual_mem (I := isProjective (WeightModuleB r))
      ModifiedTrace.isIdeal_isProjective (Projective.of_iso (rightDualIso
        (X := (Wᘁ : WeightModuleB r)) inferInstance (objDualRowPairing (isRibbon_twist r)
          (FreeMonoidalCategory.of (W, false)))).symm hW)
  exact ((cartan r).asEquivalence.map_projective_iff V).1 (Projective.of_iso i.symm h)

/-- The renormalised invariant of a reversed graph has no other values. -/
theorem isRenormalizedValue_of_reverse {Λ : ClosedDiagram r} {x : ℂ}
    (h : IsRenormalizedValue r (reverse (isRibbon_twist r) (cartan r) ι Λ) x) :
    IsRenormalizedValue r Λ x := by
  obtain ⟨E, D, hD, hdef⟩ := Diagram.exists_isDeformableTo_drawn
    (X := FreeMonoidalCategory.unit) (Y := FreeMonoidalCategory.unit) Λ
  have hE : Λ.IsPresentedBy E := ⟨D, hD, hdef.symm⟩
  obtain ⟨E', hE', hiso⟩ := exists_isPresentedBy_reverse (isRibbon_twist r) (cartan r) ι
    (isRibbon_twist r) hE
  obtain ⟨hr, t, ht, E₁, hE₁, -, V, hV, T, hT, -⟩ := id h
  have h1 := hT.trans ((isotopicB_of_isPresentedBy (.refl _) hE₁ hE').trans hiso)
  have h2 : HasAdm (isProjective (WeightModuleB r))
      (turnExpr (isRibbon_twist r) (cartan r) ι E) :=
    (hasAdm_iff_of_isotopic h1).1 (Or.inl (Or.inr (Or.inl hV)))
  obtain ⟨W, hW, S, hS⟩ := exists_closure_isotopic_of_hasAdm E (hasAdm_of_hasAdm_turnExpr
    (isRibbon_twist r) (cartan r) ι (fun V hV => projective_of_colour (ι V) hV) h2)
  have h3 : IsRenormalizedValue r Λ (t ⟨W, hW⟩ (RibbonDiagramB.eval _ S)) :=
    ⟨hr, t, ht, E, hE, ht.1, W, hW, S, hS, rfl⟩
  exact (isRenormalizedValue_reverse ι h3).unique h ▸ h3

/-- The twist of the weight module `V` by the Cartan involution is isomorphic to the dual of `V`. -/
def IsSelfDual (V : WeightModuleB r) : Prop :=
  Nonempty ((cartan r).obj V ≅ Vᘁ)

/-- The modules `V_α`, with `α` not an integer, are self-dual. -/
theorem isSelfDual_typicalModule {α : ℂ} (hα : ∀ n : ℤ, α ≠ n) : IsSelfDual (typicalModule r α) :=
  ⟨(nonempty_cartan_typicalModule_iso (Or.inl hα)).some ≪≫
    (SemiRestricted.nonempty_rightDual_typicalModule_iso hα).some⟩

open Classical in
/-- For every weight module `V` there is a colour whose dual is the twist of `V` by the Cartan
involution; it is `V` itself when `V` is self-dual. -/
theorem exists_colour :
    ∃ c : WeightModuleB r → WeightModuleB r, (∀ V, IsSelfDual V → c V = V) ∧
      Nonempty (∀ V, (cartan r).obj V ≅ (c V)ᘁ) := by
  have h : ∀ V : WeightModuleB r, ∃ W : WeightModuleB r, (IsSelfDual V → W = V) ∧
      Nonempty ((cartan r).obj V ≅ Wᘁ) := by
    intro V
    by_cases hV : IsSelfDual V
    · exact ⟨V, fun _ => rfl, hV⟩
    · refine ⟨((cartan r).obj V)ᘁ, fun h => absurd h hV, ⟨?_⟩⟩
      exact rightDualIso (X := ((cartan r).obj V)ᘁ) (objDualRowPairing (isRibbon_twist r)
        (FreeMonoidalCategory.of ((cartan r).obj V, false))) inferInstance
  choose c h1 h2 using h
  exact ⟨c, h1, ⟨fun V => (h2 V).some⟩⟩

/-- The colours of the Kirby colours of degree not an integer are not replaced. -/
theorem colour_eq_of_mem_support (hc : ∀ V, IsSelfDual V → c V = V) {n : ℕ} {α : Fin n → ℂ}
    (hα : ∀ i (k : ℤ), α i ≠ k) {W : Fin n → WeightModuleB r}
    (hW : W ∈ Fintype.piFinset fun i => (kirbyColor r (α i)).support) :
    (fun i => c (W i)) = W := by
  refine funext fun i => ?_
  obtain ⟨k, -, hk⟩ := exists_of_mem_support_kirbyColor (Fintype.mem_piFinset.1 hW i)
  rw [hk]
  exact hc _ (isSelfDual_typicalModule fun m hm => hα i (m - k) (by
    push_cast
    rw [← hm]
    ring))

/-- **The renormalised invariant with Kirby colours has the same values on a ribbon graph and on the
graph with all its ribbons reversed.** -/
theorem isKirbyColouredValue_reverse (hc : ∀ V, IsSelfDual V → c V = V) {Λ : ClosedDiagram r}
    {n : ℕ} {κ : Fin n → Fin Λ.graph.ribbons} (hκ : ∀ i, Λ.graph.annular (κ i) = true)
    {α : Fin n → ℂ} (hα : ∀ i (k : ℤ), α i ≠ k) {x : ℂ} (h : IsKirbyColouredValue r Λ κ α x) :
    IsKirbyColouredValue r (reverse (isRibbon_twist r) (cartan r) ι Λ) κ α x := by
  obtain ⟨hr, v, hv, rfl⟩ := h
  refine ⟨hr, v, fun W hW => ?_, rfl⟩
  obtain ⟨Λ', hrec, hval⟩ := hv W hW
  refine ⟨reverse (isRibbon_twist r) (cartan r) ι Λ', ?_, isRenormalizedValue_reverse ι hval⟩
  have h := isRecolouring_reverse (isRibbon_twist r) (cartan r) ι hκ hrec
  rwa [colour_eq_of_mem_support hc hα hW] at h

end CGP.ReversedRibbons
