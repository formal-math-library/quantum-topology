/-
Tests for the renormalised invariant at a typical colour.
-/
import Canon.CGP.TypicalInvariant
import Canon.Lemmas.CGP.ModifiedTrace
import Canon.RibbonDiagram.Renormalized.Sanity
import Canon.Lemmas.QuantumGroup.UnrolledUniversal
import Canon.CGP.ModifiedDim.Sanity
import Canon.QuantumGroup.UnrolledTwist.Sanity

/-!
# Tests for `CGP.IsRenormalizedInvariant`

* The link with `RibbonDiagramB.IsRenormalizedValueAt`, the value at one colour with one scalar
  in a ribbon category: the twist of the weight modules is a ribbon structure, and the invariant
  is that value at a colour `V_α` with the scalar `d(α)`; and the link with
  `RibbonDiagramB.IsRenormalizedValue`, the invariant of the modified trace on the projective
  modules.
* Existence: every graph with two ends coloured `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has a closure with a
  value.
* The number does not depend on the edge that is cut nor on the point of the cut, and it is an
  isotopy invariant: isotopic closed graphs have at most one value, and a graph isotopic to the
  unknot, which is not a closure as an expression, has the value of the unknot.
* Values: the unknot coloured `V_α` has the value `d(α)` only, in particular `-1` for `r = 2`
  and `α = 0`; with one positive full twist it has the value `d(α) q^{(α² - (r - 1)²) / 2}` only;
  the Hopf link coloured `V_α`, `V_β` has the value `(-1)^{r-1} r q^{αβ}` only.
* Non-examples: for `r = 1` there is no value; the unknot coloured by a module `V_n`, for an
  integer `n` that is not a multiple of `r`, has no value: none of its edges has a typical
  colour.
-/

namespace CGP

open CategoryTheory QuantumGroup UnrolledSl2 WeightModuleB RibbonDiagramB

variable {r : ℕ} [NeZero r]

/-! ### The links with the general notions -/

/-- The twist of the weight modules is a ribbon structure: the standing assumption of the general
notion `RibbonDiagramB.IsRenormalizedValueAt` holds for it. -/
theorem isRibbon_weightModule_twist : TensorCat.IsRibbon (WeightModuleB.twist r) :=
  isRibbon_of_ribbonSum _ ribbonSum_twist

/-- The renormalised invariant is the value of `RibbonDiagramB.IsRenormalizedValueAt` at a colour
`V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, with the scalar `d(α)`, for the twist of the weight modules and
`r ≥ 2`. -/
theorem isRenormalizedInvariant_iff
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} :
    IsRenormalizedInvariant r L x ↔
      2 ≤ r ∧ ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
        IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (modifiedDim r α) L x :=
  ⟨fun ⟨hr, α, hα, h⟩ => ⟨hr, α, hα, isRibbon_weightModule_twist,
      typicalModule_smul_id_bijective (NeZero.pos r) α, h⟩,
    fun ⟨hr, α, hα, _, _, h⟩ => ⟨hr, α, hα, h⟩⟩

/-- A value at the colour `V_α` with the scalar `d(α)`, for `α` in `(ℂ ∖ ℤ) ∪ rℤ`, is a value of
the renormalised invariant. -/
theorem isRenormalizedInvariant_of_isRenormalizedValueAt (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ}
    (h : IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (modifiedDim r α) L x) :
    IsRenormalizedInvariant r L x :=
  isRenormalizedInvariant_iff.2 ⟨hr, α, hα, h⟩

/-- A value of the renormalised invariant is a value of the invariant of every modified trace
on the projective weight modules: the definition by cutting an edge with a typical colour is a
case of the definition by a trace on the ideal of projective modules. -/
theorem IsRenormalizedInvariant.isRenormalizedValue
    {L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (h : IsRenormalizedInvariant r L x)
    {t : ∀ P : (isProjective (WeightModuleB r)).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[ℂ] ℂ}
    (ht : IsModifiedTrace r t) :
    RibbonDiagramB.IsRenormalizedValue (WeightModuleB.twist r) (isProjective (WeightModuleB r)) t
      L x := by
  obtain ⟨-, α, hα, h⟩ := isRenormalizedInvariant_iff.1 h
  have hP : isProjective (WeightModuleB r) (typicalModule r α) := projective_typicalModule hα
  exact isRenormalizedValue_of_isRenormalizedValueAt ht.1 hP (ht.2 α hP hα) h

/-! ### Existence, independence of the cut and invariance -/

/-- The closure of a graph with one incoming and one outgoing end, both coloured `V_α` with `α`
in `(ℂ ∖ ℤ) ∪ rℤ`, has a value: the image of the graph is a scalar. -/
theorem exists_isRenormalizedInvariant_closure (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r)
    (T : RibbonDiagramB (WeightModuleB r) (FreeMonoidalCategory.of (typicalModule r α, true))
      (FreeMonoidalCategory.of (typicalModule r α, true))) :
    ∃ x : ℂ, IsRenormalizedInvariant r T.closure x := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  obtain ⟨c, hc⟩ := (typicalModule_smul_id_bijective (NeZero.pos r) α).2
    (RibbonDiagramB.eval (WeightModuleB.twist r) T)
  exact ⟨modifiedDim r α * c, isRenormalizedInvariant_of_isRenormalizedValueAt hr hα
    (isRenormalizedValueAt_closure ht.1.1 (typicalModule_smul_id_bijective (NeZero.pos r) α) _ T c
      hc.symm)⟩

/-- A value on a closed graph is a value on every isotopic closed graph. -/
theorem IsRenormalizedInvariant.of_isotopic
    {L L' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x : ℂ} (h : IsRenormalizedInvariant r L x) (hL : IsotopicB L L') :
    IsRenormalizedInvariant r L' x := by
  obtain ⟨hr, α, hα, h⟩ := isRenormalizedInvariant_iff.1 h
  exact isRenormalizedInvariant_of_isRenormalizedValueAt hr hα (h.of_isotopic hL)

/-- **The invariant is well defined.**  Two values on isotopic closed graphs are equal: the
number `d(α) ⟨T⟩` depends neither on the edge that is cut, nor on the point of the cut, nor on
the graph within its isotopy class. -/
theorem IsRenormalizedInvariant.unique
    {L L' : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    {x x' : ℂ} (h : IsRenormalizedInvariant r L x) (h' : IsRenormalizedInvariant r L' x')
    (hL : IsotopicB L L') : x = x' := by
  obtain ⟨t, ht⟩ := exists_isModifiedTrace r
  have h1 := h.isRenormalizedValue ht
  have h2 := (h'.of_isotopic hL.symm).isRenormalizedValue ht
  obtain ⟨-, V, hV, T, hT, rfl⟩ := h1
  exact ((isRenormalizedValue_closure_iff ht.1 ⟨V, hV⟩ T x').1 (h2.of_isotopic hT.symm)).symm

/-! ### Values -/

/-- The unknot coloured by `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has exactly one value: `F' = d(α)`. -/
theorem isRenormalizedInvariant_unknot_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsRenormalizedInvariant r
        (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = modifiedDim r α := by
  have h0 : IsRenormalizedInvariant r
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true))))
      (modifiedDim r α) :=
    isRenormalizedInvariant_of_isRenormalizedValueAt hr hα
      ((isRenormalizedValueAt_unknot_typicalModule_iff r hα _).2 rfl)
  exact ⟨fun h => h.unique h0 (IsotopicB.refl _), fun h => h ▸ h0⟩

/-- The twist of the module `V_α` is the scalar `q ^ ((α² - (r - 1)²) / 2)`. -/
theorem twist_hom_app_typicalModule_eq_smul (α : ℂ) :
    (WeightModuleB.twist r).hom.app (typicalModule r α) =
      qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) • 𝟙 (typicalModule r α) := by
  apply ObjectProperty.hom_ext
  apply Hopf.FDRep.hom_ext
  exact WeightModuleB.twist_hom_app_typicalModule α

/-- The invariant sees the framing: the unknot with one positive full twist coloured by `V_α`,
`α ∈ (ℂ ∖ ℤ) ∪ rℤ`, has exactly one value, `F' = d(α) q^{(α² - (r - 1)²) / 2}`, the modified
dimension times the twist of `V_α`. -/
theorem isRenormalizedInvariant_closure_twist_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (x : ℂ) :
    IsRenormalizedInvariant r
        (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (typicalModule r α, true)))) x ↔
      x = modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2) := by
  have h0 : IsRenormalizedInvariant r
      (closure (RibbonDiagramB.twist (FreeMonoidalCategory.of (typicalModule r α, true))))
      (modifiedDim r α * qPow r ((α ^ 2 - ((r : ℂ) - 1) ^ 2) / 2)) :=
    ⟨hr, α, hα, RibbonDiagramB.twist _, _, IsotopicB.refl _,
      twist_hom_app_typicalModule_eq_smul α, rfl⟩
  exact ⟨fun h => h.unique h0 (IsotopicB.refl _), fun h => h ▸ h0⟩

/-- The invariant is read up to isotopy: the unknot coloured by `V_α`, `α ∈ (ℂ ∖ ℤ) ∪ rℤ`,
followed by the empty graph is isotopic to the unknot, without being the closure of a graph as
an expression, and it has the value `d(α)`. -/
theorem isRenormalizedInvariant_unknot_comp_id (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) :
    IsRenormalizedInvariant r
      ((closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r α, true)))).comp
        (RibbonDiagramB.id FreeMonoidalCategory.unit)) (modifiedDim r α) :=
  ((isRenormalizedInvariant_unknot_iff hr hα _).2 rfl).of_isotopic (IsotopicB.comp_id _).symm

/-- For `r = 2` the unknot coloured by `V_0` has the value `d(0) = -1`. -/
theorem isRenormalizedInvariant_two_unknot_zero :
    IsRenormalizedInvariant 2
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule 2 0, true)))) (-1) := by
  have h := (isRenormalizedInvariant_unknot_iff (r := 2) le_rfl (α := 0)
    (Or.inr ⟨0, by simp⟩) (modifiedDim 2 0)).2 rfl
  rwa [modifiedDim_zero_right, show (-1 : ℂ) ^ (2 - 1) = -1 by norm_num] at h

/-- The Hopf link with linking number `1` and framings `0` coloured by `V_α`,
`α ∈ (ℂ ∖ ℤ) ∪ rℤ`, and `V_β` has exactly one value: `F' = (-1)^{r-1} r q^{αβ}`. -/
theorem isRenormalizedInvariant_hopf_iff (hr : 2 ≤ r) {α : ℂ}
    (hα : (∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) (β x : ℂ) :
    IsRenormalizedInvariant r (Links.hopf (typicalModule r α) (typicalModule r β)) x ↔
      x = (-1) ^ (r - 1) * r * qPow r (α * β) := by
  have h0 : IsRenormalizedInvariant r (Links.hopf (typicalModule r α) (typicalModule r β))
      ((-1) ^ (r - 1) * r * qPow r (α * β)) :=
    isRenormalizedInvariant_of_isRenormalizedValueAt hr hα
      (isRenormalizedValueAt_hopf_typicalModule hα β)
  exact ⟨fun h => h.unique h0 (IsotopicB.refl _), fun h => h ▸ h0⟩

/-! ### Non-examples -/

/-- For `r = 1`, outside the range `r ≥ 2` of the sources, there is no value. -/
theorem not_isRenormalizedInvariant_one
    (L : RibbonDiagramB (WeightModuleB 1) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (x : ℂ) : ¬ IsRenormalizedInvariant 1 L x := by
  rintro ⟨h, -⟩
  omega

/-- The unknot coloured by `V_n`, for an integer `n` that is not a multiple of `r`, has no
value: its only edge has the colour `V_n`, which is none of the modules `V_α` with `α` in
`(ℂ ∖ ℤ) ∪ rℤ`. -/
theorem not_isRenormalizedInvariant_unknot_intCast {n : ℤ} (hn : ¬ (r : ℤ) ∣ n) (x : ℂ) :
    ¬ IsRenormalizedInvariant r
      (closure (RibbonDiagramB.id (FreeMonoidalCategory.of (typicalModule r (n : ℂ), true)))) x := by
  intro h
  obtain ⟨-, α, hα, h⟩ := isRenormalizedInvariant_iff.1 h
  refine not_isRenormalizedValueAt_unknot _ _ _ _ (fun hV => ?_) x h
  have hαn : α = n := typicalModule_injective (NeZero.ne r) hV
  rcases hα with hα | ⟨m, hm⟩
  · exact hα n hαn
  · rw [hαn] at hm
    have h1 : n = m * r := by exact_mod_cast hm
    exact hn ⟨m, by rw [h1]; ring⟩

end CGP
