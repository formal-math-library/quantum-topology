import Canon.Lemmas.CGP.RenormalizedGraph
import Canon.Lemmas.Checks.RibbonDiagram.RowCut

/-!
# The renormalised invariant does not depend on the edge that is cut

For the unrolled quantum group of `sl(2)` at a root of unity, a closed ribbon graph `L` with an edge
coloured by a typical module `V_α` is cut open at this edge, and `F'(L)` is the number `d(α)` times
the scalar by which the open graph acts on `V_α`.  Here `d(α)` is the modified dimension.  The
result is the same for all edges with typical colours, so that `F'` is an invariant of `L`.

## Main results

* `Checks.RibbonDiagram.existsUnique_isRenormalizedValueAt_typicalModule`: a closed graph with an
  edge of typical colour has one number that is the value of `RibbonDiagramB.IsRenormalizedValueAt`
  at all typical colours of its edges.
* `Checks.RibbonDiagram.isRenormalizedValueAt_of_closure_neg`: the edge may be cut at a point where
  it runs downwards.
-/

universe w v u

open CategoryTheory MonoidalCategory RibbonDiagramB

namespace Checks.RibbonDiagram

section General

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A closed graph that is cut open at a point where an edge of simple colour `V` runs downwards has
the value `d` times the scalar by which the open graph acts on the dual of `V`. -/
theorem isRenormalizedValueAt_of_closure_neg [MonoidalPreadditive C] [MonoidalLinear k C]
    (hθ : TensorCat.IsRibbon θ) {V : C} (hV : ModifiedTrace.IsSimple k V) (d : k)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit}
    (T : RibbonDiagramB C (FreeMonoidalCategory.of (V, false)) (FreeMonoidalCategory.of (V, false)))
    (hT : IsotopicB (closure T) L) {c : k} (hc : eval θ T = c • 𝟙 (Vᘁ : C)) :
    IsRenormalizedValueAt θ V d L (d * c) := by
  refine ⟨hθ, hV, rotate T, c, ((isotopic_closure_rotate T).trans hT), ?_, rfl⟩
  let _ : ExactPairing (Vᘁ : C) V := objDualRowPairing hθ (FreeMonoidalCategory.of (V, false))
  have h : Pivotal.rightMate (Vᘁ : C) V (Vᘁ : C) V (c • 𝟙 (Vᘁ : C)) = c • 𝟙 V := by
    rw [CenterInduction.rightMate_smul, CenterInduction.rightMate_id]
  refine (eval_rotate_eq_rightMate hθ T).trans ?_
  rw [hc]
  exact h

variable {I : ObjectProperty C} {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k}

/-- If the scalar `d` of the simple colour `V` is the value of a trace on the identity of `V`, the
values at the colour `V` are values of the renormalised invariant of the trace. -/
theorem isRenormalizedValue_of_at (ht : ModifiedTrace.IsRightTrace θ I t) {V : C} (hV : I V) {d : k}
    (hd : t ⟨V, hV⟩ (𝟙 V) = d)
    {L : RibbonDiagramB C FreeMonoidalCategory.unit FreeMonoidalCategory.unit} {x : k}
    (h : IsRenormalizedValueAt θ V d L x) : IsRenormalizedValue θ I t L x := by
  obtain ⟨-, -, T, c, hT, hc, rfl⟩ := h
  refine ⟨ht, V, hV, T, hT, ?_⟩
  rw [hc, map_smul, hd, smul_eq_mul, mul_comm]

end General

open QuantumGroup UnrolledSl2

/-- **The invariant `F'` is independent of the edge that is cut.**  Let `L` be a closed ribbon graph
coloured by weight modules of the unrolled quantum group of `sl(2)` at `q = e^{iπ/r}`, with at least
one edge whose colour is a module `V_α` with `α` in `(ℂ ∖ ℤ) ∪ rℤ`.  There is exactly one number
which is the value `d(α) ⟨T⟩` for every such edge, where `T` is `L` cut open at the edge and `d(α)`
is the modified dimension. -/
theorem existsUnique_isRenormalizedValueAt_typicalModule (r : ℕ) [NeZero r]
    (L : RibbonDiagramB (WeightModuleB r) FreeMonoidalCategory.unit FreeMonoidalCategory.unit)
    (hL : ∃ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) ∧
      HasAdm (fun V => V = typicalModule r α) L) :
    ∃! x : ℂ, ∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      HasAdm (fun V => V = typicalModule r α) L →
        IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (CGP.modifiedDim r α)
          L x := by
  obtain ⟨t, ht⟩ := CGP.exists_isModifiedTrace r
  have hval : ∀ α : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      HasAdm (fun V => V = typicalModule r α) L → ∃ x, IsRenormalizedValueAt (WeightModuleB.twist r)
        (typicalModule r α) (CGP.modifiedDim r α) L x := by
    intro α _ h
    obtain ⟨V, rfl, T, hT⟩ := exists_closure_isotopic_of_hasAdm L h
    have hs : ModifiedTrace.IsSimple ℂ (typicalModule r α) :=
      typicalModule_smul_id_bijective (NeZero.pos r) α
    obtain ⟨c, hc⟩ := hs.2 (eval (WeightModuleB.twist r) T)
    exact ⟨_, ht.1.1, hs, T, c, hT, hc.symm, rfl⟩
  have huniq : ∀ α β : ℂ, ((∀ n : ℤ, α ≠ n) ∨ ∃ n : ℤ, α = n * r) →
      ((∀ n : ℤ, β ≠ n) ∨ ∃ n : ℤ, β = n * r) → ∀ x y : ℂ,
      IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r α) (CGP.modifiedDim r α) L x →
      IsRenormalizedValueAt (WeightModuleB.twist r) (typicalModule r β) (CGP.modifiedDim r β) L y →
      x = y := by
    intro α β hα hβ x y hx hy
    have hPα : isProjective (WeightModuleB r) (typicalModule r α) :=
      WeightModuleB.projective_typicalModule hα
    have hPβ : isProjective (WeightModuleB r) (typicalModule r β) :=
      WeightModuleB.projective_typicalModule hβ
    obtain ⟨-, V, hV, T, hT, rfl⟩ := isRenormalizedValue_of_at ht.1 hPα (ht.2 α hPα hα) hx
    obtain ⟨-, W, hW, T', hT', rfl⟩ := isRenormalizedValue_of_at ht.1 hPβ (ht.2 β hPβ hβ) hy
    exact (isRenormalizedValue_closure_row_iff ht.1 (X := FreeMonoidalCategory.of (W, true)) hW T'
      _).1 ⟨ht.1, V, hV, T, hT.trans hT'.symm, rfl⟩
  obtain ⟨α, hα, h⟩ := hL
  obtain ⟨x, hx⟩ := hval α hα h
  refine ⟨x, fun β hβ h' => ?_, fun y hy => huniq α α hα hα y x (hy α hα h) hx⟩
  obtain ⟨y, hy⟩ := hval β hβ h'
  rwa [huniq α β hα hβ x y hx hy]

end Checks.RibbonDiagram
