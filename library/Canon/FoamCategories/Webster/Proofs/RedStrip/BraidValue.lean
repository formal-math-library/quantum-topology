/-
The bimodules of crossed red strands in the block of the extended KLR algebra.
-/
import Canon.FoamCategories.Webster.Proofs.RedKLR.StackProduct
import Canon.FoamCategories.Webster.Proofs.RedStrip.Block
import Canon.Bridge.Proofs.Stendhal.Equiv
import Canon.Lemmas.FloerLinks.Webster.CornerStrip

/-!
# Crossed red strands as strips between orders

For labels that are `lam` in the order `π`, the values of the diagrams of `B_σ` lie in the strip
between the orders `π` and `σ * π` of the block. The map respects both algebras, takes a diagram
over a diagram to the product, and moves along changes of the order.

## Main definitions

* `FloerLinks.Webster.RedStrip.algebraValue`: `T^lam` as the corner of its order.
* `FloerLinks.Webster.RedStrip.braidingStrip`: `B_σ` to the strip.

## Main statements

* `FloerLinks.Webster.RedStrip.val_braidingStrip_composeBraiding`: the product.
* `FloerLinks.Webster.RedStrip.braidingStrip_smul`,
  `FloerLinks.Webster.RedStrip.braidingStrip_op_smul`: the two actions.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap)
open KLR KLR.StendhalTriple RedKLR MulOpposite
open KLR.WStendhalDiagram (inversions)
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {lam' : Fin l → I → ℕ} {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (π σ : Equiv.Perm (Fin l))

/-- The tensor product algebra of the labels read in the order `π` as the corner of that
order. -/
def algebraValue (h : lam' = lam ∘ ⇑π⁻¹) : TensorProductAlgebra Q lam' ν ≃+*
    (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π).Corner :=
  h ▸ ((TensorProductAlgebra.otherEquiv hQ (lam ∘ ⇑π⁻¹) hν).toRingEquiv.trans
    (blockCornerEquiv hQ.toOther lam μ π).toRingEquiv)

/-- The value of the class of a diagram. -/
theorem val_algebraValue_mk (h : lam' = lam ∘ ⇑π⁻¹) (a : StendhalAlgebra Q lam' ν) :
    (algebraValue hQ lam hν π h (TensorProductAlgebra.mk Q lam' a)).val =
      blockMap hQ.toOther lam μ (orderEmbedding hQ.toOther lam μ π
        (StendhalAlgebra.toOther hQ _ hν (h ▸ a))) := by
  subst h
  show (blockCornerEquiv hQ.toOther lam μ π (TensorProductAlgebra.otherEquiv hQ _ hν
    (TensorProductAlgebra.mk Q _ a))).val = _
  rw [show TensorProductAlgebra.otherEquiv hQ _ hν (TensorProductAlgebra.mk Q _ a) = _ from
    TensorProductAlgebra.toOther_mk hQ hν a, val_blockCornerEquiv]

/-- The values on combinations of diagrams, in the block. -/
def diagramValue : WStendhalModule k lam' σ ν →ₗ[k] CutBlock hQ.toOther lam μ :=
  (blockMap hQ.toOther lam μ).toLinearMap ∘ₗ spanVal hQ lam lam' hν π σ

variable (h : lam' = lam ∘ ⇑π⁻¹)

/-- The values on `B_σ` of the labels read in the order `π`. -/
def braidingValue : BraidingBimodule Q lam' σ ν →ₗ[k] CutBlock hQ.toOther lam μ :=
  braidingLift Q (diagramValue hQ lam hν π σ (lam' := lam')) <| by
    refine le_trans (ker_braidingClass_le Q) (sup_le (fun x hx => ?_) fun x hx => ?_) <;>
      refine LinearMap.mem_ker.2 ?_ <;>
      rw [diagramValue, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    · subst h
      rw [spanVal_localRelationSpan hQ lam hν π hx, map_zero]
    · exact blockMap_eq_zero.2 (spanVal_violated hQ lam hν π hx)

/-- The value of a class. -/
theorem braidingValue_class (x : WStendhalModule k lam' σ ν) :
    braidingValue hQ lam hν π σ h (braidingClass Q lam' σ ν x) =
      blockMap hQ.toOther lam μ (quotientVal hQ lam hν π σ h (LocalWQuotient.mk x)) :=
  (braidingLift_class Q _ _ x).trans rfl

/-- The algebra at the top acts by its values. -/
theorem braidingValue_smul (a : TensorProductAlgebra Q lam' ν)
    (x : BraidingBimodule Q lam' σ ν) :
    braidingValue hQ lam hν π σ h (a • x) =
      (algebraValue hQ lam hν π h a).val * braidingValue hQ lam hν π σ h x := by
  subst h
  induction a using tensorProductAlgebra_induction generalizing x with
  | scalar r =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    rw [algebraMap_smul_braiding, map_smul, braidingValue_class,
      show algebraMap k (TensorProductAlgebra Q (lam ∘ ⇑π⁻¹) ν) r =
        TensorProductAlgebra.mk Q _ (algebraMap k _ r) from (AlgHom.commutes _ r).symm,
      val_algebraValue_mk, ← map_mul]
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, orderEmbedding_one,
      smul_mul_assoc, map_smul]
    refine congrArg (fun z => r • blockMap hQ.toOther lam μ z) ?_
    have h1 := quotientVal_top hQ lam hν π σ rfl 1 (LocalWQuotient.mk v)
    simp only [map_one, Module.End.one_apply, orderEmbedding_one] at h1
    exact h1
  | gen g =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    erw [BraidingBimodule.gen_smul_mk, braidingValue_class, braidingValue_class]
    rw [val_algebraValue_mk, ← map_mul]
    refine congrArg _ (Eq.trans ?_
      (quotientVal_top hQ lam hν π σ rfl (FreeAlgebra.ι k g) (LocalWQuotient.mk v)))
    rw [LocalWQuotient.topAction_mk, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    rw [BraidingBimodule.top_mul_smul, ha, hb, map_mul, IsIdempotentElem.Corner.val_mul,
      mul_assoc]
  | add a b ha hb =>
    rw [add_smul, map_add, ha, hb, map_add, IsIdempotentElem.Corner.val_add, add_mul]

/-- The algebra at the bottom acts by its values. -/
theorem braidingValue_op_smul {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹) (a : TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν)
    (x : BraidingBimodule Q lam' σ ν) :
    braidingValue hQ lam hν π σ h (op a • x) =
      braidingValue hQ lam hν π σ h x * (algebraValue hQ lam hν π' h' a).val := by
  induction a using tensorProductAlgebra_induction generalizing x with
  | scalar r =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    rw [op_algebraMap_smul_braiding, map_smul, braidingValue_class,
      show algebraMap k (TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν) r =
        TensorProductAlgebra.mk Q _ (StendhalAlgebra.mk Q _ (algebraMap k _ r)) by
          rw [AlgHom.commutes, AlgHom.commutes],
      val_algebraValue_mk, ← map_mul, ← quotientVal_bottom hQ lam hν π σ h hπ h',
      AlgHom.commutes, AlgHom.commutes, MulOpposite.algebraMap_apply, MulOpposite.unop_op,
      Module.algebraMap_end_apply, map_smul, map_smul]
  | gen g =>
    obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
    erw [BraidingBimodule.op_gen_smul_mk, braidingValue_class, braidingValue_class]
    rw [val_algebraValue_mk, ← map_mul, ← quotientVal_bottom hQ lam hν π σ h hπ h',
      LocalWQuotient.bottomAction_mk, FreeAlgebra.lift_ι_apply]
  | mul a b ha hb =>
    rw [BraidingBimodule.bottom_mul_smul, hb, ha, map_mul, IsIdempotentElem.Corner.val_mul,
      mul_assoc]
  | add a b ha hb =>
    rw [op_add, add_smul, map_add, ha, hb, map_add, IsIdempotentElem.Corner.val_add, mul_add]

/-- `B_σ` of the labels read in the order `π` to the strip from that order to `σ * π`. -/
def braidingStrip {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π) :
    BraidingBimodule Q lam' σ ν →+
      Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π)
        (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) π') where
  toFun x := Strip.mk (braidingValue hQ lam hν π σ h x)
    (by
      show blockUnit hQ.toOther lam μ π * _ = _
      rw [← show (algebraValue hQ lam hν π h 1).val = blockUnit hQ.toOther lam μ π by
        rw [map_one, IsIdempotentElem.Corner.val_one], ← braidingValue_smul, one_smul])
    (by
      have h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹ := by subst h; subst hπ; rfl
      show _ * blockUnit hQ.toOther lam μ π' = _
      rw [← show (algebraValue hQ lam hν π' h' 1).val = blockUnit hQ.toOther lam μ π' by
        rw [map_one, IsIdempotentElem.Corner.val_one], ← braidingValue_op_smul hQ lam hν π σ h hπ h',
        op_one, one_smul])
  map_zero' := Strip.ext (by simp)
  map_add' x y := Strip.ext (by simp)

/-- The value of the map to the strip. -/
@[simp]
theorem val_braidingStrip {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (x : BraidingBimodule Q lam' σ ν) :
    (braidingStrip hQ lam hν π σ h hπ x).val = braidingValue hQ lam hν π σ h x :=
  rfl

/-- The map respects the algebra at the top. -/
theorem braidingStrip_smul {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (a : TensorProductAlgebra Q lam' ν) (x : BraidingBimodule Q lam' σ ν) :
    braidingStrip hQ lam hν π σ h hπ (a • x) =
      algebraValue hQ lam hν π h a • braidingStrip hQ lam hν π σ h hπ x :=
  Strip.ext (by rw [val_braidingStrip, braidingValue_smul, Strip.val_smul]; rfl)

/-- The map respects the algebra at the bottom. -/
theorem braidingStrip_op_smul {π' : Equiv.Perm (Fin l)} (hπ : π' = σ * π)
    (h' : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π'⁻¹) (a : TensorProductAlgebra Q (lam' ∘ ⇑σ⁻¹) ν)
    (x : BraidingBimodule Q lam' σ ν) :
    braidingStrip hQ lam hν π σ h hπ (op a • x) =
      op (algebraValue hQ lam hν π' h' a) • braidingStrip hQ lam hν π σ h hπ x :=
  Strip.ext (by
    rw [val_braidingStrip, braidingValue_op_smul hQ lam hν π σ h hπ h', Strip.val_op_smul]; rfl)

/-- **A diagram over a diagram has the product of the values.** -/
theorem val_braidingStrip_composeBraiding {τ π₂ : Equiv.Perm (Fin l)} (hπ : π₂ = σ * π)
    (h₂ : lam' ∘ ⇑σ⁻¹ = lam ∘ ⇑π₂⁻¹) {π₃ : Equiv.Perm (Fin l)} (hπ₃ : π₃ = τ * π₂)
    (hπ' : π₃ = τ * σ * π) (hlen : inversions (τ * σ) = inversions σ + inversions τ)
    (x : BraidingBimodule Q lam' σ ν) (y : BraidingBimodule Q (lam' ∘ ⇑σ⁻¹) τ ν) :
    (braidingStrip hQ lam hν π (τ * σ) h hπ' (composeBraiding hlen Q x y)).val =
      (braidingStrip hQ lam hν π σ h hπ x).val *
        (braidingStrip hQ lam hν π₂ τ h₂ hπ₃ y).val := by
  obtain ⟨v, rfl⟩ := braidingClass_surjective Q x
  obtain ⟨w, rfl⟩ := braidingClass_surjective Q y
  rw [val_braidingStrip, val_braidingStrip, val_braidingStrip, composeBraiding_class,
    braidingValue_class, braidingValue_class, braidingValue_class, ← map_mul]
  subst hπ
  exact congrArg _ (spanVal_composeSpan hQ lam hν π σ τ hlen v w)

end FloerLinks.Webster.RedStrip

end
