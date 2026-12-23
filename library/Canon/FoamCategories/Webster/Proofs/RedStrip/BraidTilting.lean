/-
The bimodules of crossed red strands are tilting when their strips are.
-/
import Canon.FoamCategories.Webster.Proofs.RedStrip.BraidValue
import Canon.Lemmas.FloerLinks.Webster.Moves.BraidingProductIso
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingTransport

/-!
# Crossed red strands as tilting bimodules

When the map of `B_σ` to the strip from the first order to `σ` is bijective, it is semilinear along
the values of both algebras, so `B_σ` is tilting on both sides as soon as the strip is.

## Main statements

* `FloerLinks.Webster.RedStrip.isTiltingBimodule_braiding`: the transport.
* `FloerLinks.Webster.RedStrip.isTiltingBimodule_braidingGradedBimodule`: the same for the
  graded bimodule.
-/

noncomputable section

attribute [local instance] IsIdempotentElem.Corner.instModule
  IsIdempotentElem.Corner.instAlgebra

namespace FloerLinks.Webster.RedStrip

universe u v

open KLR KLR.StendhalTriple RedKLR MulOpposite
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {C : QuantumGroup.CartanDatum I}
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ}
  (hν : Finsupp.toMultiset μ = ν) (σ : Equiv.Perm (Fin l))
  (h1 : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹) (hπ : σ = σ * 1)

/-- **`B_σ` is tilting when its strip is**, given that the map to the strip is bijective. -/
theorem isTiltingBimodule_braiding
    (hb : Function.Bijective (braidingStrip hQ lam hν 1 σ h1 hπ))
    (ht :
      haveI := SMulCommClass.symm
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1).Corner
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ).Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
          (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1)
          (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
          (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ))
      IsTiltingBimodule
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1).Corner
        (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ).Corner
        (Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
          (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1)
          (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
          (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ))) :
    haveI := SMulCommClass.symm (TensorProductAlgebra Q lam ν)
      (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)ᵐᵒᵖ (BraidingBimodule Q lam σ ν)
    IsTiltingBimodule (TensorProductAlgebra Q lam ν) (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
      (BraidingBimodule Q lam σ ν) := by
  have := SMulCommClass.symm
    (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1).Corner
    (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ).Cornerᵐᵒᵖ
    (Strip (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
      (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) 1)
      (NonUnitalRingHom.id (CutBlock hQ.toOther lam μ))
      (isIdempotentElem_blockUnit (P := hQ.toOther) (lam := lam) (μ := μ) σ))
  have := SMulCommClass.symm (TensorProductAlgebra Q lam ν)
    (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)ᵐᵒᵖ (BraidingBimodule Q lam σ ν)
  set e := algebraValue hQ lam hν 1 h1
  set e' := algebraValue hQ lam hν σ (lam' := lam ∘ ⇑σ⁻¹) rfl
  set f := AddEquiv.ofBijective (braidingStrip hQ lam hν 1 σ h1 hπ) hb with hf
  have hA : ∀ a x, f (a • x) = e a • f x := fun a x => braidingStrip_smul hQ lam hν 1 σ h1 hπ a x
  have hB : ∀ b x, f (op b • x) = op (e' b) • f x :=
    fun b x => braidingStrip_op_smul hQ lam hν 1 σ h1 hπ rfl b x
  refine ht.of_semilinear e.symm e'.symm f.symm (fun a y => f.injective ?_)
    fun b y => f.injective ?_
  · rw [hA, f.apply_symm_apply, f.apply_symm_apply, e.apply_symm_apply]
  · rw [hB, f.apply_symm_apply, f.apply_symm_apply, e'.apply_symm_apply]

/-- **The graded bimodule of crossed red strands is tilting** in the same way. -/
theorem isTiltingBimodule_braidingGradedBimodule [Fintype I] [DecidableEq I] (D : ℕ) [NeZero D]
    [Fact (IsParameterPolynomials C Q)] {lam : Fin l → I → ℕ} {σ : Equiv.Perm (Fin l)}
    {h1 : lam = lam ∘ ⇑(1 : Equiv.Perm (Fin l))⁻¹} {hπ : σ = σ * 1}
    (hb : Function.Bijective (braidingStrip (Fact.out : IsParameterPolynomials C Q) lam
      (Multiset.toFinsupp_toMultiset ν) 1 σ h1 hπ))
    (ht :
      haveI := SMulCommClass.symm
        (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
          (lam := lam) (μ := ν.toFinsupp) 1).Corner
        (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
          (lam := lam) (μ := ν.toFinsupp) σ).Cornerᵐᵒᵖ
        (Strip (NonUnitalRingHom.id
            (CutBlock (Fact.out : IsParameterPolynomials C Q).toOther lam ν.toFinsupp))
          (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
            (lam := lam) (μ := ν.toFinsupp) 1)
          (NonUnitalRingHom.id
            (CutBlock (Fact.out : IsParameterPolynomials C Q).toOther lam ν.toFinsupp))
          (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
            (lam := lam) (μ := ν.toFinsupp) σ))
      IsTiltingBimodule
        (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
          (lam := lam) (μ := ν.toFinsupp) 1).Corner
        (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
          (lam := lam) (μ := ν.toFinsupp) σ).Corner
        (Strip (NonUnitalRingHom.id
            (CutBlock (Fact.out : IsParameterPolynomials C Q).toOther lam ν.toFinsupp))
          (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
            (lam := lam) (μ := ν.toFinsupp) 1)
          (NonUnitalRingHom.id
            (CutBlock (Fact.out : IsParameterPolynomials C Q).toOther lam ν.toFinsupp))
          (isIdempotentElem_blockUnit (P := (Fact.out : IsParameterPolynomials C Q).toOther)
            (lam := lam) (μ := ν.toFinsupp) σ))) :
    haveI := SMulCommClass.symm (TensorProductAlgebra Q lam ν)
      (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)ᵐᵒᵖ (braidingGradedBimodule C D Q lam σ ν).carrier
    IsTiltingBimodule (TensorProductAlgebra Q lam ν) (TensorProductAlgebra Q (lam ∘ ⇑σ⁻¹) ν)
      (braidingGradedBimodule C D Q lam σ ν).carrier :=
  isTiltingBimodule_braiding Fact.out lam (Multiset.toFinsupp_toMultiset ν) σ h1 hπ hb ht

end FloerLinks.Webster.RedStrip

end
