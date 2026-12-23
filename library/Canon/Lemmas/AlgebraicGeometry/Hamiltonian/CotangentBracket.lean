/-
The canonical Poisson bracket of the cotangent bundle of a group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.CotangentFunctions
import Canon.Lemmas.InvariantTheory.Comodule.Infinitesimal
import Canon.Lemmas.Poisson.Biderivation
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.FiniteStability
import Mathlib.Tactic.Abel

/-!
# The Poisson bracket of a cotangent bundle

In the left-invariant trivialisation `ℂ[G] ⊗ Sym 𝔤` the bracket is built from the left-invariant
derivations of `ℂ[G]` and the partial derivatives of `Sym 𝔤` along a basis of `𝔤`.

## Main results

* `ComplexAlgebraicGroup.exists_cotangentPoisson`: the bracket with `{f, f'} = 0`,
  `{η, f} = -η f` and `{η, η'} = -⁅η, η'⁆`.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra

/-- A derivation of the first factor, extended to a tensor product of algebras. -/
def Derivation.onFirstFactor {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (D : Derivation R A A) : Derivation R (A ⊗[R] B) (A ⊗[R] B) :=
  Derivation.mk' (D.toLinearMap.rTensor B) fun u v ↦ by
    simp only [smul_eq_mul]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
      | tmul c d =>
        simp [add_tmul, mul_comm d b]

/-- A derivation of the second factor, extended to a tensor product of algebras. -/
def Derivation.onSecondFactor {R A B : Type*} [CommRing R] [CommRing A] [Algebra R A] [CommRing B]
    [Algebra R B] (D : Derivation R B B) : Derivation R (A ⊗[R] B) (A ⊗[R] B) :=
  Derivation.mk' (D.toLinearMap.lTensor A) fun u v ↦ by
    simp only [smul_eq_mul]
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, mul_add, hx, hy]; ring
    | tmul a b =>
      induction v using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, add_mul, hx, hy]; ring
      | tmul c d =>
        simp [tmul_add, mul_comm c a]

namespace HopfAlgebra.PointDerivation

variable {k H : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The left-invariant derivation `(id ⊗ ξ) ∘ Δ` of a point derivation. -/
def leftInvariant (ξ : PointDerivation k H) : Derivation k H H :=
  Derivation.mk' ((RightComodule.self k H).reynolds (toForm k H ξ)) fun a b ↦ by
    have h := RightComodule.IsAlgebraCoaction.infinitesimal_mul
      (P := RightComodule.self k H) ⟨Bialgebra.comul_one, fun x y ↦ Bialgebra.comul_mul x y⟩
      (toForm_mul ξ) a b
    simp only [RightComodule.infinitesimal] at h
    rw [h, smul_eq_mul, smul_eq_mul]
    ring

/-- The values of a left-invariant derivation. -/
theorem leftInvariant_apply (ξ : PointDerivation k H) (f : H) :
    leftInvariant ξ f = TensorProduct.rid k H ((toForm k H ξ).lTensor H (comul f)) :=
  rfl

/-- Left-invariant derivations depend linearly on the point derivation. -/
theorem leftInvariant_smul_add (c : k) (ξ η : PointDerivation k H) (f : H) :
    leftInvariant (c • ξ + η) f = c • leftInvariant ξ f + leftInvariant η f := by
  simp only [leftInvariant_apply, map_add, map_smul, LinearMap.lTensor_add, LinearMap.lTensor_smul,
    LinearMap.add_apply, LinearMap.smul_apply]

/-- The bracket is the commutator of left-invariant derivations. -/
theorem leftInvariant_lie (ξ η : PointDerivation k H) (f : H) :
    leftInvariant ⁅ξ, η⁆ f =
      leftInvariant ξ (leftInvariant η f) - leftInvariant η (leftInvariant ξ f) := by
  let R : (H →ₗ[k] k) → H → H := fun φ a ↦ TensorProduct.rid k H (φ.lTensor H (comul a))
  have hcomp : ∀ φ ψ : H →ₗ[k] k, R φ (R ψ f) = R (toConv φ * toConv ψ).ofConv f := fun φ ψ ↦ by
    let Q := RightComodule.self k H
    have h1 : comul (R := k) (R ψ f) =
        ((TensorProduct.rid k H).toLinearMap ∘ₗ ψ.lTensor H ∘ₗ comul).lTensor H (comul f) := by
      have h := RightComodule.rid_lTensor_tensor (M := H) ψ (Q.coact.rTensor H (Q.coact f))
      rw [RightComodule.rid_lTensor_rTensor, Q.assoc_rTensor_coact,
        ← LinearMap.lTensor_comp_apply, LinearMap.comp_assoc] at h
      exact h
    simp only [R]
    rw [h1, ← LinearMap.lTensor_comp_apply]
    congr 3
    refine LinearMap.ext fun a ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearMap.convMul_apply]
    induction comul (R := k) a using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul b c => simp [mul_comm]
  have hlie : toForm k H ⁅ξ, η⁆ = (toConv (toForm k H ξ) * toConv (toForm k H η)).ofConv -
      (toConv (toForm k H η) * toConv (toForm k H ξ)).ofConv :=
    LinearMap.ext fun a ↦ toForm_lie ξ η a
  change R _ f = R _ (R _ f) - R _ (R _ f)
  rw [hcomp, hcomp]
  simp only [R, hlie, LinearMap.lTensor_sub, LinearMap.sub_apply, map_sub]

end HopfAlgebra.PointDerivation

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

/-- Functions on the group and linear functions on the fibre generate the functions on
`G × 𝔤*`. -/
theorem adjoin_cotangentFunctions :
    Algebra.adjoin ℂ (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G))) =
      ⊤ := by
  set B := Algebra.adjoin ℂ (Set.range (baseFunction (G := G)) ∪ Set.range (fibreFunction (G := G)))
  refine Algebra.eq_top_iff.mpr fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem B
  | add u v hu hv => exact add_mem hu hv
  | tmul f s =>
    rw [show f ⊗ₜ[ℂ] s = baseFunction f * (1 ⊗ₜ s) by simp [baseFunction]]
    refine mul_mem (Algebra.subset_adjoin (Or.inl ⟨f, rfl⟩)) ?_
    induction s using SymmetricAlgebra.induction with
    | algebraMap r =>
      rw [← Algebra.TensorProduct.includeRight_apply, AlgHom.commutes]
      exact B.algebraMap_mem r
    | ι η => exact Algebra.subset_adjoin (Or.inr ⟨η, rfl⟩)
    | mul a b ha hb => simpa using mul_mem ha hb
    | add a b ha hb => simpa [tmul_add] using add_mem ha hb

/-- The functions on `G × 𝔤*` are of finite type. -/
theorem finiteType_cotangentFunctions (G : ComplexAlgebraicGroup) :
    Algebra.FiniteType ℂ G.CotangentFunctions := by
  have : Algebra.FiniteType ℂ (SymmetricAlgebra ℂ G.LieAlg) :=
    Algebra.FiniteType.equiv inferInstance
      (SymmetricAlgebra.equivMvPolynomial (Module.finBasis ℂ G.LieAlg)).symm
  exact Algebra.FiniteType.trans (S := G.functions) inferInstance inferInstance

/-- The partial derivatives of `Sym 𝔤` along a basis. -/
theorem exists_partialDerivation (G : ComplexAlgebraicGroup) {n : ℕ}
    (b : Module.Basis (Fin n) ℂ G.LieAlg) :
    ∃ d : Fin n → Derivation ℂ (SymmetricAlgebra ℂ G.LieAlg) (SymmetricAlgebra ℂ G.LieAlg),
      ∀ i η, d i (SymmetricAlgebra.ι ℂ G.LieAlg η) = algebraMap ℂ _ (b.coord i η) := by
  classical
  let e := SymmetricAlgebra.equivMvPolynomial b
  let d := fun i ↦ Derivation.mk' (R := ℂ) (e.symm.toLinearMap ∘ₗ
      (MvPolynomial.pderiv i).toLinearMap ∘ₗ e.toLinearMap) fun s t ↦ by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, Derivation.coeFn_coe, map_mul,
      Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.symm_apply_apply]
  refine ⟨d, fun i η ↦ LinearMap.congr_fun (b.ext
    (f₁ := (d i).toLinearMap ∘ₗ SymmetricAlgebra.ι ℂ G.LieAlg)
    (f₂ := Algebra.linearMap ℂ _ ∘ₗ b.coord i) fun j ↦ ?_) η⟩
  by_cases hij : j = i
  · subst hij
    change e.symm (MvPolynomial.pderiv j (e _)) = algebraMap ℂ _ (b.coord j (b j))
    simp [e]
  · change e.symm (MvPolynomial.pderiv i (e _)) = algebraMap ℂ _ (b.coord i (b j))
    simp [e, hij]

/-- The canonical bracket of `T*G` in the left-invariant trivialisation. -/
theorem exists_cotangentPoisson (G : ComplexAlgebraicGroup) :
    ∃ P : PoissonAlgebra ℂ G.CotangentFunctions,
      (∀ f f', P.bracket (baseFunction f) (baseFunction f') = 0) ∧
      (∀ η f, P.bracket (fibreFunction η) (baseFunction f) =
        -baseFunction (PointDerivation.leftInvariant η f)) ∧
      ∀ η η', P.bracket (fibreFunction η) (fibreFunction η') = -fibreFunction ⁅η, η'⁆ := by
  classical
  let b := Module.finBasis ℂ G.LieAlg
  obtain ⟨d, hd⟩ := exists_partialDerivation G b
  let D := fun i ↦ Derivation.onSecondFactor (A := G.functions) (d i)
  let X := fun i ↦ Derivation.onFirstFactor (B := SymmetricAlgebra ℂ G.LieAlg)
    (PointDerivation.leftInvariant (b i))
  have hDb : ∀ i f, D i (baseFunction f) = 0 := fun i f ↦ by simp [D, Derivation.onSecondFactor]
  have hDf : ∀ i η, D i (fibreFunction η) = algebraMap ℂ _ (b.coord i η) := fun i η ↦ by
    simp [D, Derivation.onSecondFactor, hd, Algebra.algebraMap_eq_smul_one,
      Algebra.TensorProduct.one_def]
  have hXb : ∀ i f, X i (baseFunction f) = baseFunction (PointDerivation.leftInvariant (b i) f) :=
    fun i f ↦ by simp [X, Derivation.onFirstFactor]
  have hXf : ∀ i η, X i (fibreFunction η) = 0 := fun i η ↦ by
    simp [X, Derivation.onFirstFactor, fibreFunction]
  let L := fun i j ↦ fibreFunction ⁅b i, b j⁆
  have hL : ∀ i j, L j i = -L i j := fun i j ↦ by
    simp only [L, fibreFunction]
    rw [← lie_skew, map_neg, tmul_neg]
  let M := LinearMap.mul ℂ G.CotangentFunctions
  let br : G.CotangentFunctions →ₗ[ℂ] G.CotangentFunctions →ₗ[ℂ] G.CotangentFunctions :=
    -(∑ i, (M.compl₁₂ (D i).toLinearMap (X i).toLinearMap -
        (M.compl₁₂ (D i).toLinearMap (X i).toLinearMap).flip)) -
      ∑ i, ∑ j, L i j • M.compl₁₂ (D i).toLinearMap (D j).toLinearMap
  have hbr : ∀ a c, br a c = -(∑ i, (D i a * X i c - D i c * X i a)) -
      ∑ i, ∑ j, L i j * (D i a * D j c) := fun a c ↦ by
    simp [br, M, LinearMap.sum_apply]
  have hself : ∀ a, br a a = 0 := fun a ↦ by
    rw [hbr]
    have h : ∑ i, ∑ j, L i j * (D i a * D j a) = -∑ i, ∑ j, L i j * (D i a * D j a) := by
      conv_lhs => rw [Finset.sum_comm]
      simp only [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hL i j]; ring
    simp only [sub_self, Finset.sum_const_zero, neg_zero, zero_sub, neg_eq_zero]
    rw [eq_neg_iff_add_eq_zero, ← two_smul ℂ] at h
    exact (smul_eq_zero.mp h).resolve_left two_ne_zero
  have hleib : ∀ a c c', br a (c * c') = br a c * c' + c * br a c' := fun a c c' ↦ by
    have h1 : ∑ i, (D i a * X i (c * c') - D i (c * c') * X i a) =
        (∑ i, (D i a * X i c - D i c * X i a)) * c' +
          c * ∑ i, (D i a * X i c' - D i c' * X i a) := by
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Derivation.leibniz, smul_eq_mul]; ring
    have h2 : ∑ i, ∑ j, L i j * (D i a * D j (c * c')) =
        (∑ i, ∑ j, L i j * (D i a * D j c)) * c' + c * ∑ i, ∑ j, L i j * (D i a * D j c') := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        simp only [Derivation.leibniz, smul_eq_mul]; ring
    rw [hbr, hbr, hbr, h1, h2]
    ring
  have hbb : ∀ f f', br (baseFunction f) (baseFunction f') = 0 := fun f f' ↦ by simp [hbr, hDb]
  have hfb : ∀ η f, br (fibreFunction η) (baseFunction f) =
      -baseFunction (PointDerivation.leftInvariant η f) := fun η f ↦ by
    have hlin : PointDerivation.leftInvariant η f =
        ∑ i, b.coord i η • PointDerivation.leftInvariant (b i) f := by
      let l : G.LieAlg →ₗ[ℂ] G.functions :=
        { toFun := fun ζ ↦ PointDerivation.leftInvariant ζ f
          map_add' := fun ζ θ ↦ by simpa using PointDerivation.leftInvariant_smul_add 1 ζ θ f
          map_smul' := fun c ζ ↦ by
            simp [PointDerivation.leftInvariant_apply, LinearMap.lTensor_smul] }
      calc PointDerivation.leftInvariant η f = l (∑ i, b.coord i η • b i) := by
            rw [show ∑ i, b.coord i η • b i = η by simp [b.sum_repr]]; rfl
        _ = ∑ i, b.coord i η • l (b i) := by simp only [map_sum, map_smul]
        _ = _ := rfl
    simp [hbr, hDb, hDf, hXb, hlin, baseFunction, sum_tmul, ← Algebra.smul_def]
  have hff : ∀ η η', br (fibreFunction η) (fibreFunction η') = -fibreFunction ⁅η, η'⁆ :=
    fun η η' ↦ by
    have hlin : ⁅η, η'⁆ = ∑ i, ∑ j, (b.coord i η * b.coord j η') • ⁅b i, b j⁆ := by
      conv_lhs => rw [← b.sum_repr η, ← b.sum_repr η']
      simp only [sum_lie, lie_sum, smul_lie, lie_smul, smul_smul, Finset.smul_sum,
        Module.Basis.coord_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]
    rw [hbr]
    simp only [hDf, hXf, mul_zero, sub_zero, Finset.sum_const_zero, neg_zero, zero_sub, L,
      ← map_mul]
    rw [hlin]
    simp only [fibreFunction, map_sum, map_smul, tmul_sum, tmul_smul]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Algebra.commutes, ← Algebra.smul_def]
  have hswap : ∀ a c, br c a = -br a c := fun a c ↦ by
    have := hself (a + c)
    simp only [map_add, LinearMap.add_apply, hself, zero_add, add_zero] at this
    linear_combination this
  have hbf : ∀ η f, br (baseFunction f) (fibreFunction η) =
      baseFunction (PointDerivation.leftInvariant η f) := fun η f ↦ by
    rw [hswap, hfb, neg_neg]
  obtain ⟨P, hP⟩ := PoissonAlgebra.exists_bracket_eq hself hleib
    (adjoin_cotangentFunctions (G := G)) (by
      rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩) _ (⟨f', rfl⟩ | ⟨η', rfl⟩) _ (⟨f'', rfl⟩ | ⟨η'', rfl⟩) <;>
        simp only [hbb, hfb, hff, hbf, map_neg, map_zero, LinearMap.neg_apply,
          LinearMap.zero_apply, neg_neg, neg_zero, add_zero]
      all_goals simp [baseFunction, fibreFunction, PointDerivation.leftInvariant_lie, sub_tmul,
        lie_lie, tmul_sub]
      all_goals abel)
  exact ⟨P, hP ▸ hbb, hP ▸ hfb, hP ▸ hff⟩

end ComplexAlgebraicGroup
