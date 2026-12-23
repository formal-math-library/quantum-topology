/-
Characters with zero differential are trivial; determinants of representations and their traces.
-/
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Distribution.Separation
import Canon.Lemmas.Comodule.Dual
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.IdealOperations
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Coalgebra.GroupLike

/-!
# The determinant of the adjoint representation

Let `k` be algebraically closed of characteristic zero and `G = Spec H` connected of finite type.

* `HopfAlgebra.eq_one_of_isGroupLikeElem`: a character of `G` with zero differential is trivial.
* `HopfAlgebra.isGroupLikeElem_det`: the determinant of a representation is a character.
* `HopfAlgebra.det_eq_one_of_forall_trace_eq_zero`: a representation in which `Lie G` acts by
  traceless operators has determinant one.
* `LieAlgebra.trace_ad_eq_zero_of_isCompl`: a Lie algebra with an ideal complementary to the
  derived ideal, as the Lie algebra of a reductive group, has traceless adjoint operators.

So the adjoint representation of a connected reductive group has determinant one, and the
bundle associated with a torsor and the adjoint representation has degree zero.
-/

noncomputable section

open Coalgebra TensorProduct WithConv

namespace LieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L : Type*} [CommRing K] [LieRing L] [LieAlgebra K L]

/-- If the derived ideal has a complementary ideal, the adjoint operators are traceless. -/
theorem trace_ad_eq_zero_of_isCompl {I : LieIdeal K L}
    (hI : IsCompl ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ I) (x : L) :
    LinearMap.trace K L (LieAlgebra.ad K L x) = 0 := by
  have hder : ∀ y ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆,
      LinearMap.trace K L (LieAlgebra.ad K L y) = 0 := by
    intro y hy
    rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.lieIdeal_oper_eq_linear_span] at hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨⟨a, _⟩, ⟨b, _⟩, rfl⟩ := hy
      rw [LieHom.map_lie, Ring.lie_def, map_sub, LinearMap.trace_mul_comm, sub_self]
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  have hx : x ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ⊔ I := hI.sup_eq_top.symm ▸ LieSubmodule.mem_top x
  obtain ⟨y, hy, z, hz, rfl⟩ := (LieSubmodule.mem_sup _ _ _).1 hx
  have hadz : LieAlgebra.ad K L z = 0 := LinearMap.ext fun w ↦ by
    have h₁ : ⁅z, w⁆ ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ :=
      LieSubmodule.lie_mem_lie trivial trivial
    have h₂ : ⁅z, w⁆ ∈ I := by
      rw [← lie_skew]
      exact neg_mem (I.lie_mem hz)
    have := hI.disjoint.le_bot (show ⁅z, w⁆ ∈ ⁅(⊤ : LieIdeal K L), (⊤ : LieIdeal K L)⁆ ⊓ I from
      ⟨h₁, h₂⟩)
    simpa using this
  rw [map_add, hadz, add_zero, hder y hy]

end LieAlgebra

namespace HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type*} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A character with zero differential is trivial. -/
theorem eq_one_of_isGroupLikeElem [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] {u : H} (hu : IsGroupLikeElem k u)
    (hξ : ∀ ξ : PointDerivation k H, PointDerivation.toForm k H ξ u = 0) : u = 1 := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_distribution_eq_zero (k := k) fun x ↦ ?_
  -- evaluation at a character is an algebra map of the convolution algebra
  have hev : ∀ {v : H}, IsGroupLikeElem k v →
      ∃ e : WithConv (H →ₗ[k] k) →ₐ[k] k, ∀ φ, e φ = φ.ofConv v := fun {v} hv ↦
    ⟨AlgHom.ofLinearMap
      { toFun := fun φ ↦ φ.ofConv v, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (show (1 : WithConv (H →ₗ[k] k)).ofConv v = 1 by
        simp [LinearMap.convOne_def, hv.counit_eq_one])
      (fun φ ψ ↦ show (φ * ψ).ofConv v = φ.ofConv v * ψ.ofConv v by
        simp [LinearMap.convMul_def, hv.comul_eq_tmul_self]), fun _ ↦ rfl⟩
  obtain ⟨e, he⟩ := hev hu
  obtain ⟨e₁, he₁⟩ := hev (show IsGroupLikeElem k (1 : H) from
    ⟨by simp, by simp [Algebra.TensorProduct.one_def]⟩)
  have h : e.comp (distribution k H) = e₁.comp (distribution k H) := by
    refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun ξ ↦ ?_)
    change e (distribution k H (UniversalEnvelopingAlgebra.ι k ξ)) =
      e₁ (distribution k H (UniversalEnvelopingAlgebra.ι k ξ))
    rw [he, he₁, distribution_ι]
    simp [hξ, PointDerivation.toForm_one]
  rw [map_sub, sub_eq_zero, ← he, ← he₁]
  exact DFunLike.congr_fun h x

variable {n : ℕ} {c : Fin n → Fin n → H}

/-- The determinant of a matrix of coefficients is a character. -/
theorem isGroupLikeElem_det (hc : FDComod.IsComatrix (k := k) c) :
    IsGroupLikeElem k (Matrix.of c).det := by
  constructor
  · rw [← Bialgebra.counitAlgHom_apply, AlgHom.map_det]
    convert Matrix.det_one (n := Fin n) (R := k)
    ext i j
    simp [Matrix.one_apply, hc.2]
  · rw [← Bialgebra.comulAlgHom_apply, AlgHom.map_det]
    have h : (Bialgebra.comulAlgHom k H).mapMatrix (Matrix.of c) =
        (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H).mapMatrix (Matrix.of c) *
          (Algebra.TensorProduct.includeRight : H →ₐ[k] H ⊗[k] H).mapMatrix (Matrix.of c) := by
      ext i j
      simp [Matrix.mul_apply, hc.1]
    rw [h, Matrix.det_mul, ← AlgHom.map_det, ← AlgHom.map_det]
    simp

/-- The differential of the determinant of a representation is the trace. -/
theorem toForm_det (hc : FDComod.IsComatrix (k := k) c) (ξ : PointDerivation k H) :
    PointDerivation.toForm k H ξ (Matrix.of c).det =
      ∑ i, PointDerivation.toForm k H ξ (c i i) := by
  let f := PointDerivation.toForm k H ξ
  let φ : H →ₐ[k] DualNumber k := AlgHom.ofLinearMap
    ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ (counit (R := k) (A := H)) +
      (TrivSqZeroExt.inrHom k k).restrictScalars k ∘ₗ f)
    (by ext <;> simp [f, PointDerivation.toForm_one])
    (fun a b ↦ by ext <;> simp [f, PointDerivation.toForm_mul, mul_comm])
  have hφ : φ.mapMatrix (Matrix.of c) = (Polynomial.aeval (DualNumber.eps : DualNumber k)).mapMatrix
      (1 + (Polynomial.X : Polynomial k) •
        (Matrix.of fun i j ↦ f (c i j)).map Polynomial.C) := by
    refine Matrix.ext fun i j ↦ ?_
    have hφc : φ (c i j) = TrivSqZeroExt.inl (if i = j then 1 else 0) +
        TrivSqZeroExt.inr (f (c i j)) := by
      simp [φ, hc.2, apply_ite (TrivSqZeroExt.inl (M := k))]
    change φ (c i j) = Polynomial.aeval (DualNumber.eps : DualNumber k)
      ((1 : Matrix (Fin n) (Fin n) (Polynomial k)) i j + Polynomial.X * Polynomial.C (f (c i j)))
    rw [hφc, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, Matrix.one_apply,
      apply_ite (Polynomial.aeval (DualNumber.eps : DualNumber k)), map_one, map_zero,
      apply_ite (TrivSqZeroExt.inl (M := k)), TrivSqZeroExt.inl_one, TrivSqZeroExt.inl_zero,
      TrivSqZeroExt.algebraMap_eq_inl]
    rw [show (DualNumber.eps : DualNumber k) = TrivSqZeroExt.inr 1 from rfl,
      TrivSqZeroExt.inr_mul_inl, op_smul_eq_smul, smul_eq_mul, mul_one]
  have h := congrArg Matrix.det hφ
  rw [← AlgHom.map_det, ← AlgHom.map_det, Matrix.det_one_add_X_smul] at h
  rw [map_add, map_add, map_one, map_smul, map_mul, map_pow, Polynomial.aeval_X, pow_two,
    DualNumber.eps_mul_eps, mul_zero, add_zero] at h
  have h' := congrArg TrivSqZeroExt.snd h
  change 0 + f (Matrix.of c).det = _ at h'
  simp only [zero_add, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_one, TrivSqZeroExt.snd_smul,
    DualNumber.eps, TrivSqZeroExt.snd_inr, smul_eq_mul, mul_one] at h'
  exact h'

/-- A representation in which the Lie algebra acts by traceless operators has determinant one. -/
theorem det_eq_one_of_forall_trace_eq_zero [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H]
    [ConnectedSpace (PrimeSpectrum H)] (hc : FDComod.IsComatrix (k := k) c)
    (htr : ∀ ξ : PointDerivation k H, ∑ i, PointDerivation.toForm k H ξ (c i i) = 0) :
    (Matrix.of c).det = 1 :=
  eq_one_of_isGroupLikeElem (isGroupLikeElem_det hc) fun ξ ↦ (toForm_det hc ξ).trans (htr ξ)

end HopfAlgebra
