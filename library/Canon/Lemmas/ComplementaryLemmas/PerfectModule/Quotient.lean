import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Basic
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Finiteness of a module over the quotients of a ring

Let `J' ≤ J` be ideals of a commutative ring `Z` and `M` a `Z`-module killed by `J`, so that `M` is
a module over `Z ⧸ J` and over `Z ⧸ J'`.  As `(Z ⧸ J) ⊗ M` and `(Z ⧸ J') ⊗ M` are both `M`, these
tensor products are used for the two module structures.

* If `J ⧸ J'` is finitely generated, then `M` is finitely presented over `Z ⧸ J` exactly when it is
  finitely presented over `Z ⧸ J'`.
* If `Z ⧸ J` has a finite resolution by finitely generated projective modules over `Z ⧸ J'`, and `M`
  has one over `Z ⧸ J`, then `M` has one over `Z ⧸ J'`.
-/

universe u v

open TensorProduct

namespace ComplementaryLemmas

/-- A module with a finite resolution by finitely generated projective modules is finitely
presented. -/
theorem Resolved.finitePresentation {R : Type u} [Ring R] {M : Type v} [AddCommGroup M] [Module R M]
    (h : Resolved R M) : Module.FinitePresentation R M := by
  obtain ⟨n, h⟩ := h
  induction n generalizing M with
  | zero =>
    have := h.1
    have := h.2
    exact Module.finitePresentation_of_projective R M
  | succ n ih =>
    obtain ⟨P, _, _, f, h1, h2, h3, h4⟩ := h
    have := Module.finitePresentation_of_projective R P
    have := ih h4
    exact Module.finitePresentation_of_surjective f h3 (Module.Finite.iff_fg.1 inferInstance)

variable {Z : Type u} [CommRing Z] {J J' I : Ideal Z} {M : Type v} [AddCommGroup M] [Module Z M]

/-- A module `M` killed by `J` is `(Z ⧸ J) ⊗ M`. -/
theorem bijective_one_tmul (hM : ∀ z ∈ J, ∀ m : M, z • m = 0) :
    Function.Bijective fun m : M => (1 : Z ⧸ J) ⊗ₜ[Z] m := by
  have h0 : J • (⊤ : Submodule Z M) = ⊥ :=
    (Submodule.smul_le.2 fun z hz m _ => by rw [hM z hz m]; exact zero_mem _).antisymm bot_le
  have h1 : (fun m : M => (1 : Z ⧸ J) ⊗ₜ[Z] m) =
      (quotTensorEquivQuotSMul M J).symm ∘ Submodule.Quotient.mk := funext fun m => by
    rw [Function.comp_apply, LinearEquiv.eq_symm_apply, ← map_one (Ideal.Quotient.mk J),
      quotTensorEquivQuotSMul_mk_tmul, one_smul]
  rw [h1]
  refine (LinearEquiv.bijective _).comp ⟨fun x y hxy => ?_, Submodule.Quotient.mk_surjective _⟩
  rwa [Submodule.Quotient.eq, h0, Submodule.mem_bot, sub_eq_zero] at hxy

/-- For a module `M` over `Z ⧸ J`, the module `(Z ⧸ J) ⊗ M` over `Z ⧸ J` is `M`. -/
theorem nonempty_equiv_tensor [Module (Z ⧸ J) M] [IsScalarTower Z (Z ⧸ J) M] :
    Nonempty (M ≃ₗ[Z ⧸ J] (Z ⧸ J) ⊗[Z] M) := by
  have hM : ∀ z ∈ J, ∀ m : M, z • m = 0 := fun z hz m => by
    rw [← algebraMap_smul (Z ⧸ J) z m, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem.2 hz, zero_smul]
  exact ⟨(LinearEquiv.ofBijective (TensorProduct.mk Z (Z ⧸ J) M 1)
    (bijective_one_tmul hM)).extendScalarsOfSurjective Ideal.Quotient.mk_surjective⟩

section Factor

variable (hJ : J' ≤ J) (hM : ∀ z ∈ J, ∀ m : M, z • m = 0)

include hM in
/-- For a module `M` killed by `J`, the two modules `(Z ⧸ J') ⊗ M` and `(Z ⧸ J) ⊗ M` are isomorphic
over `Z ⧸ J'`. -/
theorem nonempty_tensor_equiv [Algebra (Z ⧸ J') (Z ⧸ J)] [IsScalarTower Z (Z ⧸ J') (Z ⧸ J)]
    (hJ : J' ≤ J) : Nonempty (((Z ⧸ J') ⊗[Z] M) ≃ₗ[Z ⧸ J'] (Z ⧸ J) ⊗[Z] M) := by
  let f : ((Z ⧸ J') ⊗[Z] M) →ₗ[Z ⧸ J'] (Z ⧸ J) ⊗[Z] M :=
    AlgebraTensorModule.map (Algebra.linearMap (Z ⧸ J') (Z ⧸ J)) LinearMap.id
  have h1 : (f ∘ fun m : M => (1 : Z ⧸ J') ⊗ₜ[Z] m) = fun m : M => (1 : Z ⧸ J) ⊗ₜ[Z] m :=
    funext fun m => by simp [f]
  refine ⟨LinearEquiv.ofBijective f ?_⟩
  rw [← Function.Bijective.of_comp_iff _ (bijective_one_tmul fun z hz => hM z (hJ hz)), h1]
  exact bijective_one_tmul hM

include hJ hM in
/-- If `J ⧸ J'` is finitely generated, then a module killed by `J` is finitely presented over
`Z ⧸ J` exactly when it is finitely presented over `Z ⧸ J'`. -/
theorem finitePresentation_tensor_iff (hfg : (J.map (Ideal.Quotient.mk J')).FG) :
    Module.FinitePresentation (Z ⧸ J) ((Z ⧸ J) ⊗[Z] M) ↔
      Module.FinitePresentation (Z ⧸ J') ((Z ⧸ J') ⊗[Z] M) := by
  let _ : Algebra (Z ⧸ J') (Z ⧸ J) := (Ideal.Quotient.factor hJ).toAlgebra
  have : IsScalarTower Z (Z ⧸ J') (Z ⧸ J) := .of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_tensor_equiv hM hJ
  constructor
  · intro h
    have : Module.FinitePresentation (Z ⧸ J') (Z ⧸ J) := by
      refine Module.finitePresentation_of_surjective (Algebra.linearMap (Z ⧸ J') (Z ⧸ J))
        (Ideal.Quotient.factor_surjective hJ) ?_
      have : LinearMap.ker (Algebra.linearMap (Z ⧸ J') (Z ⧸ J)) = J.map (Ideal.Quotient.mk J') :=
        Ideal.Quotient.factor_ker hJ
      rwa [this]
    have := Module.FinitePresentation.trans (Z ⧸ J') ((Z ⧸ J) ⊗[Z] M) (Z ⧸ J)
    exact Module.FinitePresentation.of_equiv e.symm
  · intro h
    exact Module.FinitePresentation.of_equiv
      (AlgebraTensorModule.cancelBaseChange Z (Z ⧸ J') (Z ⧸ J) (Z ⧸ J) M)

/-- For ideals `J ≤ I` the quotient `Z ⧸ I` is finitely presented over `Z ⧸ J` exactly when the
ideal `I ⧸ J` is finitely generated. -/
theorem finitePresentation_tensor_quotient_iff (hI : J ≤ I) :
    Module.FinitePresentation (Z ⧸ J) ((Z ⧸ J) ⊗[Z] (Z ⧸ I)) ↔
      (I.map (Ideal.Quotient.mk J)).FG := by
  let _ : Algebra (Z ⧸ J) (Z ⧸ I) := (Ideal.Quotient.factor hI).toAlgebra
  have : IsScalarTower Z (Z ⧸ J) (Z ⧸ I) := .of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_equiv_tensor (J := J) (M := Z ⧸ I)
  have hk : LinearMap.ker (Algebra.linearMap (Z ⧸ J) (Z ⧸ I)) = I.map (Ideal.Quotient.mk J) :=
    Ideal.Quotient.factor_ker hI
  rw [← hk]
  have h : Module.FinitePresentation (Z ⧸ J) ((Z ⧸ J) ⊗[Z] (Z ⧸ I)) ↔
      Module.FinitePresentation (Z ⧸ J) (Z ⧸ I) :=
    ⟨fun _ => Module.FinitePresentation.of_equiv e.symm,
      fun _ => Module.FinitePresentation.of_equiv e⟩
  exact h.trans (Module.FinitePresentation.fg_ker_iff (Algebra.linearMap (Z ⧸ J) (Z ⧸ I))
    (Ideal.Quotient.factor_surjective hI)).symm

/-- For ideals `J' ≤ J ≤ I` with `J ⧸ J'` finitely generated, `I ⧸ J'` is finitely generated exactly
when `I ⧸ J` is. -/
theorem fg_map_quotient_iff (hJ : J' ≤ J) (hI : J ≤ I) (hfg : (J.map (Ideal.Quotient.mk J')).FG) :
    (I.map (Ideal.Quotient.mk J')).FG ↔ (I.map (Ideal.Quotient.mk J)).FG := by
  rw [← finitePresentation_tensor_quotient_iff hI,
    ← finitePresentation_tensor_quotient_iff (hJ.trans hI)]
  refine (finitePresentation_tensor_iff hJ (fun z hz m => ?_) hfg).symm
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 (hI hz),
    zero_mul]

end Factor

section Family

variable {ι : Type*} (J : ι → Ideal Z) (hdir : ∀ i j, ∃ k, J k ≤ J i ∧ J k ≤ J j)
  (hfg : ∀ i j, J j ≤ J i → ((J i).map (Ideal.Quotient.mk (J j))).FG)

include hdir hfg

/-- Let `J` be a directed family of ideals in which the quotients `J i ⧸ J j` are finitely
generated. If `Z ⧸ I` is finitely presented over one `Z ⧸ J i` with `J i ≤ I`, then the image of `I`
in `Z ⧸ I'` is finitely generated for every ideal `I'` that contains some `J j`.  So it does not
matter over which `Z ⧸ J i` one tests `Z ⧸ I`, nor which family `J` one takes. -/
theorem fg_of_exists_finitePresentation
    (hI : ∃ i, J i ≤ I ∧ Module.FinitePresentation (Z ⧸ J i) ((Z ⧸ J i) ⊗[Z] (Z ⧸ I)))
    {I' : Ideal Z} (hj : ∃ j, J j ≤ I') : (I.map (Ideal.Quotient.mk I')).FG := by
  obtain ⟨i, hi, h⟩ := hI
  obtain ⟨j, hj⟩ := hj
  obtain ⟨k, hki, hkj⟩ := hdir i j
  have h1 := (fg_map_quotient_iff hki hi (hfg i k hki)).2
    ((finitePresentation_tensor_quotient_iff hi).1 h)
  have h2 := Ideal.FG.map h1 (Ideal.Quotient.factor (hkj.trans hj))
  rwa [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at h2

/-- For a directed family `J` of ideals in which the quotients `J i ⧸ J j` are finitely generated,
"finitely presented over some `Z ⧸ J i`" is the same as "over all of them". -/
theorem exists_finitePresentation_iff_forall :
    (∃ i, J i ≤ I ∧ Module.FinitePresentation (Z ⧸ J i) ((Z ⧸ J i) ⊗[Z] (Z ⧸ I))) ↔
      (∃ i, J i ≤ I) ∧
        ∀ i, J i ≤ I → Module.FinitePresentation (Z ⧸ J i) ((Z ⧸ J i) ⊗[Z] (Z ⧸ I)) := by
  refine ⟨fun h => ⟨h.imp fun _ => And.left, fun i hi => ?_⟩,
    fun ⟨⟨i, hi⟩, h⟩ => ⟨i, hi, h i hi⟩⟩
  exact (finitePresentation_tensor_quotient_iff hi).2
    (fg_of_exists_finitePresentation J hdir hfg h ⟨i, le_rfl⟩)

end Family

section Resolved

variable {M : Type u} [AddCommGroup M] [Module Z M]

/-- If `Z ⧸ J` has a finite resolution by finitely generated projective modules over `Z ⧸ J'`, then
a module killed by `J` that has one over `Z ⧸ J` has one over `Z ⧸ J'`. -/
theorem resolved_tensor_of_le (hJ : J' ≤ J) (hM : ∀ z ∈ J, ∀ m : M, z • m = 0)
    (hB : Resolved (Z ⧸ J') ((Z ⧸ J') ⊗[Z] (Z ⧸ J)))
    (h : Resolved (Z ⧸ J) ((Z ⧸ J) ⊗[Z] M)) : Resolved (Z ⧸ J') ((Z ⧸ J') ⊗[Z] M) := by
  let _ : Algebra (Z ⧸ J') (Z ⧸ J) := (Ideal.Quotient.factor hJ).toAlgebra
  have : IsScalarTower Z (Z ⧸ J') (Z ⧸ J) := .of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_tensor_equiv hM hJ
  obtain ⟨e'⟩ := nonempty_equiv_tensor (J := J') (M := Z ⧸ J)
  exact (Resolved.restrictScalars (hB.of_equiv e'.symm) h).of_equiv e.symm

/-- The quotient `Z ⧸ J` has a finite resolution by finitely generated projective modules over
`Z ⧸ J'` exactly when the ideal `J ⧸ J'` has one. -/
theorem resolved_tensor_quotient_iff (hJ : J' ≤ J) :
    Resolved (Z ⧸ J') ((Z ⧸ J') ⊗[Z] (Z ⧸ J)) ↔
      Resolved (Z ⧸ J') (J.map (Ideal.Quotient.mk J')) := by
  let _ : Algebra (Z ⧸ J') (Z ⧸ J) := (Ideal.Quotient.factor hJ).toAlgebra
  have : IsScalarTower Z (Z ⧸ J') (Z ⧸ J) := .of_algebraMap_eq' rfl
  obtain ⟨e⟩ := nonempty_equiv_tensor (J := J') (M := Z ⧸ J)
  have hk : LinearMap.ker (Algebra.linearMap (Z ⧸ J') (Z ⧸ J)) = J.map (Ideal.Quotient.mk J') :=
    Ideal.Quotient.factor_ker hJ
  have hi := Submodule.subtype_injective (LinearMap.ker (Algebra.linearMap (Z ⧸ J') (Z ⧸ J)))
  have hs : Function.Surjective (Algebra.linearMap (Z ⧸ J') (Z ⧸ J)) :=
    Ideal.Quotient.factor_surjective hJ
  have hx := LinearMap.exact_subtype_ker_map (Algebra.linearMap (Z ⧸ J') (Z ⧸ J))
  have hf : Resolved (Z ⧸ J') (Z ⧸ J') := .of_projective _
  rw [← hk]
  exact ⟨fun h => .of_exact_left _ _ hi hs hx hf (h.of_equiv e.symm),
    fun h => (Resolved.of_exact_right _ _ hi hs hx h hf).of_equiv e⟩

end Resolved

end ComplementaryLemmas
