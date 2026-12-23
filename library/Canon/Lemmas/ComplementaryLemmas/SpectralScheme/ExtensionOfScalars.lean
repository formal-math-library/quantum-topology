import Mathlib.RingTheory.IsTensorProduct
import Mathlib.RingTheory.RingHom.Flat

/-!
# Extension of scalars along a ring homomorphism

For a ring homomorphism `f : R → S` an additive map `g : M → N` from an `R`-module to an `S`-module
extends scalars if `M ⊗ S → N`, `x ⊗ b ↦ b g(x)`, is well defined and an isomorphism. Such maps can
be composed and cancelled.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.ExtendsScalars`
-/

open TensorProduct

namespace ComplementaryLemmas.SpectralScheme

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module S N] [AddCommGroup P] [Module T P]

/-- The map `g` exhibits the `S`-module `N` as the extension of scalars of the `R`-module `M` along
`f`. -/
def ExtendsScalars (f : R →+* S) (g : M →+ N) : Prop :=
  letI := f.toAlgebra
  ∃ e : M ⊗[R] S ≃+ N, ∀ x b, e (x ⊗ₜ b) = b • g x

/-- An extension of scalars in Mathlib's sense. -/
theorem isBaseChange_iff [Algebra R S] [Module R N] [IsScalarTower R S N] (g : M →ₗ[R] N) :
    IsBaseChange S g ↔ ∃ e : M ⊗[R] S ≃+ N, ∀ x b, e (x ⊗ₜ b) = b • g x := by
  refine ⟨fun h => ⟨(TensorProduct.comm R M S).toAddEquiv.trans h.equiv.toAddEquiv,
    fun x b => h.equiv_tmul b x⟩, fun ⟨e, he⟩ => ?_⟩
  let e' : S ⊗[R] M ≃+ N := (TensorProduct.comm R S M).toAddEquiv.trans e
  have h (s : S) (t : S ⊗[R] M) : e' (s • t) = s • e' t := by
    induction t with
    | zero => rw [smul_zero, map_zero, smul_zero]
    | tmul b x =>
      exact (he x (s * b)).trans ((mul_smul _ _ _).trans (congrArg (s • ·) (he x b).symm))
    | add t t' h h' => rw [smul_add, map_add, h, h', map_add, smul_add]
  exact IsBaseChange.of_equiv (e'.toLinearEquiv h) fun x => (he x 1).trans (one_smul S _)

variable {f : R →+* S} {g : M →+ N} {h : S →+* T} {i : N →+ P}

theorem ExtendsScalars.map_smul (hg : ExtendsScalars f g) (r : R) (x : M) :
    g (r • x) = f r • g x := by
  let _ := f.toAlgebra
  obtain ⟨e, he⟩ := hg
  rw [← one_smul S (g (r • x)), ← he, smul_tmul, he]
  exact congrArg (· • g x) (mul_one (f r))

/-- Along an isomorphism of rings exactly the isomorphisms extend scalars. -/
theorem extendsScalars_iff_bijective (hf : Function.Bijective f)
    (hg : ∀ (r : R) (x : M), g (r • x) = f r • g x) :
    ExtendsScalars f g ↔ Function.Bijective g := by
  let _ := f.toAlgebra
  let c : M ⊗[R] R ≃ₗ[R] M ⊗[R] S := TensorProduct.congr (.refl R M)
    (LinearEquiv.ofBijective (Algebra.linearMap R S) hf)
  let e : M ⊗[R] S ≃ₗ[R] M := c.symm.trans (TensorProduct.rid R M)
  have he (x : M) (b : S) : g (e (x ⊗ₜ b)) = b • g x := by
    obtain ⟨r, rfl⟩ := hf.2 b
    have h1 : c.symm (x ⊗ₜ f r) = x ⊗ₜ r := (LinearEquiv.symm_apply_eq c).2 rfl
    exact (congrArg (fun t => g (TensorProduct.rid R M t)) h1).trans
      ((congrArg g (TensorProduct.rid_tmul x r)).trans (hg r x))
  refine ⟨fun ⟨e', he'⟩ => ?_, fun hg' => ⟨e.toAddEquiv.trans (.ofBijective g hg'), he⟩⟩
  have h1 (t : M ⊗[R] S) : g (e t) = e' t := by
    induction t with
    | zero => rw [map_zero, map_zero, map_zero]
    | tmul x b => rw [he, he']
    | add t t' h h' => rw [map_add, map_add, h, h', map_add]
  have h2 : (g : M → N) = e' ∘ e.symm := funext fun x => by
    rw [Function.comp_apply, ← h1, LinearEquiv.apply_symm_apply]
  rw [h2]
  exact e'.bijective.comp e.symm.bijective

/-- An additive map that is linear over a homomorphism of rings extends scalars exactly if it does
so after another extension of scalars. -/
theorem extendsScalars_comp_iff (hg : ExtendsScalars f g)
    (hi : ∀ (s : S) (x : N), i (s • x) = h s • i x) :
    ExtendsScalars (h.comp f) (i.comp g) ↔ ExtendsScalars h i := by
  let _ := f.toAlgebra
  let _ := h.toAlgebra
  let _ := (h.comp f).toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun _ => rfl
  let _ : Module R N := Module.compHom N f
  let _ : Module S P := Module.compHom P h
  let _ : Module R P := Module.compHom P (h.comp f)
  have : IsScalarTower R S N := ⟨fun r s x => mul_smul (f r) s x⟩
  have : IsScalarTower S T P := ⟨fun r s x => mul_smul (h r) s x⟩
  have : IsScalarTower R T P := ⟨fun r s x => mul_smul (h (f r)) s x⟩
  have : IsScalarTower R S P := ⟨fun r s x =>
    (congrArg (· • x) (h.map_mul (f r) s)).trans (mul_smul _ _ _)⟩
  let g' : M →ₗ[R] N := { g with map_smul' := hg.map_smul }
  let i' : N →ₗ[S] P := { i with map_smul' := hi }
  have h1 := (isBaseChange_iff g').2 hg
  exact ((isBaseChange_iff ((i'.restrictScalars R).comp g')).symm.trans h1.comp_iff).trans
    (isBaseChange_iff i')

end ComplementaryLemmas.SpectralScheme
