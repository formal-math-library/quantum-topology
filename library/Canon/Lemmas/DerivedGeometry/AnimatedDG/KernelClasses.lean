import Canon.Lemmas.DerivedGeometry.AnimatedDG.KernelForms
import Canon.Lemmas.DerivedGeometry.AnimatedDG.RelativeForms
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.RingTheory.Flat.Basic

/-!
# The class of a simplex with coefficients in a kernel

The forms on a simplex are free over the ground ring, so the forms with coefficients that a map
`f` of complexes kills are those with coefficients in its kernel. Hence the statements about the
class of a simplex relative to its boundary hold inside the kernel.

* `DerivedGeometry.PolynomialForm.instFree`: the forms are free.
* `DerivedGeometry.PolynomialForm.exists_kernel_class_add_boundary`,
  `DerivedGeometry.PolynomialForm.exists_kernel_primitive_of_class`: the statements in the kernel.
-/

universe u

open TensorProduct

namespace DerivedGeometry.PolynomialForm

variable {k : Type u} [CommRing k]

instance instFree (m : ℕ) : Module.Free k (PolynomialForm k m) :=
  have : Module.Free (MvPolynomial (Fin m) k) (PolynomialForm k m) :=
    Module.Free.of_basis (Pi.basisFun (MvPolynomial (Fin m) k) (Fin m)).ExteriorAlgebra
  Module.Free.trans (S := MvPolynomial (Fin m) k)

variable {S T : Type u} [AddCommGroup S] [Module k S] [AddCommGroup T] [Module k T]
  {f : S →ₗ[k] T} {p dS : S →ₗ[k] S} {pT dT : T →ₗ[k] T} {n : ℕ}

theorem injective_rTensor_subtype (P : Submodule k S) :
    Function.Injective (LinearMap.rTensor (PolynomialForm k n) P.subtype) :=
  Module.Flat.rTensor_preserves_injective_linearMap _ P.subtype_injective

variable (f) in
/-- The forms with coefficients that a map kills have coefficients in its kernel. -/
theorem exists_rTensor_subtype_eq {x : S ⊗[k] PolynomialForm k n}
    (hx : LinearMap.rTensor (PolynomialForm k n) f x = 0) :
    ∃ z, LinearMap.rTensor (PolynomialForm k n) (LinearMap.ker f).subtype z = x :=
  (Module.Flat.rTensor_exact _ (LinearMap.exact_subtype_ker_map f) x).1 hx

/-- A form with coefficients in a submodule has no faces there if it has none. -/
theorem hasNoFaces_of_rTensor_subtype {P : Submodule k S} {z : P ⊗[k] PolynomialForm k n}
    (hz : HasNoFaces (A := formsTensor k S)
      (LinearMap.rTensor (PolynomialForm k n) P.subtype z)) :
    HasNoFaces (A := formsTensor k P) z := by
  cases n with
  | zero => trivial
  | succ m =>
    intro (j : Fin (m + 2))
    refine injective_rTensor_subtype (k := k) (n := m) P ?_
    refine (rTensor_lTensor P.subtype _ z).trans ((hz j).trans ?_)
    exact (map_zero _).symm

/-- The image of a form without faces has none. -/
theorem hasNoFaces_rTensor (g : S →ₗ[k] T) {z : S ⊗[k] PolynomialForm k n}
    (hz : HasNoFaces (A := formsTensor k S) z) :
    HasNoFaces (A := formsTensor k T) (LinearMap.rTensor (PolynomialForm k n) g z) := by
  cases n with
  | zero => trivial
  | succ m =>
    intro (j : Fin (m + 2))
    refine (rTensor_lTensor g _ z).symm.trans ?_
    exact (congrArg (LinearMap.rTensor (PolynomialForm k m) g) (hz j)).trans (map_zero _)

section complexes

variable [Algebra ℚ k] (hp : ∀ a, p (p a) = a) (hpd : ∀ a, p (dS a) = -dS (p a))
  (hd : ∀ a, dS (dS a) = 0) (hfd : ∀ a, f (dS a) = dT (f a)) (hfp : ∀ a, f (p a) = pT (f a))
include hp hpd hd hfd hfp

/-- Relative to the boundary a cycle that `f` kills is a multiple of the class plus a boundary,
both killed by `f`. -/
theorem exists_kernel_class_add_boundary {x : S ⊗[k] PolynomialForm k n}
    (hfx : LinearMap.rTensor (PolynomialForm k n) f x = 0)
    (hx : HasNoFaces (A := formsTensor k S) x) (hdx : tensorD p dS x = 0) :
    ∃ (a : S) (y : S ⊗[k] PolynomialForm k n), f a = 0 ∧ dS a = 0 ∧
      LinearMap.rTensor (PolynomialForm k n) f y = 0 ∧ HasNoFaces (A := formsTensor k S) y ∧
        x = a ⊗ₜ[k] relativeClass k n + tensorD p dS y := by
  obtain ⟨z, rfl⟩ := exists_rTensor_subtype_eq f hfx
  let P := LinearMap.ker f
  let dP : P →ₗ[k] P := dS.restrict fun a (ha : f a = 0) => show f (dS a) = 0 by
    rw [hfd, ha, map_zero]
  let pP : P →ₗ[k] P := p.restrict fun a (ha : f a = 0) => show f (p a) = 0 by
    rw [hfp, ha, map_zero]
  have hι := rTensor_tensorD (f := P.subtype) (p := pP) (dS := dP) (pT := p) (dT := dS)
    (m := n) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨a, y, ha, hy, rfl⟩ := exists_class_add_boundary (p := pP) (dS := dP)
    (fun a => Subtype.ext (hp a.1)) (fun a => Subtype.ext (hpd a.1)) (fun a => Subtype.ext (hd a.1))
    (hasNoFaces_of_rTensor_subtype hx)
    (injective_rTensor_subtype P (by rw [hι, hdx, map_zero]))
  refine ⟨a.1, LinearMap.rTensor (PolynomialForm k n) P.subtype y, a.2, congrArg Subtype.val ha,
    ?_, hasNoFaces_rTensor _ hy, ?_⟩
  · rw [← LinearMap.rTensor_comp_apply, LinearMap.comp_ker_subtype, LinearMap.rTensor_zero,
      LinearMap.zero_apply]
  · rw [map_add, hι, LinearMap.rTensor_tmul]
    rfl

/-- Relative to the boundary a multiple of the class that bounds a form killed by `f` is the
multiple by an exact element of the kernel. -/
theorem exists_kernel_primitive_of_class {a : S} (hfa : f a = 0) (hda : dS a = 0)
    {y : S ⊗[k] PolynomialForm k n} (hfy : LinearMap.rTensor (PolynomialForm k n) f y = 0)
    (hy : HasNoFaces (A := formsTensor k S) y)
    (e : a ⊗ₜ[k] relativeClass k n = tensorD p dS y) : ∃ b, f b = 0 ∧ a = dS b := by
  obtain ⟨z, rfl⟩ := exists_rTensor_subtype_eq f hfy
  let P := LinearMap.ker f
  let dP : P →ₗ[k] P := dS.restrict fun a (ha : f a = 0) => show f (dS a) = 0 by
    rw [hfd, ha, map_zero]
  let pP : P →ₗ[k] P := p.restrict fun a (ha : f a = 0) => show f (p a) = 0 by
    rw [hfp, ha, map_zero]
  have hι := rTensor_tensorD (f := P.subtype) (p := pP) (dS := dP) (pT := p) (dT := dS)
    (m := n) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨b, hb⟩ := exists_primitive_of_class (p := pP) (dS := dP) (a := (⟨a, hfa⟩ : P))
    (fun a => Subtype.ext (hp a.1)) (fun a => Subtype.ext (hpd a.1)) (fun a => Subtype.ext (hd a.1))
    (Subtype.ext hda) (hasNoFaces_of_rTensor_subtype hy)
    (injective_rTensor_subtype P (by rw [hι, ← e, LinearMap.rTensor_tmul]; rfl))
  exact ⟨b.1, b.2, congrArg Subtype.val hb⟩

end complexes

end DerivedGeometry.PolynomialForm
