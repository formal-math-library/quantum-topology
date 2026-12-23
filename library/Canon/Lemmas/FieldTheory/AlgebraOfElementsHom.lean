/-
Chain maps between the values of a prefactorization algebra of elements.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElementsDerivation

/-!
# Chain maps of elements

A linear map that takes the elements of one open to those of another, in each degree, and commutes
with the differential on them gives a chain map between the values of a prefactorization algebra
of elements.

## Main definitions

* `PrefactorizationAlgebra.IsAlgebraOfElements.hom`: the chain map.
* `PrefactorizationAlgebra.IsAlgebraOfElements.homOn`: the chain map of a function that is linear on
  the elements only.
-/

open TopologicalSpace

noncomputable section

universe u v w

namespace PrefactorizationAlgebra.IsAlgebraOfElements

variable {R : Type*} [CommRing R] {X : Type w} [TopologicalSpace X] {V : Type u} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra.{v} R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  (hF : F.IsAlgebraOfElements e S one mul d)
include hF

/-- **The chain map of a function** that takes the elements of one open linearly to those of
another, keeps their degrees and commutes with the differential on them. -/
def homOn (D : V → V) {U W : Opens X} (h : ∀ p, ∀ a ∈ S U p, D a ∈ S W p)
    (hadd : ∀ p, ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ p (c : R), ∀ a ∈ S U p, D (c • a) = c • D a)
    (hd : ∀ p, ∀ a ∈ S U p, D (d a) = d (D a)) : F.obj U ⟶ F.obj W where
  f p := ModuleCat.ofHom (hF.mapOn D (h p) (hadd p) (hsmul p))
  comm' p q hpq := by
    obtain rfl : p + 1 = q := hpq
    have hm (p : ℤ) := hF.mapOn_apply D (h p) (hadd p) (hsmul p)
    refine ModuleCat.hom_ext (LinearMap.ext fun a => hF.injective W _ ?_)
    exact ((hF.map_d W p _).trans (congrArg d (hm p a))).trans
      ((hd p _ (hF.apply_mem U p a)).symm.trans
        ((congrArg D (hF.map_d U p a).symm).trans (hm _ _).symm))

/-- The chain map is the given function on the elements. -/
theorem homOn_apply (D : V → V) {U W : Opens X} (h : ∀ p, ∀ a ∈ S U p, D a ∈ S W p)
    (hadd : ∀ p, ∀ a ∈ S U p, ∀ b ∈ S U p, D (a + b) = D a + D b)
    (hsmul : ∀ p (c : R), ∀ a ∈ S U p, D (c • a) = c • D a)
    (hd : ∀ p, ∀ a ∈ S U p, D (d a) = d (D a)) (p : ℤ) (a : (F.obj U).X p) :
    e W p ((hF.homOn D h hadd hsmul hd).f p a) = D (e U p a) :=
  hF.mapOn_apply D (h p) (hadd p) (hsmul p) a

/-- **The chain map of a linear map** that keeps degrees and commutes with the differential on the
elements of an open. -/
def hom (D : V →ₗ[R] V) {U W : Opens X} (h : ∀ p, ∀ a ∈ S U p, D a ∈ S W p)
    (hd : ∀ p, ∀ a ∈ S U p, D (d a) = d (D a)) : F.obj U ⟶ F.obj W :=
  hF.homOn D h (fun _ a _ b _ => map_add D a b) (fun _ c a _ => map_smul D c a) hd

/-- The chain map is the given map on the elements. -/
theorem hom_apply (D : V →ₗ[R] V) {U W : Opens X} (h : ∀ p, ∀ a ∈ S U p, D a ∈ S W p)
    (hd : ∀ p, ∀ a ∈ S U p, D (d a) = d (D a)) (p : ℤ) (a : (F.obj U).X p) :
    e W p ((hF.hom D h hd).f p a) = D (e U p a) :=
  hF.homOn_apply D h _ _ hd p a

end PrefactorizationAlgebra.IsAlgebraOfElements
