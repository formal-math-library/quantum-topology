/-
p-DG modules, their homotopy category and their derived category.
-/
import Canon.Algebra.PDG.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.CategoryTheory.Localization.Construction
import Mathlib.CategoryTheory.Quotient

/-!
# p-DG modules

A p-DG module over a p-DG algebra is a graded module with a `p`-nilpotent endomorphism of the
degree of the differential that satisfies the Leibniz rule.  Maps that differ by a null-homotopic
one are identified in the homotopy category, and the derived category inverts in it the maps that
are isomorphisms of the underlying p-complexes up to homotopy.

## Main definitions

* `PDG.Alg k p δ`, `PDG.Mod A`: bundled p-DG algebras and modules.
* `PDG.Mod.shift`: the shift of the grading.
* `PDG.IsNullHomotopic`, `PDG.HomotopyCategory`: the homotopy category.
* `PDG.IsQuasiIso`, `PDG.DerivedCategory`: the derived category.
-/

noncomputable section

open CategoryTheory

namespace PDG

universe u

/-- A p-DG algebra over `k`, with differential of degree `δ`, as a bundled object.

See more: khovanov-qi-approach-categorification-some p.14
Convention: as `PDG.IsPDGAlgebra`; the source's case is a field of characteristic `p` and `δ = 2`. -/
structure Alg (k : Type u) [CommRing k] (p : ℕ) (δ : ℤ) where
  /-- The underlying type. -/
  carrier : Type u
  [isRing : Ring carrier]
  [isAlgebra : Algebra k carrier]
  /-- The pieces of the grading. -/
  grading : ℤ → Submodule k carrier
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  /-- They form a p-DG algebra. -/
  isPDGAlgebra : IsPDGAlgebra p δ grading d

instance {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ) : Ring A.carrier :=
  A.isRing

instance {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ} (A : Alg k p δ) : Algebra k A.carrier :=
  A.isAlgebra

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

/-- A left p-DG module over the p-DG algebra `A`: a `ℤ`-graded left module with a `k`-linear
endomorphism `∂` of degree `δ` with `∂ (a m) = ∂ a m + a ∂ m` and `∂ᵖ = 0`.

See more: khovanov-qi-approach-categorification-some p.14
Convention: the degree of `∂` is that of the differential of `A`, the source's being `2`; the pieces are submodules over `k` whose internal sum is the module. -/
structure Mod (A : Alg k p δ) where
  /-- The underlying type. -/
  carrier : Type u
  [isAddCommGroup : AddCommGroup carrier]
  [isModule : Module A.carrier carrier]
  [isModuleBase : Module k carrier]
  [isScalarTower : IsScalarTower k A.carrier carrier]
  /-- The pieces of the grading. -/
  grading : ℤ → Submodule k carrier
  /-- The differential. -/
  d : carrier →ₗ[k] carrier
  /-- The module is the direct sum of its pieces. -/
  isInternal : DirectSum.IsInternal grading
  /-- Degrees add under the action. -/
  smul_mem : ∀ ⦃i j : ℤ⦄ ⦃a : A.carrier⦄ ⦃m : carrier⦄,
    a ∈ A.grading i → m ∈ grading j → a • m ∈ grading (i + j)
  /-- The differential has degree `δ`. -/
  map_mem : ∀ i, ∀ m ∈ grading i, d m ∈ grading (i + δ)
  /-- The Leibniz rule. -/
  leibniz : ∀ (a : A.carrier) (m : carrier), d (a • m) = A.d a • m + a • d m
  /-- The differential is `p`-nilpotent. -/
  pow_eq_zero : d ^ p = 0

variable {A : Alg k p δ}

instance (M : Mod A) : AddCommGroup M.carrier :=
  M.isAddCommGroup

instance (M : Mod A) : _root_.Module A.carrier M.carrier :=
  M.isModule

instance (M : Mod A) : _root_.Module k M.carrier :=
  M.isModuleBase

instance (M : Mod A) : IsScalarTower k A.carrier M.carrier :=
  M.isScalarTower

namespace Mod

/-- A morphism of p-DG modules: a linear map of degree zero that commutes with the differentials.

See more: khovanov-qi-approach-categorification-some p.14 -/
@[ext]
structure Hom (M N : Mod A) where
  /-- The linear map. -/
  toLinearMap : M.carrier →ₗ[A.carrier] N.carrier
  /-- It has degree zero. -/
  map_mem : ∀ i, ∀ m ∈ M.grading i, toLinearMap m ∈ N.grading i
  /-- It commutes with the differentials. -/
  map_d : ∀ m, toLinearMap (M.d m) = N.d (toLinearMap m)

instance : Category (Mod A) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun _ _ h => h, fun _ => rfl⟩
  comp f g := ⟨g.toLinearMap.comp f.toLinearMap, fun i m h => g.map_mem i _ (f.map_mem i m h),
    fun m => (congrArg g.toLinearMap (f.map_d m)).trans (g.map_d _)⟩

/-- The shift `M{t}` of a p-DG module: the same module and differential, the piece of degree `i`
being the piece of degree `i - t` of `M`.

See more: khovanov-qi-approach-categorification-some p.7
Convention: `(M{t})_i = M_{i-t}`, so that the graded dimension of `M{t}` is `q^t` times that of `M`. -/
def shift (M : Mod A) (t : ℤ) : Mod A where
  carrier := M.carrier
  grading i := M.grading (i - t)
  d := M.d
  isInternal := by
    have h := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).1 M.isInternal
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (h.1.comp (sub_left_injective (b := t))) ?_
    rw [← h.2]
    exact (Equiv.subRight t).iSup_comp (g := M.grading)
  smul_mem i j a m ha hm := by
    have := M.smul_mem ha hm
    rwa [← add_sub_assoc] at this
  map_mem i m hm := by
    have := M.map_mem _ m hm
    rwa [sub_add_eq_add_sub] at this
  leibniz := M.leibniz
  pow_eq_zero := M.pow_eq_zero

end Mod

/-- A map `f : M → N` between p-DG modules is null-homotopic over `R` (the algebra, or the ground
ring for maps of the underlying p-complexes) when it is `∑ i < p, ∂ⁱ ∘ h ∘ ∂^(p-1-i)` for an
`R`-linear `h` of degree `-(p-1)δ`.

See more: khovanov-qi-approach-categorification-some p.15
See more: khovanov-qi-approach-categorification-some p.8
Convention: `R = A` is the source's null-homotopy of p-DG modules and `R = k` that of p-complexes of p.8; the degree `2 - 2p` of `h` there is `-(p-1)δ` at `δ = 2`. -/
def IsNullHomotopic (R : Type*) [Semiring R] {M N : Mod A} [Module R M.carrier]
    [Module R N.carrier] (f : M.carrier → N.carrier) : Prop :=
  ∃ h : M.carrier →ₗ[R] N.carrier,
    (∀ i, ∀ m ∈ M.grading i, h m ∈ N.grading (i - ((p : ℤ) - 1) * δ)) ∧
      ∀ m, f m = ∑ i ∈ Finset.range p, (N.d ^ i) (h ((M.d ^ (p - 1 - i)) m))

/-- Two morphisms of p-DG modules are related when their difference is null-homotopic. -/
def homotopic (A : Alg k p δ) : HomRel (Mod A) := fun _ _ f g =>
  IsNullHomotopic A.carrier fun m => f.toLinearMap m - g.toLinearMap m

/-- The homotopy category of p-DG modules: morphisms up to null-homotopic ones.

See more: khovanov-qi-approach-categorification-some p.15 -/
def HomotopyCategory (A : Alg k p δ) :=
  Quotient (homotopic A)

instance (A : Alg k p δ) : Category (HomotopyCategory A) :=
  inferInstanceAs (Category (Quotient (homotopic A)))

/-- A morphism of p-DG modules is a quasi-isomorphism when it is an isomorphism of the underlying
p-complexes up to homotopy: it has an inverse, `k`-linear, of degree zero and commuting with the
differentials, up to maps that are null-homotopic over `k`.

See more: khovanov-qi-approach-categorification-some p.16
Convention: an isomorphism in the stable category of graded `H`-modules, whose zero maps are, by p.8, the maps null-homotopic over `k`. -/
def IsQuasiIso {M N : Mod A} (f : M ⟶ N) : Prop :=
  ∃ g : N.carrier →ₗ[k] M.carrier,
    (∀ i, ∀ n ∈ N.grading i, g n ∈ M.grading i) ∧ (∀ n, g (N.d n) = M.d (g n)) ∧
      IsNullHomotopic k (M := M) (N := M) (fun m => g (f.toLinearMap m) - m) ∧
      IsNullHomotopic k (M := N) (N := N) (fun n => f.toLinearMap (g n) - n)

/-- The classes of quasi-isomorphisms in the homotopy category. -/
def quasiIso (A : Alg k p δ) : MorphismProperty (HomotopyCategory A) := fun X Y φ =>
  ∃ f : X.as ⟶ Y.as, IsQuasiIso f ∧ (Quotient.functor (homotopic A)).map f = φ

/-- The derived category of a p-DG algebra: the homotopy category with the quasi-isomorphisms
inverted.

See more: khovanov-qi-approach-categorification-some p.16 -/
def DerivedCategory (A : Alg k p δ) :=
  (quasiIso A).Localization

instance (A : Alg k p δ) : Category (DerivedCategory A) :=
  inferInstanceAs (Category (quasiIso A).Localization)

/-- A p-DG module as an object of the derived category, its image under the localisation
functor.

See more: khovanov-qi-approach-categorification-some p.16 -/
def toDerived (M : Mod A) : DerivedCategory A :=
  (quasiIso A).Q.obj ((Quotient.functor (homotopic A)).obj M)

end PDG
