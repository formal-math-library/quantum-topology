import Canon.ClassicalLanglands.SquareRootDet

/-!
# The maps out of `Bun_B` over one projection to test schemes

A morphism of `BunInduced P C` carries three maps of test schemes, which are equal. The maps to
`Bun_G` and to `Bun_B` are rewritten so that they all use the map of the `T`-bundles; the composites
with the projection to test schemes are then one functor by definition. Modules pulled back along
equal maps of stacks are compared.

## Main definitions

* `ClassicalLanglands.Bun.withBase`: a functor to `Bun C G` with replaced maps of test schemes.
* `HopfAlgebra.BorelTorus.BunInduced.toBunGroupOverTorus`, and the same for `BunFibreInduced`.
* `HopfAlgebra.BorelTorus.BunInduced.toBorelOverTorus`.

## Main results

* `AlgebraicGeometry.StackModule.nonempty_pullback_iso_congr`.
-/

noncomputable section

universe u v v' w w'

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
  {Z : Type w'} [Category.{v'} Z]

/-- An inverse image along `F` is isomorphic to a module formed from the projection of `Z` exactly
when the inverse image along an equal map of stacks is. -/
theorem nonempty_pullback_iso_congr (L : StackModule π) {F F' : Z ⥤ Y} (hF : F = F')
    (R : ∀ ρ : Z ⥤ Over B, StackModule ρ) :
    Nonempty (L.pullback F ≅ R (F ⋙ π)) ↔ Nonempty (L.pullback F' ≅ R (F' ⋙ π)) := by
  subst hF
  rfl

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.Bun

variable {B : Scheme.{u}} {C G : Over B} [GrpObj G] {Z : Type w'} [Category.{v'} Z]

/-- A morphism of families with an equal map of test schemes in place of its own. -/
def Hom.withBase {a b : Bun C G} (f : a ⟶ b) (φ : a.base ⟶ b.base) (h : φ = f.base) : a ⟶ b where
  base := φ
  map :=
    { hom := f.map.hom
      isPullback := by rw [h]; exact f.map.isPullback
      act_hom := f.map.act_hom }

theorem Hom.withBase_eq {a b : Bun C G} (f : a ⟶ b) (φ : a.base ⟶ b.base) (h : φ = f.base) :
    Hom.withBase f φ h = f := by
  cases h
  rfl

/-- A functor to families with equal maps of test schemes in place of its own. -/
def withBase (Φ : Z ⥤ Bun C G) (φ : ∀ {a b : Z}, (a ⟶ b) → ((Φ.obj a).base ⟶ (Φ.obj b).base))
    (h : ∀ {a b : Z} (f : a ⟶ b), φ f = (Φ.map f).base) : Z ⥤ Bun C G where
  obj := Φ.obj
  map f := Hom.withBase (Φ.map f) (φ f) (h f)
  map_id a := (Hom.withBase_eq _ _ _).trans (Φ.map_id a)
  map_comp f g := by
    rw [Hom.withBase_eq, Hom.withBase_eq, Hom.withBase_eq]
    exact Φ.map_comp f g

theorem withBase_eq (Φ : Z ⥤ Bun C G)
    (φ : ∀ {a b : Z}, (a ⟶ b) → ((Φ.obj a).base ⟶ (Φ.obj b).base))
    (h : ∀ {a b : Z} (f : a ⟶ b), φ f = (Φ.map f).base) : withBase Φ φ h = Φ :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun a b f => by
    simp only [withBase, Hom.withBase_eq]
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm

end ClassicalLanglands.Bun

namespace HopfAlgebra.BorelTorus

open ClassicalLanglands

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {C : Over (Spec (CommRingCat.of k))}

namespace BunInduced

/-- The map `Bun_B → Bun_G` over the map of test schemes of the `T`-bundles. -/
def toBunGroupOverTorus : BunInduced P C ⥤ Bun C P.ambientGroup :=
  Bun.withBase toBunGroup (fun f => f.torus.base) fun f => f.torus_base.trans f.group_base.symm

theorem toBunGroupOverTorus_eq : (toBunGroupOverTorus : BunInduced P C ⥤ _) = toBunGroup := by
  unfold toBunGroupOverTorus
  apply Bun.withBase_eq
  intro a b f
  exact f.torus_base.trans f.group_base.symm

/-- Forgetting the induced torsors, over the map of test schemes of the `T`-bundles. -/
def toBorelOverTorus : BunInduced P C ⥤ Bun C P.borelGroup :=
  Bun.withBase toBorel (fun f => f.torus.base) fun f => f.torus_base

end BunInduced

namespace BunFibreInduced

variable (P)
  (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver
    (Spec (CommRingCat.of k))) C)

/-- The map `Bun_{N,F} → Bun_B → Bun_G` over the map of test schemes of the `T`-bundles. -/
def toBunGroupOverTorus : BunFibreInduced P F ⥤ Bun C P.ambientGroup :=
  Limits.CategoricalPullback.π₁ _ _ ⋙ BunInduced.toBunGroupOverTorus

theorem toBunGroupOverTorus_eq : toBunGroupOverTorus P F = toBunGroup P F :=
  congrArg (Limits.CategoricalPullback.π₁ _ _ ⋙ ·) BunInduced.toBunGroupOverTorus_eq

end BunFibreInduced

end HopfAlgebra.BorelTorus

end
