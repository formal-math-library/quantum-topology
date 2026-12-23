import Canon.Lemmas.DerivedGeometry.SimplicialAlgebra.Points
import Mathlib.Algebra.TrivSqZeroExt.Basic

/-!
# The square-zero extension of a ring by the circle

The cocycles of degree one on the simplices form the simplicial module of the classifying space
of the ground ring, a circle; its square-zero extension is a simplicial algebra with a loop.
-/

namespace DerivedGeometry.CircleExtension

universe u

open CategoryTheory Simplicial Opposite

noncomputable section

variable {k : Type u} [CommRing k]

variable (k) in
/-- The one-cocycles on the simplex with vertices `ι`. -/
def cocycles (ι : Type) : Submodule k (ι → ι → k) where
  carrier := {c | ∀ a b d, c a b + c b d = c a d}
  add_mem' {c c'} hc hc' a b d := by simp only [Pi.add_apply]; rw [← hc a b d, ← hc' a b d]; ring
  zero_mem' a b d := by simp
  smul_mem' r c hc a b d := by simp only [Pi.smul_apply, smul_eq_mul, ← mul_add, hc a b d]

/-- The restriction of cocycles along a map of vertices. -/
def cocyclesMap {ι κ : Type} (f : ι → κ) : cocycles k κ →ₗ[k] cocycles k ι where
  toFun c := ⟨fun a b => c.1 (f a) (f b), fun a b d => c.2 (f a) (f b) (f d)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable (k) in
/-- The extension of the ground ring by the cocycles on a simplex with vertices `ι`. -/
abbrev Level (ι : Type) : Type u :=
  TrivSqZeroExt k (cocycles k ι)

/-- The restriction of extensions along a map of vertices. -/
def levelMap {ι κ : Type} (f : ι → κ) : Level k κ →ₐ[k] Level k ι :=
  TrivSqZeroExt.map (cocyclesMap f)

theorem levelMap_id (ι : Type) : levelMap (k := k) (id : ι → ι) = AlgHom.id k (Level k ι) :=
  TrivSqZeroExt.algHom_ext fun m => TrivSqZeroExt.map_inr _ m

theorem levelMap_comp {ι κ μ : Type} (f : ι → κ) (g : κ → μ) :
    levelMap (k := k) (g ∘ f) = (levelMap f).comp (levelMap g) :=
  TrivSqZeroExt.algHom_ext fun m => by
    simp [levelMap, TrivSqZeroExt.map_inr, cocyclesMap]

variable (k) in
/-- The square-zero extension of the ground ring by the circle: at level `n` the extension by the
cocycles on the `n`-simplex. -/
def circleAlgebra : SimplicialObject (CommAlgCat.{u} k) where
  obj n := CommAlgCat.of k (Level k (Fin (n.unop.len + 1)))
  map θ := CommAlgCat.ofHom (levelMap θ.unop.toOrderHom)
  map_id n := CommAlgCat.hom_ext (levelMap_id (Fin (n.unop.len + 1)))
  map_comp θ θ' := CommAlgCat.hom_ext
    (levelMap_comp θ'.unop.toOrderHom θ.unop.toOrderHom)

end

end DerivedGeometry.CircleExtension
