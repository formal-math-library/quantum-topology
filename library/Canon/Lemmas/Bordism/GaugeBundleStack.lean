import Canon.Geometry.Manifold.WithInclusions
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.SingleObj

/-!
# Trivial bundles with all their gauge transformations

For a group `G` every manifold `M` carries one trivial `G`-bundle, whose automorphisms are all maps
from `M` to `G`. They are pulled back along inclusions of manifolds.

* `AdditionalLemmas.Gauge.bundles`: these bundles as a structure on `d`-manifolds.
* `AdditionalLemmas.Gauge.value`: the element of `G` by which a map of bundles acts at a point.
-/

open CategoryTheory Opposite

noncomputable section

namespace AdditionalLemmas.Gauge

/-- The groupoids of trivial `G`-bundles with all their automorphisms, and the pullbacks along
inclusions. -/
def presheaf (G : Type) [Group G] (d : ℕ) : (ManifoldWithInclusions.{0} d)ᵒᵖ ⥤ Cat.{0, 0} where
  obj M := Cat.of (SingleObj (M.unop → G))
  map f := (MonoidHom.toFunctor (MonoidHom.pi fun x =>
    Pi.evalMonoidHom _ (ManifoldWithInclusions.Hom.toFun f.unop x))).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Trivial `G`-bundles with all their automorphisms, as a structure on `d`-manifolds. -/
def bundles (G : Type) [Group G] (d : ℕ) :
    Pseudofunctor (LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ) Cat.{0, 0} :=
  (presheaf G d).toPseudofunctor'

variable {G : Type} [Group G] {d : ℕ} {M N P : ManifoldWithInclusions.{0} d}

/-- The trivial bundle on `M`. -/
def trivial (G : Type) [Group G] (M : ManifoldWithInclusions.{0} d) : (bundles G d).obj ⟨op M⟩ :=
  SingleObj.star (M → G)

/-- The automorphism of the trivial bundle by a map to `G`. -/
def auto (f : M → G) : trivial G M ≅ trivial G M :=
  ⟨SingleObj.toEnd (M → G) f, SingleObj.toEnd (M → G) f⁻¹, inv_mul_cancel f, mul_inv_cancel f⟩

/-- The element of `G` by which a map of bundles acts at the point `x`. -/
def value {s t : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (x : M) : G :=
  (show M → G from f) x

/-- Maps of bundles are determined by their values. -/
theorem hom_ext {s t : (bundles G d).obj ⟨op M⟩} {f g : s ⟶ t} (h : ∀ x, value f x = value g x) :
    f = g :=
  funext h

/-- A composite acts by the product. -/
theorem value_comp {s t u : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (g : t ⟶ u) (x : M) :
    value (f ≫ g) x = value g x * value f x :=
  rfl

/-- An identification of equal bundles acts by `1`. -/
theorem value_eqToHom {s t : (bundles G d).obj ⟨op M⟩} (h : s = t) (x : M) :
    value (eqToHom h) x = 1 := by
  subst h
  rfl

/-- The pullback of a map of bundles acts at a point as the map does at its image. -/
theorem value_map (i : N ⟶ M) {s t : (bundles G d).obj ⟨op M⟩} (f : s ⟶ t) (x : N) :
    value (((bundles G d).map i.op.toLoc).toFunctor.map f) x =
      value f (ManifoldWithInclusions.Hom.toFun i x) :=
  rfl

/-- A coherence between equal ways of pulling back is trivial at every point. -/
theorem value_eqToHom_app {a : LocallyDiscrete (ManifoldWithInclusions.{0} d)ᵒᵖ}
    {S T : (bundles G d).obj a ⟶ (bundles G d).obj ⟨op M⟩} (h : S = T) (s : (bundles G d).obj a)
    (x : M) : value ((eqToHom h).toNatTrans.app s) x = 1 := by
  subst h
  rfl

/-- The comparison of a pullback along a composite with the iterated pullback is trivial. -/
theorem value_mapComp'_hom (i : N ⟶ M) (k : P ⟶ N) {f : (⟨op M⟩ : LocallyDiscrete _) ⟶ ⟨op P⟩}
    (h : i.op.toLoc ≫ k.op.toLoc = f) (s : (bundles G d).obj ⟨op M⟩) (x : P) :
    value (((bundles G d).mapComp' i.op.toLoc k.op.toLoc f h).hom.toNatTrans.app s) x = 1 := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact value_eqToHom_app ((presheaf G d).map_comp i.op k.op) s x

/-- The comparison of an iterated pullback with the pullback along the composite is trivial. -/
theorem value_mapComp'_inv (i : N ⟶ M) (k : P ⟶ N) {f : (⟨op M⟩ : LocallyDiscrete _) ⟶ ⟨op P⟩}
    (h : i.op.toLoc ≫ k.op.toLoc = f) (s : (bundles G d).obj ⟨op M⟩) (x : P) :
    value (((bundles G d).mapComp' i.op.toLoc k.op.toLoc f h).inv.toNatTrans.app s) x = 1 := by
  subst h
  rw [Pseudofunctor.mapComp'_eq_mapComp]
  exact value_eqToHom_app ((presheaf G d).map_comp i.op k.op).symm s x

end AdditionalLemmas.Gauge
