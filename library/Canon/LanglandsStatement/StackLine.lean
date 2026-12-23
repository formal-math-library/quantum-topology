import Canon.DerivedGeometry.ClassicalStack
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.RingTheory.PicardGroup

/-!
# Lines on prestacks in groupoids

A line on a prestack in groupoids on algebras gives an invertible module for each point and, for
each morphism of points over a map of algebras `R ⟶ S`, a semilinear map whose image spans: the
comparison `S ⊗_R L a → L b` is then a surjection of invertible modules, so an isomorphism.
-/

universe u

open CategoryTheory TensorProduct

namespace LanglandsStatement

open DerivedGeometry

variable {k : Type u} [CommRing k]

/-- A line bundle on a prestack in groupoids: an invertible module at each point, with
semilinear maps along the morphisms of points, compatible with composition, whose images span.

See more: Stacks Project, Tag 06WI
Convention: pullback isomorphisms are given by their restrictions to the modules; as source and target are invertible, spanning says that these are isomorphisms. -/
structure StackLine (X : ClassicalPrestack k) where
  /-- The module at a point. -/
  module (a : X.obj) : ModuleCat.{u} (X.p.obj a)
  invertible (a : X.obj) : Module.Invertible (X.p.obj a) (module a)
  /-- The map along a morphism of points. -/
  map {a b : X.obj} (φ : a ⟶ b) : module a →+ module b
  map_smul {a b : X.obj} (φ : a ⟶ b) (r : X.p.obj a) (x : module a) :
    map φ (r • x) = (X.p.map φ).hom r • map φ x
  span_range_map {a b : X.obj} (φ : a ⟶ b) :
    Submodule.span (X.p.obj b) (Set.range (map φ)) = ⊤
  map_id (a : X.obj) (x : module a) : map (𝟙 a) x = x
  map_comp {a b c : X.obj} (φ : a ⟶ b) (ψ : b ⟶ c) (x : module a) :
    map (φ ≫ ψ) x = map ψ (map φ x)

instance {X : ClassicalPrestack k} (L : StackLine X) (a : X.obj) :
    Module.Invertible (X.p.obj a) (L.module a) :=
  L.invertible a

namespace StackLine

variable {X : ClassicalPrestack k}

/-- The trivial line. -/
def trivial (X : ClassicalPrestack k) : StackLine X where
  module a := ModuleCat.of _ (X.p.obj a)
  invertible _ := inferInstanceAs (Module.Invertible _ (X.p.obj _))
  map φ := (X.p.map φ).hom.toRingHom.toAddMonoidHom
  map_smul φ r x := map_mul (X.p.map φ).hom r x
  span_range_map {a b} φ := by
    refine Submodule.eq_top_iff'.2 fun y => ?_
    have h1 : (1 : X.p.obj b) ∈ Set.range ((X.p.map φ).hom.toRingHom.toAddMonoidHom) :=
      ⟨(1 : X.p.obj a), map_one (X.p.map φ).hom⟩
    simpa using Submodule.smul_mem _ y (Submodule.subset_span (R := X.p.obj b) h1)
  map_id a x := by simp
  map_comp φ ψ x := by simp

/-- An isomorphism of lines on a prestack: linear equivalences commuting with the maps.

See more: Stacks Project, Tag 06WI -/
structure Iso (L L' : StackLine X) where
  /-- The equivalence at a point. -/
  app (a : X.obj) : L.module a ≃ₗ[X.p.obj a] L'.module a
  naturality {a b : X.obj} (φ : a ⟶ b) (x : L.module a) :
    app b (L.map φ x) = L'.map φ (app a x)

end StackLine

end LanglandsStatement
