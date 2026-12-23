import Canon.AlgebraicGeometry.PoissonScheme
import Canon.Lemmas.Poisson.PlaneBracket
import Mathlib.Algebra.Category.AlgCat.Limits
import Mathlib.Topology.Sheaves.Forget

/-!
# The functions on a scheme over a ring, as a sheaf of algebras

For a scheme `Y` over `k` and a morphism `f : Y ⟶ X` of schemes, the functions on `Y` are a sheaf of
`k`-algebras on `X`.  With the zero bracket a scheme over `k` is a Poisson scheme.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ComplementaryLemmas.PoissonSheaf

variable {k : Type u} [CommRing k] {X Y : Scheme.{u}}

/-- Restriction of functions on a scheme over `k` is a map of `k`-algebras. -/
theorem map_sectionsAlgebra (s : Y ⟶ Spec (.of k)) {U V : Y.Opens} (h : V ≤ U) (c : k) :
    (Y.presheaf.map (homOfLE h).op).hom (@algebraMap k Γ(Y, U) _ _ (s.sectionsAlgebra U) c) =
      @algebraMap k Γ(Y, V) _ _ (s.sectionsAlgebra V) c :=
  ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·)
    (s.appLE_map (U := ⊤) le_top (homOfLE h).op)) c

/-- Functions on a scheme over `k` pull back by maps of `k`-algebras. -/
theorem app_sectionsAlgebra (f : Y ⟶ X) (s : X ⟶ Spec (.of k)) (U : X.Opens) (c : k) :
    (f.app U).hom (@algebraMap k Γ(X, U) _ _ (s.sectionsAlgebra U) c) =
      @algebraMap k Γ(Y, f ⁻¹ᵁ U) _ _ ((f ≫ s).sectionsAlgebra (f ⁻¹ᵁ U)) c := by
  have h := Scheme.Hom.appLE_comp_appLE f s ⊤ U (f ⁻¹ᵁ U) le_top le_rfl
  rw [Scheme.Hom.appLE_eq_app] at h
  exact ConcreteCategory.congr_hom (congrArg ((Scheme.ΓSpecIso (.of k)).inv ≫ ·) h) c

/-- The functions on a scheme over `k`, as a sheaf of `k`-algebras on the target of a morphism. -/
def pushforward (f : Y ⟶ X) (s : Y ⟶ Spec (.of k)) : TopCat.Sheaf (AlgCat.{u} k) X where
  obj :=
    { obj U := letI := s.sectionsAlgebra (f ⁻¹ᵁ U.unop); AlgCat.of k Γ(Y, f ⁻¹ᵁ U.unop)
      map {U V} i :=
        letI := s.sectionsAlgebra (f ⁻¹ᵁ U.unop)
        letI := s.sectionsAlgebra (f ⁻¹ᵁ V.unop)
        AlgCat.ofHom
          { toRingHom := (Y.presheaf.map ((Opens.map f.base).map i.unop).op).hom
            commutes' := map_sectionsAlgebra s (f.preimage_mono i.unop.le) }
      map_id U := AlgCat.Hom.ext (DFunLike.ext _ _ fun x =>
        ConcreteCategory.congr_hom (Y.presheaf.map_id (op (f ⁻¹ᵁ U.unop))) x)
      map_comp i j := AlgCat.Hom.ext (DFunLike.ext _ _ fun x =>
        ConcreteCategory.congr_hom (Y.presheaf.map_comp ((Opens.map f.base).map i.unop).op
          ((Opens.map f.base).map j.unop).op) x) }
  property :=
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (AlgCat.{u} k)) _).mpr
      ((TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget CommRingCat.{u}) _).mp
        ((TopCat.Sheaf.pushforward CommRingCat.{u} f.base).obj Y.sheaf).property)

/-- A scheme over `k` with the zero bracket. -/
def zeroBracket (s : X ⟶ Spec (.of k)) : PoissonScheme k where
  toScheme := X
  structureMap := s
  bracket U := @PoissonPlane.zeroBracket k Γ(X, U) _ _ (s.sectionsAlgebra U)
  map_bracket _ _ _ := map_zero _

end ComplementaryLemmas.PoissonSheaf
