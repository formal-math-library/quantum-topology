import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.QuasiIso
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.NerveFibration
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# The underlying simplicial set of the complexes of comodules is a nerve

The fibre over the set with one point of the nerve of the operator category of complexes of
comodules is the nerve of the category of complexes.

## Main definitions and results

* `DerivedGeometry.ComoduleTuple.underlyingIso k H`: the isomorphism;
* `DerivedGeometry.ComoduleTuple.mem_quasiIsoEdges_iff`: it carries the quasi-isomorphisms of
  cochain complexes of comodules to the quasi-isomorphisms.
-/

universe u

open CategoryTheory SSet Simplicial InfinityCat Opposite

noncomputable section

namespace DerivedGeometry.ComoduleTuple

variable (k : Type u) [Field k] (H : Type u) [CommRing H] [Bialgebra k H]

/-- The nerve of the inclusion of the fibre over the point takes values in the underlying
simplicial set. -/
theorem range_nerveMap_fiberInclusion_le :
    Subcomplex.range (nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H)) ≤
      underlying (proj k H) := by
  refine range_le_fibre _ _ _ ?_
  ext Δ F
  exact CategoryTheory.Functor.ext (fun i => (F.obj i).2) fun i j f => by
    have := (F.map f).2
    exact IsHomLift.fac' (toFinPtd k H) (𝟙 (FinPtd.of.{u + 1} 1)) (F.map f).1

/-- A vertex of the underlying simplicial set is a complex. -/
theorem exists_of_mem_underlying_zero (y : (nerve (ComoduleTuple k H)) _⦋0⦌)
    (hy : y ∈ (underlying (proj k H)).obj (op ⦋0⦌)) :
    ∃ x, (nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H)).app _ x =
      y := by
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective y
  have h := congrArg nerveEquiv ((vertex_mem_fibre_iff _ _ _).1 hy)
  exact ⟨ComposableArrows.mk₀ ⟨X, h⟩, nerveMap_app_mk₀ _ _⟩

/-- An edge of the underlying simplicial set is a map of complexes. -/
theorem exists_of_mem_underlying_one (y : (nerve (ComoduleTuple k H)) _⦋1⦌)
    (hy : y ∈ (underlying (proj k H)).obj (op ⦋1⦌)) :
    ∃ x, (nerveMap (Functor.Fiber.fiberInclusion : Point k H ⥤ ComoduleTuple k H)).app _ x =
      y := by
  obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective y
  have h1 : (NFin.{u + 1}).map ψ.op (NFin.pt 1) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{u + 1} 1)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  have h2 : (proj k H).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
      ComposableArrows.mk₁ ((toFinPtd k H).map f) :=
    ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
  obtain ⟨hX, hY, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 (h2.symm.trans (hψ.symm.trans h1))
  have : (toFinPtd k H).IsHomLift (𝟙 (FinPtd.of.{u + 1} 1)) f :=
    IsHomLift.of_fac' _ _ _ hX hY hf
  let a : Point k H := ⟨X, hX⟩
  let b : Point k H := ⟨Y, hY⟩
  let g : a ⟶ b := ⟨f, this⟩
  exact ⟨ComposableArrows.mk₁ g, nerveMap_app_mk₁ _ g⟩

/-- The underlying simplicial set of the complexes of comodules is the nerve of the category of
complexes. -/
def underlyingIso : nerve (Point k H) ≅ (underlying (proj k H) : SSet.{u + 1}) :=
  haveI : IsIso (Subcomplex.lift _ (range_nerveMap_fiberInclusion_le k H)) :=
    isIso_lift_nerveMap Functor.Fiber.fiberInclusion (fun _ _ h => Subtype.ext h) _ _
      (exists_of_mem_underlying_zero k H) (exists_of_mem_underlying_one k H)
  asIso (Subcomplex.lift _ (range_nerveMap_fiberInclusion_le k H))

variable {k H}

/-- An edge of the underlying simplicial set is a quasi-isomorphism exactly when the map of
cochain complexes of comodules is one. -/
theorem mem_quasiIsoEdges_iff (e : (nerve (Point k H)) _⦋1⦌) :
    (underlyingIso k H).hom.app _ e ∈ quasiIsoEdges ↔
      QuasiIso ((toCochainFunctor k H).map (e : ComposableArrows (Point k H) 1).hom) :=
  isQuasiIso_iff_quasiIso _

end DerivedGeometry.ComoduleTuple
