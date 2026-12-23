import Canon.FactorizationHomology.ConstructibleAlgebra
import Canon.Lemmas.InfinityCat.CoCartesianInvertibleBase
import Canon.Lemmas.InfinityCat.SectionConservative

/-!
# Squares of disjoint unions

An algebra over the open sets of a space is multiplicative: it sends the family of the parts of a
disjoint union, mapped to the union, to a coCartesian edge. Hence an inclusion of disjoint unions
whose parts go to equivalences goes to an equivalence.

## Main results

* `FactorizationHomology.isInvertibleEdge_of_square`: in a square with coCartesian sides, the
  inclusion of open sets goes to an equivalence when the map of families does.
-/

universe u

open CategoryTheory SSet Simplicial TopologicalSpace Opposite InfinityCat

namespace FactorizationHomology

/-- Let `f` be a map of families of open sets which lies over a map `U₁ ≤ V₁` of single open sets.
If `A` sends `f` to an equivalence and the two maps of the families to the single open sets to
coCartesian edges, then it sends the inclusion of `U₁` in `V₁` to an equivalence. -/
theorem isInvertibleEdge_of_square {X : Type u} [TopologicalSpace X]
    {C : SymmetricMonoidalInfinityCategory.{u}} {A : nerve (OpenFam X) ⟶ C.total}
    (hA : A ≫ C.proj = OpenFam.proj X) {U V : OpenFam X} {U₁ V₁ : Opens X} {f : U ⟶ V}
    {u : U ⟶ OpenFam.single.obj U₁} {v : V ⟶ OpenFam.single.obj V₁} {h : U₁ ≤ V₁}
    (w : u ≫ OpenFam.single.map (homOfLE h) = f ≫ v)
    (hf : IsInvertibleEdge (Edge.mk' (A.app _ (ComposableArrows.mk₁ f))))
    (hu : IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ u)))
    (hv : IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ v))) :
    IsInvertibleEdge (Edge.mk' (A.app _
      (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h))))) := by
  have hq : InnerFibration C.proj := C.isSymmetricMonoidal.isCoCartesianFibration.1
  have := hq
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have : Quasicategory C.total := quasicategory_of_innerFibration C.proj
  have d₀ {U V W : OpenFam X} (f : U ⟶ V) (g : V ⟶ W) :
      C.total.δ 0 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ g) :=
    (δ_naturality_apply A (n := 1) 0 _).symm.trans (congrArg (A.app _) (nerve.δ₀_mk₂_eq _ _))
  have d₁ {U V W : OpenFam X} (f : U ⟶ V) (g : V ⟶ W) :
      C.total.δ 1 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ (f ≫ g)) :=
    (δ_naturality_apply A (n := 1) 1 _).symm.trans (congrArg (A.app _) (nerve.δ₁_mk₂_eq _ _))
  have d₂ {U V W : OpenFam X} (f : U ⟶ V) (g : V ⟶ W) :
      C.total.δ 2 (A.app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ f) :=
    (δ_naturality_apply A (n := 1) 2 _).symm.trans (congrArg (A.app _) (nerve.δ₂_mk₂_eq _ _))
  have hf' : IsCoCartesianEdge C.proj (A.app _ (ComposableArrows.mk₁ f)) :=
    isCoCartesianEdge_of_isInvertibleEdge hq (Edge.mk' _) ((isInvertibleEdge_iff_edge _).1 hf)
  have hfv := IsCoCartesianEdge.long_of_triangle hq (A.app _ (ComposableArrows.mk₂ f v))
    ((d₂ f v).symm ▸ hf') ((d₀ f v).symm ▸ hv)
  have hs := IsCoCartesianEdge.second_of_triangle hq
    (A.app _ (ComposableArrows.mk₂ u (OpenFam.single.map (homOfLE h)))) ((d₂ u _).symm ▸ hu)
      ((d₁ u _).symm ▸ w ▸ d₁ f v ▸ hfv)
  rw [d₀] at hs
  refine (isInvertibleEdge_iff_edge _).2 (hs.isInvertibleEdge_of_base hq (Edge.mk' _) ?_)
  have hb : C.proj.app _ (A.app (op ⦋1⦌) (ComposableArrows.mk₁ (OpenFam.single.map (homOfLE h)))) =
      (nerve FinPtd.{u}).σ 0 (ComposableArrows.mk₀ (FinPtd.of 1)) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hA (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ rfl rfl rfl)
  exact hb ▸ ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

end FactorizationHomology
