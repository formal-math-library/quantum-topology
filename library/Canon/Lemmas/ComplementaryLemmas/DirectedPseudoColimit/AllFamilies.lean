import Canon.Lemmas.ComplementaryLemmas.DirectedPseudoColimit.Graded
import Mathlib.Algebra.Category.FGModuleCat.Abelian

/-!
# Families with finite support and all families

The category of all families of finite-dimensional vector spaces with an infinite set of indices is
not equivalent to that of the families with finite support.  So the colimit of the categories of
families supported in the finite subsets is not their limit.

## Main results

* `ComplementaryLemmas.DirectedPseudoColimit.Graded.isEmpty_equivalence`: the comparison, for families of
  objects of a category with a generator.
* `ComplementaryLemmas.DirectedPseudoColimit.Graded.isEmpty_equivalence_vectorSpaces`: for vector spaces.
-/

universe w

open CategoryTheory Limits

namespace ComplementaryLemmas.DirectedPseudoColimit.Graded

variable {X C : Type w} [Category.{w} C]

/-- A family is a zero object if its members are. -/
theorem isZero_pi {N : X → C} (h : ∀ x, IsZero (N x)) : IsZero N where
  unique_to M := ⟨⟨⟨fun x => (h x).to_ (M x)⟩, fun _ => funext fun x => (h x).eq_of_src _ _⟩⟩
  unique_from M := ⟨⟨⟨fun x => (h x).from_ (M x)⟩, fun _ => funext fun x => (h x).eq_of_tgt _ _⟩⟩

/-- In a category with a zero object let `G` be an object that is not zero, such that each object
with only one morphism from `G` is zero. If the set of indices is infinite, the category of the
families with finite support is not equivalent to that of all families. -/
theorem isEmpty_equivalence [Infinite X] [HasZeroObject C] {G : C} (hG : ¬ IsZero G)
    (h : ∀ N : C, Subsingleton (G ⟶ N) → IsZero N) :
    IsEmpty ((finiteSupport X C).FullSubcategory ≌ (X → C)) := ⟨fun e => by
  classical
  let W := e.inverse.obj fun _ => G
  obtain ⟨A, hA⟩ := W.property
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset A
  obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := C)
  have hZ' (y : X) (hy : y ≠ x) : IsZero (Function.update (fun _ => Z) x G y : C) := by
    rwa [Function.update_of_ne hy]
  let N : (finiteSupport X C).FullSubcategory := ⟨Function.update (fun _ => Z) x G, {x},
    fun y hy => hZ' y fun h => hy (Finset.mem_singleton.2 h)⟩
  have hN (y : X) : Nonempty (Unique (W.obj y ⟶ N.obj y)) := by
    by_cases hy : y = x
    · exact hy ▸ (hA x hx).unique_to _
    · exact (hZ' y hy).unique_from _
  let i : ((fun _ : X => G) ⟶ e.functor.obj N) ≃ (∀ y, W.obj y ⟶ N.obj y) :=
    (e.symm.toAdjunction.homEquiv _ _).symm.trans
      (ObjectProperty.fullyFaithfulι (finiteSupport X C)).homEquiv
  have f₀ : (fun _ : X => G) ⟶ e.functor.obj N := i.symm fun y => (hN y).some.default
  have hs (a b : (fun _ : X => G) ⟶ e.functor.obj N) : a = b :=
    i.injective (funext fun y => ((hN y).some.uniq _).trans ((hN y).some.uniq _).symm)
  have h₀ : IsZero (e.functor.obj N) := isZero_pi fun y => h _ ⟨fun a b => by
    simpa using congrFun (hs (Function.update f₀ y a) (Function.update f₀ y b)) y⟩
  have h₁ := congrArg (fun f => f.hom x)
    ((IsZero.of_full_of_faithful_of_isZero e.functor N h₀).eq_of_src (𝟙 N)
      (ObjectProperty.homMk fun y => hZ.from_ _ ≫ hZ.to_ _))
  have h₂ : IsZero (N.obj x) := hZ.of_iso ⟨hZ.from_ _, hZ.to_ _, h₁.symm, hZ.eq_of_src _ _⟩
  exact hG (by simpa [N] using h₂)⟩

/-- If the set of indices is infinite, the category of the families of finite-dimensional vector
spaces with finite support is not equivalent to that of all families. -/
theorem isEmpty_equivalence_vectorSpaces (X : Type) [Infinite X] (k : Type) [Field k] :
    IsEmpty ((finiteSupport X (SmallModel.{0} (FGModuleCat.{0} k))).FullSubcategory ≌
      (X → SmallModel.{0} (FGModuleCat.{0} k))) := by
  let e := equivSmallModel.{0} (FGModuleCat.{0} k)
  have h₀ (M : FGModuleCat.{0} k) (h : Subsingleton M) : IsZero M :=
    IsZero.of_full_of_faithful_of_isZero (forget₂ (FGModuleCat k) (ModuleCat k)) M
      (@ModuleCat.isZero_of_subsingleton _ _ ((forget₂ (FGModuleCat k) (ModuleCat k)).obj M) h)
  have h₁ {N} (h : IsZero (e.inverse.obj N)) := IsZero.of_full_of_faithful_of_isZero e.inverse N h
  have : HasZeroObject (SmallModel.{0} (FGModuleCat.{0} k)) :=
    ⟨⟨_, h₁ ((h₀ (FGModuleCat.of k PUnit) inferInstance).of_iso (e.unitIso.app _).symm)⟩⟩
  refine isEmpty_equivalence (G := e.functor.obj (FGModuleCat.of k k)) (fun h => ?_) fun N h => ?_
  · have h := (IsZero.of_full_of_faithful_of_isZero e.functor _ h).eq_of_src (𝟙 _) 0
    exact one_ne_zero (congrArg (fun f => f.hom.hom (1 : k)) h)
  · refine h₁ (h₀ _ ⟨fun a b => ?_⟩)
    let f (a : e.inverse.obj N) : FGModuleCat.of k k ⟶ e.inverse.obj N :=
      FGModuleCat.ofHom (LinearMap.toSpanSingleton k (e.inverse.obj N) a)
    have hf : f a = f b := (e.toAdjunction.homEquiv _ _).symm.injective (Subsingleton.elim _ _)
    exact (one_smul k a).symm.trans
      ((congrArg (fun g => g.hom.hom (1 : k)) hf).trans (one_smul k b))

end ComplementaryLemmas.DirectedPseudoColimit.Graded
