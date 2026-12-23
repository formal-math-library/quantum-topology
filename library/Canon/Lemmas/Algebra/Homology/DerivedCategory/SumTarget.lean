import Canon.Lemmas.CategoryTheory.Abelian.NoetherianSigma
import Mathlib.Algebra.Homology.DerivedCategory.Plus

/-!
# Morphisms from complexes to direct sums

Let `A` be a Grothendieck abelian category in which the noetherian objects separate morphisms. Every
morphism from a bounded complex with noetherian cohomology to a direct sum of objects, in one
degree, is a morphism to a finite partial sum.

## Main definitions

* `DerivedCategory.Plus.mapsToFiniteSums`: the complexes with this property, a triangulated
  subcategory.

## Main results

* `DerivedCategory.Plus.mapsToFiniteSums_single`: the noetherian objects have this property.
-/

universe w

open CategoryTheory Limits Pretriangulated Abelian

namespace CategoryTheory.Limits.Sigma

variable {C : Type*} [Category* C] [Preadditive C] {J : Type w} [DecidableEq J] (Y : J → C)
  [HasCoproduct Y]

/-- The projections of a direct sum to its finite partial sums are compatible. -/
theorem sum_comp_sum {s t : Finset J} (h : s ⊆ t) :
    (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i) ≫ ∑ i ∈ t, Sigma.π Y i ≫ Sigma.ι Y i =
      ∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i := by
  rw [Preadditive.sum_comp]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [Category.assoc, ι_comp_sum Y t (h hi)]

/-- An additive functor that preserves a direct sum preserves its finite partial sums. -/
theorem map_sum_comp {D : Type*} [Category* D] [Preadditive D] (G : C ⥤ D) [G.Additive]
    [PreservesColimit (Discrete.functor Y) G] [HasCoproduct fun i ↦ G.obj (Y i)] (s : Finset J) :
    G.map (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i) ≫ (PreservesCoproduct.iso G Y).hom =
      (PreservesCoproduct.iso G Y).hom ≫
        ∑ i ∈ s, Sigma.π (fun i ↦ G.obj (Y i)) i ≫ Sigma.ι (fun i ↦ G.obj (Y i)) i := by
  have hι (i : J) : G.map (Sigma.ι Y i) ≫ (PreservesCoproduct.iso G Y).hom =
      Sigma.ι (fun i ↦ G.obj (Y i)) i := by
    rw [← ι_comp_sigmaComparison, ← PreservesCoproduct.inv_hom, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  have hπ (i : J) : (PreservesCoproduct.iso G Y).hom ≫ Sigma.π _ i = G.map (Sigma.π Y i) := by
    rw [← Iso.eq_inv_comp, PreservesCoproduct.inv_hom]
    refine Sigma.hom_ext _ _ fun j ↦ ?_
    rw [ι_comp_sigmaComparison_assoc, ← Functor.map_comp]
    obtain rfl | h := eq_or_ne j i
    · simp
    · rw [Sigma.ι_π_of_ne _ h, Sigma.ι_π_of_ne _ h, Functor.map_zero]
  simp_rw [Functor.map_sum, Preadditive.sum_comp, Preadditive.comp_sum, Functor.map_comp,
    Category.assoc, hι, reassoc_of% hπ]

end CategoryTheory.Limits.Sigma

namespace DerivedCategory.Plus

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

variable (A) in
/-- The complexes with the following property: every morphism from them to a direct sum of objects
in one degree is a morphism to a finite partial sum. -/
def mapsToFiniteSums [HasCoproducts.{w} A] : ObjectProperty (Plus A) := fun K ↦
  ∀ ⦃J : Type w⦄ [DecidableEq J] (Y : J → A) (n : ℤ) (f : K ⟶ (singleFunctor A n).obj (∐ Y)),
    ∃ s : Finset J, f ≫ (singleFunctor A n).map (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i) = f

instance [HasCoproducts.{w} A] : (mapsToFiniteSums.{w} A).IsClosedUnderIsomorphisms where
  of_iso e h J _ Y n f := by
    obtain ⟨s, hs⟩ := h Y n (e.hom ≫ f)
    exact ⟨s, by rwa [Category.assoc, cancel_epi] at hs⟩

instance [HasCoproducts.{w} A] : (mapsToFiniteSums.{w} A).IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, fun _ _ _ _ _ ↦ ⟨∅, (isZero_zero _).eq_of_src _ _⟩⟩
  isStableUnderShiftBy a := ⟨fun K hK J _ Y n f ↦ by
    let e := (singleFunctors A).shiftIso a n (a + n) rfl
    obtain ⟨g, hg⟩ := (shiftFunctor (Plus A) a).map_surjective (f ≫ e.inv.app _)
    obtain ⟨s, hs⟩ := hK Y (a + n) g
    refine ⟨s, ?_⟩
    rw [← cancel_mono (e.inv.app _), Category.assoc, e.inv.naturality, reassoc_of% hg.symm]
    exact ((Functor.map_comp _ _ _).symm.trans (congrArg _ hs)).trans hg⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ J _ Y n f ↦ by
    let p (s : Finset J) := (singleFunctor A n).map (∑ i ∈ s, Sigma.π Y i ≫ Sigma.ι Y i)
    have hp {s t : Finset J} (h : s ⊆ t) : p s ≫ p t = p s := by
      rw [← Functor.map_comp, Sigma.sum_comp_sum Y h]
    obtain ⟨s, hs⟩ := h₁ Y n (T.mor₁ ≫ f)
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T hT (f - f ≫ p s) (by
      rw [Preadditive.comp_sub, sub_eq_zero, ← Category.assoc]
      exact hs.symm)
    obtain ⟨t, ht⟩ := h₃ Y n g
    have hst : (f - f ≫ p s) ≫ p (s ∪ t) = f - f ≫ p s := by
      rw [hg, Category.assoc, ← ht, Category.assoc, hp Finset.subset_union_right]
    rw [Preadditive.sub_comp, Category.assoc, hp Finset.subset_union_left, sub_left_inj] at hst
    exact ⟨s ∪ t, hst⟩

/-- If the noetherian objects separate morphisms, they have this property, as complexes. -/
theorem mapsToFiniteSums_single [IsGrothendieckAbelian.{w} A]
    (h : (isNoetherianObject (C := A)).IsSeparating) {F : A} (hF : isNoetherianObject F) :
    mapsToFiniteSums.{w} A ((singleFunctor A 0).obj F) := fun J _ Y n f ↦ by
  obtain hn | hn := lt_or_ge 0 n
  · exact ⟨∅, (TStructure.t.zero _ 0 n).trans (TStructure.t.zero _ 0 n).symm⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -m := ⟨n.natAbs, by lia⟩
  have : HasExt A := hasExt_of_hasDerivedCategory A
  have : IsNoetherianObject F := ⟨hF⟩
  let e := (DerivedCategory.singleFunctors A).shiftIso (m : ℤ) (-m) 0 (by lia)
  let g : (DerivedCategory.singleFunctor A 0).obj F ⟶
    (DerivedCategory.singleFunctor A (-m)).obj (∐ Y) := ι.map f
  obtain ⟨x, hx⟩ := Ext.homEquiv.surjective (g ≫ e.inv.app _)
  obtain ⟨s, hs⟩ := exists_finset_comp_sum_eq Y h x
  refine ⟨s, ι.map_injective ?_⟩
  change g ≫ (DerivedCategory.singleFunctor A (-m)).map _ = g
  rw [← cancel_mono (e.inv.app _), Category.assoc, e.inv.naturality, ← reassoc_of% hx, ← hx]
  refine Eq.trans ?_ (congrArg Ext.hom hs)
  rw [Ext.comp_hom, Ext.mk₀_hom, ShiftedHom.comp_mk₀]
  rfl

end DerivedCategory.Plus
