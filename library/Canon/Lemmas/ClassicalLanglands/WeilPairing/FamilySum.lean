import Canon.Lemmas.ClassicalLanglands.WeilPairing.Family
import Canon.Lemmas.ClassicalLanglands.WeilPairing.SumDeterminant

/-!
# The sum of two families of line bundles

Two families of line bundles over a stack have a sum, a family of bundles of rank two with
determinant the tensor product of the families.

## Main definitions

* `AlgebraicGeometry.DetCohomology.BundleFamily.sum`.
* `AlgebraicGeometry.DetCohomology.BundleFamily.detSumIso`: its determinant.
-/

noncomputable section

universe u v w

open CategoryTheory Limits

namespace AlgebraicGeometry

namespace Scheme.Modules

variable {X Y Z : Scheme.{u}} (g : X ⟶ Y) {M N : Y.Modules} {M' N' : X.Modules}
  (a : (pullback g).obj M ⟶ M') (b : (pullback g).obj N ⟶ N')

/-- Maps out of the inverse images of two modules give one out of the inverse image of the sum. -/
def sumComparison : (pullback g).obj (M ⊞ N) ⟶ M' ⊞ N' :=
  biprod.lift ((pullback g).map biprod.fst ≫ a) ((pullback g).map biprod.snd ≫ b)

/-- The comparison map of a sum on the first summand. -/
theorem map_inl_sumComparison :
    (pullback g).map biprod.inl ≫ sumComparison g a b = a ≫ biprod.inl := by
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [sumComparison, Category.assoc, biprod.lift_fst, biprod.inl_fst, Category.comp_id]
    rw [← Functor.map_comp_assoc, biprod.inl_fst, CategoryTheory.Functor.map_id, Category.id_comp]
  · simp only [sumComparison, Category.assoc, biprod.lift_snd, biprod.inl_snd, comp_zero]
    rw [← Functor.map_comp_assoc, biprod.inl_snd, Functor.map_zero, zero_comp]

/-- The comparison map of a sum on the second summand. -/
theorem map_inr_sumComparison :
    (pullback g).map biprod.inr ≫ sumComparison g a b = b ≫ biprod.inr := by
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [sumComparison, Category.assoc, biprod.lift_fst, biprod.inr_fst, comp_zero]
    rw [← Functor.map_comp_assoc, biprod.inr_fst, Functor.map_zero, zero_comp]
  · simp only [sumComparison, Category.assoc, biprod.lift_snd, biprod.inr_snd, Category.comp_id]
    rw [← Functor.map_comp_assoc, biprod.inr_snd, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The comparison map of a sum of isomorphisms is an isomorphism. -/
theorem isIso_sumComparison [IsIso a] [IsIso b] : IsIso (sumComparison g a b) := by
  refine ⟨biprod.desc (inv a ≫ (pullback g).map biprod.inl) (inv b ≫ (pullback g).map biprod.inr),
    ?_, ?_⟩
  · rw [sumComparison, biprod.lift_desc, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc,
      IsIso.hom_inv_id_assoc, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_add,
      biprod.total, CategoryTheory.Functor.map_id]
  · refine biprod.hom_ext' _ _ ?_ ?_
    · rw [biprod.inl_desc_assoc, Category.assoc, map_inl_sumComparison, IsIso.inv_hom_id_assoc,
        Category.comp_id]
    · rw [biprod.inr_desc_assoc, Category.assoc, map_inr_sumComparison, IsIso.inv_hom_id_assoc,
        Category.comp_id]

/-- The comparison map of a sum of identifications along an identity is one. -/
theorem sumComparison_id {g : X ⟶ X} (e : g = 𝟙 X) (M N : X.Modules) :
    sumComparison g (pullbackIdCongrIso e M).hom (pullbackIdCongrIso e N).hom =
      (pullbackIdCongrIso e (M ⊞ N)).hom := by
  have key : ∀ {A B : X.Modules} (u : A ⟶ B), (pullback g).map u ≫ (pullbackIdCongrIso e B).hom =
      (pullbackIdCongrIso e A).hom ≫ u := fun u => by
    rw [pullbackIdCongrIso_hom, pullbackIdCongrIso_hom, Category.assoc, NatTrans.naturality_assoc]
    exact congrArg (_ ≫ ·) ((pullbackId X).hom.naturality u)
  refine biprod.hom_ext _ _ ?_ ?_
  · rw [sumComparison, biprod.lift_fst, key]
  · rw [sumComparison, biprod.lift_snd, key]

/-- The comparison maps of sums compose if those of the summands do. -/
theorem isPullbackComp_sumComparison {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z} {e : g₁ ≫ g₂ = g₃}
    {M N : Z.Modules} {M' N' : Y.Modules} {M'' N'' : X.Modules}
    {a' : (pullback g₂).obj M ⟶ M'} {a : (pullback g₁).obj M' ⟶ M''}
    {a'' : (pullback g₃).obj M ⟶ M''} {b' : (pullback g₂).obj N ⟶ N'}
    {b : (pullback g₁).obj N' ⟶ N''} {b'' : (pullback g₃).obj N ⟶ N''}
    (ha : IsPullbackComp g₁ g₂ e a' a a'') (hb : IsPullbackComp g₁ g₂ e b' b b'') :
    IsPullbackComp g₁ g₂ e (sumComparison g₂ a' b') (sumComparison g₁ a b)
      (sumComparison g₃ a'' b'') := by
  rw [IsPullbackComp] at *
  refine biprod.hom_ext _ _ ?_ ?_
  · simp only [sumComparison, Category.assoc, biprod.lift_fst]
    rw [← Functor.map_comp_assoc, biprod.lift_fst, Functor.map_comp, Category.assoc, ha,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ a'') (isPullbackSquare_pullbackCompCongrIso e biprod.fst)
  · simp only [sumComparison, Category.assoc, biprod.lift_snd]
    rw [← Functor.map_comp_assoc, biprod.lift_snd, Functor.map_comp, Category.assoc, hb,
      ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ b'') (isPullbackSquare_pullbackCompCongrIso e biprod.snd)

end Scheme.Modules

namespace DetCohomology.BundleFamily

open Scheme.Modules hiding pullback

variable {k : Type u} [Field k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over (Spec (.of k))} (M N : BundleFamily f π)

/-- The sum of two families. -/
def sum (h : ∀ y, (M.obj y ⊞ N.obj y).IsVectorBundle) : BundleFamily f π :=
  StackFamily.ofHom (fun y => M.obj y ⊞ N.obj y) h
    (fun g => sumComparison (totalMap f (π.map g)) (M.map g).hom (N.map g).hom)
    (fun _ => isIso_sumComparison _ _ _)
    (fun a => by
      rw [M.map_id, N.map_id]
      exact sumComparison_id (totalMap_id f (π.map_id a)) _ _)
    fun g h => isPullbackComp_sumComparison (M.isPullbackComp_map g h) (N.isPullbackComp_map g h)

variable {M N}

/-- The determinant of the sum of two families of line bundles is their tensor product. -/
def detSumIso (hM : ∀ y, (M.obj y).IsInvertible) (hN : ∀ y, (N.obj y).IsInvertible) (y : Y) :
    det (M.obj y ⊞ N.obj y) 2 ≅ (M.tensor N).obj y :=
  (@asIso _ _ _ _ (wedgeHom (biprod.inl : M.obj y ⟶ M.obj y ⊞ N.obj y) biprod.inr)
    (isIso_wedgeHom (hM y) (hN y))).symm

/-- The determinant of a sum, on comparison maps. -/
theorem map_detSumIso (hM : ∀ y, (M.obj y).IsInvertible) (hN : ∀ y, (N.obj y).IsInvertible)
    {a b : Y} (g : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap f (π.map g))).map (detSumIso hM hN b).hom ≫
        ((M.tensor N).map g).hom =
      (detPullback (totalMap f (π.map g)) _ 2 ≫
        detMap (sumComparison (totalMap f (π.map g)) (M.map g).hom (N.map g).hom) 2) ≫
          (detSumIso hM hN a).hom := by
  have h := map_wedgeHom (totalMap f (π.map g))
    (map_inl_sumComparison _ (M.map g).hom (N.map g).hom)
    (map_inr_sumComparison _ (M.map g).hom (N.map g).hom)
  exact (CommSq.horiz_inv
    (f := (Scheme.Modules.pullback (totalMap f (π.map g))).mapIso (detSumIso hM hN b).symm)
    (i := (detSumIso hM hN a).symm) ⟨h.trans (Category.assoc _ _ _).symm⟩).w

/-- The determinant of a sum times a further family, on comparison maps. -/
theorem map_detSumIso_tensor (E : BundleFamily f π) (hM : ∀ y, (M.obj y).IsInvertible)
    (hN : ∀ y, (N.obj y).IsInvertible) {a b : Y} (g : a ⟶ b) :
    (Scheme.Modules.pullback (totalMap f (π.map g))).map
        (tensorMapIso (detSumIso hM hN b) (Iso.refl (E.obj b))).hom ≫
          (((M.tensor N).tensor E).map g).hom =
      tensorPullback (totalMap f (π.map g)) _ _ ≫
        tensorMap (detPullback (totalMap f (π.map g)) _ 2 ≫
          detMap (sumComparison (totalMap f (π.map g)) (M.map g).hom (N.map g).hom) 2)
            (E.map g).hom ≫ (tensorMapIso (detSumIso hM hN a) (Iso.refl (E.obj a))).hom := by
  rw [tensorMapIso_hom, tensorMapIso_hom]
  exact (ClassicalLanglands.tensorPullback_natural_left _ _ _ _ (E.map g).hom
    (map_detSumIso hM hN g)).trans (Category.assoc _ _ _)

end DetCohomology.BundleFamily

end AlgebraicGeometry
