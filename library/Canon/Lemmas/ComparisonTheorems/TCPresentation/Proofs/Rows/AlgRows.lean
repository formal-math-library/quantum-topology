/-
Composite algebras in rows that satisfy the Segal condition.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.Link.CompatibleDirections
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Rows.SegalRows
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Rows.FibreSquares

/-!
# Composite algebras in Segal rows

* `ComparisonTheorems.TCPresentation.isNUpleSegal_of_isAlgRows`: composite algebras in rows that satisfy
  the Segal condition form uple Segal spaces.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherCat.Bridge
open InfinityCat hiding sliceFunctor

universe w v u

namespace ComparisonTheorems.TCPresentation

variable {m n : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}}

/-- Composite algebras in symmetric monoidal rows form uple Segal spaces if the rows are compatible
with geometric realizations, satisfy the Segal condition and have only the objects of the row at
`(0, …, 0)`, and if the degeneracies out of this row are homotopy monomorphisms. -/
theorem isNUpleSegal_of_isAlgRows (hn : 1 ≤ n)
    (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l))
    (hdeg : ∀ (l : Fin m → SimplexCategory) (e : (𝒱.obj (op (zeroIndex m))) _⦋1⦌),
      IsCoCartesianEdge (π.app (op (zeroIndex m))) e →
        IsCoCartesianEdge (π.app (op l)) ((𝒱.map (toZero l).op).app _ e))
    (himg : ∀ l, IsIso ((imageRowIncl 𝒱).app l))
    (hc : IsCompatibleRows (nerve (DeltaCat.{u} 1)ᵒᵖ) π)
    (hmono : ∀ (l : Fin m → SimplexCategory) (K : SSet.{u}),
      IsHomotopyPullback (𝟙 _) (𝟙 _) (InfinityCat.coreMap ((ihom K).map (𝒱.map (toZero l).op)))
        (InfinityCat.coreMap ((ihom K).map (𝒱.map (toZero l).op))))
    (hseg : ∀ (i : Fin m) (l : Fin m → SimplexCategory) (p q : ℕ) (K : SSet.{u}),
      IsHomotopyPullback
        (InfinityCat.coreMap ((ihom K).map (𝒱.map ((sliceFunctor i l).map
          (SimplexCategory.subinterval (n := p + q) 0 p (by omega))).op)))
        (InfinityCat.coreMap ((ihom K).map (𝒱.map ((sliceFunctor i l).map
          (SimplexCategory.subinterval (n := p + q) p q le_rfl)).op)))
        (InfinityCat.coreMap ((ihom K).map (𝒱.map ((sliceFunctor i l).map
          (SimplexCategory.const ⦋0⦌ ⦋p⦌ (Fin.last p))).op)))
        (InfinityCat.coreMap ((ihom K).map (𝒱.map ((sliceFunctor i l).map
          (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0)).op))))
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)} (hY : IsAlgRows π n Y)
    (k : SegalGamma) : IsNUpleSegal (Y.obj k) := by
  have := hπ (op (zeroIndex m))
  have hgood : ∀ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1),
      IsDeltaOfSymmetric (π.app (op (zeroIndex m))) r → HasGoodRelativeTensorProducts r :=
    fun _ _ hr => hasGoodRelativeTensorProducts_of_isDeltaOfSymmetric hc.1 hr
  intro i K
  induction i using Fin.addCases with
  | left i =>
    induction i using Fin.lastCases with
    | last => exact isSegalSpace_slice_castAdd_last hπ hdeg hn hgood hY k K
    | cast i =>
      refine isSegalSpace_slice_of_isCompatibleRows hπ hdeg hc (fun l G hG j => ?_) hY k i K
      have hw := (π.naturality (toZero l).op).trans (Category.comp_id _)
      have hid : SSet.fibreOverMap (𝟙 (𝒱.obj (op (zeroIndex m)))) (Category.id_comp _)
          (NFin.pt.{u} 1) = 𝟙 (underlying (π.app (op (zeroIndex m))) : SSet.{u}) :=
        (cancel_mono (SSet.Subcomplex.ι _)).1 (by
          rw [SSet.fibreOverMap_ι, Category.comp_id, Category.id_comp])
      have hG' : G = SSet.fibreOverMap (𝒱.map (toZero l).op) hw (NFin.pt.{u} 1) :=
        (cancel_mono (SSet.Subcomplex.ι _)).1 (hG.trans (SSet.fibreOverMap_ι _ _ _).symm)
      have h : IsHomotopyPullback
          (coreMap ((ihom (SSet.stdSimplex.{u}.obj ⦋j⦌)).map
            (𝟙 (underlying (π.app (op (zeroIndex m))) : SSet.{u}))))
          (coreMap ((ihom (SSet.stdSimplex.{u}.obj ⦋j⦌)).map (𝟙 _)))
          (coreMap ((ihom (SSet.stdSimplex.{u}.obj ⦋j⦌)).map G))
          (coreMap ((ihom (SSet.stdSimplex.{u}.obj ⦋j⦌)).map G)) := by
        rw [← hid, hG']
        exact isHomotopyPullback_coreMap_fibreOverMap (D := FinPtd.{u}) (hπ _).1 (hπ _).1 (hπ _).1
          (hπ _).1 (Category.id_comp _) (Category.id_comp _) hw hw
          (by rw [CategoryTheory.Functor.map_id, coreMap_id]; exact hmono l _) (NFin.pt 1)
      have : ∀ l, SSet.Quasicategory (underlying (π.app (op l)) : SSet.{u}) := fun l =>
        have := (hπ (op l)).1.1
        quasicategory_fibre _ _
      have key := (isHomotopyPullback_coreMap_iff_sset rfl).1 h
      rwa [CategoryTheory.Functor.map_id, SSet.coreMap_id] at key
  | right i =>
    have h₁ := fun (l : Fin m → SimplexCategory) (c : NFin.{u} _⦋0⦌) (j : ℕ) =>
      isHomotopyPullback_imageRow_fibre hπ hdeg himg (w₁ := 𝟙 _) (w₂ := 𝟙 _) (v₁ := toZero l)
        (v₂ := toZero l) rfl (SSet.stdSimplex.{u}.obj ⦋j⦌) (by
          rw [op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, coreMap_id]
          exact hmono l _) c
    have h₂ := fun (i : Fin m) (l : Fin m → SimplexCategory) (p q : ℕ) (c : NFin.{u} _⦋0⦌)
      (j : ℕ) => isHomotopyPullback_imageRow_fibre hπ hdeg himg (by
        rw [← Functor.map_comp, ← Functor.map_comp, const_comp_front])
        (SSet.stdSimplex.{u}.obj ⦋j⦌) (hseg i l p q _) c
    have hid : ∀ c : NFin.{u} _⦋0⦌, SSet.fibreOverMap ((imageRow 𝒱).map (𝟙 (zeroIndex m)).op)
        (imageRow_map_proj π (𝟙 _)) c = 𝟙 _ := fun c => (cancel_mono (SSet.Subcomplex.ι _)).1 (by
      rw [SSet.fibreOverMap_ι, op_id, CategoryTheory.Functor.map_id, Category.comp_id,
        Category.id_comp])
    refine isSegalSpace_slice_natAdd hπ hdeg (fun l c j => ?_) h₂ hn hgood hY k i K
    have h := h₁ l c j
    rwa [hid] at h

end ComparisonTheorems.TCPresentation
