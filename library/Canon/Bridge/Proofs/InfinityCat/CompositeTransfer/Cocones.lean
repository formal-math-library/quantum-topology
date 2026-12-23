import Canon.Bridge.Proofs.HigherCat.Morita.PredicateSpace
import Canon.InfinityCat.Colimit
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Colimit cocones of the two parts of the library

The alternative slice under a diagram is isomorphic to the simplicial set of cocones, so the two
notions of a colimit cocone agree. Hence colimit cocones in a quasicategory are stable under
invertible transformations.

## Main results

* `InfinityCat.altSlice.isoCoconeSpace`
* `InfinityCat.isColimitCocone_iff_isColimitCylinder`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {K C : SSet.{u}}

/-- The simplices of the alternative slice are the cocone simplices. -/
def altSlice.simplexEquiv (p : K ⟶ C) (m : SimplexCategoryᵒᵖ) :
    (altSlice p).obj m ≃ CoconeSimplex p m where
  toFun s := ⟨yonedaEquiv s.1.2, s.1.1, s.2.1,
    s.2.2.trans (congrArg (snd _ _ ≫ ·) (yonedaEquiv.symm_apply_apply _).symm)⟩
  invFun s := ⟨⟨s.hom, yonedaEquiv.symm s.apex⟩, s.hom_zero, s.hom_one⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (yonedaEquiv.symm_apply_apply _))
  right_inv _ := CoconeSimplex.ext (yonedaEquiv.apply_symm_apply _) rfl

/-- The alternative slice is the simplicial set of cocones. -/
noncomputable def altSlice.isoCoconeSpace (p : K ⟶ C) : altSlice p ≅ coconeSpace_o p :=
  NatIso.ofComponents (fun m => (altSlice.simplexEquiv p m).toIso) fun {m m'} a =>
    ConcreteCategory.hom_ext _ _ fun s => CoconeSimplex.ext
      (by exact (yonedaEquiv_naturality a.unop s.1.2).symm) (by rfl)

/-- An isomorphism carries strongly initial vertices to initial vertices and back. -/
theorem isStronglyInitial_iff_isInitialVertex {X Y : SSet.{u}} (e : X ≅ Y) (x : X _⦋0⦌) :
    IsStronglyInitial x ↔ IsInitialVertex_o (e.hom.app _ x) := by
  constructor
  · intro h m φ hφ
    obtain ⟨τ, hτ⟩ := h m (φ ≫ e.inv) (by
      show e.inv.app _ (φ.app _ (boundaryVertexZero m)) = x
      rw [hφ, ← CategoryTheory.comp_apply, ← NatTrans.comp_app, e.hom_inv_id]
      rfl)
    exact ⟨τ ≫ e.hom, by rw [← Category.assoc, hτ, Category.assoc, e.inv_hom_id, Category.comp_id]⟩
  · intro h m φ hφ
    obtain ⟨τ, hτ⟩ := h m (φ ≫ e.hom) (congrArg (e.hom.app _) hφ)
    exact ⟨τ ≫ e.inv, by rw [← Category.assoc, hτ, Category.assoc, e.hom_inv_id, Category.comp_id]⟩

/-- The two notions of a colimit cocone agree. -/
theorem isColimitCocone_iff_isColimitCylinder {h : K ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} :
    IsColimitCocone h x ↔ IsColimitCylinder h x := by
  have key : ∀ (hx : ι₁ ≫ h = const x) (H : Homotopy (ι₀ ≫ h) (const x)), H.h = h →
      (IsStronglyInitial (altSlice.coconeVertex h x hx) ↔
        IsColimitCocone_o (coconeSpace_o.ofHomotopy H)) := fun hx H hH => by
    refine (isStronglyInitial_iff_isInitialVertex (altSlice.isoCoconeSpace _) _).trans
      (iff_of_eq (congrArg IsInitialVertex_o ?_))
    exact CoconeSimplex.ext (by exact yonedaEquiv_const x)
      (by exact congrArg (fst _ _ ▷ Δ[1] ≫ ·) hH.symm)
  constructor
  · rintro ⟨hx, hi⟩
    exact ⟨_, Homotopy.ofCylinder h rfl hx, rfl, (key hx _ rfl).1 hi⟩
  · intro hh
    obtain ⟨H, hH, hi⟩ := hh.exists_homotopy
    have hx : ι₁ ≫ h = const x := by rw [← hH, H.h₁]
    exact ⟨hx, (key hx H hH).2 hi⟩

end InfinityCat
