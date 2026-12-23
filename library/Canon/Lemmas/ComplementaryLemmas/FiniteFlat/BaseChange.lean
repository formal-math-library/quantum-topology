import Canon.Lemmas.ComplementaryLemmas.FiniteFlat.Classical
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.NerveProducts
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve

/-!
# Base change in a geometry with discrete algebras

In the geometry that a category of spaces with a category of algebras gives, a map of algebras
`b → b'` exhibits the spectrum of `b'` as the base change of a space `X` exactly when this spectrum
is the product of `X` and the spectrum of `b`.
-/

universe w u

open CategoryTheory Simplicial Limits
open Opposite SSet ComplementaryLemmas.Spectral

noncomputable section

namespace ComplementaryLemmas.FiniteFlat

section Corepresentable

variable {D : Type*} [Category* D] {F F' : D ⥤ Type w} {S S' S₀ S₀' : D}

/-- Two corepresenting objects are isomorphic. -/
def compareIso (r : F.CorepresentableBy S) (r₀ : F.CorepresentableBy S₀) : S ≅ S₀ where
  hom := r.homEquiv.symm (r₀.homEquiv (𝟙 S₀))
  inv := r₀.homEquiv.symm (r.homEquiv (𝟙 S))
  hom_inv_id := by simp [r.homEquiv_symm_comp, ← r₀.homEquiv_comp]
  inv_hom_id := by simp [r₀.homEquiv_symm_comp, ← r.homEquiv_comp]

/-- A product with a corepresenting object does not depend on the corepresenting objects. -/
theorem exists_isLimit_of_corepresentableBy (α : F ⟶ F') {X : D}
    (r : F.CorepresentableBy S) (r' : F'.CorepresentableBy S')
    (r₀ : F.CorepresentableBy S₀) (r₀' : F'.CorepresentableBy S₀') {p : S' ⟶ X}
    (h : Nonempty (IsLimit (BinaryFan.mk p (r'.homEquiv.symm (α.app S (r.homEquiv (𝟙 S))))))) :
    ∃ p₀ : S₀' ⟶ X, Nonempty (IsLimit (BinaryFan.mk p₀
      (r₀'.homEquiv.symm (α.app S₀ (r₀.homEquiv (𝟙 S₀)))))) := by
  let i := compareIso r r₀
  let i' := compareIso r' r₀'
  have e : r'.homEquiv.symm (α.app S (r.homEquiv (𝟙 S))) ≫ i.hom =
      i'.hom ≫ r₀'.homEquiv.symm (α.app S₀ (r₀.homEquiv (𝟙 S₀))) := by
    refine r'.homEquiv.injective ?_
    rw [r'.homEquiv_comp, r'.homEquiv_comp]
    simp only [i, i', compareIso, Equiv.apply_symm_apply]
    rw [← r₀'.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply, ← α.naturality_apply,
      ← r.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  refine ⟨i'.inv ≫ p, h.map fun h => ?_⟩
  have h' := BinaryFan.isLimitCompRightIso _ i.hom h
  exact h'.ofIsoLimit (BinaryFan.ext i' (i'.hom_inv_id_assoc p).symm e)

/-- A transformation between corepresented functors, on elements. -/
theorem map_homEquiv_eq_iff (α : F ⟶ F') (r : F.CorepresentableBy S) (r' : F'.CorepresentableBy S')
    {X Y : D} (x : S' ⟶ X) (v : X ⟶ Y) (y : S ⟶ Y) :
    F'.map v (r'.homEquiv x) = α.app Y (r.homEquiv y) ↔
      x ≫ v = r'.homEquiv.symm (α.app S (r.homEquiv (𝟙 S))) ≫ y := by
  rw [← r'.homEquiv.injective.eq_iff, r'.homEquiv_comp, r'.homEquiv_comp, Equiv.apply_symm_apply,
    ← α.naturality_apply, ← r.homEquiv_comp, Category.id_comp]

/-- The map of corepresenting objects that a transformation gives does not depend on these
objects. -/
theorem exists_corepresentableBy_iff (α : F ⟶ F') (r₀ : F.CorepresentableBy S₀)
    (r₀' : F'.CorepresentableBy S₀') (v : S' ⟶ S) :
    (∃ (r' : F'.CorepresentableBy S') (r : F.CorepresentableBy S),
      F'.map v (r'.homEquiv (𝟙 S')) = α.app S (r.homEquiv (𝟙 S))) ↔
      Nonempty (Arrow.mk (r₀'.homEquiv.symm (α.app S₀ (r₀.homEquiv (𝟙 S₀)))) ≅ Arrow.mk v) := by
  refine ⟨fun ⟨r', r, h⟩ => ?_, fun ⟨i⟩ => ?_⟩
  · have w : (compareIso r₀' r').hom ≫ v =
        r₀'.homEquiv.symm (α.app S₀ (r₀.homEquiv (𝟙 S₀))) ≫ (compareIso r₀ r).hom := by
      refine r₀'.homEquiv.injective ?_
      rw [r₀'.homEquiv_comp, r₀'.homEquiv_comp]
      simp only [compareIso, Equiv.apply_symm_apply]
      rw [h, ← α.naturality_apply, ← r₀.homEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
    exact ⟨Arrow.isoMk (compareIso r₀' r') (compareIso r₀ r) w⟩
  · let i₁ : S₀' ≅ S' := Arrow.leftFunc.mapIso i
    let i₂ : S₀ ≅ S := Arrow.rightFunc.mapIso i
    have w : i₁.hom ≫ v = r₀'.homEquiv.symm (α.app S₀ (r₀.homEquiv (𝟙 S₀))) ≫ i₂.hom :=
      Arrow.w i.hom
    refine ⟨r₀'.ofIsoObj i₁.symm, r₀.ofIsoObj i₂.symm, ?_⟩
    rw [← Functor.CorepresentableBy.homEquiv_comp, Category.id_comp]
    refine (congrArg r₀'.homEquiv w).trans ?_
    rw [r₀'.homEquiv_comp, Equiv.apply_symm_apply, ← α.naturality_apply, ← r₀.homEquiv_comp,
      Category.id_comp]
    exact congrArg (fun f => α.app S (r₀.homEquiv f)) (Category.comp_id i₂.hom).symm

end Corepresentable

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J] (spec : Jᵒᵖ ⥤ C)
  [spec.Full] [spec.Faithful] (P : Fin 5 → ObjectProperty C) [∀ i, (P i).IsClosedUnderIsomorphisms]

end ComplementaryLemmas.FiniteFlat

end
