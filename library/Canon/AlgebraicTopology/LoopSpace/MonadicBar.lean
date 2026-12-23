import Canon.CategoryTheory.Monad.Algebra
import Canon.AlgebraicTopology.SimplicialSpace.Realization
import Mathlib.AlgebraicTopology.SimplexCategory.MorphismProperty

universe v₁ v₂ u₁ u₂ u

open CategoryTheory Limits Opposite

namespace CategoryTheory.Monad

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

variable (T : Monad C) (X : T.Algebra)

/-- The iterate `Tᵠ X` of the underlying object of a `T`-algebra (`T⁰ X = X`, `Tᵠ⁺¹ X = T Tᵠ X`).
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
def barIter : ℕ → C
  | 0 => X.A
  | q + 1 => T.obj (barIter q)

/-- The map `Tᵏ⁺¹ X ⟶ Tᵏ X` that is `Tʲ μ Tᵏ⁻ʲ⁻¹` for `j < k` and `Tᵏ ξ` for `j = k`.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
def barTailFace : (k : ℕ) → Fin (k + 1) → (T.barIter X (k + 1) ⟶ T.barIter X k)
  | 0, _ => X.a
  | k + 1, ⟨0, _⟩ => T.μ.app (T.barIter X k)
  | k + 1, ⟨j + 1, h⟩ => T.map (barTailFace k ⟨j, by omega⟩)

/-- The map `Tᵏ X ⟶ Tᵏ⁺¹ X` inserting the unit, `Tʲ η Tᵏ⁻ʲ`.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
def barTailDegeneracy : (k : ℕ) → Fin (k + 1) → (T.barIter X k ⟶ T.barIter X (k + 1))
  | k, ⟨0, _⟩ => T.η.app (T.barIter X k)
  | k + 1, ⟨j + 1, h⟩ => T.map (barTailDegeneracy k ⟨j, by omega⟩)
  | 0, ⟨_ + 1, h⟩ => absurd h (by omega)

/-- The face `dᵢ : F Tᵏ⁺¹ X ⟶ F Tᵏ X` of `B_*(F, T, X)`: `d₀ = λ`, `dᵢ = F Tⁱ⁻¹ μ Tᵏ⁻ⁱ` for
`0 < i ≤ k` and `d_{k+1} = F Tᵏ ξ`.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
def barFace (F : RightModule T D) (k : ℕ) (i : Fin (k + 2)) :
    F.F.obj (T.barIter X (k + 1)) ⟶ F.F.obj (T.barIter X k) :=
  Fin.cases (motive := fun _ ↦ F.F.obj (T.barIter X (k + 1)) ⟶ F.F.obj (T.barIter X k))
    (F.act.app (T.barIter X k)) (fun j ↦ F.F.map (T.barTailFace X k j)) i

open Simplicial in
/-- May's two-sided bar construction `B_*(F, T, X)` for a `T`-functor `(F, λ)` and a `T`-algebra
`(X, ξ)`: a simplicial object with `B_q ≅ F Tᵠ X` under which the faces are `barFace` and the
degeneracies `sⱼ = F Tʲ η Tᵏ⁻ʲ`.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
structure TwoSidedBar (F : RightModule T D) where
  /-- The simplicial object `B_*(F, T, X)`. -/
  toSimplicialObject : SimplicialObject D
  /-- `B_q ≅ F Tᵠ X`. -/
  iso (q : ℕ) : toSimplicialObject _⦋q⦌ ≅ F.F.obj (T.barIter X q)
  /-- Under `iso`, the face `δᵢ` is `barFace`. -/
  δ_eq (k : ℕ) (i : Fin (k + 2)) :
    toSimplicialObject.δ i = (iso (k + 1)).hom ≫ T.barFace X F k i ≫ (iso k).inv
  /-- Under `iso`, the degeneracy `σⱼ` is `F Tʲ η Tᵏ⁻ʲ`. -/
  σ_eq (k : ℕ) (j : Fin (k + 1)) : toSimplicialObject.σ j =
    (iso k).hom ≫ F.F.map (T.barTailDegeneracy X k j) ≫ (iso (k + 1)).inv

section Functoriality

variable {T X} {X' : T.Algebra} (f : X ⟶ X')

/-- The iterate `Tᵠ f : Tᵠ X ⟶ Tᵠ X'` of a morphism of `T`-algebras.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose using Construction 9.6
and Definition 11.1.
Catalogue: ht-con-bar-construction-6. -/
def barIterMap : (q : ℕ) → T.barIter X q ⟶ T.barIter X' q
  | 0 => f.f
  | q + 1 => T.map (barIterMap q)

end Functoriality

namespace TwoSidedBar

section Map

variable {T X} {X' : T.Algebra} {F F' : RightModule T D}

open Simplicial in
/-- The `q`-th component `B_q ≅ F Tᵠ X ⟶ F' Tᵠ X' ≅ B'_q` of `B_*(φ, 1, f)`, `F Tᵠ f ≫ φ_{Tᵠ X'}`.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose using Construction 9.6
and Definition 11.1.
Catalogue: ht-con-bar-construction-6. -/
def mapApp (B : T.TwoSidedBar X F) (B' : T.TwoSidedBar X' F') (f : X ⟶ X') (φ : F ⟶ F')
    (q : ℕ) : B.toSimplicialObject _⦋q⦌ ⟶ B'.toSimplicialObject _⦋q⦌ :=
  (B.iso q).hom ≫ F.F.map (barIterMap f q) ≫ φ.τ.app _ ≫ (B'.iso q).inv

/-- The simplicial map `B_*(φ, 1, f) : B_*(F, T, X) ⟶ B_*(F', T, X')` induced by a morphism of
`T`-algebras `f : X ⟶ X'` and a morphism of `T`-functors `φ : F ⟶ F'`, with `q`-th component
`F Tᵠ f ≫ φ_{Tᵠ X'}` (`mapApp`); it commutes with faces and degeneracies, which generate `Δ`.
Functoriality in a morphism of monads is not defined here.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose using Construction 9.6
and Definition 11.1.
Catalogue: ht-con-bar-construction-6. -/
def map (B : T.TwoSidedBar X F) (B' : T.TwoSidedBar X' F') (f : X ⟶ X') (φ : F ⟶ F') :
    B.toSimplicialObject ⟶ B'.toSimplicialObject where
  app n := B.mapApp B' f φ n.unop.len
  naturality _ _ θ := by
    have hface (k : ℕ) : ∀ j : Fin (k + 1),
        T.barTailFace X k j ≫ barIterMap f k = barIterMap f (k + 1) ≫ T.barTailFace X' k j := by
      induction k with
      | zero => exact fun _ ↦ f.h.symm
      | succ k ih =>
        rintro ⟨_ | j, h⟩
        · exact (T.μ.naturality (barIterMap f k)).symm
        · exact (T.map_comp _ _).symm.trans
            ((congrArg T.map (ih ⟨j, by omega⟩)).trans (T.map_comp _ _))
    have hdeg (k : ℕ) : ∀ j : Fin (k + 1),
        T.barTailDegeneracy X k j ≫ barIterMap f (k + 1) =
          barIterMap f k ≫ T.barTailDegeneracy X' k j := by
      induction k with
      | zero =>
        rintro ⟨_ | j, h⟩
        · exact (T.η.naturality (barIterMap f 0)).symm
        · omega
      | succ k ih =>
        rintro ⟨_ | j, h⟩
        · exact (T.η.naturality (barIterMap f (k + 1))).symm
        · exact (T.map_comp _ _).symm.trans
            ((congrArg T.map (ih ⟨j, by omega⟩)).trans (T.map_comp _ _))
    refine (SimplexCategory.morphismProperty_eq_top
      (MorphismProperty.naturalityProperty (F₁ := B.toSimplicialObject)
        (F₂ := B'.toSimplicialObject) fun n ↦ B.mapApp B' f φ n.unop.len).unop
      (fun {k} i ↦ ?_) (fun {k} j ↦ ?_)).symm.le θ.unop trivial
    · change B.toSimplicialObject.δ i ≫ _ = _ ≫ B'.toSimplicialObject.δ i
      rw [B.δ_eq, B'.δ_eq]
      simp only [mapApp, Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      induction i using Fin.cases with
      | zero =>
        refine (F.act.naturality_assoc (barIterMap f k) _).symm.trans ?_
        exact congrArg (_ ≫ ·) ((reassoc_of% (φ.comm _)) _)
      | succ j =>
        change F.F.map (T.barTailFace X k j) ≫ _ = _ ≫ _ ≫ F'.F.map (T.barTailFace X' k j) ≫ _
        rw [← φ.τ.naturality_assoc, ← F.F.map_comp_assoc, ← F.F.map_comp_assoc, hface]
    · change B.toSimplicialObject.σ j ≫ _ = _ ≫ B'.toSimplicialObject.σ j
      rw [B.σ_eq, B'.σ_eq]
      simp only [mapApp, Category.assoc, Iso.inv_hom_id_assoc]
      congr 1
      rw [← φ.τ.naturality_assoc, ← F.F.map_comp_assoc, ← F.F.map_comp_assoc, hdeg]

end Map

section Realization

variable {T X} {F : RightModule T TopCat.{u}} (B : T.TwoSidedBar X F)

/-- `B(F, T, X) = |B_*(F, T, X)|`, the geometric realization.
See more: May, The geometry of iterated loop spaces, §9, Construction 9.6.
Catalogue: ht-con-bar-construction-6. -/
noncomputable abbrev realization : TopCat.{u} :=
  SimplicialObject.geometricRealization.obj B.toSimplicialObject

/-- `B(φ, 1, f) = |B_*(φ, 1, f)| : B(F, T, X) ⟶ B(F', T, X')` for a morphism of `T`-algebras
`f : X ⟶ X'` and a morphism of `T`-functors `φ : F ⟶ F'`.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose using Construction 9.6
and Definition 11.1.
Catalogue: ht-con-bar-construction-6. -/
noncomputable def realizationMap {X' : T.Algebra} {F' : RightModule T TopCat.{u}}
    (B' : T.TwoSidedBar X' F') (f : X ⟶ X') (φ : F ⟶ F') : B.realization ⟶ B'.realization :=
  SimplicialObject.geometricRealization.map (B.map B' f φ)

/-- `τ(ξ) = |τ_*(ξ)| : Y ⟶ B(F, T, X)` for `ξ : Y ⟶ F X`: `ξ` followed by the vertex inclusion.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose following the
definition of B(F,C,X).
Catalogue: ht-con-natural-maps-tau-xi-and-epsilon-alpha-associated-to-the-bar. -/
noncomputable def tau {Y : TopCat.{u}} (ξ : Y ⟶ F.F.obj X.A) : Y ⟶ B.realization :=
  ξ ≫ (B.iso 0).inv ≫ B.toSimplicialObject.realizationιZero

/-- `ε(α) = |ε_*(α)| : B(F, T, X) ⟶ Y` for `α : F X ⟶ Y` with `α ∘ λ = α ∘ F ξ`.
See more: May, The geometry of iterated loop spaces, §13, unnumbered, prose following the
definition of B(F,C,X).
Catalogue: ht-con-natural-maps-tau-xi-and-epsilon-alpha-associated-to-the-bar. -/
noncomputable def epsilon {Y : TopCat.{u}} (α : F.F.obj X.A ⟶ Y)
    (hα : F.act.app X.A ≫ α = F.F.map X.a ≫ α) : B.realization ⟶ Y :=
  B.toSimplicialObject.realizationDescZero ((B.iso 0).hom ≫ α) (by
    rw [B.δ_eq 0 0, B.δ_eq 0 1]
    simp only [Category.assoc]
    have h := Iso.inv_hom_id_assoc (B.iso 0) α
    exact congrArg ((B.iso 1).hom ≫ ·) ((congrArg (T.barFace X F 0 0 ≫ ·) h).trans
      (hα.trans (congrArg (T.barFace X F 0 1 ≫ ·) h).symm)))

end Realization

end TwoSidedBar

end CategoryTheory.Monad
