import Canon.HigherCat.DualizableObject
import Canon.Lemmas.HigherCat.AdjunctionNamed
import Canon.Lemmas.HigherCat.AdjunctionReflection
import Canon.Lemmas.HigherCat.Nerve
import Mathlib.CategoryTheory.SingleObj

/-!
# Adjunctions in an ∞-groupoid

In an `∞`-groupoid `K` the 1-morphisms are the paths of `K`, and the objects can be moved along the
same paths. The ends of a unit and of a counit are fixed only up to such motions, so every 4-simplex
of `K` presents an adjunction (`HigherCat.AdmitsAdjoints.IsAdjunctionCell`), whatever its edges. In
the classifying space of a group its edges can be any elements, inverse to each other or not, and
any two elements satisfy `HigherCat.IsTwoDualizableObject.IsDualityOf` with identities as unit and
counit.
-/

namespace RefinedNotions.ClassifyingSpace

universe u

open CategoryTheory Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory

variable {K : SSet.{u}}

/-- An `∞`-groupoid `K` as a bisimplicial space: the `a`-simplices of the first direction are the
maps from the simplex `Δ[a]` to `K`, so 1-morphisms are paths of `K`. -/
noncomputable def ofGroupoid (K : SSet.{u}) : SimplicialObject (SimplicialObject SSet.{u}) :=
  SSet.stdSimplex.op ⋙ MonoidalClosed.internalHom.flip.obj K ⋙ Functor.const SimplexCategoryᵒᵖ

/-- A map from a simplex to `K` as a simplex of the first direction. -/
noncomputable def simplexOf {n : ℕ} (f : Δ[n] ⟶ K) : (((ofGroupoid K) _⦋n⦌) _⦋0⦌) _⦋0⦌ :=
  SSet.yonedaEquiv (MonoidalClosed.curry (fst Δ[n] Δ[0] ≫ f))

/-- The levels of an `∞`-groupoid are Kan complexes. -/
theorem kanComplex_ofGroupoid [SSet.KanComplex K] (a b : SimplexCategoryᵒᵖ) :
    SSet.KanComplex (((ofGroupoid K).obj a).obj b) :=
  inferInstanceAs (SSet.KanComplex ((ihom (SSet.stdSimplex.obj a.unop)).obj K))

/-- The contraction of a simplex to its first vertex. -/
def toFirstVertex (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app m := ↾fun x => SSet.stdSimplex.objMk
    ⟨fun l => if SSet.stdSimplex.asOrderHom x.2 l = 0 then 0 else SSet.stdSimplex.asOrderHom x.1 l,
      fun a b hab => by
        have h := (SSet.stdSimplex.asOrderHom x.2).monotone hab
        dsimp only
        split_ifs with ha hb hb
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd (le_antisymm (hb ▸ h) (Fin.zero_le _)) ha
        · exact (SSet.stdSimplex.asOrderHom x.1).monotone hab⟩
  naturality _ _ _ := rfl

/-- Every simplex of an `∞`-groupoid is joined by a path to the degenerate simplex on its first
vertex. -/
theorem π₀_mk_simplexOf {n : ℕ} (f : Δ[n] ⟶ K) :
    SSet.π₀.mk (degenerateSimplex (ofGroupoid K) n
      (simplexOf (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ f))) =
        SSet.π₀.mk (simplexOf f) := by
  let γ : Δ[1] ⟶ (ihom (Δ[n] : SSet.{u})).obj K := MonoidalClosed.curry (toFirstVertex n ≫ f)
  have h (i : Fin 2) : ((ihom (Δ[n] : SSet.{u})).obj K).δ i (SSet.yonedaEquiv γ) =
      SSet.yonedaEquiv (MonoidalClosed.curry
        (((Δ[n] ◁ SSet.stdSimplex.δ i) ≫ toFirstVertex n) ≫ f)) := by
    rw [Category.assoc, MonoidalClosed.curry_natural_left, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h₀ : (Δ[n] ◁ SSet.stdSimplex.δ (0 : Fin 2)) ≫ toFirstVertex.{u} n = fst Δ[n] Δ[0] := by
    ext m x
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext l
    rfl
  have h₁ : (Δ[n] ◁ SSet.stdSimplex.δ (1 : Fin 2)) ≫ toFirstVertex.{u} n =
      fst Δ[n] Δ[0] ≫ SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) := by
    have h : ∀ a : Fin 1, (SimplexCategory.δ (1 : Fin 2)).toOrderHom a = 0 := by decide
    ext m x
    refine SSet.stdSimplex.objEquiv.injective ?_
    ext l : 3
    exact if_pos (h _)
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv γ) ((h 1).trans ?_) ((h 0).trans ?_))
  · rw [h₁]
    rfl
  · rw [h₀]
    rfl

/-- In an `∞`-groupoid every 4-simplex presents an adjunction, whatever its edges: paths between the
objects make up for the difference. -/
theorem isAdjunctionCell_simplexOf [SSet.KanComplex K] (f : Δ[4] ⟶ K) :
    AdmitsAdjoints.IsAdjunctionCell (ofGroupoid K) (simplexOf f) :=
  Bridge.isAdjunctionCell_of_π₀_eq kanComplex_ofGroupoid (π₀_mk_simplexOf f)
    (unitCounitCell_degenerateSimplex _)

/-- The path in the classifying space of a group that an element of the group gives. -/
noncomputable def groupPath {G : Type u} [Group G] (g : G) : Δ[1] ⟶ nerve (SingleObj G) :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) g)

/-- In the classifying space of a group any two elements, inverse to each other or not, are the
edges `ω_{12}` and `ω_{23}` of a 4-simplex that presents an adjunction. -/
theorem exists_isAdjunctionCell_groupPath {G : Type u} [Group G] (g h : G) :
    ∃ ω, AdmitsAdjoints.IsAdjunctionCell (ofGroupoid (nerve (SingleObj G))) ω ∧
      edgeOf _ ω 1 2 = simplexOf (groupPath g) ∧ edgeOf _ ω 2 3 = simplexOf (groupPath h) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := kanComplex_nerve_of_groupoid _
  let s : (nerve (SingleObj G)) _⦋4⦌ := ComposableArrows.mk₄ (X₀ := SingleObj.star G)
    (X₁ := SingleObj.star G) (X₂ := SingleObj.star G) (X₃ := SingleObj.star G)
    (X₄ := SingleObj.star G) (1 : G) g h (1 : G)
  have key {a b : Fin 5} (k : G) (hk : (nerve (SingleObj G)).map
      (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op s =
        ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) k) :
      SSet.stdSimplex.map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left) ≫ SSet.yonedaEquiv.symm s =
        groupPath k :=
    (SSet.yonedaEquiv_symm_naturality_left _ _).trans (congrArg SSet.yonedaEquiv.symm hk)
  refine ⟨_, isAdjunctionCell_simplexOf (SSet.yonedaEquiv.symm s), congrArg simplexOf (key g ?_),
    congrArg simplexOf (key h ?_)⟩
  · exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  · exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- In the classifying space of a group any two elements `g` and `h` satisfy
`HigherCat.IsTwoDualizableObject.IsDualityOf` with an identity as unit and as counit: both are
joined by paths to the identity 1-morphism. -/
theorem isDualityOf_groupPath {G : Type u} [Group G] (g h : G) :
    ∃ c, IsTwoDualizableObject.IsDualityOf (ofGroupoid (nerve (SingleObj G)))
      (simplexOf (groupPath g)) (simplexOf (groupPath h)) (HoArrow.id c) (HoArrow.id c) := by
  have : SSet.KanComplex (nerve (SingleObj G)) := kanComplex_nerve_of_groupoid _
  let x := simplexOf (SSet.const (ComposableArrows.mk₀ (SingleObj.star G)) :
    Δ[0] ⟶ nerve (SingleObj G))
  have key (k : G) : SSet.π₀.mk (degenerateSimplex (ofGroupoid (nerve (SingleObj G))) 1 x) =
      SSet.π₀.mk (simplexOf (groupPath k)) := by
    refine Eq.trans (congrArg (fun y => SSet.π₀.mk (degenerateSimplex _ 1 (simplexOf y))) ?_)
      (π₀_mk_simplexOf (groupPath k))
    exact SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
  have iso (k : G) (a b : Fin 5) : ∃ e : HoArrow ((ofGroupoid (nerve (SingleObj G))) _⦋1⦌),
      e.IsIso ∧ e.src = simplexOf (groupPath k) ∧
        e.tgt = edgeOf (ofGroupoid (nerve (SingleObj G))) (degenerateSimplex _ 4 x) a b :=
    (HoArrow.isIso_id (degenerateSimplex _ 1 x)).exists_of_π₀_eq (kanComplex_ofGroupoid _) (key k)
      (congrArg _ (edgeOf_degenerateSimplex _ x a b).symm)
  have id : IsTwoDualizableObject.IsIsoArrow (HoArrow.id (degenerateSimplex _ 1 x))
      (HoArrow.id (degenerateSimplex (ofGroupoid (nerve (SingleObj G))) 1 x)) :=
    ⟨_, _, _, HoArrow.isIso_id _, HoArrow.isIso_id _, HoArrow.isComposite_id _,
      HoArrow.isComposite_id _⟩
  exact ⟨degenerateSimplex _ 1 x, _, _, ⟨_, unitCounitCellOf_degenerateSimplex x, iso g 1 2,
    iso h 2 3⟩, id, id⟩

end RefinedNotions.ClassifyingSpace
