/-
Triangles of the total simplicial space with two given short sides.
-/
import Canon.FusionFieldTheory.GradedVect.Proofs.LaxCoslice.PairReading
import Canon.Lemmas.HigherCat.EckmannHilton

/-!
# Two composable arrows span a triangle

In a cartesian target the restriction of the total simplicial space to two intervals with a
common end is a trivial fibration. So two arrows with a common vertex are the short sides of a
triangle, and its image in the replacement restricts to the images of the arrows.

## Main results

* `FusionFieldTheory.Codiagonal.exists_triangle_intervals`: the triangle.
* `FusionFieldTheory.EdgePairs.exists_twoPiece`: **the point with given pieces.**
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HomotopicalAlgebra SSet.modelCategoryQuillen HigherCat HigherCat.Bridge
open CobordismLow
open CobordismLow.Local (Index IsTarget model part part_mono Sub)

noncomputable section

namespace FusionFieldTheory

namespace Codiagonal

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- **A triangle with given short sides.** Restriction of a triangle to two intervals is a trivial
fibration, so any pair of points which agree at the common end is that of a triangle. -/
theorem exists_triangle_intervals (hC : IsTarget C) (hcart : IsCartesian C) (r m n : ℕ)
    (a : ((total C r) _⦋m⦌) _⦋0⦌) (b : ((total C r) _⦋n⦌) _⦋0⦌)
    (h : ((total C r).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op).app (op ⦋0⦌) a =
      ((total C r).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op).app (op ⦋0⦌) b) :
    ∃ s, ((total C r).map (SimplexCategory.subinterval (n := m + n) 0 m (by omega)).op).app
        (op ⦋0⦌) s = a ∧
      ((total C r).map (SimplexCategory.subinterval (n := m + n) m n le_rfl).op).app
        (op ⦋0⦌) s = b := by
  obtain ⟨fA, fB, sq, hA, hB⟩ := exists_isPushout_intervals r m n
  let Z := model C
  let incl := Sub.homOfLE (part_mono (ends_le_triangle (r := r) (n := ⦋m + n⦌) (a := m)))
  have := fun X : CobordismLow.Local.Diagram 2 ↦
    CobordismLow.Local.kanComplex_mapSpace_model hC X
  have : Fibration (Canon.mapSpace.precomp incl Z) :=
    CobordismLow.Local.fibration_precomp_model _ hC
  have pb := Canon.mapSpace.isPullback_precomp sq Z
  let p := pb.lift (SSet.const a : Δ[0] ⟶ _) (SSet.const b)
    ((SSet.const_comp a _).trans ((congrArg SSet.const h).trans (SSet.const_comp b _).symm))
  obtain ⟨d, -, hd⟩ := exists_lift_of_fibration_of_isWeakEquivalence
    ((Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_precomp_ends hC hcart (r := r)
      (n := ⦋m + n⦌) (a := m) (Nat.le_add_right m n)))
    (⊥ : (Δ[0] : SSet.{0}).Subcomplex) (SSet.Subcomplex.isInitialBot.to _) p
    (SSet.Subcomplex.isInitialBot.hom_ext _ _)
  have key : ∀ {k : ℕ} {g : ⦋k⦌ ⟶ ⦋m + n⦌}
      (f : (part (triangle r ⦋k⦌)).toDiagram ⟶ _), f ≫ incl = shapeMap (simplexHom r g) →
      ((total C r).map g.op).app (op ⦋0⦌) (SSet.yonedaEquiv d) =
        SSet.yonedaEquiv (p ≫ Canon.mapSpace.precomp f Z) := fun {k g} f e ↦ by
    refine (SSet.yonedaEquiv_comp d _).symm.trans (congrArg SSet.yonedaEquiv ?_)
    change d ≫ Canon.mapSpace.precomp (shapeMap (simplexHom r g)) Z = _
    rw [← e, Canon.mapSpace.precomp_comp, ← Category.assoc, hd]
  exact ⟨SSet.yonedaEquiv d,
    (key fA hA).trans ((congrArg SSet.yonedaEquiv (pb.lift_fst _ _ _)).trans
      (SSet.yonedaEquiv_const _)),
    (key fB hB).trans ((congrArg SSet.yonedaEquiv (pb.lift_snd _ _ _)).trans
      (SSet.yonedaEquiv_const _))⟩

/-- The uncurried codiagonal on a map of simplices at one label. -/
theorem uncurry_map_lineMap (r : ℕ) {n n' : SimplexCategory} (φ : n ⟶ n') :
    (Functor.uncurry.obj (obj C)).map (lineMap r φ) = (total C r).map φ.op := by
  change ((obj C).map (𝟙 _)).app _ ≫ _ = _
  rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
  rfl

end Codiagonal

namespace EdgePairs

open Codiagonal (lineIndex lineMap total)

variable {D : SegalGamma ⥤ NUpleSimplicialSpace.{0} 2}

/-- A natural map takes a point with given image to one with the image of that. -/
theorem app_app_naturality {J : Type} [Category.{0} J] {F G : J ⥤ SSet.{0}} (u : F ⟶ G) {x y : J}
    (f : x ⟶ y) {g : F.obj x ⟶ F.obj y} (hg : F.map f = g) (s : (F.obj x) _⦋0⦌)
    {e : (F.obj y) _⦋0⦌} (he : g.app (op ⦋0⦌) s = e) :
    (G.map f).app (op ⦋0⦌) ((u.app x).app (op ⦋0⦌) s) = (u.app y).app (op ⦋0⦌) e := by
  subst he hg
  exact app_app_of_comp_eq (u.naturality f).symm s

/-- **The point with given pieces**: two arrows of the total simplicial space with a common
vertex have a simplex with two intervals in the replacement whose pieces are their images. -/
theorem exists_twoPiece (hD : IsTarget D) (hcart : Codiagonal.IsCartesian D) (r : ℕ)
    (E : Fin 2 → ((total D r) _⦋1⦌) _⦋0⦌)
    (h : ((total D r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op).app (op ⦋0⦌) (E 0) =
      ((total D r).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op).app (op ⦋0⦌) (E 1)) :
    ∃ S : ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).obj
      (lineIndex r ⦋2⦌)) _⦋0⦌, ∀ k,
        ((Canon.InjectiveReplacement.obj (Functor.uncurry.obj (Codiagonal.obj D))).map
          (piece r k)).app (op ⦋0⦌) S =
        ((Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))).app
          (lineIndex r ⦋1⦌)).app (op ⦋0⦌) (E k) := by
  obtain ⟨s, hs₀, hs₁⟩ := Codiagonal.exists_triangle_intervals hD hcart r 1 1 (E 0) (E 1) h
  rw [subinterval_zero_one_eq_δ_two] at hs₀
  rw [subinterval_one_one_eq_δ_zero] at hs₁
  let u := Canon.InjectiveReplacement.unit (Functor.uncurry.obj (Codiagonal.obj D))
  have hs : ∀ k, ((total D r).map (SimplexCategory.δ (![2, 0] k : Fin 3)).op).app (op ⦋0⦌) s =
      E k := Fin.forall_fin_two.2 ⟨hs₀, hs₁⟩
  exact ⟨(u.app (lineIndex r ⦋2⦌)).app (op ⦋0⦌) s, fun k ↦
    app_app_naturality u (piece r k) (Codiagonal.uncurry_map_lineMap r _) s (hs k)⟩

end EdgePairs

end FusionFieldTheory
