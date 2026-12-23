/-
The pointed homotopy class of a simplicial map that moves the base point along an edge.
-/
import Canon.Lemmas.Checks.PointedHomotopyClasses
import Canon.Lemmas.FurtherNotions.KanRealization.HomotopyAlongEdge

/-!
# Pointed classes of maps that move the base point

A simplicial map into a Kan complex that does not respect the base vertices is homotopic to based
maps, by homotopies that move the base point along an edge. Their class depends on the edge.

* `SSet.eq_iff_exists_homotopy_along`: if the maps with a property `T` that are the ends of a
  simplicial homotopy along an edge with a property `P` have one class `c`, then `c` is the class of
  the based maps homotopic to a map with the property `T` along an edge with the property `P`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite AlgebraicTopology FurtherNotions

namespace SSet

variable {B X : SSet.{u}} {b : B _⦋0⦌} {v : X _⦋0⦌}

/-- Let a homotopy along an edge with the property `P` preserve the property `T` of simplicial maps
into a Kan complex, and let `c` be the class of every based map with the property `T`. Then `c` is
the class of the based maps homotopic to a given map with this property along such an edge. -/
theorem eq_iff_exists_homotopy_along [KanComplex X] {T : (B ⟶ X) → Prop} {P : X _⦋1⦌ → Prop}
    (hT : ∀ K : B ⊗ Δ[1] ⟶ X, T (ι₀ ≫ K) → P (K.app (op ⦋1⦌) (verticalEdge b)) → T (ι₁ ≫ K))
    {c : PointedHomotopyClasses (pointedRealization b) (pointedRealization v)}
    (hc : ∀ (ψ : B ⟶ X) (f : pointedRealization b ⟶ pointedRealization v), ψ.app _ b = v →
      f.right = SSet.toTop.map ψ → T ψ → c = (Quotient.functor _).map f)
    {φ : B ⟶ X} (hφ : T φ) (he : ∃ e, X.δ 1 e = φ.app _ b ∧ X.δ 0 e = v ∧ P e)
    (c' : PointedHomotopyClasses (pointedRealization b) (pointedRealization v)) :
    let φ' : (pointedRealization b).right ⟶ (pointedRealization v).right := SSet.toTop.map φ
    c = c' ↔ ∃ (f : pointedRealization b ⟶ pointedRealization v)
      (H : φ'.hom.Homotopy f.right.hom) (e : X _⦋1⦌),
      (Quotient.functor PointedTopCat.homotopic).map f = c' ∧ P e ∧
        ∀ t, H (t, (pointedRealization b).pt) =
          simplexMap e (stdSimplexHomeomorphUnitInterval.symm t) := by
  constructor
  · rintro rfl
    obtain ⟨e, h₀, rfl, hP⟩ := he
    obtain ⟨K, hK, hKe⟩ := exists_homotopy_along φ b e h₀
    have hb : (ι₁ ≫ K).app _ b = X.δ 0 e := by rw [← δ_zero_verticalEdge, hKe]
    let f : pointedRealization b ⟶ pointedRealization (X.δ 0 e) :=
      Under.homMk (SSet.toTop.map (ι₁ ≫ K)) (by
        ext
        exact (toTop_map_realizationPoint _ b).trans (congrArg realizationPoint hb))
    obtain ⟨H, hH⟩ := exists_homotopy_toTop hK rfl b
    exact ⟨f, H, e, (hc _ f hb rfl (hT K (hK ▸ hφ) (hKe ▸ hP))).symm, hP, fun t =>
      (hH t).trans (by rw [hKe])⟩
  · rintro ⟨f, H, e, rfl, hP, hH⟩
    obtain ⟨K, hK, hKe, hKf⟩ := exists_simplicial_homotopy φ b e H hH
    have hpt : SSet.toTop.map (ι₁ ≫ K) (realizationPoint b) = realizationPoint v := by
      obtain ⟨R⟩ := hKf
      exact ((R.apply_one _).symm.trans (R.eq_fst 1 rfl)).trans
        (Checks.PointedHomotopyClasses.map_pt f)
    have hb : (ι₁ ≫ K).app _ b = v := simplexMap_injective (ContinuousMap.ext fun t => by
      rw [Subsingleton.elim t default, ← realizationPoint_eq_simplexMap,
        ← toTop_map_realizationPoint, hpt, realizationPoint_eq_simplexMap])
    let f' : pointedRealization b ⟶ pointedRealization v :=
      Under.homMk (SSet.toTop.map (ι₁ ≫ K)) (by ext; exact hpt)
    exact (hc _ f' hb rfl (hT K (hK ▸ hφ) (hKe ▸ hP))).trans
      ((Checks.PointedHomotopyClasses.mk_eq_mk_iff f f').2 hKf).symm

end SSet

end
