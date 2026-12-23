import Canon.HigherCat.HoInvertible.Witnesses.EdgeClass
import Canon.HigherCat.NMCategory
import Canon.Lemmas.HigherCat.CospanInvariance
import Canon.Lemmas.HigherCat.EssentiallyConstantComplete
import Canon.Lemmas.HigherCat.HomSpaceKan
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.UnderlyingSegalGlobular

/-!
# Essentially constant diagrams of Kan complexes are (∞,0)-categories

The spaces of arrows of an essentially constant diagram of Kan complexes are again of this kind,
and every arrow lies in the component of an identity. So all morphisms of every positive
dimension are invertible.

## Main results

* `HigherCat.IsEssentiallyConstant.isNMCategory_zero`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

/-- The spaces of arrows of an essentially constant diagram of Kan complexes are essentially
constant. -/
theorem IsEssentiallyConstant.homSpace {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}
    (h : IsEssentiallyConstant X) (hX : ∀ k, SSet.KanComplex (X.obj k)) (x y : X.Obj) :
    IsEssentiallyConstant (X.homSpace x y) := fun k => by
  let φ := (toZero k).op
  have hw : ∀ a : SimplexCategoryᵒᵖ, IsWeakEquivalence ((X.curry.obj a).map φ) := fun a =>
    h.isWeakEquivalence_map_op _
  have : ∀ a K, SSet.KanComplex ((X.curry.obj a).obj K) := fun a K => hX _
  have : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌ ⊗ X.curry _⦋0⦌).obj K) := fun K =>
    kanComplex_tensor ((X.curry _⦋0⦌).obj K) ((X.curry _⦋0⦌).obj K)
  have : ∀ K, SSet.KanComplex
      (((Functor.const (Fin n → SimplexCategory)ᵒᵖ).obj (Δ[0] : SSet.{u})).obj K) := fun _ =>
    kanComplex_stdSimplex_zero
  have h₀ : IsWeakEquivalence ((X.curry _⦋0⦌).map φ ⊗ₘ (X.curry _⦋0⦌).map φ) := by
    rw [MonoidalCategory.tensorHom_def]
    exact ((hw _).tensor_right _).comp ((hw _).tensor_left _)
  have : ∀ K, SSet.KanComplex ((X.curry _⦋0⦌).obj K ⊗ (X.curry _⦋0⦌).obj K) := fun K =>
    kanComplex_tensor _ _
  exact isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (hw (op ⦋1⦌))
    (isWeakEquivalence_id _) h₀
    ((lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).naturality φ).symm
    ((lift (X.objPoint x) (X.objPoint y)).naturality φ).symm

/-- All morphisms of an essentially constant diagram of Kan complexes are invertible. -/
theorem IsEssentiallyConstant.areInvertibleAbove_zero :
    ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, IsEssentiallyConstant X →
      (∀ k, SSet.KanComplex (X.obj k)) → AreInvertibleAbove 0 X
  | 0, X, _, _ => (Iff.of_eq (AreInvertibleAbove.eq_1 0 X)).2 trivial
  | n + 1, X, h, hX => by
    refine (Iff.of_eq (AreInvertibleAbove.eq_2 n X)).2 ⟨fun f => ?_, fun x y =>
      areInvertibleAbove_zero (h.homSpace hX x y) (kanComplex_homSpace_obj hX x y)⟩
    have hσ : IsWeakEquivalence (X.zeroSlice.σ (0 : Fin 1)) := h.isWeakEquivalence_map_op _
    obtain ⟨c, hc⟩ := hσ.bijective_mapπ₀.2 (SSet.π₀.mk f)
    obtain ⟨x, rfl⟩ := c.mk_surjective
    rw [SSet.mapπ₀_mk] at hc
    exact hoCat.isIso_homOfEdge_of_isInvertible (NUpleSimplicialSpace.ofSimplicial.obj X.zeroSlice)
      f _ _ ((isInvertible_congr_of_π₀_mk_eq (fun m => hX _) hc).1 (isInvertible_degenerate _ x))

/-- An essentially constant diagram of Kan complexes is an `(∞, 0)`-category. -/
theorem IsEssentiallyConstant.isNMCategory_zero {n : ℕ} {X : NUpleSimplicialSpace.{u} n}
    (h : IsEssentiallyConstant X) (hX : ∀ k, SSet.KanComplex (X.obj k)) : IsNMCategory ⊤ 0 X :=
  ⟨Or.inl ⟨rfl, h.isCompleteNFoldSegal hX⟩, h.areInvertibleAbove_zero hX⟩

end HigherCat
