import Canon.Lemmas.Checks.PointedMorita.CellFaces
import Canon.Lemmas.Checks.PointedMorita.HalfSpaces
import Canon.Lemmas.Checks.PointedMorita.Proofs.OpenRestriction
import Canon.Lemmas.Checks.Proofs.PointedMorita.FactorizationCells
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# The source and the target of the k-morphisms of the pointed Morita category

Let a `(k + 1)`-morphism of the pointed Morita category be given by a factorization algebra `F` on
`ℝⁿ` that is constructible for the flag of the subspaces on which the first `r` coordinates
vanish, `r ≤ k + 1`.  Then its source and its target are given by the restrictions of `F` to the
half-spaces on which the next coordinate is negative or positive.  They are constructible for the
flag of the subspaces with `r ≤ k`.

## Main results

* `FactorizationHomology.IsFlagConstructible.half`
* `HigherCat.PointedPresentation.IsCell.half`
* `HigherCat.IsPointedMoritaGamma.exists_isCell_half`
-/

universe u

open CategoryTheory SSet Simplicial Opposite TopologicalSpace Topology
open InfinityCat InfinityCat.CatTransfer FactorizationHomology Checks.PointedMorita

namespace FactorizationHomology

variable {n k : ℕ} {v : Fin 2}

/-- The maps of the line give an open embedding of `ℝⁿ` in itself as a half-space. -/
theorem isOpenEmbedding_halfSpace (n k : ℕ) (v : Fin 2) :
    IsOpenEmbedding (coordinateMap.{u} (n := n) (halfSpace k v)) :=
  isOpenEmbedding_coordinateMap (strictMono_halfSpace k v) (continuous_halfSpace k v)

/-- The functor of flag grids is given by the images of the boxes. -/
theorem CubeFlagGrid.toHalf_comp_toFam (n k : ℕ) (v : Fin 2) :
    toHalf.{u} n k v ⋙ FlagGrid.toFam =
      FlagGrid.toFam ⋙ OpenFam.image (isOpenEmbedding_halfSpace n k v) := by
  have : (OpenFam.index (ULift.{u} (Fin n → ℝ))).Faithful := ⟨fun h => Subtype.ext h⟩
  refine functor_eq_of_comp_eq (OpenFam.index _) (fun g => ?_) rfl
  refine congrArg (OpenFam.mk _) (funext fun i => Opens.ext ?_)
  exact (coordinateMap_image_box (strictMono_halfSpace k v) (continuous_halfSpace k v) _ _).symm

/-- The restriction of a factorization algebra that is constructible for the flag of `k + 1`
subspaces to a half-space is constructible for the flag of `k` subspaces. -/
theorem IsFlagConstructible.half {C : SymmetricMonoidalInfinityCategory.{u}}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ C.total} (hF : IsFlagConstructible (k + 1) C F)
    (hk : k < n) (v : Fin 2) :
    IsFlagConstructible k C (nerveMap (OpenFam.image (isOpenEmbedding_halfSpace n k v)) ≫ F) := by
  have hbox {U : Opens (ULift.{u} (Fin n → ℝ))} (hU : IsOpenBox U) :
      IsOpenBox ⟨coordinateMap (halfSpace k v) '' U,
        (isOpenEmbedding_halfSpace n k v).isOpenMap _ U.isOpen⟩ := by
    obtain ⟨lo, hi, h, hU⟩ := hU
    exact ⟨_, _, fun d => strictMono_halfSpace k v d (h d), (congrArg _ hU).trans
      (coordinateMap_image_box (strictMono_halfSpace k v) (continuous_halfSpace k v) _ _)⟩
  have hmem (r : ℕ) (x : ULift.{u} (Fin n → ℝ)) :
      coordinateMap (halfSpace k v) x ∈ flagSubspace n r ↔ r ≤ k ∧ x ∈ flagSubspace n r := by
    have hd (d : Fin n) (hd : (d : ℕ) ≠ k) : (coordinateMap (halfSpace k v) x).down d = x.down d :=
      congrFun (if_neg hd) (x.down d)
    refine ⟨fun hx => ?_, fun ⟨hr, hx⟩ d h => (hd d (h.trans_le hr).ne).trans (hx d h)⟩
    have hr : r ≤ k := not_lt.1 fun hr => halfLine_ne_zero v (x.down ⟨k, hk⟩)
      ((congrFun (if_pos rfl) _).symm.trans (hx ⟨k, hk⟩ hr))
    exact ⟨hr, fun d h => (hd d (h.trans_le hr).ne).symm.trans (hx d h)⟩
  have hmeet (U : Opens (ULift.{u} (Fin n → ℝ))) (r : ℕ) :
      (coordinateMap (halfSpace k v) '' U ∩ flagSubspace n r).Nonempty ↔
        r ≤ k ∧ ((U : Set _) ∩ flagSubspace n r).Nonempty := by
    rw [← Set.image_inter_preimage, Set.image_nonempty]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨((hmem r x).1 h).1, x, hx, ((hmem r x).1 h).2⟩,
      fun ⟨hr, x, hx, h⟩ => ⟨x, hx, (hmem r x).2 ⟨hr, h⟩⟩⟩
  refine ⟨hF.1.image _, fun U W h hU hW hr => ?_⟩
  exact (congrArg (fun d => IsInvertibleEdge (SSet.Edge.mk' (F.app _ d)))
    (nerveMap_app_mk₁ (OpenFam.image _) _)).mpr (hF.2 _ _ (Set.image_mono h) (hbox hU) (hbox hW)
      fun r _ => (hmeet U r).trans ((and_congr_right (hr r)).trans (hmeet W r).symm))

end FactorizationHomology

namespace HigherCat

variable {m n k : ℕ} {S : SegalGamma ⥤ NUpleSimplicialSpace.{u} (1 + m)}
  {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}

/-- The source and the target of a `(k + 1)`-morphism that is given by a factorization algebra are
given by its restrictions to the half-spaces. -/
theorem PointedPresentation.IsCell.half {P : PointedPresentation S n B}
    {F : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ P.values.total}
    {f : ((B.obj (1 : ℕ)).obj (op (flagIndex (n + 1 + m) (k + 1)))) _⦋0⦌} (h : P.IsCell (k + 1) F f)
    (hk : k < n) (v : Fin 2) :
    P.IsCell k (nerveMap (OpenFam.image (isOpenEmbedding_halfSpace n k v)) ≫ F)
      (((B.obj (1 : ℕ)).map (flagEnd _ k v).op).app (op ⦋0⦌) f) := by
  obtain ⟨M, F', hM, hF', rfl, hE⟩ := h
  refine ⟨nerveMap (Globular.map (flagEnd n k v)) ≫ M, nerveMap (OpenFam.image _) ≫ F',
    hM.map (flagEnd _ k v) (Fin.ext (if_neg hk.ne')), ⟨(Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) hF'.1), fun d hd => hF'.2 _ (OpenFam.isInertEdgeOver_mapOpens _ _ hd)⟩,
    Category.assoc _ _ _, ?_⟩
  have e := congrArg nerveMap (CubeFlagGrid.toHalf_comp_toFam.{u} n k v)
  exact (congrArg (· ≫ F') e) ▸
    areNaturallyEquivalentOver_comp_left (nerveMap (CubeFlagGrid.toHalf.{u} n k v)) hE

/-- **For `k < n` a constructible factorization algebra on `ℝⁿ`, stratified by the flag of the
subspaces on which the first `r ≤ k + 1` coordinates vanish, is a `(k + 1)`-morphism of the pointed
Morita category of `S` from its restriction to one half-space to its restriction to the other.** -/
theorem IsPointedMoritaGamma.exists_isCell_half (h : IsPointedMoritaGamma S n B) (hk : k < n) {F}
    (hF : IsConstructibleFactorizationAlgebra (n + 1) (flagStrata n (k + 1))
      h.presentation.values F) :
    ∃ f, h.presentation.IsCell (k + 1) F f ∧ ∀ v, h.presentation.IsCell k
      (nerveMap (OpenFam.image (isOpenEmbedding_halfSpace n k v)) ≫ F)
      (((B.obj (1 : ℕ)).map (flagEnd _ k v).op).app (op ⦋0⦌) f) :=
  (h.exists_isCell hk hF).imp fun _ hf => ⟨hf, hf.half hk⟩

end HigherCat
