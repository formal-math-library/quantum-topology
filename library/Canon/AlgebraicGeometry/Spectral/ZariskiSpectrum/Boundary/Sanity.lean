import Canon.AlgebraicTopology.GeneralizedCohomology.Basic.Sanity
import Canon.Lemmas.ComplementaryLemmas.Spectral.KilledProducts

/-!
# Tests for the boundary maps of Mayer and Vietoris

The boundary map kills exactly the sums of classes restricted from the two parts of the space
(`mayerVietorisBoundary_eq_zero_iff`), so it is not zero in a theory that is not zero. It is linear
in every theory with relative products (`isBoundaryLinear_ofRelative`), and it is not in the theory
that has the same groups but no products of classes of nonzero degree
(`not_isBoundaryLinear_killProducts`).
-/

namespace ComplementaryLemmas

universe u

open CategoryTheory Opposite TopPair CohomologyTheorySanity

/-- In a theory that is not zero some boundary map is not zero: on the punctured plane the class
that is `1` on one side of an axis and `0` on the other does not come from the two parts. -/
theorem exists_mayerVietorisBoundary_ne_zero (E : _root_.MultiplicativeCohomologyTheory.{u})
    (hE : E.one (TopCat.of PUnit) ≠ 0) :
    ∃ w, mayerVietorisBoundary E.toCohomologyTheory
      (closure_lowerAxis_subset (TopCat.of PUnit)) 0 w ≠ 0 := by
  obtain ⟨w, hw, hw'⟩ := exists_class_side E (TopCat.of PUnit)
  exact ⟨w, fun h => hE (hw.symm.trans ((pull_side_eq E.toCohomologyTheory 0 _ w h).trans hw'))⟩

/-- The connecting homomorphism of a pair `(X, Y)` on the absolute classes of `Y`, read as relative
classes for the empty subset. -/
theorem pairδ_ofEmpty (T : TopPair.MultiplicativeCohomologyTheory.{u}) (n : ℤ) {X : TopCat.{u}}
    (Y : Set X) (z : (T.A n).obj (op (ofSubset (∅ : Set (TopCat.of ↥Y))))) :
    ((pairδ T.toGeneralizedCohomologyTheory n).app (op (ofSubset Y))).hom
        (ofEmpty T n (TopCat.of ↥Y) z) =
      (T.δ n (ofSubset (∅ : Set (TopCat.of ↥Y))).map (ofSubset Y).map (isEmbedding_map _)
        (isEmbedding_map _)).hom z := by
  have h : j (ofSubset (∅ : Set (TopCat.of ↥Y))) = (emptyIso (TopCat.of ↥Y)).inv := by
    ext x <;> rfl
  refine .trans ?_ (congrArg (fun q => q.hom z) (T.δ_eq_map_comp_pairδ n _ _ _ _)).symm
  exact congrArg (fun q => ((pairδ T.toGeneralizedCohomologyTheory n).app (op (ofSubset Y))).hom
    (((T.A n).map q.op).hom z)) h.symm

/-- The boundary maps are linear in the theory of absolute classes of every theory with relative
products. -/
theorem isBoundaryLinear_ofRelative (T : TopPair.MultiplicativeCohomologyTheory.{u}) :
    IsBoundaryLinear (ofRelative T) := by
  intro X B U h n m k e e' u v
  have hE := fun l : ℤ => T.excision l X B U
    (subset_closure.trans (h.trans interior_subset)) h
  let exc := GeneralizedCohomologyTheory.excisionMap X B U
  let f : TopCat.of ↥Uᶜ ⟶ X := TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let A : Set (TopCat.of ↥Uᶜ) := Subtype.val ⁻¹' B
  let v' := toEmpty T m X v
  let x := ((pairδ T.toGeneralizedCohomologyTheory n).app (op (ofSubset A))).hom u
  let w := (inv ((T.A (n + 1)).map exc.op)).hom x
  have hw : ((T.A (n + 1)).map exc.op).hom w = x :=
    congrArg (fun q => q.hom x) (IsIso.inv_hom_id ((T.A (n + 1)).map exc.op))
  have hx : x = (T.δ n (ofSubset (∅ : Set (TopCat.of ↥A))).map (ofSubset A).map
      (isEmbedding_map _) (isEmbedding_map _)).hom (toEmpty T n _ u) :=
    (congrArg _ (ofEmpty_toEmpty T n _ u).symm).trans (pairδ_ofEmpty T n A _)
  let p := T.mul (.inr (.inr rfl)) (Set.union_empty B) e' w v'
  have h₁ : ((T.A (k + 1)).map exc.op).hom p =
      ((pairδ T.toGeneralizedCohomologyTheory k).app (op (ofSubset A))).hom
        ((ofRelative T).mul _ e u (((incl.op ⋙ T.A m).map
          (Hom.snd exc ≫ (ofSubset B).map).op).hom v)) := by
    refine (T.map_mul f (Y' := A) (Z' := ∅) (W' := A) (.inr (.inr rfl)) (.inr (.inr rfl))
      (Set.union_empty A) (Set.union_empty B) e' (fun _ h => h) (Set.mapsTo_empty f ∅)
      (fun _ h => h) w v').trans ?_
    refine .trans ?_ (pairδ_ofEmpty T k A _).symm
    refine .trans ?_ ((congrArg _ (congrArg (T.absMul e (toEmpty T n _ u)) ?_)).trans
      (T.δ_mul A e e' (.inr (.inr rfl)) (.inr (.inr rfl)) (Set.union_empty _)
        (Set.union_empty A) (Set.mapsTo_empty _ ∅) (toEmpty T n _ u) (T.absMap f m v'))).symm
    · exact congrArg (fun q => T.mul (.inr (.inr rfl)) (Set.union_empty A) e' q
        (T.absMap f m v')) (hw.trans hx)
    · refine (toEmpty_map T (Hom.snd exc ≫ (ofSubset B).map) m v).trans ?_
      refine .trans (congrArg (fun q : ofSubset (∅ : Set (TopCat.of ↥A)) ⟶ ofSubset (∅ : Set X) =>
        ((T.A m).map q.op).hom v') ?_) (TripleSequence.map_map_apply T.A m
          (subsetMap (ofSubset A).map (Set.mapsTo_empty _ ∅))
          (subsetMap f (Set.mapsTo_empty f ∅)) v').symm
      ext y
      · exact y.2.elim
      · rfl
  have h₂ : ((T.A (k + 1)).map (j (ofSubset B)).op).hom p =
      (ofRelative T).mul X e' (((T.A (n + 1)).map (j (ofSubset B)).op).hom w) v := by
    have hj (l : ℤ) (y : (T.A l).obj (op (ofSubset B))) :
        ((T.A l).map (j (ofSubset B)).op).hom y = ofEmpty T l X
          (((T.A l).map (subsetMap (𝟙 X) (Set.empty_subset B)).op).hom y) := by
      refine .trans (congrArg (fun q : incl.obj X ⟶ ofSubset B => ((T.A l).map q.op).hom y) ?_)
        (TripleSequence.map_map_apply T.A l _ _ y).symm
      ext z
      · exact z.elim
      · rfl
    refine (hj _ p).trans (congrArg (ofEmpty T (k + 1) X) ?_)
    refine (T.map_mul (𝟙 X) (.inr (.inr rfl)) (.inr (.inr rfl)) (Set.union_empty ∅)
      (Set.union_empty B) e' (Set.empty_subset B) (Set.mapsTo_empty _ ∅) (Set.empty_subset B)
      w v').trans ?_
    refine congrArg₂ (fun a b => T.absMul e' a b) ?_ ?_
    · exact (toEmpty_ofEmpty T _ X _).symm.trans (congrArg (toEmpty T _ X) (hj _ w).symm)
    · exact congrArg (fun q => q.hom v') ((T.A m).map_id _)
  refine .trans ?_ h₂
  refine congrArg ((T.A (k + 1)).map (j (ofSubset B)).op).hom ?_
  refine (congrArg (inv ((T.A (k + 1)).map exc.op)).hom h₁.symm).trans ?_
  exact congrArg (fun q => q.hom p) (IsIso.hom_inv_id ((T.A (k + 1)).map exc.op))

end ComplementaryLemmas
