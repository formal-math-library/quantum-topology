import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctors

/-!
# Deleting visits of curves over an arrow

Deleting visits of a curve over an arrow in accordance with deletions at its ends gives a
homotopy of the maps into the arrows of cells, so the transformation of the curve followed by the
deletion at the target is that at the source followed by the transformation of the smaller curve.

## Main results

* `HigherCat.Bridge.curveArrow_comp_deletesNatHom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace HigherCat.Bridge

open Canon.Planar (Curve deletesHomotopy deletesHomotopy_natural)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {q : SegalGamma} {a : ℕ} (ha : a ≤ 1)
  {E E' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌}
  {C C' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}

/-- An end of the homotopy of a deletion over an arrow is that of the deletion at the end. -/
theorem deletesHomotopy_end (hE : E.IsValid) (hE' : E'.IsValid) (hC : C.IsValid)
    (hC' : C'.IsValid) (P : Curve.Deletes E' E) (P₀ : Curve.Deletes C' C) (i : Fin 2)
    (R : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _) (𝟙 _))
    (R' : Curve.Restricts C' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _) (𝟙 _))
    (hkeep : ∀ t, R.under (P₀.keep t) = P.keep (R'.under t)) :
    (deletesHomotopy (S := S) hE hE' (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
        (cellPlace hj) (placeHom hj a 1) hgood (cellIndexShape_len_le_one hj ha le_rfl) P).h ≫
        (((moritaCells S n j).obj q).obj (op ⦋a⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      (deletesHomotopy (S := S) hC hC' (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
        (cellIndexShape_len_le_one hj ha zero_le_one) P₀).h := by
  have e := deletesHomotopy_natural (S := S) (P := P) (P' := P₀) hE hE' hC hC' R R' hkeep
    (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (cellPlace hj) (placeHom hj a 1)
    (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (placeHom hj a 0)
    (𝟙 (cellIndexShape j n a 0)) (placeHom_naturality hj _ _) rfl hgood
    (cellIndexShape_len_le_one hj ha le_rfl) (cellIndexShape_len_le_one hj ha zero_le_one)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at e
  refine e.trans ?_
  have h : cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫
      cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ 𝟙 _ = 𝟙 _ := by
    rw [Category.comp_id, ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg (cellIndexFunctor j (n + 1)).map
      (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))
  have key : ∀ {r : cellIndexShape j n a 0 ⟶ cellIndexShape j n a 0}, r = 𝟙 _ →
      (deletesHomotopy (S := S) hC hC' r (cellPlace hj) (placeHom hj a 0) hgood
        (cellIndexShape_len_le_one hj ha zero_le_one) P₀).h =
      (deletesHomotopy (S := S) hC hC' (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
        (cellIndexShape_len_le_one hj ha zero_le_one) P₀).h := by
    rintro _ rfl
    rfl
  exact key h

variable {D D' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}

/-- **Deletions commute with the transformations of curves over an arrow.** -/
theorem curveArrow_comp_deletesNatHom (hE : E.IsValid) (hE' : E'.IsValid) (hC : C.IsValid)
    (hC' : C'.IsValid) (hD : D.IsValid) (hD' : D'.IsValid) (P : Curve.Deletes E' E)
    (P₀ : Curve.Deletes C' C) (P₁ : Curve.Deletes D' D)
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (R₀' : Curve.Restricts C' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁' : Curve.Restricts D' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (k₀ : ∀ t, R₀.under (P₀.keep t) = P.keep (R₀'.under t))
    (k₁ : ∀ t, R₁.under (P₁.keep t) = P.keep (R₁'.under t)) :
    curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁ ≫
        deletesNatHom S hn hgood hj₀ hj hD hD' ha P₁ =
      deletesNatHom S hn hgood hj₀ hj hC hC' ha P₀ ≫
        curveArrow S hn hgood hj₀ hj hE' hC' hD' ha R₀' R₁' :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 1
  HoPoint.edgeNat_comm (K := cellPoints S n j a) (Z := ((moritaCells S n j).obj q).obj (op ⦋a⦌))
    (hZ := (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row q (op ⦋a⦌))
    (hK := (GammaFibred.isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))
    (E := edgeMap S hgood hj hE ha) (E' := edgeMap S hgood hj hE' ha)
    (deletesHomotopy (S := S) hE hE' (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0))
      (cellPlace hj) (placeHom hj a 1) hgood (cellIndexShape_len_le_one hj ha le_rfl) P)
    (deletesHomotopy (S := S) hC hC' (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
      (cellIndexShape_len_le_one hj ha zero_le_one) P₀)
    (deletesHomotopy (S := S) hD hD' (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
      (cellIndexShape_len_le_one hj ha zero_le_one) P₁)
    (deletesHomotopy_end S hgood hj ha hE hE' hC hC' P P₀ 0 R₀ R₀' k₀)
    (deletesHomotopy_end S hgood hj ha hE hE' hD hD' P P₁ 1 R₁ R₁' k₁)
    (edgeMap_end S hgood hj hE hC ha 0 R₀) (edgeMap_end S hgood hj hE hD ha 1 R₁)
    (edgeMap_end S hgood hj hE' hC' ha 0 R₀') (edgeMap_end S hgood hj hE' hD' ha 1 R₁')

end HigherCat.Bridge
