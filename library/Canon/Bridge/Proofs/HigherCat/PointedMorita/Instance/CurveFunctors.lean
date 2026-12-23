import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.HomotopyArrows
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CellsDiagram
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.CurveHomotopy

/-!
# Curves as functors and transformations

At chains of length at most `1` a valid curve over the point in the second direction of the cells
of degree `j` gives a functor from the homotopy category of points of `⟨1⟩` to that of its target,
a curve over an arrow gives a transformation between those of its ends, and deleting visits gives
an isomorphism. These commute with maps of finite pointed sets and of chains.

## Main definitions and results

* `HigherCat.Bridge.curveFun`, `HigherCat.Bridge.curveArrow`, `HigherCat.Bridge.deletesNatHom`
* `HigherCat.Bridge.curveFun_comp_map`, `HigherCat.Bridge.arrow_map_curveArrow`,
  `HigherCat.Bridge.arrow_map_deletesNatHom`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory

namespace Canon.Planar.Curve

/-- A curve restricts itself along identities. -/
def Restricts.refl {p p' : SegalGamma} {A : SimplexCategory} (C : Curve p p' A) :
    Restricts C C (𝟙 A) (𝟙 p) (𝟙 p') where
  under := id
  vertex_eq _ := rfl
  up_eq _ := rfl
  tag_eq _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, h.symm⟩

end Canon.Planar.Curve

namespace HigherCat.GammaFibred

variable {A : SegalGamma ⥤ SimplicialObject (SimplicialObject SSet.{u})} (hA : IsSegalDiagram A)
  {q q' : SegalGamma} {a a' : SimplexCategoryᵒᵖ}

/-- The functor of a map of finite pointed sets and one of chains. -/
theorem hoFunctor_map_toFunctor (f : q ⟶ q') (θ : a ⟶ a') :
    ((hoFunctor hA).map (Prod.mkHom f θ : (q, a) ⟶ (q', a'))).toFunctor =
      HoPoint.map (hZ := hA.row q a) (hZ' := hA.row q' a')
        ((A.map f).app a ≫ (A.obj q').map θ) :=
  rfl

end HigherCat.GammaFibred

namespace HigherCat.Bridge

open GammaFibred (hoFunctor hom₂ ground isSegalDiagram_ground)
open Canon.Planar (Curve curveMap curveMap_natural deletesHomotopy deletesHomotopy_natural)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

/-- The index of the cells of degree `j` at a pair of simplices. -/
abbrev cellIndexShape (j n a b : ℕ) : Canon.MultiSimplex (n + 1) :=
  (cellIndexFunctor j (n + 1)).obj (⦋a⦌, ⦋b⦌)

/-- The place of the second direction. -/
abbrev cellPlace : Fin n := ⟨j, hj⟩

/-- The entry of the index at the place of the second direction. -/
theorem cellIndexShape_place (a b : ℕ) :
    cellIndexShape j n a b (cellPlace hj).castSucc = ⦋b⦌ := by
  simp [cellIndexShape, cellIndexFunctor]

include hj in
/-- Short chains and short cells give short indices. -/
theorem cellIndexShape_len_le_one {a b : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (i : Fin n) :
    (cellIndexShape j n a b i.castSucc).len ≤ 1 := by
  by_cases hi : i = cellPlace hj
  · subst hi
    rw [cellIndexShape_place hj]
    exact hb
  · have hi' : (i : ℕ) ≠ j := fun e => hi (Fin.ext e)
    simp only [cellIndexShape, cellIndexFunctor, Functor.pi'_obj, Fin.val_castSucc]
    split_ifs <;> simp [ha]

/-- The identification of the entry at the place of the second direction. -/
def placeHom (a b : ℕ) : cellIndexShape j n a b (cellPlace hj).castSucc ⟶ ⦋b⦌ :=
  eqToHom (cellIndexShape_place hj a b)

/-- The map of indices of maps in both directions. -/
abbrev cellMap (j n : ℕ) {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (ψ : ⦋b'⦌ ⟶ ⦋b⦌) :
    cellIndexShape j n a' b' ⟶ cellIndexShape j n a b :=
  (cellIndexFunctor j (n + 1)).map (Prod.mkHom θ ψ)

/-- Maps of indices at the place of the second direction. -/
theorem placeHom_naturality {a a' b b' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (ψ : ⦋b'⦌ ⟶ ⦋b⦌) :
    placeHom hj a' b' ≫ ψ = cellMap j n θ ψ (cellPlace hj).castSucc ≫ placeHom hj a b := by
  have h : (if ((cellPlace hj).castSucc : ℕ) + 1 < j then (Functor.const _).obj ⦋1⦌
      else if ((cellPlace hj).castSucc : ℕ) + 1 = j then CategoryTheory.Prod.fst _ _
      else if ((cellPlace hj).castSucc : ℕ) = j then CategoryTheory.Prod.snd _ _
      else (Functor.const _).obj ⦋0⦌ : SimplexCategory × SimplexCategory ⥤ SimplexCategory) =
      CategoryTheory.Prod.snd _ _ := by simp
  have key : ∀ {F : SimplexCategory × SimplexCategory ⥤ SimplexCategory}
      (hF : F = CategoryTheory.Prod.snd _ _) (e' : F.obj (⦋a'⦌, ⦋b'⦌) = ⦋b'⦌)
      (e : F.obj (⦋a⦌, ⦋b⦌) = ⦋b⦌),
      eqToHom e' ≫ ψ = F.map (Prod.mkHom θ ψ) ≫ eqToHom e := by
    rintro F rfl e' e
    exact (Category.id_comp ψ).trans (Category.comp_id ψ).symm
  exact key h (cellIndexShape_place hj a' b') (cellIndexShape_place hj a b)

/-- The map of indices at an entry which is a point has only one value. -/
theorem cellMap_place_zero {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    (cellMap j n θ (𝟙 ⦋0⦌) (cellPlace hj).castSucc).toOrderHom 0 = 0 := by
  refine Fin.ext ?_
  have h := ((cellMap j n θ (𝟙 ⦋0⦌) (cellPlace hj).castSucc).toOrderHom 0).isLt
  have e := congrArg SimplexCategory.len (cellIndexShape_place hj a 0)
  change _ = 0 at e
  simp only [Fin.val_zero]
  omega

/-- The space of points of the cells over one entry. -/
noncomputable abbrev cellPoints (n j a : ℕ) : SSet.{u} :=
  (((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌)) _⦋0⦌

include hn hgood in
/-- The spaces of cells are Kan complexes. -/
theorem kanComplex_cells (hj' : j < n + 1) (q : SegalGamma) (a b : ℕ) :
    SSet.KanComplex ((((moritaCells S n j).obj q).obj (op ⦋a⦌)) _⦋b⦌) :=
  (isSegalSpace_moritaCells S hn hgood hj' q (op ⦋a⦌)).1 b

/-- The map of a row of cells along a map of finite pointed sets and one of chains. -/
noncomputable abbrev cellsRowMap {q q' : SegalGamma} (f : q ⟶ q') {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    ((moritaCells S n j).obj q).obj (op ⦋a⦌) ⟶ ((moritaCells S n j).obj q').obj (op ⦋a'⦌) :=
  ((moritaCells S n j).map f).app (op ⦋a⦌) ≫ ((moritaCells S n j).obj q').map θ.op

/-- Its components are maps of composite algebras. -/
theorem cellsRowMap_app {q q' : SegalGamma} (f : q ⟶ q') {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) (b : ℕ) :
    (cellsRowMap S (n := n) (j := j) f θ).app (op ⦋b⦌) =
      (S.moritaGamma n).map (Prod.mkHom (toCanonGamma.map f) (cellMap j n θ (𝟙 ⦋b⦌)).op :
        (toCanonGamma.obj q, op (cellIndexShape j n a b)) ⟶
          (toCanonGamma.obj q', op (cellIndexShape j n a' b))) := by
  change (S.moritaGamma n).map _ ≫ (S.moritaGamma n).map _ = _
  rw [← Functor.map_comp]
  refine congrArg (S.moritaGamma n).map (Prod.ext (Category.comp_id _) ?_)
  exact Category.id_comp _

section Curves

variable {q q' : SegalGamma} {a a' : ℕ}

/-- The functor of a curve over the point. -/
noncomputable def curveFun {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
    (hC : C.IsValid) (ha : a ≤ 1) :
    HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row q
        (op ⦋a⦌)) :=
  HoPoint.pointFunctor (Z := ((moritaCells S n j).obj q).obj (op ⦋a⦌))
    (curveMap hC (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
      (cellIndexShape_len_le_one hj ha zero_le_one))

/-- The map of the space of points into the cells of a curve over an arrow. -/
noncomputable def edgeMap {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌}
    (hE : E.IsValid) (ha : a ≤ 1) :
    cellPoints S n j a ⟶ (((moritaCells S n j).obj q).obj (op ⦋a⦌)) _⦋1⦌ :=
  curveMap hE (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (cellPlace hj)
    (placeHom hj a 1) hgood (cellIndexShape_len_le_one hj ha le_rfl)

variable {E : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋1⦌} (hE : E.IsValid)
  {C D : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌} (hC : C.IsValid)
  (hD : D.IsValid) (ha : a ≤ 1)

/-- An end of the cells of a curve over an arrow is that of the restricted curve. -/
theorem edgeMap_end (i : Fin 2)
    (R : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) (𝟙 _) (𝟙 _)) :
    edgeMap S hgood hj hE ha ≫
        (((moritaCells S n j).obj q).obj (op ⦋a⦌)).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ i).op =
      curveMap hC (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
        (cellIndexShape_len_le_one hj ha zero_le_one) := by
  have e := curveMap_natural (S := S) (g₀ := 𝟙 (cellIndexShape j n a 0)) hE hC R
    (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)) (cellPlace hj) (placeHom hj a 1)
    (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) (placeHom hj a 0)
    (placeHom_naturality hj _ _) rfl hgood (cellIndexShape_len_le_one hj ha le_rfl)
    (cellIndexShape_len_le_one hj ha zero_le_one)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp] at e
  refine e.trans ?_
  have h : cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋0⦌ ⦋1⦌ i) ≫
      cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ 𝟙 _ = 𝟙 _ := by
    rw [Category.comp_id, ← Functor.map_comp, ← CategoryTheory.Functor.map_id]
    exact congrArg (cellIndexFunctor j (n + 1)).map
      (Prod.ext (Category.comp_id _) (Subsingleton.elim _ _))
  congr 1

/-- The transformation of a curve over an arrow. -/
noncomputable def curveArrow
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _)) :
    curveFun S hn hgood hj₀ hj hC ha ⟶ curveFun S hn hgood hj₀ hj hD ha :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  HoPoint.edgeNat (edgeMap S hgood hj hE ha) _ _ (edgeMap_end S hgood hj hE hC ha 0 R₀)
    (edgeMap_end S hgood hj hE hD ha 1 R₁)

/-- The isomorphism of deleting visits. -/
noncomputable def deletesNatHom (P : Curve.Deletes D C) :
    curveFun S hn hgood hj₀ hj hC ha ⟶ curveFun S hn hgood hj₀ hj hD ha :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  HoPoint.homotopyNat (deletesHomotopy hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
    (cellIndexShape_len_le_one hj ha zero_le_one) P)

/-- It is invertible. -/
theorem isIso_deletesNatHom (P : Curve.Deletes D C) :
    IsIso (deletesNatHom S hn hgood hj₀ hj hC hD ha P) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  haveI : ∀ x, IsIso ((deletesNatHom S hn hgood hj₀ hj hC hD ha P).app x) := fun x =>
    HoPoint.isIso_homotopyNat _ x
  NatIso.isIso_of_isIso_app _

section Push

variable {C' D' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋0⦌}
  {E' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋1⦌} (hC' : C'.IsValid)
  (hD' : D'.IsValid) (hE' : E'.IsValid) (f : q ⟶ q') (θ : ⦋a'⦌ ⟶ ⦋a⦌) (ha' : a' ≤ 1)

/-- The restriction of points along a map of chains. -/
noncomputable abbrev pointsRes (n j : ℕ) {a a' : ℕ} (θ : ⦋a'⦌ ⟶ ⦋a⦌) :
    cellPoints S n j a ⟶ cellPoints S n j a' :=
  (((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).map θ.op).app (op ⦋0⦌)

/-- Restrictions and pushes carry the map of a curve at `b` to that of the pushed curve. -/
theorem curveMap_cellsRowMap {b : ℕ} {A : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋b⦌}
    {A' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋b⦌} (hA : A.IsValid)
    (hA' : A'.IsValid) (R : Curve.Restricts A' A (𝟙 _) (𝟙 _) (toCanonGamma.map f)) (hb : b ≤ 1) :
    pointsRes S n j θ ≫ curveMap hA' (cellMap j n (𝟙 ⦋a'⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
        (cellPlace hj) (placeHom hj a' b) hgood (cellIndexShape_len_le_one hj ha' hb) =
      curveMap hA (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) (cellPlace hj)
          (placeHom hj a b) hgood (cellIndexShape_len_le_one hj ha hb) ≫
        (cellsRowMap S (n := n) (j := j) f θ).app (op ⦋b⦌) := by
  have sq : placeHom hj a' b ≫ 𝟙 _ =
      cellMap j n θ (𝟙 ⦋b⦌) (cellPlace hj).castSucc ≫ placeHom hj a b :=
    placeHom_naturality hj θ (𝟙 _)
  have e₁ := curveMap_natural (S := S) (g₀ := 𝟙 (cellIndexShape j n a 0)) hA hA' R
    (cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)) (cellPlace hj) (placeHom hj a b)
    (cellMap j n θ (𝟙 ⦋b⦌)) (placeHom hj a' b) sq rfl hgood (cellIndexShape_len_le_one hj ha hb)
    (cellIndexShape_len_le_one hj ha' hb)
  have e₂ := curveMap_natural (S := S) (g₀ := cellMap j n θ (𝟙 ⦋0⦌)) hA' hA'
    (Curve.Restricts.refl A') (cellMap j n (𝟙 ⦋a'⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0))
    (cellPlace hj) (placeHom hj a' b) (𝟙 _) (placeHom hj a' b) ((Category.comp_id _).trans
      (Category.id_comp _).symm) (cellMap_place_zero hj θ) hgood
    (cellIndexShape_len_le_one hj ha' hb) (cellIndexShape_len_le_one hj ha' hb)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.id_comp] at e₁
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a' b)).op :
      (toCanonGamma.obj q', op (cellIndexShape j n a' b)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id] at e₂
  rw [cellsRowMap_app]
  refine (congrArg (· ≫ _) ?_).trans (e₂.trans (Eq.trans ?_ e₁.symm))
  · rfl
  · have h : 𝟙 (cellIndexShape j n a' b) ≫ cellMap j n (𝟙 ⦋a'⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) ≫
        cellMap j n θ (𝟙 ⦋0⦌) =
      cellMap j n θ (𝟙 ⦋b⦌) ≫ cellMap j n (𝟙 ⦋a⦌) (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0) ≫ 𝟙 _ := by
      rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (cellIndexFunctor j (n + 1)).map
        (Prod.ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Subsingleton.elim _ _))
    congr 1

/-- The maps of curves over the point, with an identity of indices. -/
theorem curveMap_cellsRowMap_zero
    (R : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f)) :
    pointsRes S n j θ ≫ curveMap hC' (𝟙 _) (cellPlace hj) (placeHom hj a' 0) hgood
        (cellIndexShape_len_le_one hj ha' zero_le_one) =
      curveMap hC (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
          (cellIndexShape_len_le_one hj ha zero_le_one) ≫
        (cellsRowMap S (n := n) (j := j) f θ).app (op ⦋0⦌) := by
  have h : ∀ c : ℕ, cellMap j n (𝟙 ⦋c⦌) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) = 𝟙 _ :=
    fun c => by
      rw [← CategoryTheory.Functor.map_id]
      exact congrArg (cellIndexFunctor j (n + 1)).map (Prod.ext rfl (Subsingleton.elim _ _))
  have e := curveMap_cellsRowMap S hgood hj ha f θ ha' hC hC' R zero_le_one
  rw [h, h] at e
  exact e

/-- Restriction of the points, as a functor. -/
noncomputable abbrev pointsResFun :
    HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_ground
        (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
          ((1 : ℕ) : SegalGamma) (op ⦋a'⦌)) :=
  HoPoint.map (constSpaceMap (pointsRes S n j θ))

/-- The functor of a map of finite pointed sets and one of chains. -/
noncomputable abbrev cellsRowFun :
    HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row q (op ⦋a⦌)) ⥤
      HoPoint ((isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)).row q'
        (op ⦋a'⦌)) :=
  HoPoint.map (cellsRowMap S (n := n) (j := j) f θ)

/-- The functors of curves commute with restrictions and pushes. -/
theorem curveFun_comp_map (R : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f)) :
    curveFun S hn hgood hj₀ hj hC ha ⋙
        cellsRowFun S hn hgood hj₀ hj f θ =
      pointsResFun S hn hgood hj₀ hj θ ⋙ curveFun S hn hgood hj₀ hj hC' ha' :=
  HoPoint.pointFunctor_comp_map _ _
    (curveMap_cellsRowMap_zero S hgood hj hC ha hC' f θ ha' R)

/-- Restrictions and pushes carry the transformation of a curve to that of the pushed curve. -/
theorem arrow_map_curveArrow (R : Curve.Restricts E' E (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (R₀ : Curve.Restricts C E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁ : Curve.Restricts D E (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (R₀' : Curve.Restricts C' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (𝟙 _) (𝟙 _))
    (R₁' : Curve.Restricts D' E' (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) (𝟙 _) (𝟙 _))
    (x : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :
    HoPoint.arrow ((cellsRowFun S hn hgood hj₀ hj f θ).map
          ((curveArrow S hn hgood hj₀ hj hE hC hD ha R₀ R₁).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj hE' hC' hD' ha' R₀' R₁').app
        ((pointsResFun S hn hgood hj₀ hj θ).obj x)) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a' 0
  HoPoint.arrow_map_edgeNat _ (pointsRes S n j θ)
    (curveMap_cellsRowMap S hgood hj ha f θ ha' hE hE' R le_rfl) x

/-- Restrictions and pushes carry the homotopy of a deletion to that of the pushed one. -/
theorem deletesHomotopy_cellsRowMap (P : Curve.Deletes D C) (P' : Curve.Deletes D' C')
    (RC : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (RD : Curve.Restricts D' D (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t)) :
    pointsRes S n j θ ▷ SSet.stdSimplex.obj ⦋1⦌ ≫
        (deletesHomotopy hC' hD' (𝟙 _) (cellPlace hj) (placeHom hj a' 0) hgood
          (cellIndexShape_len_le_one hj ha' zero_le_one) P').h =
      (deletesHomotopy hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
          (cellIndexShape_len_le_one hj ha zero_le_one) P).h ≫
        (cellsRowMap S (n := n) (j := j) f θ).app (op ⦋0⦌) := by
  have e₁ := deletesHomotopy_natural (S := S) (P := P) (P' := P') hC hD hC' hD' RC RD hkeep
    (𝟙 (cellIndexShape j n a 0)) (cellPlace hj) (placeHom hj a 0) (cellMap j n θ (𝟙 ⦋0⦌))
    (placeHom hj a' 0) (𝟙 _) (placeHom_naturality hj θ (𝟙 _)) rfl hgood
    (cellIndexShape_len_le_one hj ha zero_le_one) (cellIndexShape_len_le_one hj ha' zero_le_one)
  have e₂ := deletesHomotopy_natural (S := S) (P := P') (P' := P') hC' hD' hC' hD'
    (Curve.Restricts.refl C') (Curve.Restricts.refl D') (fun _ => rfl)
    (𝟙 (cellIndexShape j n a' 0)) (cellPlace hj) (placeHom hj a' 0) (𝟙 _) (placeHom hj a' 0)
    (cellMap j n θ (𝟙 ⦋0⦌)) ((Category.comp_id _).trans (Category.id_comp _).symm)
    (cellMap_place_zero hj θ) hgood (cellIndexShape_len_le_one hj ha' zero_le_one)
    (cellIndexShape_len_le_one hj ha' zero_le_one)
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a 0)).op :
      (Canon.SegalGamma.mk 1, op (cellIndexShape j n a 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, Category.id_comp] at e₁
  rw [show (Prod.mkHom (𝟙 _) (𝟙 (cellIndexShape j n a' 0)).op :
      (toCanonGamma.obj q', op (cellIndexShape j n a' 0)) ⟶ _) = 𝟙 _ from rfl,
    CategoryTheory.Functor.map_id, Category.comp_id] at e₂
  have h : 𝟙 (cellIndexShape j n a' 0) ≫ 𝟙 _ ≫ cellMap j n θ (𝟙 ⦋0⦌) =
      cellMap j n θ (𝟙 ⦋0⦌) ≫ 𝟙 (cellIndexShape j n a 0) ≫ 𝟙 _ := by simp
  refine e₂.trans (Eq.trans ?_ (e₁.symm.trans
    (congrArg (_ ≫ ·) (cellsRowMap_app S f θ 0).symm)))
  congr 2

/-- Restrictions and pushes carry the isomorphism of a deletion to that of the pushed one. -/
theorem arrow_map_deletesNatHom (P : Curve.Deletes D C) (P' : Curve.Deletes D' C')
    (RC : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (RD : Curve.Restricts D' D (𝟙 _) (𝟙 _) (toCanonGamma.map f))
    (hkeep : ∀ t, RC.under (P'.keep t) = P.keep (RD.under t))
    (x : HoPoint ((isSegalDiagram_ground
      (isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj))).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌))) :
    HoPoint.arrow ((cellsRowFun S hn hgood hj₀ hj f θ).map
          ((deletesNatHom S hn hgood hj₀ hj hC hD ha P).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj hC' hD' ha' P').app
        ((pointsResFun S hn hgood hj₀ hj θ).obj x)) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q a 0
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) q' a' 0
  HoPoint.arrow_map_homotopyNat (cellsRowMap S (n := n) (j := j) f θ) (pointsRes S n j θ)
    (deletesHomotopy hC hD (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood
      (cellIndexShape_len_le_one hj ha zero_le_one) P)
    (deletesHomotopy hC' hD' (𝟙 _) (cellPlace hj) (placeHom hj a' 0) hgood
      (cellIndexShape_len_le_one hj ha' zero_le_one) P')
    (deletesHomotopy_cellsRowMap S hgood hj hC hD ha hC' hD' f θ ha' P P' RC RD hkeep) x

end Push

end Curves

end HigherCat.Bridge
