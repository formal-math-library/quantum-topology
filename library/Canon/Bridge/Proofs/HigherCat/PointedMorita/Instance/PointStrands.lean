import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.CurveFunctors
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.GroundReversal
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.EmptyVertex
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.ReversedHomotopy

/-!
# The strands of a point

At chains of length at most `1` a point beside its reversal is, entry by entry and naturally, the
pair of an upward and a downward strand, whose fold a cap joins to the empty curve and a cup from
it.

## Main definitions and results

* `HigherCat.Bridge.pointsFun`, `HigherCat.Bridge.partnerFun`
* `HigherCat.Bridge.straightNat`, `HigherCat.Bridge.reversedNat`
* `HigherCat.Bridge.strandFst`, `HigherCat.Bridge.strandSnd`
* `HigherCat.Bridge.capEdge`, `HigherCat.Bridge.cupEdge`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma}

/-- Pushing two strands gives the two strands of the pushed tags. -/
def Restricts.pairTags {ψ : p' ⟶ p''} {φ φ' : p ⟶ p'} {χ χ' : p ⟶ p''} (b : Bool)
    (h : φ ≫ ψ = χ) (h' : φ' ≫ ψ = χ') :
    Restricts (pair b χ χ') (pair b φ φ') (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h.symm.trans (Category.id_comp _).symm
    · exact h'.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred (hoFunctor hom₂ isSegalDiagram_ground IsSegalDiagram)
open Canon.Planar (Curve curveMap reversedPlace)

/-- A composite with two isomorphisms after a transport is invertible. -/
private theorem isIso_eqToHom_comp_comp {C : Type*} [Category C] {X Y Z W : C} {e : X = Y}
    {f : Y ⟶ Z} {g : Z ⟶ W} (hf : IsIso f) (hg : IsIso g) : IsIso (eqToHom e ≫ f ≫ g) := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  infer_instance

/-- The tag of one strand among `k`. -/
def strandTag (k : ℕ) (i : Fin k) :
    Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((k : ℕ) : SegalGamma) :=
  ⟨fun _ => some i⟩

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n)

/-- The cells of degree `j` form a Segal diagram. -/
abbrev cellsSegal :=
  isSegalDiagram_moritaCells S hn hgood hj₀ (Nat.lt_succ_of_lt hj)

/-- The functor of a map of finite pointed sets. -/
noncomputable abbrev pushFun {q q' : SegalGamma} (f : q ⟶ q') (a : ℕ) :
    (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (q, op ⦋a⦌) ⥤
      (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (q', op ⦋a⦌) :=
  ((hoFunctor (cellsSegal S hn hgood hj₀ hj)).map
    (Prod.mkHom f (𝟙 _) : (q, op ⦋a⦌) ⟶ (q', op ⦋a⦌))).toFunctor

variable {a : ℕ} (ha : a ≤ 1)

/-- The functors of curves commute with pushes. -/
theorem curveFun_comp_pushFun {q q' : SegalGamma}
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q) ⦋0⦌}
    {C' : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj q') ⦋0⦌} (hC : C.IsValid)
    (hC' : C'.IsValid) (f : q ⟶ q')
    (R : Curve.Restricts C' C (𝟙 _) (𝟙 _) (toCanonGamma.map f)) :
    curveFun S hn hgood hj₀ hj hC ha ⋙ pushFun S hn hgood hj₀ hj f a =
      curveFun S hn hgood hj₀ hj hC' ha := by
  have e := curveFun_comp_map S hn hgood hj₀ hj hC ha hC' f (𝟙 ⦋a⦌) ha R
  have h : pointsResFun S hn hgood hj₀ hj (𝟙 ⦋a⦌) = 𝟭 _ := by
    refine (congrArg HoPoint.map ?_).trans HoPoint.map_id
    rw [pointsRes, op_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
    rfl
  rw [h] at e
  refine Eq.trans ?_ (e.trans (Functor.id_comp _))
  refine congrArg (curveFun S hn hgood hj₀ hj hC ha ⋙ ·) ?_
  exact GammaFibred.hoFunctor_map_toFunctor (cellsSegal S hn hgood hj₀ hj) f (𝟙 _)

/-- The reversal of the points. -/
noncomputable abbrev reversedPoints (n j a : ℕ) (hj : j < n) :
    cellPoints S n j a ⟶ cellPoints S n j a :=
  S.revLevel (secondDirection j (n + 1)) (decide_eq_false (Nat.ne_of_gt hj))
    (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) (cellIndexShape j n a 0)

/-- The points as cells. -/
noncomputable abbrev pointsFun (a : ℕ) :
    HoPoint ((isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((1 : ℕ) : SegalGamma), op ⦋a⦌) :=
  HoPoint.pointFunctor (Z := ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌))
    (hZ := (cellsSegal S hn hgood hj₀ hj).row _ _) (𝟙 (cellPoints S n j a))

/-- Their reversals as cells. -/
noncomputable abbrev partnerFun (a : ℕ) :
    HoPoint ((isSegalDiagram_ground (cellsSegal S hn hgood hj₀ hj)).row
        ((1 : ℕ) : SegalGamma) (op ⦋a⦌)) ⥤
      (hoFunctor (cellsSegal S hn hgood hj₀ hj)).obj (((1 : ℕ) : SegalGamma), op ⦋a⦌) :=
  HoPoint.pointFunctor (Z := ((moritaCells S n j).obj ((1 : ℕ) : SegalGamma)).obj (op ⦋a⦌))
    (hZ := (cellsSegal S hn hgood hj₀ hj).row _ _) (reversedPoints S n j a hj)

/-- The homotopy of the straight curve to the identity of the points. -/
noncomputable def straightTo :
    SSet.Homotopy (curveMap (Canon.Planar.Curve.isValid_straight (𝟙 (Canon.SegalGamma.mk 1)))
        (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood (cellIndexShape_len_le_one hj ha zero_le_one))
      (𝟙 (cellPoints S n j a)) :=
  let H := Canon.Planar.straightHomotopy (S := S) (𝟙 (Canon.SegalGamma.mk 1))
    (𝟙 (cellIndexShape j n a 0)) (cellPlace hj) hgood (cellIndexShape_len_le_one hj ha zero_le_one)
    (placeHom hj a 0) fun u => Fin.ext (by
      have h := u.isLt
      have e := congrArg SimplexCategory.len (cellIndexShape_place hj a 0)
      change _ = 0 at e
      change (u : ℕ) = 0
      omega)
  { h := H.h
    h₀ := H.h₀
    h₁ := H.h₁.trans ((S.moritaGamma n).map_id _)
    rel := H.rel }

/-- The place of the second direction is the reversed place. -/
theorem reversedPlace_cellPlace :
    reversedPlace (cellPlace hj) = secondDirection j (n + 1) := by
  funext i
  simp [reversedPlace, secondDirection, Fin.ext_iff]

/-- The homotopy of the reversed curve to the reversal of the points. -/
noncomputable def reversedTo :
    SSet.Homotopy (curveMap (Canon.Planar.Curve.isValid_reversed (𝟙 (Canon.SegalGamma.mk 1)))
        (𝟙 _) (cellPlace hj) (placeHom hj a 0) hgood (cellIndexShape_len_le_one hj ha zero_le_one))
      (reversedPoints S n j a hj) :=
  let H := Canon.Planar.reversedHomotopy (S := S) (Canon.SegalGamma.mk 1) (cellPlace hj) hgood
    (cellIndexShape_len_le_one hj ha zero_le_one)
    (congrArg SimplexCategory.len (cellIndexShape_place hj a 0))
    (placeHom hj a 0)
  { h := H.h
    h₀ := H.h₀
    h₁ := H.h₁.trans (by simp only [reversedPlace_cellPlace]; rfl)
    rel := H.rel }

/-- The straight strand is the point. -/
noncomputable def straightNat :
    curveFun S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Canon.Planar.Curve.isValid_straight (𝟙 (Canon.SegalGamma.mk 1))) ha ⟶
      pointsFun S hn hgood hj₀ hj a :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  HoPoint.homotopyNat (straightTo S hgood hj ha)

/-- The reversed strand is the reversal of the point. -/
noncomputable def reversedNat :
    curveFun S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Canon.Planar.Curve.isValid_reversed (𝟙 (Canon.SegalGamma.mk 1))) ha ⟶
      partnerFun S hn hgood hj₀ hj a :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  HoPoint.homotopyNat (reversedTo S hgood hj ha)

/-- It is invertible. -/
theorem isIso_straightNat : IsIso (straightNat S hn hgood hj₀ hj ha) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI : ∀ x, IsIso ((straightNat S hn hgood hj₀ hj ha).app x) := fun x =>
    HoPoint.isIso_homotopyNat _ x
  NatIso.isIso_of_isIso_app _

/-- It is invertible. -/
theorem isIso_reversedNat : IsIso (reversedNat S hn hgood hj₀ hj ha) :=
  haveI := kanComplex_cells S hn hgood (Nat.lt_succ_of_lt hj) ((1 : ℕ) : SegalGamma) a 0
  haveI : ∀ x, IsIso ((reversedNat S hn hgood hj₀ hj ha).app x) := fun x =>
    HoPoint.isIso_homotopyNat _ x
  NatIso.isIso_of_isIso_app _

/-- The functor of the points, or of their reversals. -/
noncomputable abbrev strandFun (b : Bool) (a : ℕ) :=
  bif b then pointsFun S hn hgood hj₀ hj a else partnerFun S hn hgood hj₀ hj a

/-- A single strand is the point, or its reversal. -/
noncomputable def strandNat (b : Bool)
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    (hχ : χ = 𝟙 (Canon.SegalGamma.mk 1))
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    (hC : C.IsValid) (eC : C = bif b then Curve.straight χ else Curve.reversed χ) :
    curveFun S hn hgood hj₀ hj hC ha ⟶ strandFun S hn hgood hj₀ hj b a :=
  match b with
  | true => eqToHom (by subst hχ eC; rfl) ≫ straightNat S hn hgood hj₀ hj ha
  | false => eqToHom (by subst hχ eC; rfl) ≫ reversedNat S hn hgood hj₀ hj ha

/-- It is invertible. -/
theorem isIso_strandNat (b : Bool)
    {χ : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj ((1 : ℕ) : SegalGamma)}
    (hχ : χ = 𝟙 (Canon.SegalGamma.mk 1))
    {C : Curve (Canon.SegalGamma.mk 1) (toCanonGamma.obj ((1 : ℕ) : SegalGamma)) ⦋0⦌}
    (hC : C.IsValid) (eC : C = bif b then Curve.straight χ else Curve.reversed χ) :
    IsIso (strandNat S hn hgood hj₀ hj ha b hχ hC eC) := by
  cases b
  · exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (isIso_reversedNat S hn hgood hj₀ hj ha)
  · exact @IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (isIso_straightNat S hn hgood hj₀ hj ha)

/-- The pair of the strands of a point and its reversal, in either order. -/
noncomputable abbrev pairFun (b : Bool) (a : ℕ) (ha : a ≤ 1) :=
  curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
    (Canon.Planar.Curve.isValid_pair b (strandTag 2 0) (strandTag 2 1)) ha

/-- The functor of the empty curve over no entries. -/
noncomputable abbrev emptyFun (a : ℕ) (ha : a ≤ 1) :=
  curveFun S hn hgood hj₀ hj (q := ((0 : ℕ) : SegalGamma))
    (Canon.Planar.Curve.isValid_empty (p := Canon.SegalGamma.mk 1)
      (p' := toCanonGamma.obj ((0 : ℕ) : SegalGamma)) ⦋0⦌) ha

/-- The tags of two strands at an entry. -/
theorem strandTag_comp_segal (i k : Fin 2) :
    strandTag 2 i ≫ toCanonGamma.map (SegalGamma.segalMorphism 2 k) =
      ⟨fun _ => if i = k then some (0 : Fin 1) else none⟩ := by
  rw [toCanonGamma_map_segalMorphism]
  rfl

/-- The tags of two strands after the fold. -/
theorem strandTag_comp_fold (i : Fin 2) :
    strandTag 2 i ≫ toCanonGamma.map (SegalGamma.foldMorphism 2) =
      𝟙 (Canon.SegalGamma.mk 1) := by
  apply Canon.SegalGamma.Hom.ext
  funext c
  fin_cases i <;> fin_cases c <;> rfl

/-- The first entry of a pair of strands is the point, or its reversal. -/
noncomputable def strandFst (b : Bool) :
    pairFun S hn hgood hj₀ hj b a ha ⋙ pushFun S hn hgood hj₀ hj (SegalGamma.segalMorphism 2 0) a ⟶
      strandFun S hn hgood hj₀ hj b a :=
  eqToHom (curveFun_comp_pushFun S hn hgood hj₀ hj ha _ (Canon.Planar.Curve.isValid_pair b _ _)
      (SegalGamma.segalMorphism 2 0)
      (Curve.Restricts.pairTags b (strandTag_comp_segal 0 0) (strandTag_comp_segal 1 0))) ≫
    deletesNatHom S hn hgood hj₀ hj (Canon.Planar.Curve.isValid_pair b _ _)
      (by cases b <;> first
        | exact Canon.Planar.Curve.isValid_straight _
        | exact Canon.Planar.Curve.isValid_reversed _) ha
      (Curve.Deletes.pairFirst b fun _ => rfl) ≫
    strandNat S hn hgood hj₀ hj ha b (Canon.SegalGamma.Hom.ext (funext fun c => by
      fin_cases c; rfl)) _ rfl

/-- The second entry of a pair of strands is the reversal of the first. -/
noncomputable def strandSnd (b : Bool) :
    pairFun S hn hgood hj₀ hj b a ha ⋙ pushFun S hn hgood hj₀ hj (SegalGamma.segalMorphism 2 1) a ⟶
      strandFun S hn hgood hj₀ hj (!b) a :=
  eqToHom (curveFun_comp_pushFun S hn hgood hj₀ hj ha _ (Canon.Planar.Curve.isValid_pair b _ _)
      (SegalGamma.segalMorphism 2 1)
      (Curve.Restricts.pairTags b (strandTag_comp_segal 0 1) (strandTag_comp_segal 1 1))) ≫
    deletesNatHom S hn hgood hj₀ hj (Canon.Planar.Curve.isValid_pair b _ _)
      (by cases b <;> first
        | exact Canon.Planar.Curve.isValid_straight _
        | exact Canon.Planar.Curve.isValid_reversed _) ha
      (Curve.Deletes.pairSecond b fun _ => rfl) ≫
    strandNat S hn hgood hj₀ hj ha (!b)
      (χ := (⟨fun _ => some (0 : Fin 1)⟩ : Canon.SegalGamma.mk 1 ⟶ Canon.SegalGamma.mk 1))
      (Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c; rfl)) _ (by cases b <;> rfl)

/-- The first entry is invertible. -/
theorem isIso_strandFst (b : Bool) : IsIso (strandFst S hn hgood hj₀ hj ha b) := by
  unfold strandFst
  exact isIso_eqToHom_comp_comp (isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _)
    (isIso_strandNat S hn hgood hj₀ hj ha b _ _ _)

/-- The second entry is invertible. -/
theorem isIso_strandSnd (b : Bool) : IsIso (strandSnd S hn hgood hj₀ hj ha b) := by
  unfold strandSnd
  exact isIso_eqToHom_comp_comp (isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _)
    (isIso_strandNat S hn hgood hj₀ hj ha (!b) _ _ _)

/-- The fold of the pair, with one tag. -/
theorem pairFun_comp_fold (b : Bool) :
    pairFun S hn hgood hj₀ hj b a ha ⋙ pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 2) a =
      curveFun S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Canon.Planar.Curve.isValid_pair b (𝟙 (Canon.SegalGamma.mk 1))
          (𝟙 (Canon.SegalGamma.mk 1))) ha :=
  curveFun_comp_pushFun S hn hgood hj₀ hj ha _ _ (SegalGamma.foldMorphism 2)
    (Curve.Restricts.pairTags b (strandTag_comp_fold 0) (strandTag_comp_fold 1))

/-- The fold of the empty curve. -/
theorem emptyFun_comp_fold :
    emptyFun S hn hgood hj₀ hj a ha ⋙ pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 0) a =
      curveFun S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Canon.Planar.Curve.isValid_empty (p := Canon.SegalGamma.mk 1)
          (p' := Canon.SegalGamma.mk 1) ⦋0⦌) ha :=
  curveFun_comp_pushFun S hn hgood hj₀ hj ha _ _ (SegalGamma.foldMorphism 0)
    (Curve.Restricts.emptyPush _)

/-- The cap joins the fold of the pair to that of the empty curve. -/
noncomputable def capEdge :
    pairFun S hn hgood hj₀ hj true a ha ⋙ pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 2) a ⟶
      emptyFun S hn hgood hj₀ hj a ha ⋙
        pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 0) a :=
  eqToHom (pairFun_comp_fold S hn hgood hj₀ hj ha true) ≫
    curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Canon.Planar.Curve.isValid_cap (𝟙 (Canon.SegalGamma.mk 1))) _ _ ha
      (Curve.Restricts.capSource _) (Curve.Restricts.capTarget _) ≫
    eqToHom (emptyFun_comp_fold S hn hgood hj₀ hj ha).symm

/-- The cup joins the fold of the empty curve to that of the pair. -/
noncomputable def cupEdge :
    emptyFun S hn hgood hj₀ hj a ha ⋙
        pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 0) a ⟶
      pairFun S hn hgood hj₀ hj false a ha ⋙
        pushFun S hn hgood hj₀ hj (SegalGamma.foldMorphism 2) a :=
  eqToHom (emptyFun_comp_fold S hn hgood hj₀ hj ha) ≫
    curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Canon.Planar.Curve.isValid_cup (𝟙 (Canon.SegalGamma.mk 1))) _ _ ha
      (Curve.Restricts.cupSource _) (Curve.Restricts.cupTarget _) ≫
    eqToHom (pairFun_comp_fold S hn hgood hj₀ hj ha false).symm

end HigherCat.Bridge
