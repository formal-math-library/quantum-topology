import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.PointSnakeFirst

/-!
# The second snake of a point

The two faces of the reversed planar snake, as arrows over the two merges of three entries, make
the second snake of the cap and the cup of a point invertible up to an isomorphism in its middle.

## Main results

* `HigherCat.Bridge.exists_isIso_middle_pointPairing'`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace Canon.Planar.Curve

variable {p p' p'' : SegalGamma}

/-- Without a strand which does not go to the base point, the reversed curve is empty. -/
def Deletes.reversedNone {φ : p ⟶ p'} (h : ∀ c, φ.toFun c = none) :
    Deletes (Curve.empty p p' ⦋0⦌) (reversed φ) where
  keep t := t.elim0
  strictMono t := t.elim0
  visit_eq t := t.elim0
  killed _ _ := h

/-- Pushing three strands, the reversed way, gives those of the pushed tags. -/
def Restricts.tripleReversedTags {ψ : p' ⟶ p''} {φ₀ φ₁ φ₂ : p ⟶ p'} {χ₀ χ₁ χ₂ : p ⟶ p''}
    (h₀ : φ₀ ≫ ψ = χ₀) (h₁ : φ₁ ≫ ψ = χ₁) (h₂ : φ₂ ≫ ψ = χ₂) :
    Restricts (tripleReversed χ₀ χ₁ χ₂) (tripleReversed φ₀ φ₁ φ₂) (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
    · exact h₂.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

/-- Pushing a cup and a reversed strand gives those of the pushed tags. -/
def Restricts.cupReversedTags {ψ : p' ⟶ p''} {φ₀ φ₁ : p ⟶ p'} {χ₀ χ₁ : p ⟶ p''}
    (h₀ : φ₀ ≫ ψ = χ₀) (h₁ : φ₁ ≫ ψ = χ₁) :
    Restricts (cupReversed χ₀ χ₁) (cupReversed φ₀ φ₁) (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

/-- Pushing a reversed strand and a cap gives those of the pushed tags. -/
def Restricts.reversedCapTags {ψ : p' ⟶ p''} {φ₀ φ₁ : p ⟶ p'} {χ₀ χ₁ : p ⟶ p''}
    (h₀ : φ₀ ≫ ψ = χ₀) (h₁ : φ₁ ≫ ψ = χ₁) :
    Restricts (reversedCap χ₀ χ₁) (reversedCap φ₀ φ₁) (𝟙 _) (𝟙 p) ψ where
  under := id
  vertex_eq t := by fin_cases t <;> rfl
  up_eq t := by fin_cases t <;> rfl
  tag_eq t := by
    fin_cases t
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₀.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
    · exact h₁.symm.trans (Category.id_comp _).symm
  order _ _ h := Or.inl h
  cover s _ h := ⟨s, rfl, by fin_cases s <;> exact h.symm⟩

end Canon.Planar.Curve

namespace HigherCat.Bridge

open GammaFibred PointedMorita
open Canon.Planar (Curve)

variable (S : Canon.SymmetricMonoidalQuasicategory.{u}) {n : ℕ} (hn : 1 ≤ n)
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn n)) {j : ℕ} (hj₀ : 0 < j)
  (hj : j < n) {a : ℕ} (ha : a ≤ 1)

/-- A reversed strand beside a cup whose tag goes to the base point gives an isomorphism. -/
theorem isIso_curveArrow_cupReversed_none :
    IsIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_cupReversed noTag oneTag) (Curve.isValid_reversed _)
      (Curve.isValid_tripleReversed _ _ _) ha (Curve.Restricts.cupReversedSource _ _)
      (Curve.Restricts.cupReversedTarget _ _)) := by
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have := isIso_curveArrow_reversedArrow S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma)) oneTag
    (rC := Curve.Restricts.reversedArrowSource _) (rG := Curve.Restricts.reversedArrowTarget _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_reversed oneTag) (Curve.isValid_reversed oneTag) ha (Curve.Deletes.id _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed noTag noTag oneTag) (Curve.isValid_reversed oneTag) ha
    (Curve.Deletes.tripleReversedLast hk hk)
  exact IsIso.of_isIso_fac_right (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha
    (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cupReversed noTag oneTag) (Curve.isValid_reversedArrow oneTag)
    (Curve.isValid_reversed _) (Curve.isValid_reversed _) (Curve.isValid_tripleReversed _ _ _)
    (Curve.isValid_reversed _) (Curve.Deletes.cupReversedRight hk) (Curve.Deletes.id _)
    (Curve.Deletes.tripleReversedLast hk hk) (Curve.Restricts.cupReversedSource _ _)
    (Curve.Restricts.cupReversedTarget _ _) (Curve.Restricts.reversedArrowSource _)
    (Curve.Restricts.reversedArrowTarget _) (fun t => by fin_cases t; rfl)
    (fun t => by fin_cases t; rfl))

/-- A cap beside a reversed strand, the tag of the cap going to the base point, gives an
isomorphism. -/
theorem isIso_curveArrow_reversedCap_none :
    IsIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_reversedCap oneTag noTag) (Curve.isValid_tripleReversed _ _ _)
      (Curve.isValid_reversed _) ha (Curve.Restricts.reversedCapSource _ _)
      (Curve.Restricts.reversedCapTarget _ _)) := by
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have := isIso_curveArrow_reversedArrow S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma)) oneTag
    (rC := Curve.Restricts.reversedArrowSource _) (rG := Curve.Restricts.reversedArrowTarget _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_reversed oneTag) (Curve.isValid_reversed oneTag) ha (Curve.Deletes.id _)
  have := isIso_deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed oneTag noTag noTag) (Curve.isValid_reversed oneTag) ha
    (Curve.Deletes.tripleReversedFirst hk hk)
  exact IsIso.of_isIso_fac_right (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha
    (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_reversedCap oneTag noTag) (Curve.isValid_reversedArrow oneTag)
    (Curve.isValid_tripleReversed _ _ _) (Curve.isValid_reversed _) (Curve.isValid_reversed _)
    (Curve.isValid_reversed _) (Curve.Deletes.reversedCapLeft hk)
    (Curve.Deletes.tripleReversedFirst hk hk) (Curve.Deletes.id _)
    (Curve.Restricts.reversedCapSource _ _)
    (Curve.Restricts.reversedCapTarget _ _) (Curve.Restricts.reversedArrowSource _)
    (Curve.Restricts.reversedArrowTarget _) (fun t => by fin_cases t; rfl)
    (fun t => by fin_cases t; rfl))

variable (x : GroundPoints S hn hgood hj₀ hj a)

/-- A push of the face of a reversed strand beside a cup. -/
theorem arrow_map_cupReversed {q : SegalGamma}
    {χ χ' : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj q} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) q)
    (h : strandTag 2 0 ≫ toCanonGamma.map f = χ) (h' : strandTag 2 1 ≫ toCanonGamma.map f = χ') :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) f (op ⦋a⦌)).map
        ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_cupReversed (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_reversed _)
          (Curve.isValid_tripleReversed _ _ _) ha (Curve.Restricts.cupReversedSource _ _)
          (Curve.Restricts.cupReversedTarget _ _)).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := q) (Curve.isValid_cupReversed χ χ')
        (Curve.isValid_reversed _) (Curve.isValid_tripleReversed _ _ _) ha
        (Curve.Restricts.cupReversedSource _ _) (Curve.Restricts.cupReversedTarget _ _)).app x) :=
  arrow_map_pushFun_curveArrow S hn hgood hj₀ hj ha _ _ _ f
      (Curve.Restricts.cupReversedTags h h') _ _ x

/-- A push of the face of a cap beside a reversed strand. -/
theorem arrow_map_reversedCap {q : SegalGamma}
    {χ χ' : Canon.SegalGamma.mk 1 ⟶ toCanonGamma.obj q} (f : @Quiver.Hom SegalGamma _ (2 : ℕ) q)
    (h : strandTag 2 0 ≫ toCanonGamma.map f = χ) (h' : strandTag 2 1 ≫ toCanonGamma.map f = χ') :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) f (op ⦋a⦌)).map
        ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_reversedCap (strandTag 2 0) (strandTag 2 1))
              (Curve.isValid_tripleReversed _ _ _)
          (Curve.isValid_reversed _) ha (Curve.Restricts.reversedCapSource _ _)
          (Curve.Restricts.reversedCapTarget _ _)).app x)) =
      HoPoint.arrow ((curveArrow S hn hgood hj₀ hj (q := q) (Curve.isValid_reversedCap χ χ')
        (Curve.isValid_tripleReversed _ _ _) (Curve.isValid_reversed _) ha
        (Curve.Restricts.reversedCapSource _ _) (Curve.Restricts.reversedCapTarget _ _)).app x) :=
  arrow_map_pushFun_curveArrow S hn hgood hj₀ hj ha _ _ _ f
      (Curve.Restricts.reversedCapTags h h') _ _ x

/-- Merging the last two of three strands. -/
theorem obj_merge_reversedStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.merge 1 2) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag
              (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed (strandTag 2 0) (strandTag 2 1) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_tripleReversed _ _ _)
        (Curve.isValid_tripleReversed _ _ _) (SegalGamma.merge 1 2)
    (Curve.Restricts.tripleReversedTags (strandTag_merge 0) (strandTag_merge 1)
        (strandTag_merge 2)) x

/-- Merging the first two of three strands. -/
theorem obj_merge_reversedStrands' :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.merge 2 1) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag
              (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed (strandTag 2 0) (strandTag 2 0) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_tripleReversed _ _ _)
        (Curve.isValid_tripleReversed _ _ _) (SegalGamma.merge 2 1)
    (Curve.Restricts.tripleReversedTags (strandTag_merge' 0) (strandTag_merge' 1)
        (strandTag_merge' 2)) x

/-- The last two of three strands. -/
theorem obj_collapseRight_reversedStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.collapseRight 1 2) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag
              (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed noTagTwo (strandTag 2 0) (strandTag 2 1)) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_tripleReversed _ _ _)
        (Curve.isValid_tripleReversed _ _ _) (SegalGamma.collapseRight 1 2)
    (Curve.Restricts.tripleReversedTags (strandTag_collapseRight 0) (strandTag_collapseRight 1)
        (strandTag_collapseRight 2)) x

/-- The first two of three strands. -/
theorem obj_collapseLeft_reversedStrands :
    (rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.collapseLeft 2 1) (op ⦋a⦌)).obj
        ((curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag
              (1 + 2) 2))
          ha).obj x) =
      (curveFun S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed (strandTag 2 0) (strandTag 2 1) noTagTwo) ha).obj x :=
  pushFun_obj_curveFun S hn hgood hj₀ hj ha (q := ((1 + 2 : ℕ) : SegalGamma))
    (q' := ((2 : ℕ) : SegalGamma)) (Curve.isValid_tripleReversed _ _ _)
        (Curve.isValid_tripleReversed _ _ _) (SegalGamma.collapseLeft 2 1)
    (Curve.Restricts.tripleReversedTags (strandTag_collapseLeft 0) (strandTag_collapseLeft 1)
        (strandTag_collapseLeft 2)) x

/-- The fold of the block of the cup. -/
theorem arrow_map_cupBlockReversed :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.foldMorphism 2)
        (op ⦋a⦌)).map
        ((deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed (strandTag 2 0) (strandTag 2 1) noTagTwo)
              (Curve.isValid_pair false (strandTag 2 0) (strandTag 2 1))
          ha (Curve.Deletes.tripleReversedInit fun _ => rfl)).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed oneTag oneTag noTag)
            (Curve.isValid_pair false oneTag oneTag) ha
        (Curve.Deletes.tripleReversedInit fun _ => rfl)).app x) :=
  arrow_map_pushFun_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _
    (Curve.Restricts.tripleReversedTags (strandTag_comp_fold 0) (strandTag_comp_fold 1)
      (Canon.SegalGamma.Hom.ext (funext fun i => by fin_cases i; rfl)))
    (Curve.Restricts.pairTags false (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (fun t => by fin_cases t <;> rfl) x

/-- The fold of the block of the cap. -/
theorem arrow_map_capBlockReversed :
    HoPoint.arrow ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.foldMorphism 2)
        (op ⦋a⦌)).map
        ((deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
          (Curve.isValid_tripleReversed noTagTwo (strandTag 2 0) (strandTag 2 1))
              (Curve.isValid_pair true (strandTag 2 0) (strandTag 2 1))
          ha (Curve.Deletes.tripleReversedTail fun _ => rfl)).app x)) =
      HoPoint.arrow ((deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_tripleReversed noTag oneTag oneTag)
            (Curve.isValid_pair true oneTag oneTag) ha
        (Curve.Deletes.tripleReversedTail fun _ => rfl)).app x) :=
  arrow_map_pushFun_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _
    (Curve.Restricts.tripleReversedTags (Canon.SegalGamma.Hom.ext
        (funext fun i => by fin_cases i; rfl))
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (Curve.Restricts.pairTags true (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (fun t => by fin_cases t <;> rfl) x

/-- The short faces of the snake compose to an isomorphism at a point. -/
theorem isIso_snakeReversed_app :
    IsIso ((curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_cupReversed oneTag oneTag) (Curve.isValid_reversed oneTag)
        (Curve.isValid_tripleReversed oneTag oneTag oneTag) ha
            (Curve.Restricts.cupReversedSource _ _)
        (Curve.Restricts.cupReversedTarget _ _)).app x ≫
      (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
        (Curve.isValid_reversedCap oneTag oneTag)
            (Curve.isValid_tripleReversed oneTag oneTag oneTag)
        (Curve.isValid_reversed oneTag) ha (Curve.Restricts.reversedCapSource _ _)
        (Curve.Restricts.reversedCapTarget _ _)).app x) := by
  have := isIso_curveArrow_snakeReversed S hn hgood hj₀ hj ha (q := ((1 : ℕ) : SegalGamma))
    (D := Curve.tripleReversed oneTag oneTag oneTag) (Curve.isValid_tripleReversed _ _ _) oneTag
    (rC := Curve.Restricts.cupReversedSource _ _) (rD := Curve.Restricts.cupReversedTarget _ _)
    (rD' := Curve.Restricts.reversedCapSource _ _) (rG := Curve.Restricts.reversedCapTarget _ _)
  rw [← NatTrans.comp_app]
  exact NatIso.isIso_app_of_isIso _ x

/-- The reversed entry of a face is invertible. -/
theorem isIso_segal_cupReversed :
    IsIso ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.segalMorphism 2 1) (op ⦋a⦌)).map
      ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_cupReversed (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_reversed _)
            (Curve.isValid_tripleReversed _ _ _)
        ha (Curve.Restricts.cupReversedSource _ _)
            (Curve.Restricts.cupReversedTarget _ _)).app x)) :=
  have := isIso_curveArrow_cupReversed_none S hn hgood hj₀ hj ha
  have := NatIso.isIso_app_of_isIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_cupReversed noTag oneTag) (Curve.isValid_reversed _)
          (Curve.isValid_tripleReversed _ _ _)
      ha (Curve.Restricts.cupReversedSource _ _) (Curve.Restricts.cupReversedTarget _ _)) x
  HoPoint.isIso_of_arrow_eq (arrow_map_cupReversed S hn hgood hj₀ hj ha x (χ := noTag)
      (χ' := oneTag) _
    (strandTag_segal 0 1) (strandTag_segal 1 1))

/-- The reversed entry of a face is invertible. -/
theorem isIso_segal_reversedCap :
    IsIso ((rowPushFun (cellsSegal S hn hgood hj₀ hj) (SegalGamma.segalMorphism 2 0) (op ⦋a⦌)).map
      ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
        (Curve.isValid_reversedCap (strandTag 2 0) (strandTag 2 1))
            (Curve.isValid_tripleReversed _ _ _) (Curve.isValid_reversed _)
        ha (Curve.Restricts.reversedCapSource _ _)
            (Curve.Restricts.reversedCapTarget _ _)).app x)) :=
  have := isIso_curveArrow_reversedCap_none S hn hgood hj₀ hj ha
  have := NatIso.isIso_app_of_isIso (curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
      (Curve.isValid_reversedCap oneTag noTag) (Curve.isValid_tripleReversed _ _ _)
          (Curve.isValid_reversed _)
      ha (Curve.Restricts.reversedCapSource _ _) (Curve.Restricts.reversedCapTarget _ _)) x
  HoPoint.isIso_of_arrow_eq (arrow_map_reversedCap S hn hgood hj₀ hj ha x (χ := oneTag)
      (χ' := noTag) _
    (strandTag_segal 0 0) (strandTag_segal 1 0))

/-- **The second snake of a point is invertible up to an isomorphism in its middle.** -/
theorem exists_isIso_middle_pointPairing' :
    let C := squareData (cellsEquivalences S hn hgood hj₀ hj)
    let D := pointPairing S hn hgood hj₀ hj ha x
    ∃ b, C.IsIso (n := a) b ∧ C.src b = D.X ∧ C.tgt b = D.X ∧
      ∀ g g', C.IsIso (C.comp (C.comp (C.tenM D.T (C.one D.Y))
        (C.tenM (C.tenM (C.one D.Y) b) (C.one D.Y)) g) (C.tenM (C.one D.Y) D.S) g') := by
  have := isIso_strandFst S hn hgood hj₀ hj ha true
  have := isIso_strandSnd S hn hgood hj₀ hj ha true
  have := isIso_strandFst S hn hgood hj₀ hj ha false
  have := isIso_strandSnd S hn hgood hj₀ hj ha false
  have hk : ∀ c, noTag.toFun c = none := fun _ => rfl
  have hk₂ : ∀ c, noTagTwo.toFun c = none := fun _ => rfl
  let τ := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cupReversed oneTag noTag) (Curve.isValid_reversed noTag)
    (Curve.isValid_tripleReversed oneTag oneTag noTag) ha (Curve.Restricts.cupReversedSource _ _)
    (Curve.Restricts.cupReversedTarget _ _)
  let G := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed oneTag oneTag noTag) (Curve.isValid_pair false oneTag oneTag) ha
    (Curve.Deletes.tripleReversedInit hk)
  let H := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_reversed noTag) (Curve.isValid_empty _) ha (Curve.Deletes.reversedNone hk)
  let κ := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cup oneTag) (Curve.isValid_empty _) (Curve.isValid_pair false oneTag oneTag) ha
    (Curve.Restricts.cupSource _) (Curve.Restricts.cupTarget _)
  have sq : τ.app x ≫ G.app x = H.app x ≫ κ.app x :=
    NatTrans.congr_app (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _ _ _
      (Curve.Deletes.cupReversedLeft hk) _ _ _ _ _ _ (fun t => t.elim0)
      (fun t => by fin_cases t <;> rfl)) x
  let τ' := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_reversedCap noTag oneTag) (Curve.isValid_tripleReversed noTag oneTag oneTag)
    (Curve.isValid_reversed noTag) ha (Curve.Restricts.reversedCapSource _ _)
    (Curve.Restricts.reversedCapTarget _ _)
  let G' := deletesNatHom S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed noTag oneTag oneTag) (Curve.isValid_pair true oneTag oneTag) ha
    (Curve.Deletes.tripleReversedTail hk)
  let κ' := curveArrow S hn hgood hj₀ hj (q := ((1 : ℕ) : SegalGamma))
    (Curve.isValid_cap oneTag) (Curve.isValid_pair true oneTag oneTag) (Curve.isValid_empty _) ha
    (Curve.Restricts.capSource _) (Curve.Restricts.capTarget _)
  have : IsIso H := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso (H.app x) := inferInstance
  have sq' : τ'.app x ≫ H.app x = G'.app x ≫ κ'.app x :=
    NatTrans.congr_app (curveArrow_comp_deletesNatHom S hn hgood hj₀ hj ha _ _ _ _ _ _
      (Curve.Deletes.reversedCapRight hk) _ _ _ _ _ _ (fun t => by fin_cases t <;> rfl)
      (fun t => t.elim0)) x
  let v := Curve.isValid_tripleReversed (strandTag (1 + 2) 0) (strandTag (1 + 2) 1) (strandTag
      (1 + 2) 2)
  let g := deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed (strandTag 2 0) (strandTag 2 1) noTagTwo)
    (Curve.isValid_pair false _ _) ha (Curve.Deletes.tripleReversedInit hk₂)
  let g' := deletesNatHom S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
    (Curve.isValid_tripleReversed noTagTwo (strandTag 2 0) (strandTag 2 1))
    (Curve.isValid_pair true _ _) ha (Curve.Deletes.tripleReversedTail hk₂)
  have : IsIso g := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso g' := isIso_deletesNatHom S hn hgood hj₀ hj _ _ ha _
  have : IsIso (g.app x) := NatIso.isIso_app_of_isIso g x
  have : IsIso (g'.app x) := NatIso.isIso_app_of_isIso g' x
  exact exists_isIso_middle_points' (cellsSegal S hn hgood hj₀ hj)
    (x₁ := (pointsFun S hn hgood hj₀ hj a).obj x) (x₂ := (partnerFun S hn hgood hj₀ hj a).obj x)
    (z₁ := (pairFun S hn hgood hj₀ hj true a ha).obj x)
    (z₂ := (pairFun S hn hgood hj₀ hj false a ha).obj x)
    (o₁ := (emptyFun S hn hgood hj₀ hj a ha).obj x) (o₂ := (emptyFun S hn hgood hj₀ hj a ha).obj x)
    (u₁ := inv ((strandFst S hn hgood hj₀ hj ha true).app x))
    (u₂ := inv ((strandSnd S hn hgood hj₀ hj ha true).app x))
    (w₁ := (strandFst S hn hgood hj₀ hj ha false).app x)
    (w₂ := (strandSnd S hn hgood hj₀ hj ha false).app x)
    (capE := (capEdge S hn hgood hj₀ hj ha).app x) (cupE := (cupEdge S hn hgood hj₀ hj ha).app x)
    (z := (curveFun S hn hgood hj₀ hj (q := ((1 + 2 : ℕ) : SegalGamma)) v ha).obj x)
    (obj_merge_reversedStrands' S hn hgood hj₀ hj ha x)
    (obj_merge_reversedStrands S hn hgood hj₀ hj ha x)
    (obj_collapseLeft_reversedStrands S hn hgood hj₀ hj ha x)
    (obj_collapseRight_reversedStrands S hn hgood hj₀ hj ha x)
    ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
      (Curve.isValid_cupReversed (strandTag 2 0) (strandTag 2 1)) (Curve.isValid_reversed _)
      (Curve.isValid_tripleReversed _ _ _) ha (Curve.Restricts.cupReversedSource _ _)
      (Curve.Restricts.cupReversedTarget _ _)).app x)
    ((curveArrow S hn hgood hj₀ hj (q := ((2 : ℕ) : SegalGamma))
      (Curve.isValid_reversedCap (strandTag 2 0) (strandTag 2 1))
      (Curve.isValid_tripleReversed _ _ _)
      (Curve.isValid_reversed _) ha (Curve.Restricts.reversedCapSource _ _)
      (Curve.Restricts.reversedCapTarget _ _)).app x)
    _ _ (isIso_snakeReversed_app S hn hgood hj₀ hj ha x)
    (arrow_map_cupReversed S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := oneTag) _
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (arrow_map_reversedCap S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := oneTag) _
      (strandTag_comp_fold 0) (strandTag_comp_fold 1))
    (isIso_segal_cupReversed S hn hgood hj₀ hj ha x)
    (isIso_segal_reversedCap S hn hgood hj₀ hj ha x)
    (g.app x) (g'.app x) (τ.app x) (G.app x) (H.app x) (κ.app x) sq
    (arrow_map_cupReversed S hn hgood hj₀ hj ha x (χ := oneTag) (χ' := noTag) _
      (strandTag_segal 0 0) (strandTag_segal 1 0))
    (arrow_map_cupBlockReversed S hn hgood hj₀ hj ha x)
    (arrow_cupEdge S hn hgood hj₀ hj ha x)
    (τ'.app x) (G'.app x) (inv (H.app x)) (κ'.app x)
    (by rw [← Category.assoc, ← sq', Category.assoc, IsIso.hom_inv_id, Category.comp_id])
    (arrow_map_reversedCap S hn hgood hj₀ hj ha x (χ := noTag) (χ' := oneTag) _
      (strandTag_segal 0 1) (strandTag_segal 1 1))
    (arrow_map_capBlockReversed S hn hgood hj₀ hj ha x)
    (arrow_capEdge S hn hgood hj₀ hj ha x)

end HigherCat.Bridge
