/-
The bends of the six words of a 4-simplex whose last vertex becomes the first.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Square

/-!
# The rotated pentagon

The six bends of the rotated words are isomorphic to the bends of the six old words, in an order
shifted by three; the old slide is absorbed by the isomorphisms.

## Main definitions

* `DouglasReutter.Reorder.nodeIso₁`, ..., `nodeIso₆`: the isomorphisms of bends.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  {t₀₁₂ : M.tensorObj a b ⟶ e₀₂} {t₁₂₃ : M.tensorObj b c ⟶ e₁₃}
  {t₂₃₄ : M.tensorObj c d ⟶ e₂₄} {t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃}
  {t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃} {t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄}
  {t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄} {t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄}
  {t₀₂₄ : M.tensorObj e₀₂ e₂₄ ⟶ e₀₄} {t₀₃₄ : M.tensorObj e₀₃ d ⟶ e₀₄}
  {g₀₁₄ : M.tensorObj (S.dualObj e₀₄) a ⟶ S.dualObj e₁₄}
  {g₀₂₄ : M.tensorObj (S.dualObj e₀₄) e₀₂ ⟶ S.dualObj e₂₄}
  {g₀₃₄ : M.tensorObj (S.dualObj e₀₄) e₀₃ ⟶ S.dualObj d}
  {g₁₂₄ : M.tensorObj (S.dualObj e₁₄) b ⟶ S.dualObj e₂₄}
  {g₁₃₄ : M.tensorObj (S.dualObj e₁₄) e₁₃ ⟶ S.dualObj d}
  {g₂₃₄ : M.tensorObj (S.dualObj e₂₄) c ⟶ S.dualObj d}
  (c₀₁₄ : RotIso S t₀₁₄ g₀₁₄) (c₀₂₄ : RotIso S t₀₂₄ g₀₂₄) (c₀₃₄ : RotIso S t₀₃₄ g₀₃₄)
  (c₁₂₄ : RotIso S t₁₂₄ g₁₂₄) (c₁₃₄ : RotIso S t₁₃₄ g₁₃₄) (c₂₃₄ : RotIso S t₂₃₄ g₂₃₄)

/-- The first rotated node and the fourth old one. -/
noncomputable def nodeIso₁ :
    (bendR S (node₁ g₀₁₄ g₁₂₄ g₂₃₄)).eval ≅ (bendL S (node₄ t₂₃₄ t₁₂₄ t₀₁₄)).eval :=
  rightIso S c₂₃₄ (rotLeftIso S c₀₁₄ c₁₂₄)

/-- The second rotated node and the sixth old one. -/
noncomputable def nodeIso₂ (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (c₀₂₄ : RotIso S t₀₂₄ g₀₂₄)
    (c₂₃₄ : RotIso S t₂₃₄ g₂₃₄) :
    (bendR S (node₂ t₀₁₂ g₀₂₄ g₂₃₄)).eval ≅ (bendL S (node₆ t₀₁₂ t₂₃₄ t₀₂₄)).eval :=
  Cell.preIso ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]) (rotLeftIso S c₀₂₄ c₂₃₄)

/-- The third rotated node and the first old one. -/
noncomputable def nodeIso₃ (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃)
    (c₀₃₄ : RotIso S t₀₃₄ g₀₃₄) :
    (bendR S (node₃ t₀₁₂ t₀₂₃ g₀₃₄)).eval ≅ (bendL S (node₁ t₀₁₂ t₀₂₃ t₀₃₄)).eval :=
  Cell.preIso ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]) (rotRightIso S t₀₂₃ c₀₃₄)

/-- The fourth rotated node and the second old one. -/
noncomputable def nodeIso₄ (t₁₂₃ : M.tensorObj b c ⟶ e₁₃) (t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃)
    (c₀₃₄ : RotIso S t₀₃₄ g₀₃₄) :
    (bendR S (node₄ t₁₂₃ t₀₁₃ g₀₃₄)).eval ≅ (bendL S (node₂ t₁₂₃ t₀₁₃ t₀₃₄)).eval :=
  Cell.preIso (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]) (rotRightIso S t₀₁₃ c₀₃₄)

/-- The fifth rotated node and the third old one. -/
noncomputable def nodeIso₅ (t₁₂₃ : M.tensorObj b c ⟶ e₁₃) (c₀₁₄ : RotIso S t₀₁₄ g₀₁₄)
    (c₁₃₄ : RotIso S t₁₃₄ g₁₃₄) :
    (bendR S (node₅ g₀₁₄ t₁₂₃ g₁₃₄)).eval ≅ (bendL S (node₃ t₁₂₃ t₁₃₄ t₀₁₄)).eval :=
  Cell.preIso (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]) (rotLeftIso S c₀₁₄ c₁₃₄)

/-- The sixth rotated node and the third old one. -/
noncomputable def nodeIso₆ (t₁₂₃ : M.tensorObj b c ⟶ e₁₃) (c₀₁₄ : RotIso S t₀₁₄ g₀₁₄)
    (c₁₃₄ : RotIso S t₁₃₄ g₁₃₄) :
    (bendR S (node₆ g₀₁₄ t₁₂₃ g₁₃₄)).eval ≅ (bendL S (node₃ t₁₂₃ t₁₃₄ t₀₁₄)).eval :=
  leftIso S c₀₁₄ (rotRightIso S t₁₂₃ c₁₃₄)

/-- The isomorphism of the first nodes, built from the other side. -/
theorem nodeIso₁_eq_leftIso :
    nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄ = leftIso S c₀₁₄ (rotLeftIso S c₁₂₄ c₂₃₄) := by
  have hP : unslide (leftWord g₀₁₄ g₁₂₄) (tri t₂₃₄) =
      (unslide (tri g₁₂₄) (tri t₂₃₄)).pre ((tri g₀₁₄).tensR [b, c, d]) ≫
        (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])).post ((tri g₁₂₄).tensR [e₂₄]) := by
    have e : slideIso (leftWord g₀₁₄ g₁₂₄) (tri t₂₃₄) =
        Cell.postIso (slideIso (tri g₀₁₄) ((tri t₂₃₄).tensL [b])) ((tri g₁₂₄).tensR [e₂₄]) ≪≫
          Cell.preIso ((tri g₀₁₄).tensR [b, c, d]) (slideIso (tri g₁₂₄) (tri t₂₃₄)) :=
      Iso.ext ((eq_of_heq (slide_append_left ((tri g₀₁₄).tensR [b]) (tri g₁₂₄)
        (tri t₂₃₄))).trans (congrArg
        (fun z => Cell.post z ((tri g₁₂₄).tensR [e₂₄]) ≫
          (slide (tri g₁₂₄) (tri t₂₃₄)).pre ((tri g₀₁₄).tensR [b, c, d]))
        (eq_of_heq (slide_tensR_tensL [b] (tri g₀₁₄) (tri t₂₃₄)))))
    exact congrArg Iso.inv e
  have hR : unslide (tri g₀₁₄) (rightWord t₂₃₄ t₁₂₄) =
      (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])).post ((tri t₁₂₄).tensL [S.dualObj e₁₄]) ≫
        (unslide (tri g₀₁₄) (tri t₁₂₄)).pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) := by
    have e : slideIso (tri g₀₁₄) (rightWord t₂₃₄ t₁₂₄) =
        Cell.preIso ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (slideIso (tri g₀₁₄) (tri t₁₂₄)) ≪≫
          Cell.postIso (slideIso (tri g₀₁₄) ((tri t₂₃₄).tensL [b]))
            ((tri t₁₂₄).tensL [S.dualObj e₁₄]) :=
      Iso.ext (eq_of_heq (slide_append_right (tri g₀₁₄) ((tri t₂₃₄).tensL [b]) (tri t₁₂₄)))
    exact congrArg Iso.inv e
  refine Iso.ext ?_
  -- the six factors of either side
  let X₁ := Cell.pre (((tri g₀₁₄).tensR [b, c, d]).append ((tri g₁₂₄).tensR [c, d])) c₂₃₄.hom
  let X₂ := Cell.pre ((tri g₀₁₄).tensR [b, c, d])
    ((unslide (tri g₁₂₄) (tri t₂₃₄)).post (dualFold S e₂₄))
  let X₃ := (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])).post (bendR S (tri g₁₂₄))
  let Y₃ := (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])).post (bendL S (tri t₁₂₄))
  let X₄ := Cell.pre (((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]).append
    ((tri g₀₁₄).tensR [b, e₂₄])) c₁₂₄.hom
  let Y₄ := Cell.pre (((tri g₀₁₄).tensR [b, c, d]).append
    ((tri t₂₃₄).tensL [S.dualObj e₁₄, b])) c₁₂₄.hom
  let X₅ := ((unslide (tri g₀₁₄) (tri t₁₂₄)).pre
    ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b])).post (dualFold S e₁₄)
  let X₆ := Cell.pre ((rightWord t₂₃₄ t₁₂₄).tensL [S.dualObj e₀₄, a]) c₀₁₄.hom
  have hM : (unslide (leftWord g₀₁₄ g₁₂₄) (tri t₂₃₄)).post (dualFold S e₂₄) = X₂ ≫ X₃ :=
    (congrArg (fun z => Cell.post z (dualFold S e₂₄)) hP).trans ((Cell.post_comp _ _ _).trans
      (congr (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_post ((tri g₀₁₄).tensR [b, c, d])
        (unslide (tri g₁₂₄) (tri t₂₃₄)) (dualFold S e₂₄)))) (eq_of_heq (Cell.post_post _ _ _))))
  have hN : Cell.pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (rotLeftIso S c₀₁₄ c₁₂₄).hom =
      X₄ ≫ X₅ ≫ X₆ :=
    (Cell.pre_comp _ _ _).trans (congr
      (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b])
        ((tri g₀₁₄).tensR [b, e₂₄]) c₁₂₄.hom)))
      ((Cell.pre_comp _ _ _).trans (congr
        (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_post
          ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (unslide (tri g₀₁₄) (tri t₁₂₄))
            (dualFold S e₁₄)).symm))
        (eq_of_heq (Cell.pre_pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b])
          ((tri t₁₂₄).tensL [S.dualObj e₀₄, a]) c₀₁₄.hom)))))
  have hK : Cell.pre ((tri g₀₁₄).tensR [b, c, d]) (rotLeftIso S c₁₂₄ c₂₃₄).hom = X₁ ≫ X₂ ≫ Y₄ :=
    (Cell.pre_comp _ _ _).trans (congr
      (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_pre ((tri g₀₁₄).tensR [b, c, d])
        ((tri g₁₂₄).tensR [c, d]) c₂₃₄.hom)))
      ((Cell.pre_comp _ _ _).trans (congrArg (fun y => X₂ ≫ y)
        (eq_of_heq (Cell.pre_pre ((tri g₀₁₄).tensR [b, c, d])
          ((tri t₂₃₄).tensL [S.dualObj e₁₄, b]) c₁₂₄.hom)))))
  have hJ : (unslide (tri g₀₁₄) (rightWord t₂₃₄ t₁₂₄)).post (dualFold S e₁₄) = Y₃ ≫ X₅ :=
    (congrArg (fun z => Cell.post z (dualFold S e₁₄)) hR).trans ((Cell.post_comp _ _ _).trans
      (congrArg (fun x => x ≫ X₅) (eq_of_heq (Cell.post_post
        (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])) ((tri t₁₂₄).tensL [S.dualObj e₁₄])
          (dualFold S e₁₄)))))
  have hL : (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).hom = X₁ ≫ X₂ ≫ X₃ ≫ X₄ ≫ X₅ ≫ X₆ := by
    show X₁ ≫ 𝟙 _ ≫ (unslide (leftWord g₀₁₄ g₁₂₄) (tri t₂₃₄)).post (dualFold S e₂₄) ≫
      Cell.pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (rotLeftIso S c₀₁₄ c₁₂₄).hom = _
    refine congrArg (fun z => X₁ ≫ z) ((Category.id_comp _).trans ?_)
    refine (congr (congrArg (fun x y => x ≫ y) hM) hN).trans ?_
    exact Category.assoc _ _ _
  have hR' : (leftIso S c₀₁₄ (rotLeftIso S c₁₂₄ c₂₃₄)).hom =
      X₁ ≫ X₂ ≫ Y₄ ≫ Y₃ ≫ X₅ ≫ X₆ := by
    show Cell.pre ((tri g₀₁₄).tensR [b, c, d]) (rotLeftIso S c₁₂₄ c₂₃₄).hom ≫
      (unslide (tri g₀₁₄) (rightWord t₂₃₄ t₁₂₄)).post (dualFold S e₁₄) ≫ 𝟙 _ ≫ X₆ = _
    refine (congr (congrArg (fun x y => x ≫ y) hK) (congr (congrArg (fun x y => x ≫ y) hJ)
      (Category.id_comp X₆))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (fun z => X₁ ≫ z) ((Category.assoc _ _ _).trans
      (congrArg (fun z => X₂ ≫ Y₄ ≫ z) (Category.assoc _ _ _))))
  have swap : X₃ ≫ X₄ = Y₄ ≫ Y₃ :=
    Cell.exchange (unslide (tri g₀₁₄) ((tri t₂₃₄).tensL [b])) c₁₂₄.hom
  rw [hL, hR']
  exact congrArg (fun z => X₁ ≫ X₂ ≫ z) ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ _) swap).trans (Category.assoc _ _ _)))

/-- Sliding back a triangle past the rotated association with it. -/
theorem unslide_rightWord (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₂₃₄ : M.tensorObj c d ⟶ e₂₄)
    (g₀₂₄ : M.tensorObj (S.dualObj e₀₄) e₀₂ ⟶ S.dualObj e₂₄) :
    unslide (rightWord t₀₁₂ g₀₂₄) (tri t₂₃₄) =
      (unslide (tri g₀₂₄) (tri t₂₃₄)).pre
          ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]) ≫
        ((unslide (tri t₀₁₂) (tri t₂₃₄)).tensL [S.dualObj e₀₄]).post
          ((tri g₀₂₄).tensR [e₂₄]) := by
  have e : slideIso (rightWord t₀₁₂ g₀₂₄) (tri t₂₃₄) =
      Cell.postIso (slideIso ((tri t₀₁₂).tensL [S.dualObj e₀₄]) (tri t₂₃₄))
          ((tri g₀₂₄).tensR [e₂₄]) ≪≫
        Cell.preIso ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d])
          (slideIso (tri g₀₂₄) (tri t₂₃₄)) :=
    Iso.ext (eq_of_heq (slide_append_left ((tri t₀₁₂).tensL [S.dualObj e₀₄]) (tri g₀₂₄)
      (tri t₂₃₄)))
  have e' : slideIso ((tri t₀₁₂).tensL [S.dualObj e₀₄]) (tri t₂₃₄) =
      tensLIso [S.dualObj e₀₄] (slideIso (tri t₀₁₂) (tri t₂₃₄)) :=
    Iso.ext (eq_of_heq (slide_tensL [S.dualObj e₀₄] (tri t₀₁₂) (tri t₂₃₄)))
  exact (congrArg Iso.inv e).trans
    (congrArg (fun z => _ ≫ Cell.post z ((tri g₀₂₄).tensR [e₂₄])) (congrArg Iso.inv e'))

/-- The isomorphism of the second nodes, with the old slide undone. -/
theorem rightIso_rotRightIso (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) :
    (rightIso S c₂₃₄ (rotRightIso S t₀₁₂ c₀₂₄)).hom ≫
        bendLCell S ((slide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) =
      (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄).hom := by
  let V := (((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]
  let W := ((tri t₀₁₂).tensR [e₂₄]).tensL [S.dualObj e₀₄]
  have hP := unslide_rightWord S t₀₁₂ t₂₃₄ g₀₂₄
  let T := (unslide (tri t₀₁₂) (tri t₂₃₄)).tensL [S.dualObj e₀₄]
  let X₁ := Cell.pre (V.append ((tri g₀₂₄).tensR [c, d])) c₂₃₄.hom
  let X₂ := Cell.pre V ((unslide (tri g₀₂₄) (tri t₂₃₄)).post (dualFold S e₂₄))
  let X₃ := T.post (bendR S (tri g₀₂₄))
  let X₄ := Cell.pre (((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]).append W) c₀₂₄.hom
  let Y₃ := Cell.pre (V.append ((tri t₂₃₄).tensL [S.dualObj e₀₄, e₀₂])) c₀₂₄.hom
  let Y₄ := T.post (bendL S (tri t₀₂₄))
  have hM : (unslide (rightWord t₀₁₂ g₀₂₄) (tri t₂₃₄)).post (dualFold S e₂₄) = X₂ ≫ X₃ :=
    (congrArg (fun z => Cell.post z (dualFold S e₂₄)) hP).trans ((Cell.post_comp _ _ _).trans
      (congr (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_post V
        (unslide (tri g₀₂₄) (tri t₂₃₄)) (dualFold S e₂₄)))) (eq_of_heq (Cell.post_post _ _ _))))
  have hN : Cell.pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (rotRightIso S t₀₁₂ c₀₂₄).hom =
      X₄ :=
    eq_of_heq (Cell.pre_pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) W c₀₂₄.hom)
  have hR : (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄).hom = X₁ ≫ X₂ ≫ Y₃ :=
    (Cell.pre_comp _ _ _).trans (congr
      (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_pre V ((tri g₀₂₄).tensR [c, d])
        c₂₃₄.hom)))
      ((Cell.pre_comp _ _ _).trans (congrArg (fun y => X₂ ≫ y)
        (eq_of_heq (Cell.pre_pre V ((tri t₂₃₄).tensL [S.dualObj e₀₄, e₀₂]) c₀₂₄.hom)))))
  have hS : bendLCell S ((slide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) =
      ((slide (tri t₀₁₂) (tri t₂₃₄)).tensL [S.dualObj e₀₄]).post (bendL S (tri t₀₂₄)) :=
    eq_of_heq (bendLCell_post S _ _)
  have hid : Y₄ ≫ ((slide (tri t₀₁₂) (tri t₂₃₄)).tensL [S.dualObj e₀₄]).post
      (bendL S (tri t₀₂₄)) = 𝟙 _ :=
    (Cell.postIso (tensLIso [S.dualObj e₀₄] (slideIso (tri t₀₁₂) (tri t₂₃₄)))
      (bendL S (tri t₀₂₄))).inv_hom_id
  have swap : X₃ ≫ X₄ = Y₃ ≫ Y₄ := Cell.exchange T c₀₂₄.hom
  show (X₁ ≫ 𝟙 _ ≫ (unslide (rightWord t₀₁₂ g₀₂₄) (tri t₂₃₄)).post (dualFold S e₂₄) ≫
    Cell.pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) (rotRightIso S t₀₁₂ c₀₂₄).hom) ≫ _ = _
  refine (congr (congrArg (fun x y => x ≫ y) (congrArg (fun z => X₁ ≫ z)
    ((Category.id_comp _).trans ((congr (congrArg (fun x y => x ≫ y) hM) hN).trans
      ((Category.assoc _ _ _).trans (congrArg (fun z => X₂ ≫ z) swap)))))) hS).trans ?_
  refine Eq.trans ?_ hR.symm
  refine (Category.assoc _ _ _).trans (congrArg (fun z => X₁ ≫ z) ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun z => X₂ ≫ z) ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => Y₃ ≫ z) hid).trans (Category.comp_id _))

/-- Sliding back a triangle past a first association with it. -/
theorem unslide_leftWord (t₁₂₃ : M.tensorObj b c ⟶ e₁₃) (t₁₃₄ : M.tensorObj e₁₃ d ⟶ e₁₄)
    (g₀₁₄ : M.tensorObj (S.dualObj e₀₄) a ⟶ S.dualObj e₁₄) :
    unslide (tri g₀₁₄) (leftWord t₁₂₃ t₁₃₄) =
      (unslide (tri g₀₁₄) ((tri t₁₂₃).tensR [d])).post ((tri t₁₃₄).tensL [S.dualObj e₁₄]) ≫
        (unslide (tri g₀₁₄) (tri t₁₃₄)).pre
          (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]) := by
  have e : slideIso (tri g₀₁₄) (leftWord t₁₂₃ t₁₃₄) =
      Cell.preIso (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d])
          (slideIso (tri g₀₁₄) (tri t₁₃₄)) ≪≫
        Cell.postIso (slideIso (tri g₀₁₄) ((tri t₁₂₃).tensR [d]))
          ((tri t₁₃₄).tensL [S.dualObj e₁₄]) :=
    Iso.ext (eq_of_heq (slide_append_right (tri g₀₁₄) ((tri t₁₂₃).tensR [d]) (tri t₁₃₄)))
  exact congrArg Iso.inv e

/-- The rotated slide is the change from the fifth to the sixth isomorphism. -/
theorem bendRCell_slide (t₁₂₃ : M.tensorObj b c ⟶ e₁₃) :
    bendRCell S ((slide (tri g₀₁₄) (tri t₁₂₃)).post (tri g₁₃₄)) =
      (nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄).hom ≫ (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).inv := by
  let Z := ((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]
  let σ := slideIso (tri g₀₁₄) ((tri t₁₂₃).tensR [d])
  let X₄ := Cell.pre (Z.append ((tri g₀₁₄).tensR [e₁₃, d])) c₁₃₄.hom
  let Y₄ := Cell.pre (((tri g₀₁₄).tensR [b, c, d]).append
    (((tri t₁₂₃).tensR [d]).tensL [S.dualObj e₁₄])) c₁₃₄.hom
  let X₅ := Cell.pre Z ((unslide (tri g₀₁₄) (tri t₁₃₄)).post (dualFold S e₁₄))
  let X₆ := Cell.pre ((leftWord t₁₂₃ t₁₃₄).tensL [S.dualObj e₀₄, a]) c₀₁₄.hom
  have h₅ : (nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄).hom = X₄ ≫ X₅ ≫ X₆ :=
    (Cell.pre_comp _ _ _).trans (congr
      (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_pre Z ((tri g₀₁₄).tensR [e₁₃, d])
        c₁₃₄.hom)))
      ((Cell.pre_comp _ _ _).trans (congrArg (fun y => X₅ ≫ y)
        (eq_of_heq (Cell.pre_pre Z ((tri t₁₃₄).tensL [S.dualObj e₀₄, a]) c₀₁₄.hom)))))
  have hM : (unslide (tri g₀₁₄) (leftWord t₁₂₃ t₁₃₄)).post (dualFold S e₁₄) =
      Cell.post σ.inv (bendL S (tri t₁₃₄)) ≫ X₅ :=
    (congrArg (fun z => Cell.post z (dualFold S e₁₄)) (unslide_leftWord S t₁₂₃ t₁₃₄ g₀₁₄)).trans
      ((Cell.post_comp _ _ _).trans (congr (congrArg (fun x y => x ≫ y)
        (eq_of_heq (Cell.post_post _ _ _))) (eq_of_heq (Cell.pre_post Z _ _))))
  have h₆ : (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).hom =
      Y₄ ≫ Cell.post σ.inv (bendL S (tri t₁₃₄)) ≫ X₅ ≫ X₆ := by
    show Cell.pre ((tri g₀₁₄).tensR [b, c, d]) (rotRightIso S t₁₂₃ c₁₃₄).hom ≫
      (unslide (tri g₀₁₄) (leftWord t₁₂₃ t₁₃₄)).post (dualFold S e₁₄) ≫ 𝟙 _ ≫ X₆ = _
    refine (congr (congrArg (fun x y => x ≫ y) (eq_of_heq (Cell.pre_pre _ _ _)))
      (congr (congrArg (fun x y => x ≫ y) hM) (Category.id_comp X₆))).trans ?_
    exact congrArg (fun z => Y₄ ≫ z) (Category.assoc _ _ _)
  have hS : bendRCell S ((slide (tri g₀₁₄) (tri t₁₂₃)).post (tri g₁₃₄)) =
      Cell.post σ.hom (bendR S (tri g₁₃₄)) :=
    (eq_of_heq (bendRCell_post S _ _)).trans (congrArg (fun z => Cell.post z (bendR S (tri g₁₃₄)))
      (eq_of_heq (slide_tensR [d] (tri g₀₁₄) (tri t₁₂₃))).symm)
  have swap : Cell.post σ.hom (bendR S (tri g₁₃₄)) ≫ Y₄ =
      X₄ ≫ Cell.post σ.hom (bendL S (tri t₁₃₄)) := Cell.exchange σ.hom c₁₃₄.hom
  refine (Iso.eq_comp_inv _).2 ?_
  rw [hS, h₅, h₆]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (fun z => z ≫ _) swap).trans ?_)
  refine (Category.assoc _ _ _).trans (congrArg (fun z => X₄ ≫ z) ?_)
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (fun z => z ≫ _) (Cell.postIso σ (bendL S (tri t₁₃₄))).hom_inv_id).trans
    (Category.id_comp _)

end DouglasReutter.Reorder
