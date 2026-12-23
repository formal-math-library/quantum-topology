/-
The 10j symbol of a 4-simplex whose last vertex becomes the first.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Rotation.Nodes
import Canon.Lemmas.Bicategory.PlanarTraceCyclic

/-!
# The 10j symbol and the rotation of the vertices

When the last vertex of a 4-simplex becomes the first, the 10j symbol is unchanged, for either
orientation: bent on the right, the six rotated edges are the conjugates of the six old edges
bent on the left, and sphericality exchanges the two bends.

## Main results

* `DouglasReutter.Reorder.posValue_rot`, `negValue_rot`.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

/-- Six composable conjugates with cancelling isomorphisms, on a cyclic shift by three. -/
theorem conj₆ {C : Type*} [Category C] {s₁ s₂ s₃ s₄ s₅ s₆ n₁ n₂ n₃ n₄ n₅ n₆ : C}
    (k₁ : s₁ ≅ n₄) (k₂ : s₂ ≅ n₆) (k₃ : s₃ ≅ n₁) (k₄ : s₄ ≅ n₂) (k₅ : s₅ ≅ n₃) (k₆ : s₆ ≅ n₃)
    {x₁ : s₁ ⟶ s₂} {x₂ : s₂ ⟶ s₃} {x₃ : s₃ ⟶ s₄} {x₄ : s₄ ⟶ s₅} {x₅ : s₅ ⟶ s₆} {x₆ : s₆ ⟶ s₁}
    (y₁ : n₁ ⟶ n₂) (y₂ : n₂ ⟶ n₃) (y₃ : n₃ ⟶ n₄) (y₄ : n₄ ⟶ n₅) (y₅ : n₅ ⟶ n₆) (y₆ : n₆ ⟶ n₁)
    (h₁ : x₁ = k₁.hom ≫ y₄ ≫ y₅ ≫ k₂.inv) (h₂ : x₂ = k₂.hom ≫ y₆ ≫ k₃.inv)
    (h₃ : x₃ = k₃.hom ≫ y₁ ≫ k₄.inv) (h₄ : x₄ = k₄.hom ≫ y₂ ≫ k₅.inv)
    (h₅ : x₅ = k₅.hom ≫ k₆.inv) (h₆ : x₆ = k₆.hom ≫ y₃ ≫ k₁.inv) :
    x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ = k₁.hom ≫ (y₄ ≫ y₅ ≫ y₆ ≫ y₁ ≫ y₂ ≫ y₃) ≫ k₁.inv := by
  simp [h₁, h₂, h₃, h₄, h₅, h₆]

/-- Six composable conjugates with cancelling isomorphisms, in the opposite direction. -/
theorem conj₆' {C : Type*} [Category C] {s₁ s₂ s₃ s₄ s₅ s₆ n₁ n₂ n₃ n₄ n₅ n₆ : C}
    (k₁ : s₁ ≅ n₄) (k₂ : s₂ ≅ n₆) (k₃ : s₃ ≅ n₁) (k₄ : s₄ ≅ n₂) (k₅ : s₅ ≅ n₃) (k₆ : s₆ ≅ n₃)
    {x₁ : s₁ ⟶ s₆} {x₂ : s₆ ⟶ s₅} {x₃ : s₅ ⟶ s₄} {x₄ : s₄ ⟶ s₃} {x₅ : s₃ ⟶ s₂} {x₆ : s₂ ⟶ s₁}
    (y₁ : n₁ ⟶ n₆) (y₂ : n₆ ⟶ n₅) (y₃ : n₅ ⟶ n₄) (y₄ : n₄ ⟶ n₃) (y₅ : n₃ ⟶ n₂) (y₆ : n₂ ⟶ n₁)
    (h₁ : x₁ = k₁.hom ≫ y₄ ≫ k₆.inv) (h₂ : x₂ = k₆.hom ≫ k₅.inv)
    (h₃ : x₃ = k₅.hom ≫ y₅ ≫ k₄.inv) (h₄ : x₄ = k₄.hom ≫ y₆ ≫ k₃.inv)
    (h₅ : x₅ = k₃.hom ≫ y₁ ≫ k₂.inv) (h₆ : x₆ = k₂.hom ≫ y₂ ≫ y₃ ≫ k₁.inv) :
    x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ = k₁.hom ≫ (y₄ ≫ y₅ ≫ y₆ ≫ y₁ ≫ y₂ ≫ y₃) ≫ k₁.inv := by
  simp [h₁, h₂, h₃, h₄, h₅, h₆]

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P)

/-- The bend on the right of a composite of six cells. -/
theorem bendRCell_comp₆ {l : List B} {X : B} {n₁ n₂ n₃ n₄ n₅ n₆ : M.Word l [S.dualObj X]}
    (x₁ : Cell n₁ n₂) (x₂ : Cell n₂ n₃) (x₃ : Cell n₃ n₄) (x₄ : Cell n₄ n₅) (x₅ : Cell n₅ n₆)
    (x₆ : Cell n₆ n₁) :
    bendRCell S (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ : Cell n₁ n₁) = bendRCell S x₁ ≫ bendRCell S x₂ ≫
      bendRCell S x₃ ≫ bendRCell S x₄ ≫ bendRCell S x₅ ≫ bendRCell S x₆ := by
  rw [bendRCell_comp, bendRCell_comp, bendRCell_comp, bendRCell_comp, bendRCell_comp]

/-- The bend on the left of a composite of six cells. -/
theorem bendLCell_comp₆ {l : List B} {Y : B} {n₁ n₂ n₃ n₄ n₅ n₆ : M.Word l [Y]}
    (x₁ : Cell n₁ n₂) (x₂ : Cell n₂ n₃) (x₃ : Cell n₃ n₄) (x₄ : Cell n₄ n₅) (x₅ : Cell n₅ n₆)
    (x₆ : Cell n₆ n₁) :
    bendLCell S (x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ ≫ x₆ : Cell n₁ n₁) = bendLCell S x₁ ≫ bendLCell S x₂ ≫
      bendLCell S x₃ ≫ bendLCell S x₄ ≫ bendLCell S x₅ ≫ bendLCell S x₆ := by
  rw [bendLCell_comp, bendLCell_comp, bendLCell_comp, bendLCell_comp, bendLCell_comp]

/-- The trace of six composable 2-morphisms is invariant under a cyclic shift by three. -/
theorem backTrace_comp₆_shift {x y : B} {n₁ n₂ n₃ n₄ n₅ n₆ : x ⟶ y} (y₁ : n₁ ⟶ n₂) (y₂ : n₂ ⟶ n₃)
    (y₃ : n₃ ⟶ n₄) (y₄ : n₄ ⟶ n₅) (y₅ : n₅ ⟶ n₆) (y₆ : n₆ ⟶ n₁) :
    S.backTrace (y₄ ≫ y₅ ≫ y₆ ≫ y₁ ≫ y₂ ≫ y₃) = S.backTrace (y₁ ≫ y₂ ≫ y₃ ≫ y₄ ≫ y₅ ≫ y₆) := by
  have key := S.backTrace_comp_comm (y₄ ≫ y₅ ≫ y₆) (y₁ ≫ y₂ ≫ y₃)
  simp only [Category.assoc] at key
  exact key

/-- The trace of a cell whose bend on the right is a conjugate of a bend on the left. -/
theorem backTrace_of_bendRCell_eq_conj (hS : S.IsSpherical) {a b c d Y : B}
    {p : M.Word [S.dualObj Y, a, b, c] [S.dualObj d]} {q : M.Word [a, b, c, d] [Y]}
    (κ : (bendR S p).eval ≅ (bendL S q).eval) {γ : Cell p p} {δ : Cell q q}
    (h : bendRCell S γ = κ.hom ≫ bendLCell S δ ≫ κ.inv) :
    S.backTrace γ = S.backTrace δ := by
  rw [backTrace_eq_rightTrace_bendR, h, ← hS.frontTrace_eq_backTrace,
    frontTrace_eq_rightTrace_bendL, P.toPlanarPivotal.rightTrace_comp_comm]
  refine congrArg P.rightTrace ?_
  exact (Category.assoc _ _ _).trans ((congrArg (fun z => bendLCell S δ ≫ z) κ.inv_hom_id).trans
    (Category.comp_id _))

variable {a b c d e₀₂ e₁₃ e₂₄ e₀₃ e₁₄ e₀₄ : B}
  (t₀₁₂ : M.tensorObj a b ⟶ e₀₂) (t₁₂₃ : M.tensorObj b c ⟶ e₁₃)
  {t₂₃₄ : M.tensorObj c d ⟶ e₂₄} (t₀₁₃ : M.tensorObj a e₁₃ ⟶ e₀₃)
  (t₀₂₃ : M.tensorObj e₀₂ c ⟶ e₀₃) {t₁₂₄ : M.tensorObj b e₂₄ ⟶ e₁₄}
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

/-- An edge whiskered with the triangle `012`. -/
theorem bendRCell_pre₀₁₂ {p' q' : M.Word [S.dualObj e₀₄, e₀₂, c] [S.dualObj d]}
    {p q : M.Word [e₀₂, c, d] [e₀₄]} {γ : Cell p q} {γ' : Cell p' q'}
    {r : (bendR S p').eval ≅ (bendL S p).eval} {r' : (bendR S q').eval ≅ (bendL S q).eval}
    (sq : bendRCell S γ' = r.hom ≫ bendLCell S γ ≫ r'.inv) :
    bendRCell S (γ'.pre (((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄])) =
      (Cell.preIso ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]) r).hom ≫
        bendLCell S (γ.pre ((tri t₀₁₂).tensR [c, d])) ≫
          (Cell.preIso ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d]) r').inv :=
  (eq_of_heq (bendRCell_pre S (((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]) γ')).trans
    ((congrArg (Cell.pre _) sq).trans ((pre_conj _ r r' _).trans
      (congrArg (fun z => _ ≫ z ≫ _)
        (eq_of_heq (bendLCell_pre S ((tri t₀₁₂).tensR [c, d]) γ)).symm)))

/-- An edge whiskered with the triangle `123`. -/
theorem bendRCell_pre₁₂₃ {p' q' : M.Word [S.dualObj e₀₄, a, e₁₃] [S.dualObj d]}
    {p q : M.Word [a, e₁₃, d] [e₀₄]} {γ : Cell p q} {γ' : Cell p' q'}
    {r : (bendR S p').eval ≅ (bendL S p).eval} {r' : (bendR S q').eval ≅ (bendL S q).eval}
    (sq : bendRCell S γ' = r.hom ≫ bendLCell S γ ≫ r'.inv) :
    bendRCell S (γ'.pre ((tri t₁₂₃).tensL [S.dualObj e₀₄, a])) =
      (Cell.preIso (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]) r).hom ≫
        bendLCell S (γ.pre (((tri t₁₂₃).tensL [a]).tensR [d])) ≫
          (Cell.preIso (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d]) r').inv :=
  (eq_of_heq (bendRCell_pre S ((tri t₁₂₃).tensL [S.dualObj e₀₄, a]) γ')).trans
    ((congrArg (Cell.pre _) sq).trans ((pre_conj _ r r' _).trans
      (congrArg (fun z => _ ≫ z ≫ _)
        (eq_of_heq (bendLCell_pre S (((tri t₁₂₃).tensL [a]).tensR [d]) γ)).symm)))

/-- A rotated edge before the triangle `234`, positively oriented. -/
theorem bendRCell_right_pos {γ : Cell (rightWord t₁₂₄ t₀₁₄) (leftWord t₀₁₂ t₀₂₄)}
    {γ' : Cell (leftWord g₀₁₄ g₁₂₄) (rightWord t₀₁₂ g₀₂₄)}
    (sq : bendRCell S γ' = (rotLeftIso S c₀₁₄ c₁₂₄).hom ≫ bendLCell S γ ≫
      (rotRightIso S t₀₁₂ c₀₂₄).inv) :
    bendRCell S ((γ'.tensR [c]).post (tri g₂₃₄)) =
      (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).hom ≫ bendLCell S (γ.pre ((tri t₂₃₄).tensL [a, b])) ≫
        bendLCell S ((slide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) ≫
          (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄).inv := by
  have e : (γ'.tensR [c]).tensR [d] = γ'.tensR [c, d] :=
    eq_of_heq (Cell.tens_tens [] [d] [] [c] γ')
  refine ((eq_of_heq (bendRCell_post S (γ'.tensR [c]) (tri g₂₃₄))).trans
    ((congrArg (fun z => Cell.post z (bendR S (tri g₂₃₄))) e).trans
      (post_bendR_right S c₂₃₄ sq))).trans ?_
  refine congrArg (fun z => (rightIso S c₂₃₄ (rotLeftIso S c₀₁₄ c₁₂₄)).hom ≫ z) ?_
  refine congr (congrArg (fun x y => x ≫ y)
    (eq_of_heq (bendLCell_pre S ((tri t₂₃₄).tensL [a, b]) γ)).symm) ?_
  exact (Iso.eq_comp_inv (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄)).2
    ((Iso.inv_comp_eq (rightIso S c₂₃₄ (rotRightIso S t₀₁₂ c₀₂₄))).2
      (rightIso_rotRightIso S c₀₂₄ c₂₃₄ t₀₁₂).symm)

/-- A rotated edge before the triangle `234`, negatively oriented. -/
theorem bendRCell_right_neg {γ : Cell (leftWord t₀₁₂ t₀₂₄) (rightWord t₁₂₄ t₀₁₄)}
    {γ' : Cell (rightWord t₀₁₂ g₀₂₄) (leftWord g₀₁₄ g₁₂₄)}
    (sq : bendRCell S γ' = (rotRightIso S t₀₁₂ c₀₂₄).hom ≫ bendLCell S γ ≫
      (rotLeftIso S c₀₁₄ c₁₂₄).inv) :
    bendRCell S ((γ'.tensR [c]).post (tri g₂₃₄)) =
      (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄).hom ≫
        bendLCell S ((unslide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) ≫
          bendLCell S (γ.pre ((tri t₂₃₄).tensL [a, b])) ≫
            (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).inv := by
  have e : (γ'.tensR [c]).tensR [d] = γ'.tensR [c, d] :=
    eq_of_heq (Cell.tens_tens [] [d] [] [c] γ')
  refine ((eq_of_heq (bendRCell_post S (γ'.tensR [c]) (tri g₂₃₄))).trans
    ((congrArg (fun z => Cell.post z (bendR S (tri g₂₃₄))) e).trans
      (post_bendR_right S c₂₃₄ sq))).trans ?_
  have hφ : bendLCell S ((slide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) ≫
      bendLCell S ((unslide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) = 𝟙 _ := by
    refine (bendLCell_comp S _ _).symm.trans ((congrArg (bendLCell S)
      (Cell.postIso (slideIso (tri t₀₁₂) (tri t₂₃₄)) (tri t₀₂₄)).hom_inv_id).trans ?_)
    exact (congrArg (fun z => Cell.post z (dualFold S e₀₄)) (tensL_id _ _)).trans (Cell.post_id _ _)
  have key : (rightIso S c₂₃₄ (rotRightIso S t₀₁₂ c₀₂₄)).hom =
      (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄).hom ≫
        bendLCell S ((unslide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)) :=
    ((congrArg (fun z => z ≫ bendLCell S ((unslide (tri t₀₁₂) (tri t₂₃₄)).post (tri t₀₂₄)))
      (rightIso_rotRightIso S c₀₂₄ c₂₃₄ t₀₁₂).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (fun z => (rightIso S c₂₃₄ (rotRightIso S t₀₁₂ c₀₂₄)).hom ≫ z) hφ).trans
          (Category.comp_id _)))).symm
  refine (congr (congrArg (fun x y => x ≫ y) key) (congrArg
    (fun z => z ≫ (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).inv)
      (eq_of_heq (bendLCell_pre S ((tri t₂₃₄).tensL [a, b]) γ)).symm)).trans ?_
  exact Category.assoc _ _ _

/-- A rotated edge after the triangle `014`, positively oriented. -/
theorem bendRCell_left_pos {γ : Cell (leftWord t₁₂₃ t₁₃₄) (rightWord t₂₃₄ t₁₂₄)}
    {γ' : Cell (rightWord t₁₂₃ g₁₃₄) (leftWord g₁₂₄ g₂₃₄)}
    (sq : bendRCell S γ' = (rotRightIso S t₁₂₃ c₁₃₄).hom ≫ bendLCell S γ ≫
      (rotLeftIso S c₁₂₄ c₂₃₄).inv) :
    bendRCell S (γ'.pre ((tri g₀₁₄).tensR [b, c])) =
      (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).hom ≫ bendLCell S ((γ.tensL [a]).post (tri t₀₁₄)) ≫
        (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).inv := by
  have e : (γ.tensL [a]).tensL [S.dualObj e₀₄] = γ.tensL [S.dualObj e₀₄, a] :=
    eq_of_heq (Cell.tens_tens [S.dualObj e₀₄] [] [a] [] γ)
  rw [nodeIso₁_eq_leftIso]
  refine ((eq_of_heq (bendRCell_pre S ((tri g₀₁₄).tensR [b, c]) γ')).trans
    (pre_bendRCell_left S c₀₁₄ sq)).trans ?_
  exact congrArg (fun z => _ ≫ z ≫ _) ((eq_of_heq (bendLCell_post S (γ.tensL [a]) (tri t₀₁₄))).trans
    (congrArg (fun z => Cell.post z (bendL S (tri t₀₁₄))) e)).symm

/-- A rotated edge after the triangle `014`, negatively oriented. -/
theorem bendRCell_left_neg {γ : Cell (rightWord t₂₃₄ t₁₂₄) (leftWord t₁₂₃ t₁₃₄)}
    {γ' : Cell (leftWord g₁₂₄ g₂₃₄) (rightWord t₁₂₃ g₁₃₄)}
    (sq : bendRCell S γ' = (rotLeftIso S c₁₂₄ c₂₃₄).hom ≫ bendLCell S γ ≫
      (rotRightIso S t₁₂₃ c₁₃₄).inv) :
    bendRCell S (γ'.pre ((tri g₀₁₄).tensR [b, c])) =
      (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄).hom ≫ bendLCell S ((γ.tensL [a]).post (tri t₀₁₄)) ≫
        (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).inv := by
  have e : (γ.tensL [a]).tensL [S.dualObj e₀₄] = γ.tensL [S.dualObj e₀₄, a] :=
    eq_of_heq (Cell.tens_tens [S.dualObj e₀₄] [] [a] [] γ)
  rw [nodeIso₁_eq_leftIso]
  refine ((eq_of_heq (bendRCell_pre S ((tri g₀₁₄).tensR [b, c]) γ')).trans
    (pre_bendRCell_left S c₀₁₄ sq)).trans ?_
  exact congrArg (fun z => _ ≫ z ≫ _) ((eq_of_heq (bendLCell_post S (γ.tensL [a]) (tri t₀₁₄))).trans
    (congrArg (fun z => Cell.post z (bendL S (tri t₀₁₄))) e)).symm

/-- The rotated slide back, bent. -/
theorem bendRCell_unslide :
    bendRCell S ((unslide (tri g₀₁₄) (tri t₁₂₃)).post (tri g₁₃₄)) =
      (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).hom ≫ (nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄).inv := by
  have hid : bendRCell S ((unslide (tri g₀₁₄) (tri t₁₂₃)).post (tri g₁₃₄)) ≫
      bendRCell S ((slide (tri g₀₁₄) (tri t₁₂₃)).post (tri g₁₃₄)) = 𝟙 _ := by
    refine (bendRCell_comp S _ _).symm.trans ((congrArg (bendRCell S)
      (Cell.postIso (slideIso (tri g₀₁₄) (tri t₁₂₃)) (tri g₁₃₄)).inv_hom_id).trans ?_)
    exact (congrArg (fun z => Cell.post z (dualFold S d)) (Cell.tens_id _ _ _)).trans
      (Cell.post_id _ _)
  rw [bendRCell_slide S c₀₁₄ c₁₃₄ t₁₂₃] at hid
  exact ((Iso.eq_comp_inv ((nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄) ≪≫
    (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄).symm)).2 hid).trans (Category.id_comp _)

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
  (h : M.IsPrefusion k)

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- An edge before the triangle at the last vertex, positively oriented. -/
theorem bendRCell_last_pos (A₄ : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃)) :
    bendRCell S ((A₄.tensL [S.dualObj e₀₄]).post (tri g₀₃₄)) =
      (nodeIso₃ S t₀₁₂ t₀₂₃ c₀₃₄).hom ≫ bendLCell S ((A₄.tensR [d]).post (tri t₀₃₄)) ≫
        (nodeIso₄ S t₁₂₃ t₀₁₃ c₀₃₄).inv := by
  have e : (A₄.tensL [S.dualObj e₀₄]).tensR [d] = (A₄.tensR [d]).tensL [S.dualObj e₀₄] :=
    eq_of_heq ((Cell.tens_tens [] [d] [S.dualObj e₀₄] [] A₄).trans
      (Cell.tens_tens [S.dualObj e₀₄] [] [] [d] A₄).symm)
  refine ((eq_of_heq (bendRCell_post S (A₄.tensL [S.dualObj e₀₄]) (tri g₀₃₄))).trans
    (post_eq_conj _ c₀₃₄)).trans ?_
  refine congr (congrArg (fun x y => x ≫ y) ?_) (congr (congrArg (fun x y => x ≫ y) ?_) ?_)
  · exact (eq_of_heq (Cell.pre_pre ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d])
      (((tri t₀₂₃).tensL [S.dualObj e₀₄]).tensR [d]) c₀₃₄.hom)).symm
  · rw [e]
    exact (eq_of_heq (bendLCell_post S (A₄.tensR [d]) (tri t₀₃₄))).symm
  · exact (eq_of_heq (Cell.pre_pre (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d])
      (((tri t₀₁₃).tensL [S.dualObj e₀₄]).tensR [d]) c₀₃₄.inv)).symm

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- An edge before the triangle at the last vertex, negatively oriented. -/
theorem bendRCell_last_neg (B₄ : Cell (rightWord t₁₂₃ t₀₁₃) (leftWord t₀₁₂ t₀₂₃)) :
    bendRCell S ((B₄.tensL [S.dualObj e₀₄]).post (tri g₀₃₄)) =
      (nodeIso₄ S t₁₂₃ t₀₁₃ c₀₃₄).hom ≫ bendLCell S ((B₄.tensR [d]).post (tri t₀₃₄)) ≫
        (nodeIso₃ S t₀₁₂ t₀₂₃ c₀₃₄).inv := by
  have e : (B₄.tensL [S.dualObj e₀₄]).tensR [d] = (B₄.tensR [d]).tensL [S.dualObj e₀₄] :=
    eq_of_heq ((Cell.tens_tens [] [d] [S.dualObj e₀₄] [] B₄).trans
      (Cell.tens_tens [S.dualObj e₀₄] [] [] [d] B₄).symm)
  refine ((eq_of_heq (bendRCell_post S (B₄.tensL [S.dualObj e₀₄]) (tri g₀₃₄))).trans
    (post_eq_conj _ c₀₃₄)).trans ?_
  refine congr (congrArg (fun x y => x ≫ y) ?_) (congr (congrArg (fun x y => x ≫ y) ?_) ?_)
  · exact (eq_of_heq (Cell.pre_pre (((tri t₁₂₃).tensL [S.dualObj e₀₄, a]).tensR [d])
      (((tri t₀₁₃).tensL [S.dualObj e₀₄]).tensR [d]) c₀₃₄.hom)).symm
  · rw [e]
    exact (eq_of_heq (bendLCell_post S (B₄.tensR [d]) (tri t₀₃₄))).symm
  · exact (eq_of_heq (Cell.pre_pre ((((tri t₀₁₂).tensR [c]).tensL [S.dualObj e₀₄]).tensR [d])
      (((tri t₀₂₃).tensL [S.dualObj e₀₄]).tensR [d]) c₀₃₄.inv)).symm

variable [IsAlgClosed k]

/-- **The 10j symbol of a positive 4-simplex is unchanged by the rotation.** -/
theorem posValue_rot (hS : S.IsSpherical)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    Moves.posValue h S g₀₁₄ t₀₁₂ t₁₂₃ g₀₂₄ g₁₂₄ t₀₁₃ t₀₂₃ g₀₃₄ g₁₃₄ g₂₃₄
        (rotNeg S h t₀₁₂ c₀₁₄ c₀₂₄ c₁₂₄ b₃) (rotNeg S h t₀₂₃ c₀₂₄ c₀₃₄ c₂₃₄ b₁) a₄
        (rotPos S h t₀₁₃ c₀₁₄ c₀₃₄ c₁₃₄ a₂) (rotPos S h t₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ a₀) =
      Moves.posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₄ a₂ a₀ b₃ b₁ := by
  obtain ⟨A₄, rfl⟩ := (posCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).surjective a₄
  obtain ⟨A₂, rfl⟩ := (posCellEquiv k t₀₁₃ t₀₃₄ t₁₃₄ t₀₁₄).surjective a₂
  obtain ⟨A₀, rfl⟩ := (posCellEquiv k t₁₂₃ t₁₃₄ t₂₃₄ t₁₂₄).surjective a₀
  obtain ⟨B₃, rfl⟩ := (negCellEquiv k t₀₁₂ t₀₂₄ t₁₂₄ t₀₁₄).surjective b₃
  obtain ⟨B₁, rfl⟩ := (negCellEquiv k t₀₂₃ t₀₃₄ t₂₃₄ t₀₂₄).surjective b₁
  simp only [rotPos, rotNeg, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine (posValue_eq_backTrace_posCells g₀₁₄ t₀₁₂ t₁₂₃ g₀₂₄ g₁₂₄ t₀₁₃ t₀₂₃ g₀₃₄ g₁₃₄ g₂₃₄ h S
    _ _ _ _ _).trans (Eq.trans (congrArg h.endUnitEquiv ?_) (posValue_eq_backTrace_posCells
      t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ h S A₄ A₂ A₀ B₃ B₁).symm)
  refine (backTrace_of_bendRCell_eq_conj S hS (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄)
    (δ := (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ : Cell (node₄ t₂₃₄ t₁₂₄ t₀₁₄) (node₄ t₂₃₄ t₁₂₄ t₀₁₄)))
    ((bendRCell_comp₆ S _ _ _ _ _ _).trans ((conj₆ _ (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄)
      (nodeIso₃ S t₀₁₂ t₀₂₃ c₀₃₄) (nodeIso₄ S t₁₂₃ t₀₁₃ c₀₃₄) (nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄)
      (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄) _ _ _ _ _ _
      (bendRCell_right_pos S t₀₁₂ c₀₁₄ c₀₂₄ c₁₂₄ c₂₃₄
        (bendRCell_rotNegCell S h c₀₁₄ c₀₂₄ c₁₂₄ B₃))
      (bendRCell_pre₀₁₂ S t₀₁₂ (bendRCell_rotNegCell S h c₀₂₄ c₀₃₄ c₂₃₄ B₁))
      (bendRCell_last_pos S t₀₁₂ t₁₂₃ t₀₁₃ t₀₂₃ c₀₃₄ A₄)
      (bendRCell_pre₁₂₃ S t₁₂₃ (bendRCell_rotPosCell S h c₀₁₄ c₀₃₄ c₁₃₄ A₂))
      (bendRCell_slide S c₀₁₄ c₁₃₄ t₁₂₃)
      (bendRCell_left_pos S t₁₂₃ c₀₁₄ c₁₂₄ c₁₃₄ c₂₃₄
        (bendRCell_rotPosCell S h c₁₂₄ c₁₃₄ c₂₃₄ A₀))).trans
      (congrArg (fun z => _ ≫ z ≫ _) (bendLCell_comp₆ S _ _ _ _ _ _).symm)))).trans ?_
  exact backTrace_comp₆_shift S _ _ _ _ _ _

/-- **The 10j symbol of a negative 4-simplex is unchanged by the rotation.** -/
theorem negValue_rot (hS : S.IsSpherical)
    (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄)
    (b₀ : assocRight M t₂₃₄ t₁₂₄ ⟶ assocLeft M t₁₂₃ t₁₃₄)
    (b₂ : assocRight M t₁₃₄ t₀₁₄ ⟶ assocLeft M t₀₁₃ t₀₃₄)
    (b₄ : assocRight M t₁₂₃ t₀₁₃ ⟶ assocLeft M t₀₁₂ t₀₂₃) :
    Moves.negValue h S g₀₁₄ t₀₁₂ t₁₂₃ g₀₂₄ g₁₂₄ t₀₁₃ t₀₂₃ g₀₃₄ g₁₃₄ g₂₃₄
        (rotNeg S h t₁₂₃ c₁₂₄ c₁₃₄ c₂₃₄ b₀) (rotNeg S h t₀₁₃ c₀₁₄ c₀₃₄ c₁₃₄ b₂) b₄
        (rotPos S h t₀₂₃ c₀₂₄ c₀₃₄ c₂₃₄ a₁) (rotPos S h t₀₁₂ c₀₁₄ c₀₂₄ c₁₂₄ a₃) =
      Moves.negValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃ b₀ b₂ b₄ := by
  obtain ⟨A₁, rfl⟩ := (posCellEquiv k t₀₂₃ t₀₃₄ t₂₃₄ t₀₂₄).surjective a₁
  obtain ⟨A₃, rfl⟩ := (posCellEquiv k t₀₁₂ t₀₂₄ t₁₂₄ t₀₁₄).surjective a₃
  obtain ⟨B₀, rfl⟩ := (negCellEquiv k t₁₂₃ t₁₃₄ t₂₃₄ t₁₂₄).surjective b₀
  obtain ⟨B₂, rfl⟩ := (negCellEquiv k t₀₁₃ t₀₃₄ t₁₃₄ t₀₁₄).surjective b₂
  obtain ⟨B₄, rfl⟩ := (negCellEquiv k t₀₁₂ t₀₂₃ t₁₂₃ t₀₁₃).surjective b₄
  simp only [rotPos, rotNeg, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  refine (negValue_eq_backTrace_negCells g₀₁₄ t₀₁₂ t₁₂₃ g₀₂₄ g₁₂₄ t₀₁₃ t₀₂₃ g₀₃₄ g₁₃₄ g₂₃₄ h S
    _ _ _ _ _).trans (Eq.trans (congrArg h.endUnitEquiv ?_) (negValue_eq_backTrace_negCells
      t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ h S A₁ A₃ B₀ B₂ B₄).symm)
  refine (backTrace_of_bendRCell_eq_conj S hS (nodeIso₁ S c₀₁₄ c₁₂₄ c₂₃₄)
    (δ := (_ ≫ _ ≫ _ ≫ _ ≫ _ ≫ _ : Cell (node₄ t₂₃₄ t₁₂₄ t₀₁₄) (node₄ t₂₃₄ t₁₂₄ t₀₁₄)))
    ((bendRCell_comp₆ S _ _ _ _ _ _).trans ((conj₆' _ (nodeIso₂ S t₀₁₂ c₀₂₄ c₂₃₄)
      (nodeIso₃ S t₀₁₂ t₀₂₃ c₀₃₄) (nodeIso₄ S t₁₂₃ t₀₁₃ c₀₃₄) (nodeIso₅ S t₁₂₃ c₀₁₄ c₁₃₄)
      (nodeIso₆ S t₁₂₃ c₀₁₄ c₁₃₄) _ _ _ _ _ _
      (bendRCell_left_neg S t₁₂₃ c₀₁₄ c₁₂₄ c₁₃₄ c₂₃₄
        (bendRCell_rotNegCell S h c₁₂₄ c₁₃₄ c₂₃₄ B₀))
      (bendRCell_unslide S t₁₂₃ c₀₁₄ c₁₃₄)
      (bendRCell_pre₁₂₃ S t₁₂₃ (bendRCell_rotNegCell S h c₀₁₄ c₀₃₄ c₁₃₄ B₂))
      (bendRCell_last_neg S t₀₁₂ t₁₂₃ t₀₁₃ t₀₂₃ c₀₃₄ B₄)
      (bendRCell_pre₀₁₂ S t₀₁₂ (bendRCell_rotPosCell S h c₀₂₄ c₀₃₄ c₂₃₄ A₁))
      (bendRCell_right_neg S t₀₁₂ c₀₁₄ c₀₂₄ c₁₂₄ c₂₃₄
        (bendRCell_rotPosCell S h c₀₁₄ c₀₂₄ c₁₂₄ A₃))).trans
      (congrArg (fun z => _ ≫ z ≫ _) (bendLCell_comp₆ S _ _ _ _ _ _).symm)))).trans ?_
  exact backTrace_comp₆_shift S _ _ _ _ _ _

end DouglasReutter.Reorder
