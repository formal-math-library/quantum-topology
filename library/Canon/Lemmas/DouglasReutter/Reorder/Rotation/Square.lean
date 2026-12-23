/-
Squares between the bends of words on a 4-simplex whose last vertex becomes the first.
-/
import Canon.Lemmas.DouglasReutter.Reorder.Pentagon

/-!
# Squares between bends

A cell that is the conjugate, on bends, of a cell of the rotated words stays one after whiskering
with a triangle and after a slide past a triangle.

## Main definitions

* `DouglasReutter.Reorder.lastIso`, `leftIso`, `rightIso`: isomorphisms of the bends of nodes.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {x y z t : List B}

/-- Whiskering on the left equal cells with equal words. -/
theorem pre_congr {x' y' z' : List B} (hx : x = x') (hy : y = y') (hz : z = z')
    {u : M.Word x y} {u' : M.Word x' y'} (hu : HEq u u') {p q : M.Word y z} {p' q' : M.Word y' z'}
    (hp : HEq p p') (hq : HEq q q') {α : Cell p q} {α' : Cell p' q'} (hα : HEq α α') :
    HEq (α.pre u) (α'.pre u') := by
  subst hx hy hz
  obtain rfl := eq_of_heq hu
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  rw [eq_of_heq hα]

/-- Whiskering on the right equal cells with equal words. -/
theorem post_congr {x' y' z' : List B} (hx : x = x') (hy : y = y') (hz : z = z')
    {p q : M.Word x y} {p' q' : M.Word x' y'} (hp : HEq p p') (hq : HEq q q') {α : Cell p q}
    {α' : Cell p' q'} (hα : HEq α α') {v : M.Word y z} {v' : M.Word y' z'} (hv : HEq v v') :
    HEq (α.post v) (α'.post v') := by
  subst hx hy hz
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hq
  obtain rfl := eq_of_heq hv
  rw [eq_of_heq hα]

/-- A transported word is equal to the word. -/
theorem word_cast_heq {x' z' : List B} (hx : x = x') (hz : z = z') (p : M.Word x z) :
    HEq (p.cast hx hz) p := by
  subst hx hz
  rfl

/-- A word tensored on the left is the word tensored on both sides. -/
theorem tensL_word_heq (l : List B) (p : M.Word x y) : HEq (p.tensL l) (p.tens l []) :=
  (heq_of_eq (tensTo_eq l [] p _ _)).trans (word_cast_heq _ _ _)

/-- A cell tensored on the left is the cell tensored on both sides. -/
theorem tensL_cell_heq (l : List B) {p q : M.Word x y} (α : Cell p q) :
    HEq (α.tensL l) (α.tens l []) :=
  (Cell.cast_heq _ _ _).trans (Cell.reindex_heq _ _ _)

/-- Tensoring on the left distributes over whiskering on the left. -/
theorem tensL_pre (l : List B) (u : M.Word x y) {p q : M.Word y z} (α : Cell p q) :
    HEq ((α.pre u).tensL l) ((α.tensL l).pre (u.tensL l)) :=
  (tensL_cell_heq l _).trans <| (Cell.tens_pre l [] u α).trans <|
    pre_congr (List.append_nil _) (List.append_nil _) (List.append_nil _)
      (tensL_word_heq _ _).symm (tensL_word_heq _ _).symm (tensL_word_heq _ _).symm
      (tensL_cell_heq _ _).symm

/-- Tensoring on the left distributes over whiskering on the right. -/
theorem tensL_post (l : List B) {p q : M.Word x y} (α : Cell p q) (v : M.Word y z) :
    HEq ((α.post v).tensL l) ((α.tensL l).post (v.tensL l)) :=
  (tensL_cell_heq l _).trans <| (Cell.tens_post l [] α v).trans <|
    post_congr (List.append_nil _) (List.append_nil _) (List.append_nil _)
      (tensL_word_heq _ _).symm (tensL_word_heq _ _).symm (tensL_cell_heq _ _).symm
      (tensL_word_heq _ _).symm

/-- Tensoring on the left preserves identity cells. -/
theorem tensL_id (l : List B) (p : M.Word x y) :
    Cell.tensL l (𝟙 p.eval : Cell p p) = 𝟙 (p.tensL l).eval :=
  eq_of_heq ((Cell.tensL_heq _ _).trans ((heq_of_eq ((M.tensorLeft _).map_id _)).trans
    (id_cell_heq (M.tensorList_append l x).symm (M.tensorList_append l y).symm
      (eval_tensL_heq _ _).symm)))

/-- An isomorphism of words tensored on the left with a list. -/
noncomputable def tensLIso (l : List B) {p q : M.Word x y} (α : p.eval ≅ q.eval) :
    (p.tensL l).eval ≅ (q.tensL l).eval where
  hom := Cell.tensL l α.hom
  inv := Cell.tensL l α.inv
  hom_inv_id := by rw [← tensL_comp, α.hom_inv_id, tensL_id]
  inv_hom_id := by rw [← tensL_comp, α.inv_hom_id, tensL_id]

/-- A cell may be moved past an isomorphism of the words that follow it. -/
theorem post_eq_conj {p p' : M.Word x y} (α : Cell p p') {q q' : M.Word y z}
    (c : q.eval ≅ q'.eval) :
    α.post q = (Cell.preIso p c).hom ≫ α.post q' ≫ (Cell.preIso p' c).inv := by
  rw [← Category.assoc, Iso.eq_comp_inv]
  exact Cell.exchange α c.hom

/-- Whiskering on the left a conjugate of a cell. -/
theorem pre_conj (u : M.Word x y) {p p' q q' : M.Word y z} (r : p'.eval ≅ p.eval)
    (r' : q'.eval ≅ q.eval) (γ : Cell p q) :
    Cell.pre u (r.hom ≫ γ ≫ r'.inv : Cell p' q') =
      (Cell.preIso u r).hom ≫ γ.pre u ≫ (Cell.preIso u r').inv :=
  (Cell.pre_comp u r.hom (γ ≫ r'.inv)).trans (congrArg (_ ≫ ·) (Cell.pre_comp u γ r'.inv))

omit [Bicategory.Strict B] in
/-- Two conjugations in turn. -/
theorem conj_conj {a c : B} {f₀ f₁ f₂ g₀ g₁ g₂ : a ⟶ c} (u : f₀ ≅ f₁) (v : f₁ ≅ f₂) (u' : g₀ ≅ g₁)
    (v' : g₁ ≅ g₂) (α : f₂ ⟶ g₂) :
    u.hom ≫ (v.hom ≫ α ≫ v'.inv) ≫ u'.inv = (u ≪≫ v).hom ≫ α ≫ (u' ≪≫ v').inv := by
  simp

omit [Bicategory.Strict B] in
/-- Four conjugations in turn. -/
theorem conj_conj₄ {a c : B} {f₀ f₁ f₂ f₃ f₄ g₀ g₁ g₂ g₃ g₄ : a ⟶ c} (u : f₀ ≅ f₁) (v : f₁ ≅ f₂)
    (w : f₂ ≅ f₃) (x : f₃ ≅ f₄) (u' : g₀ ≅ g₁) (v' : g₁ ≅ g₂) (w' : g₂ ≅ g₃) (x' : g₃ ≅ g₄)
    (α : f₄ ⟶ g₄) :
    u.hom ≫ (v.hom ≫ (w.hom ≫ (x.hom ≫ α ≫ x'.inv) ≫ w'.inv) ≫ v'.inv) ≫ u'.inv =
      (u ≪≫ v ≪≫ w ≪≫ x).hom ≫ α ≫ (u' ≪≫ v' ≪≫ w' ≪≫ x').inv := by
  simp

variable {P : M.PlanarPivotal} (S : Pivotal P) {X Y : B}

/-- The bend on the right of a cell whiskered on the left. -/
theorem bendRCell_pre (u : M.Word x y) {p q : M.Word y [S.dualObj X]} (α : Cell p q) :
    HEq (bendRCell S (α.pre u)) ((bendRCell S α).pre (u.tensR [X])) :=
  (post_congr (M := M) rfl rfl rfl (heq_of_eq (tensR_append u p [X]))
    (heq_of_eq (tensR_append u q [X])) (Cell.tens_pre [] [X] u α) HEq.rfl).trans
    (Cell.pre_post _ _ _)

/-- The bend on the left of a cell whiskered on the left. -/
theorem bendLCell_pre (u : M.Word x y) {p q : M.Word y [Y]} (α : Cell p q) :
    HEq (bendLCell S (α.pre u)) ((bendLCell S α).pre (u.tensL [S.dualObj Y])) :=
  (post_congr (M := M) rfl rfl rfl (heq_of_eq (tensL_append [S.dualObj Y] u p))
    (heq_of_eq (tensL_append [S.dualObj Y] u q)) (tensL_pre _ u α) HEq.rfl).trans
    (Cell.pre_post _ _ _)

/-- The bend on the right of a cell whiskered on the right. -/
theorem bendRCell_post {p q : M.Word x y} (α : Cell p q) (v : M.Word y [S.dualObj X]) :
    HEq (bendRCell S (α.post v)) ((α.tensR [X]).post (bendR S v)) :=
  (post_congr (M := M) rfl rfl rfl (heq_of_eq (tensR_append p v [X]))
    (heq_of_eq (tensR_append q v [X])) (Cell.tens_post [] [X] α v) HEq.rfl).trans
    (Cell.post_post _ _ _)

/-- The bend on the left of a cell whiskered on the right. -/
theorem bendLCell_post {p q : M.Word x y} (α : Cell p q) (v : M.Word y [Y]) :
    HEq (bendLCell S (α.post v)) ((α.tensL [S.dualObj Y]).post (bendL S v)) :=
  (post_congr (M := M) rfl rfl rfl (heq_of_eq (tensL_append [S.dualObj Y] p v))
    (heq_of_eq (tensL_append [S.dualObj Y] q v)) (tensL_post _ α v) HEq.rfl).trans
    (Cell.post_post _ _ _)

/-- The associativity of concatenation, as an isomorphism of 1-morphisms. -/
noncomputable def assocIso (p : M.Word x y) (q : M.Word y z) (r : M.Word z t) :
    ((p.append q).append r).eval ≅ (p.append (q.append r)).eval :=
  eqToIso (congrArg Word.eval (append_assoc p q r))

/-- Whiskering twice on the right, along associativity. -/
theorem post_post_eq {p p' : M.Word x y} (α : Cell p p') (v : M.Word y z) (w : M.Word z t) :
    (α.post v).post w = (assocIso p v w).hom ≫ α.post (v.append w) ≫ (assocIso p' v w).inv :=
  eq_of_heq ((Cell.post_post α v w).trans
    (eqToHom_conj_cell_heq (congrArg Word.eval (append_assoc p v w))
      (congrArg Word.eval (append_assoc p' v w)).symm _).symm)

/-- Whiskering with a concatenation, along associativity. -/
theorem post_append_eq {p p' : M.Word x y} (α : Cell p p') (v : M.Word y z) (w : M.Word z t) :
    α.post (v.append w) = (assocIso p v w).inv ≫ (α.post v).post w ≫ (assocIso p' v w).hom := by
  simp [post_post_eq]

variable {a b c d e₁₄ e₂₄ e₀₄ : B}

/-- The bends of the triangle at the first vertex and a word after it. -/
noncomputable def leftIso {p : M.Word [b, c, d] [e₁₄]}
    {t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄} {g₀₁₄ : M.tensorObj (S.dualObj e₀₄) a ⟶ S.dualObj e₁₄}
    (c₀₁₄ : RotIso S t₀₁₄ g₀₁₄) {p' : M.Word [S.dualObj e₁₄, b, c] [S.dualObj d]}
    (r : (bendR S p').eval ≅ (bendL S p).eval) :
    (((tri g₀₁₄).tensR [b, c, d]).append (bendR S p')).eval ≅
      ((p.tensL [S.dualObj e₀₄, a]).append (bendL S (tri t₀₁₄))).eval :=
  Cell.preIso ((tri g₀₁₄).tensR [b, c, d]) r ≪≫
    Cell.postIso (slideIso (tri g₀₁₄) p).symm (dualFold S e₁₄) ≪≫ assocIso _ _ _ ≪≫
    Cell.preIso (p.tensL [S.dualObj e₀₄, a]) c₀₁₄

/-- A square after the triangle at the first vertex. -/
theorem pre_bendRCell_left {p q : M.Word [b, c, d] [e₁₄]} {t₀₁₄ : M.tensorObj a e₁₄ ⟶ e₀₄}
    {g₀₁₄ : M.tensorObj (S.dualObj e₀₄) a ⟶ S.dualObj e₁₄} (c₀₁₄ : RotIso S t₀₁₄ g₀₁₄)
    {p' q' : M.Word [S.dualObj e₁₄, b, c] [S.dualObj d]} {γ : Cell p q} {γ' : Cell p' q'}
    {r : (bendR S p').eval ≅ (bendL S p).eval} {r' : (bendR S q').eval ≅ (bendL S q).eval}
    (sq : bendRCell S γ' = r.hom ≫ bendLCell S γ ≫ r'.inv) :
    (bendRCell S γ').pre ((tri g₀₁₄).tensR [b, c, d]) =
      (leftIso S c₀₁₄ r).hom ≫ (γ.tensL [S.dualObj e₀₄, a]).post (bendL S (tri t₀₁₄)) ≫
        (leftIso S c₀₁₄ r').inv := by
  have nat : (γ.tensL [S.dualObj e₁₄]).pre ((tri g₀₁₄).tensR [b, c, d]) =
      unslide (tri g₀₁₄) p ≫
        (γ.tensL [S.dualObj e₀₄, a]).post ((tri g₀₁₄).tensR [e₁₄]) ≫ slide (tri g₀₁₄) q :=
    (Iso.eq_inv_comp _).2 (slide_natural_right (tri g₀₁₄) γ).symm
  have lift : (bendLCell S γ).pre ((tri g₀₁₄).tensR [b, c, d]) =
      (Cell.postIso (slideIso (tri g₀₁₄) p).symm (dualFold S e₁₄)).hom ≫
        ((assocIso _ _ _).hom ≫
          (γ.tensL [S.dualObj e₀₄, a]).post (bendR S (tri g₀₁₄)) ≫ (assocIso _ _ _).inv) ≫
            (Cell.postIso (slideIso (tri g₀₁₄) q).symm (dualFold S e₁₄)).inv :=
    (eq_of_heq (Cell.pre_post _ _ _).symm).trans
      ((congrArg (fun z => Cell.post z (dualFold S e₁₄)) nat).trans
        ((Cell.post_comp _ _ _).trans ((congrArg (_ ≫ ·) (Cell.post_comp _ _ _)).trans
          (congrArg (fun z => _ ≫ z ≫ _) (post_post_eq _ _ _)))))
  refine (congrArg (Cell.pre _) sq).trans ((pre_conj _ r r' _).trans ?_)
  rw [lift, post_eq_conj _ c₀₁₄]
  exact conj_conj₄ _ _ _ _ _ _ _ _ _

/-- The bends of a word followed by the triangle on the last three vertices. -/
noncomputable def rightIso {t₂₃₄ : M.tensorObj c d ⟶ e₂₄}
    {g₂₃₄ : M.tensorObj (S.dualObj e₂₄) c ⟶ S.dualObj d} (c₂₃₄ : RotIso S t₂₃₄ g₂₃₄)
    {p' : M.Word [S.dualObj e₀₄, a, b] [S.dualObj e₂₄]} {p : M.Word [a, b, e₂₄] [e₀₄]}
    (r : (bendR S p').eval ≅ (bendL S p).eval) :
    ((p'.tensR [c, d]).append (bendR S (tri g₂₃₄))).eval ≅
      (((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]).append (bendL S p)).eval :=
  Cell.preIso (p'.tensR [c, d]) c₂₃₄ ≪≫ (assocIso _ _ _).symm ≪≫
    Cell.postIso (slideIso p' (tri t₂₃₄)).symm (dualFold S e₂₄) ≪≫
    Cell.preIso ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) r

/-- A square before the triangle on the last three vertices. -/
theorem post_bendR_right {t₂₃₄ : M.tensorObj c d ⟶ e₂₄}
    {g₂₃₄ : M.tensorObj (S.dualObj e₂₄) c ⟶ S.dualObj d} (c₂₃₄ : RotIso S t₂₃₄ g₂₃₄)
    {p' q' : M.Word [S.dualObj e₀₄, a, b] [S.dualObj e₂₄]} {p q : M.Word [a, b, e₂₄] [e₀₄]}
    {γ : Cell p q} {γ' : Cell p' q'} {r : (bendR S p').eval ≅ (bendL S p).eval}
    {r' : (bendR S q').eval ≅ (bendL S q).eval}
    (sq : bendRCell S γ' = r.hom ≫ bendLCell S γ ≫ r'.inv) :
    (γ'.tensR [c, d]).post (bendR S (tri g₂₃₄)) =
      (rightIso S c₂₃₄ r).hom ≫ (bendLCell S γ).pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) ≫
        (rightIso S c₂₃₄ r').inv := by
  have nat : (γ'.tensR [c, d]).post ((tri t₂₃₄).tensL [S.dualObj e₂₄]) =
      unslide p' (tri t₂₃₄) ≫
        (γ'.tensR [e₂₄]).pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) ≫ slide q' (tri t₂₃₄) :=
    (Iso.eq_inv_comp _).2 (slide_natural_left γ' (tri t₂₃₄)).symm
  have mid : ((γ'.tensR [e₂₄]).pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b])).post
      (dualFold S e₂₄) = (Cell.preIso ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) r).hom ≫
        (bendLCell S γ).pre ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) ≫
          (Cell.preIso ((tri t₂₃₄).tensL [S.dualObj e₀₄, a, b]) r').inv :=
    (eq_of_heq (Cell.pre_post _ _ _)).trans ((congrArg (Cell.pre _) sq).trans (pre_conj _ r r' _))
  refine (post_eq_conj _ c₂₃₄).trans ?_
  refine (congrArg (fun z => _ ≫ z ≫ _) ((post_append_eq _ _ _).trans
    (congrArg (fun z => _ ≫ z ≫ _) ((congrArg (fun z => Cell.post z _) nat).trans
      ((Cell.post_comp _ _ _).trans (congrArg (_ ≫ ·) ((Cell.post_comp _ _ _).trans
        (congrArg (· ≫ _) mid)))))))).trans ?_
  exact conj_conj₄ (Cell.preIso (p'.tensR [c, d]) c₂₃₄) (assocIso _ _ _).symm
    (Cell.postIso (slideIso p' (tri t₂₃₄)).symm (dualFold S e₂₄)) _
    (Cell.preIso (q'.tensR [c, d]) c₂₃₄)
    (assocIso _ _ _).symm (Cell.postIso (slideIso q' (tri t₂₃₄)).symm (dualFold S e₂₄)) _ _

end DouglasReutter.Reorder
