/-
The pentagonator endomorphisms as cells between words.
-/
import Canon.Lemmas.DouglasReutter.Moves.Short
import Canon.Lemmas.DouglasReutter.Pentagon.ShortFamily

/-!
# The pentagonator endomorphisms as cells

The two composites of three triangles of a tetrahedron are words of two letters, and a
2-morphism between them is a cell.  For the edges of a 4-simplex as explicit lists the two
sides of the pentagon are composites of whiskered cells without transports, and the 10j symbol
is the trace of their composite.

* `DouglasReutter.Moves.leftWord`, `DouglasReutter.Moves.rightWord`: the words of a tetrahedron.
* `DouglasReutter.Moves.toCell`, `DouglasReutter.Moves.toCell'`: 2-morphisms as cells.
* `DouglasReutter.Moves.longPath`, `DouglasReutter.Moves.shortPathBack`: the sides of the
  pentagon that a positive symbol composes.
* `DouglasReutter.Moves.composeLongPos_heq`, `DouglasReutter.Moves.composeShortPos_heq`,
  `DouglasReutter.Moves.composeShortNeg_heq`: the composites of the pentagon as cells.
* `DouglasReutter.Moves.posValue_eq_cellTrace`: the positive symbol as a trace.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}

section Words

variable {a b c p q : B}

/-- The letter of a triangle, tensored on the right with a list. -/
abbrev tri (t : M.tensorObj a b ⟶ p) (r : List B) : M.Word ([a, b] ++ r) ([p] ++ r) :=
  Word.single [] (a := [a, b]) (c := [p]) t r

/-- The 1-morphism of a letter. -/
theorem eval_tri_heq (t : M.tensorObj a b ⟶ p) (r : List B) :
    HEq (tri t r).eval ((M.tensorRight (M.tensorList r)).obj t) :=
  (heq_of_eq (eval_single _ _ _)).trans
    ((M.tensorBetween_obj [] r _).trans (M.tensorLeft_unit_obj _))

/-- The 1-morphism of a letter with nothing beside it. -/
theorem eval_tri_nil (t : M.tensorObj a b ⟶ p) : (tri t []).eval = t :=
  eq_of_heq ((eval_tri_heq t []).trans (M.tensorRight_unit_obj t))

/-- The word `[(012)3]`. -/
noncomputable abbrev leftWord (t : M.tensorObj a b ⟶ p) (t' : M.tensorObj p c ⟶ q) : M.Word [a, b, c] [q] :=
  (tri t [c]).append (tri t' [])

/-- The word `[0(123)]`. -/
noncomputable abbrev rightWord (t : M.tensorObj b c ⟶ p) (t' : M.tensorObj a p ⟶ q) : M.Word [a, b, c] [q] :=
  ((tri t []).tensL [a]).append (tri t' [])

/-- The 1-morphism of `[(012)3]`. -/
theorem eval_leftWord (t : M.tensorObj a b ⟶ p) (t' : M.tensorObj p c ⟶ q) :
    (leftWord t t').eval = assocLeft M t t' :=
  eq_of_heq <| (heq_of_eq (eval_append _ _)).trans <|
    (comp_heq_comp (M.tensorObj_assoc a b c).symm rfl rfl (eval_tri_heq t [c])
      (heq_of_eq (eval_tri_nil t'))).trans (eqToHom_comp_heq _ _).symm

/-- The 1-morphism of `[0(123)]`. -/
theorem eval_rightWord (t : M.tensorObj b c ⟶ p) (t' : M.tensorObj a p ⟶ q) :
    (rightWord t t').eval = assocRight M t t' :=
  eq_of_heq <| (heq_of_eq (eval_append _ _)).trans <|
    comp_heq_comp rfl rfl rfl ((eval_tensL_heq [a] (tri t [])).trans
      (M.tensorLeft_obj_congr rfl rfl rfl (heq_of_eq (eval_tri_nil t))))
      (heq_of_eq (eval_tri_nil t'))

end Words

/-- Whiskering on the left by an equality of objects does nothing. -/
theorem eqToHom_whiskerLeft_heq {A A' X : B} (e : A = A') {f g : A' ⟶ X} (α : f ⟶ g) :
    HEq (eqToHom e ◁ α) α := by
  subst e
  exact id_whiskerLeft_heq α

section Cells

variable {a b c p q p' : B} {t : M.tensorObj a b ⟶ p} {t' : M.tensorObj p c ⟶ q}
  {s : M.tensorObj b c ⟶ p'} {s' : M.tensorObj a p' ⟶ q}

/-- A 2-morphism from `[(012)3]` to `[0(123)]` as a cell. -/
noncomputable def toCell (α : assocLeft M t t' ⟶ assocRight M s s') : Cell (leftWord t t') (rightWord s s') :=
  eqToHom (eval_leftWord t t') ≫ α ≫ eqToHom (eval_rightWord s s').symm

/-- A 2-morphism from `[0(123)]` to `[(012)3]` as a cell. -/
noncomputable def toCell' (β : assocRight M s s' ⟶ assocLeft M t t') : Cell (rightWord s s') (leftWord t t') :=
  eqToHom (eval_rightWord s s') ≫ β ≫ eqToHom (eval_leftWord t t').symm

/-- A cell of a 2-morphism is that 2-morphism. -/
theorem toCell_heq (α : assocLeft M t t' ⟶ assocRight M s s') : HEq (toCell α) α :=
  eqToHom_conj_cell_heq _ _ _

/-- A cell of a 2-morphism in the opposite direction is that 2-morphism. -/
theorem toCell'_heq (β : assocRight M s s' ⟶ assocLeft M t t') : HEq (toCell' β) β :=
  eqToHom_conj_cell_heq _ _ _

end Cells

section Paths

variable {a b c d o₀₂ o₁₃ o₂₄ o₀₃ o₁₄ o₀₄ : B}
  (t₀₁₂ : M.tensorObj a b ⟶ o₀₂) (t₁₂₃ : M.tensorObj b c ⟶ o₁₃)
  (t₂₃₄ : M.tensorObj c d ⟶ o₂₄) (t₀₁₃ : M.tensorObj a o₁₃ ⟶ o₀₃)
  (t₀₂₃ : M.tensorObj o₀₂ c ⟶ o₀₃) (t₁₂₄ : M.tensorObj b o₂₄ ⟶ o₁₄)
  (t₁₃₄ : M.tensorObj o₁₃ d ⟶ o₁₄) (t₀₁₄ : M.tensorObj a o₁₄ ⟶ o₀₄)
  (t₀₂₄ : M.tensorObj o₀₂ o₂₄ ⟶ o₀₄) (t₀₃₄ : M.tensorObj o₀₃ d ⟶ o₀₄)

/-- The word `[((01)2)3)4]` of a 4-simplex. -/
noncomputable abbrev sourceWord : M.Word [a, b, c, d] [o₀₄] :=
  ((leftWord t₀₁₂ t₀₂₃).tensR [d]).append (tri t₀₃₄ [])

/-- The word `[0(1(2(34)))]` of a 4-simplex. -/
noncomputable abbrev targetWord : M.Word [a, b, c, d] [o₀₄] :=
  ((rightWord t₂₃₄ t₁₂₄).tensL [a]).append (tri t₀₁₄ [])

variable {t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄}

/-- The long side of the pentagon. -/
noncomputable def longPath (a₄ : Cell (leftWord t₀₁₂ t₀₂₃) (rightWord t₁₂₃ t₀₁₃))
    (a₂ : Cell (leftWord t₀₁₃ t₀₃₄) (rightWord t₁₃₄ t₀₁₄))
    (a₀ : Cell (leftWord t₁₂₃ t₁₃₄) (rightWord t₂₃₄ t₁₂₄)) :
    Cell (sourceWord t₀₁₂ t₀₂₃ t₀₃₄) (targetWord t₂₃₄ t₁₂₄ t₀₁₄) :=
  ((a₄.tensR [d]).post (tri t₀₃₄ []) :
      Cell (sourceWord t₀₁₂ t₀₂₃ t₀₃₄)
        (((rightWord t₁₂₃ t₀₁₃).tensR [d]).append (tri t₀₃₄ []))) ≫
    (a₂.pre ((tri t₁₂₃ [d]).tensL [a]) :
      Cell (((rightWord t₁₂₃ t₀₁₃).tensR [d]).append (tri t₀₃₄ []))
        (((tri t₁₂₃ [d]).tensL [a]).append (rightWord t₁₃₄ t₀₁₄))) ≫
    ((a₀.tensL [a]).post (tri t₀₁₄ []) :
      Cell (((tri t₁₂₃ [d]).tensL [a]).append (rightWord t₁₃₄ t₀₁₄))
        (targetWord t₂₃₄ t₁₂₄ t₀₁₄))

/-- The short side of the pentagon. -/
noncomputable def shortPath (a₁ : Cell (leftWord t₀₂₃ t₀₃₄) (rightWord t₂₃₄ t₀₂₄))
    (a₃ : Cell (leftWord t₀₁₂ t₀₂₄) (rightWord t₁₂₄ t₀₁₄)) :
    Cell (sourceWord t₀₁₂ t₀₂₃ t₀₃₄) (targetWord t₂₃₄ t₁₂₄ t₀₁₄) :=
  shortGen (p := tri t₀₁₂ []) (q := tri t₂₃₄ []) (F := tri t₀₂₄ [])
    (A := leftWord t₀₂₃ t₀₃₄) (C := rightWord t₁₂₄ t₀₁₄) a₁ a₃

/-- The short side of the pentagon, backwards. -/
noncomputable def shortPathBack (b₁ : Cell (rightWord t₂₃₄ t₀₂₄) (leftWord t₀₂₃ t₀₃₄))
    (b₃ : Cell (rightWord t₁₂₄ t₀₁₄) (leftWord t₀₁₂ t₀₂₄)) :
    Cell (targetWord t₂₃₄ t₁₂₄ t₀₁₄) (sourceWord t₀₁₂ t₀₂₃ t₀₃₄) :=
  shortGenBack (p := tri t₀₁₂ []) (q := tri t₂₃₄ []) (F' := tri t₀₂₄ [])
    (A := leftWord t₀₂₃ t₀₃₄) (C := rightWord t₁₂₄ t₀₁₄) b₁ b₃

end Paths

/-- The 2-morphisms between equal 1-morphisms correspond linearly. -/
theorem exists_heq_linearMap [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
    [∀ a b : B, Linear k (a ⟶ b)] {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') :
    ∃ L : (f ⟶ g) →ₗ[k] (f' ⟶ g'), ∀ α, HEq (L α) α := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨LinearMap.id, fun _ => HEq.rfl⟩

/-- Inverse interchangers of equal 1-morphisms are equal. -/
theorem interchange_inv_heq_congr {A A' X X' : B} {f f' : A ⟶ A'} {g g' : X ⟶ X'} (hf : HEq f f')
    (hg : HEq g g') : HEq (M.interchange f g).inv (M.interchange f' g').inv := by
  rw [eq_of_heq hf, eq_of_heq hg]

section Compose

variable {a b c d o₀₂ o₁₃ o₂₄ o₀₃ o₁₄ o₀₄ : B}
  {t₀₁₂ : M.tensorObj a b ⟶ o₀₂} {t₁₂₃ : M.tensorObj b c ⟶ o₁₃}
  {t₂₃₄ : M.tensorObj c d ⟶ o₂₄} {t₀₁₃ : M.tensorObj a o₁₃ ⟶ o₀₃}
  {t₀₂₃ : M.tensorObj o₀₂ c ⟶ o₀₃} {t₁₂₄ : M.tensorObj b o₂₄ ⟶ o₁₄}
  {t₁₃₄ : M.tensorObj o₁₃ d ⟶ o₁₄} {t₀₁₄ : M.tensorObj a o₁₄ ⟶ o₀₄}
  {t₀₂₄ : M.tensorObj o₀₂ o₂₄ ⟶ o₀₄} {t₀₃₄ : M.tensorObj o₀₃ d ⟶ o₀₄}

/-- The 1-morphism of `[((01)2)3)4]`. -/
theorem eval_sourceWord_heq (t₀₁₂ : M.tensorObj a b ⟶ o₀₂) (t₀₂₃ : M.tensorObj o₀₂ c ⟶ o₀₃)
    (t₀₃₄ : M.tensorObj o₀₃ d ⟶ o₀₄) :
    HEq (sourceWord t₀₁₂ t₀₂₃ t₀₃₄).eval (pentagonSource M t₀₁₂ t₀₂₃ t₀₃₄) :=
  (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b, c] [d]) rfl rfl
    ((eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃)))) (heq_of_eq (eval_tri_nil t₀₃₄)))

/-- The 1-morphism of `[0(1(2(34)))]`. -/
theorem eval_targetWord_heq (t₂₃₄ : M.tensorObj c d ⟶ o₂₄) (t₁₂₄ : M.tensorObj b o₂₄ ⟶ o₁₄)
    (t₀₁₄ : M.tensorObj a o₁₄ ⟶ o₀₄) :
    HEq (targetWord t₂₃₄ t₁₂₄ t₀₁₄).eval (eqToHom (pentagon_assoc M a b c d) ≫
      (M.tensorLeft a).obj (assocRight M t₂₃₄ t₁₂₄) ≫ t₀₁₄) :=
  ((eqToHom_comp_heq _ _).trans ((comp_heq_comp rfl rfl rfl
    ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_rightWord _ _)))).symm (heq_of_eq (eval_tri_nil t₀₁₄)).symm).trans
    (heq_of_eq (eval_append _ _).symm))).symm

/-- The long composite as a cell. -/
theorem composeLongPos_heq (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄) :
    HEq (composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀)
      (longPath (toCell a₄) (toCell a₂) (toCell a₀)) := by
  have hd := pentagon_assoc M a b c d
  have hS := eval_sourceWord_heq t₀₁₂ t₀₂₃ t₀₃₄
  have h₄ : HEq (((rightWord t₁₂₃ t₀₁₃).tensR [d]).append (tri t₀₃₄ [])).eval
      ((M.tensorRight d).obj (assocRight M t₁₂₃ t₀₁₃) ≫ t₀₃₄) :=
    (heq_of_eq (eval_append _ _)).trans (comp_heq_comp (M.tensorList_append [a, b, c] [d]) rfl rfl
      ((eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃)))) (heq_of_eq (eval_tri_nil t₀₃₄)))
  have hu : HEq ((tri t₁₂₃ [d]).tensL [a]).eval
      ((M.tensorRight d).obj ((M.tensorLeft a).obj t₁₂₃)) :=
    (eval_tensL_heq [a] _).trans ((M.tensorLeft_obj_congr rfl
      (M.tensorList_append [b, c] [d]) rfl (eval_tri_heq t₁₂₃ [d])).trans
      (M.tensorLeft_tensorRight_obj a d t₁₂₃))
  have e₂ : HEq (eqToHom (M.tensorObj_assoc a o₁₃ d) ≫ assocLeft M t₀₁₃ t₀₃₄)
      (leftWord t₀₁₃ t₀₃₄).eval :=
    (eqToHom_comp_heq _ _).trans (heq_of_eq (eval_leftWord _ _).symm)
  have e₂' : HEq (eqToHom (M.tensorObj_assoc a o₁₃ d) ≫ assocRight M t₁₃₄ t₀₁₄)
      (rightWord t₁₃₄ t₀₁₄).eval :=
    (eqToHom_comp_heq _ _).trans (heq_of_eq (eval_rightWord _ _).symm)
  have h₅ : HEq ((M.tensorRight d).obj ((M.tensorLeft a).obj t₁₂₃) ≫
      eqToHom (M.tensorObj_assoc a o₁₃ d) ≫ assocRight M t₁₃₄ t₀₁₄)
      (((tri t₁₂₃ [d]).tensL [a]).append (rightWord t₁₃₄ t₀₁₄)).eval :=
    (comp_heq_comp hd (M.tensorObj_assoc a o₁₃ d) rfl hu.symm (heq_of_eq
      (eval_rightWord t₁₃₄ t₀₁₄).symm |> (eqToHom_comp_heq _ _).trans)).trans
      (heq_of_eq (eval_append _ _).symm)
  unfold composeLongPos longPath
  refine comp_eqToHom_comp_heq hd rfl _ hS.symm h₄.symm (eval_targetWord_heq _ _ _).symm
    ((Cell.post_heq _ _).trans (whiskerRight_cell_heq (M.tensorList_append [a, b, c] [d]) rfl rfl
      ((eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃))))
      ((eval_tensR_heq _ _).trans (M.tensorRight_obj_congr rfl rfl rfl
        (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))))
      ((Cell.tensR_heq _ _).trans (M.tensorRight_map_congr rfl rfl rfl
        (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₃)) (heq_of_eq (eval_rightWord t₁₂₃ t₀₁₃))
        (toCell_heq a₄))) (heq_of_eq (eval_tri_nil t₀₃₄)))).symm ?_
  refine comp_eqToHom_comp_heq hd rfl _
    ((heq_of_eq (pentagon_eq₁ M t₁₂₃ t₀₁₃ t₀₃₄).symm).trans h₄.symm) h₅ (eval_targetWord_heq _ _ _).symm
    (HEq.trans (whiskerLeft_cell_heq hd (M.tensorObj_assoc a o₁₃ d) rfl hu.symm e₂ e₂'
      ((eqToHom_whiskerLeft_heq _ _).trans (toCell_heq a₂).symm)) (Cell.pre_heq _ _).symm) ?_
  exact ((eqToHom_whiskerLeft_heq _ _).trans (HEq.symm ((Cell.post_heq _ _).trans
      (whiskerRight_cell_heq rfl rfl rfl
        ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
          (heq_of_eq (eval_leftWord t₁₂₃ t₁₃₄))))
        ((eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
          (heq_of_eq (eval_rightWord t₂₃₄ t₁₂₄))))
        ((Cell.tensL_heq _ _).trans (M.tensorLeft_map_congr rfl rfl rfl
          (heq_of_eq (eval_leftWord t₁₂₃ t₁₃₄)) (heq_of_eq (eval_rightWord t₂₃₄ t₁₂₄))
          (toCell_heq a₀))) (heq_of_eq (eval_tri_nil t₀₁₄))))))

/-- The negative short composite as a cell. -/
theorem composeShortNeg_heq (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄) :
    HEq (composeShortNeg M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ b₁ b₃)
      (shortPathBack (toCell' b₁) (toCell' b₃)) := by
  have hd := pentagon_assoc M a b c d
  have hS := eval_sourceWord_heq t₀₁₂ t₀₂₃ t₀₃₄
  have hT := eval_targetWord_heq t₂₃₄ t₁₂₄ t₀₁₄
  have hp : HEq (((tri t₂₃₄ []).tensL [b]).tensL [a]).eval
      ((M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄)) :=
    (eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
      ((eval_tensL_heq [b] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_tri_nil t₂₃₄)))))
  have hv : HEq (tri t₀₁₂ [c, d]).eval ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂) :=
    eval_tri_heq t₀₁₂ [c, d]
  have hB := M.tensorList_append [a, b] [c, d]
  have h₇ : HEq (eqToHom hd ≫ (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫
      assocLeft M t₀₁₂ t₀₂₄)
      ((slideSource (tri t₀₁₂ []) (tri t₂₃₄ [])).append (tri t₀₂₄ [])).eval :=
    (eqToHom_comp_heq _ _).trans ((comp_heq_comp rfl rfl rfl hp.symm
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄).symm)).trans (heq_of_eq (eval_append _ _).symm))
  have hσ := (eval_slideSource_heq (tri t₀₁₂ []) (tri t₂₃₄ [])).trans
    (comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₂₃₄))) (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₀₁₂))))
  have hτ := (eval_slideTarget_heq (tri t₀₁₂ []) (tri t₂₃₄ [])).trans
    (comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₀₁₂))) (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₂₃₄))))
  have h₈ : HEq (eqToHom (pentagon_assoc' M a b c d) ≫
      ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂ ≫ (M.tensorLeft o₀₂).obj t₂₃₄) ≫ t₀₂₄)
      ((slideTarget (tri t₀₁₂ []) (tri t₂₃₄ [])).append (tri t₀₂₄ [])).eval :=
    (eqToHom_comp_heq _ _).trans ((comp_heq_comp hB.symm rfl rfl hτ.symm
      (heq_of_eq (eval_tri_nil t₀₂₄).symm)).trans (heq_of_eq (eval_append _ _).symm))
  unfold composeShortNeg shortPathBack shortGenBack
  refine (eqToHom_comp_cell_heq _ _).trans ?_
  refine comp_eqToHom_comp_heq hd rfl _
    ((heq_of_eq (pentagon_eq₃ M t₂₃₄ t₁₂₄ t₀₁₄).symm).trans hT.symm) h₇ hS.symm
    ((eqToHom_whiskerLeft_heq _ _).trans (HEq.trans (whiskerLeft_cell_heq rfl rfl rfl hp.symm
      (heq_of_eq (eval_rightWord t₁₂₄ t₀₁₄).symm) (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄).symm)
      (toCell'_heq b₃).symm) (Cell.pre_heq _ _).symm)) ?_
  refine comp_eqToHom_comp_heq hd rfl _
    ((heq_of_eq (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄).symm).trans h₇) h₈ hS.symm
    ((eqToHom_whiskerLeft_heq _ _).trans (HEq.symm ((Cell.post_heq _ _).trans
      (whiskerRight_cell_heq hB rfl rfl hσ hτ ((slide_heq _ _).trans
        (interchange_heq_congr rfl rfl rfl rfl (heq_of_eq (eval_tri_nil t₀₁₂))
          (heq_of_eq (eval_tri_nil t₂₃₄)))) (heq_of_eq (eval_tri_nil t₀₂₄)))))) ?_
  refine (comp_eqToHom_cell_heq _ _).trans ((eqToHom_whiskerLeft_heq _ _).trans
    (HEq.trans (whiskerLeft_cell_heq hB.symm rfl rfl hv.symm
      (heq_of_eq (eval_rightWord t₂₃₄ t₀₂₄).symm) (heq_of_eq (eval_leftWord t₀₂₃ t₀₃₄).symm)
      (toCell'_heq b₁).symm) (Cell.pre_heq _ _).symm))



/-- The positive short composite as a cell. -/
theorem composeShortPos_heq (a₁ : assocLeft M t₀₂₃ t₀₃₄ ⟶ assocRight M t₂₃₄ t₀₂₄)
    (a₃ : assocLeft M t₀₁₂ t₀₂₄ ⟶ assocRight M t₁₂₄ t₀₁₄) :
    HEq (composeShortPos M t₀₁₂ t₂₃₄ t₀₂₃ t₁₂₄ t₀₁₄ t₀₂₄ t₀₃₄ a₁ a₃)
      (shortPath (toCell a₁) (toCell a₃)) := by
  have hd := pentagon_assoc M a b c d
  have hS := eval_sourceWord_heq t₀₁₂ t₀₂₃ t₀₃₄
  have hT := eval_targetWord_heq t₂₃₄ t₁₂₄ t₀₁₄
  have hp : HEq (((tri t₂₃₄ []).tensL [b]).tensL [a]).eval
      ((M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄)) :=
    (eval_tensL_heq [a] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
      ((eval_tensL_heq [b] _).trans (M.tensorLeft_obj_congr rfl rfl rfl
        (heq_of_eq (eval_tri_nil t₂₃₄)))))
  have hv : HEq (tri t₀₁₂ [c, d]).eval ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂) :=
    eval_tri_heq t₀₁₂ [c, d]
  have hB := M.tensorList_append [a, b] [c, d]
  have h₇ : HEq (eqToHom hd ≫ (M.tensorLeft a).obj ((M.tensorLeft b).obj t₂₃₄) ≫
      assocLeft M t₀₁₂ t₀₂₄)
      ((slideSource (tri t₀₁₂ []) (tri t₂₃₄ [])).append (tri t₀₂₄ [])).eval :=
    (eqToHom_comp_heq _ _).trans ((comp_heq_comp rfl rfl rfl hp.symm
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄).symm)).trans (heq_of_eq (eval_append _ _).symm))
  have hσ := (eval_slideSource_heq (tri t₀₁₂ []) (tri t₂₃₄ [])).trans
    (comp_heq_comp rfl rfl rfl (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₂₃₄))) (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₀₁₂))))
  have hτ := (eval_slideTarget_heq (tri t₀₁₂ []) (tri t₂₃₄ [])).trans
    (comp_heq_comp rfl rfl rfl (M.tensorRight_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₀₁₂))) (M.tensorLeft_obj_congr rfl rfl rfl
      (heq_of_eq (eval_tri_nil t₂₃₄))))
  have h₈ : HEq (eqToHom (pentagon_assoc' M a b c d) ≫
      ((M.tensorRight (M.tensorObj c d)).obj t₀₁₂ ≫ (M.tensorLeft o₀₂).obj t₂₃₄) ≫ t₀₂₄)
      ((slideTarget (tri t₀₁₂ []) (tri t₂₃₄ [])).append (tri t₀₂₄ [])).eval :=
    (eqToHom_comp_heq _ _).trans ((comp_heq_comp hB.symm rfl rfl hτ.symm
      (heq_of_eq (eval_tri_nil t₀₂₄).symm)).trans (heq_of_eq (eval_append _ _).symm))
  unfold composeShortPos shortPath shortGen
  refine (eqToHom_comp_cell_heq _ _).trans ?_
  refine comp_eqToHom_comp_heq hd rfl _ ((heq_of_eq (pentagon_eq₆ M t₀₁₂ t₀₂₃ t₀₃₄)).trans hS.symm)
    ((heq_of_eq (pentagon_eq₅ M t₀₁₂ t₂₃₄ t₀₂₄).symm).trans h₈) hT.symm ?first ?_
  case first =>
    refine (eqToHom_whiskerLeft_heq _ _).trans (HEq.trans ?_ (Cell.cast_heq _ _ _).symm)
    exact HEq.trans (whiskerLeft_cell_heq hB.symm rfl rfl hv.symm
      (heq_of_eq (eval_leftWord t₀₂₃ t₀₃₄).symm) (heq_of_eq (eval_rightWord t₂₃₄ t₀₂₄).symm)
      (toCell_heq a₁).symm) (Cell.pre_heq _ _).symm
  refine comp_eqToHom_comp_heq hd rfl _
    h₈
    ((heq_of_eq (pentagon_eq₄ M t₀₁₂ t₂₃₄ t₀₂₄).symm).trans h₇) hT.symm
    ((eqToHom_whiskerLeft_heq _ _).trans (HEq.symm ((Cell.post_heq _ _).trans
      (whiskerRight_cell_heq hB rfl rfl hτ hσ ((unslide_heq _ _).trans
        (interchange_inv_heq_congr (heq_of_eq (eval_tri_nil t₀₁₂))
          (heq_of_eq (eval_tri_nil t₂₃₄)))) (heq_of_eq (eval_tri_nil t₀₂₄)))))) ?_
  refine (comp_eqToHom_cell_heq _ _).trans ((eqToHom_whiskerLeft_heq _ _).trans
    ((HEq.trans (whiskerLeft_cell_heq rfl rfl rfl hp.symm
      (heq_of_eq (eval_leftWord t₀₁₂ t₀₂₄).symm) (heq_of_eq (eval_rightWord t₁₂₄ t₀₁₄).symm)
      (toCell_heq a₃).symm) (Cell.pre_heq _ _).symm).trans (Cell.cast_heq _ _ _).symm))

end Compose

section Values

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P) {a b c d o₀₂ o₁₃ o₂₄ o₀₃ o₁₄ o₀₄ : B}
  {t₀₁₂ : M.tensorObj a b ⟶ o₀₂} {t₁₂₃ : M.tensorObj b c ⟶ o₁₃}
  {t₂₃₄ : M.tensorObj c d ⟶ o₂₄} {t₀₁₃ : M.tensorObj a o₁₃ ⟶ o₀₃}
  {t₀₂₃ : M.tensorObj o₀₂ c ⟶ o₀₃} {t₁₂₄ : M.tensorObj b o₂₄ ⟶ o₁₄}
  {t₁₃₄ : M.tensorObj o₁₃ d ⟶ o₁₄} {t₀₁₄ : M.tensorObj a o₁₄ ⟶ o₀₄}
  {t₀₂₄ : M.tensorObj o₀₂ o₂₄ ⟶ o₀₄} {t₀₃₄ : M.tensorObj o₀₃ d ⟶ o₀₄}

/-- The positive 10j symbol is the trace of the long side and the short side backwards. -/
theorem posValue_eq_cellTrace (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (b₃ : assocRight M t₁₂₄ t₀₁₄ ⟶ assocLeft M t₀₁₂ t₀₂₄)
    (b₁ : assocRight M t₂₃₄ t₀₂₄ ⟶ assocLeft M t₀₂₃ t₀₃₄) :
    posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₂₄ t₀₃₄ a₄ a₂ a₀ b₃ b₁ =
      cellTrace h S (longPath (toCell a₄) (toCell a₂) (toCell a₀) ≫
        shortPathBack (toCell' b₁) (toCell' b₃)) := by
  rw [posValue_eq_tracePairing]
  exact congrArg h.endUnitEquiv (backTrace_congr S (pentagon_assoc M a b c d) rfl
    (eval_sourceWord_heq _ _ _).symm (comp_cell_heq (pentagon_assoc M a b c d) rfl
      (eval_sourceWord_heq _ _ _).symm (eval_targetWord_heq _ _ _).symm
      (eval_sourceWord_heq _ _ _).symm (composeLongPos_heq a₄ a₂ a₀)
      (composeShortNeg_heq b₁ b₃)))

/-- **Contraction along the short side, for cells**: against any linear form on the cells from
`[((01)2)3)4]` to `[0(1(2(34)))]`, the positive symbols give that form on the long side. -/
theorem sum_posValue_mul_cell (R : HomFamily (M.tensorObj o₀₂ o₂₄) o₀₄)
    (a₄ : assocLeft M t₀₁₂ t₀₂₃ ⟶ assocRight M t₁₂₃ t₀₁₃)
    (a₂ : assocLeft M t₀₁₃ t₀₃₄ ⟶ assocRight M t₁₃₄ t₀₁₄)
    (a₀ : assocLeft M t₁₂₃ t₁₃₄ ⟶ assocRight M t₂₃₄ t₁₂₄)
    (Φ : Cell (sourceWord t₀₁₂ t₀₂₃ t₀₃₄) (targetWord t₂₃₄ t₁₂₄ t₀₁₄) →ₗ[k] k) :
    ∑ i, h.dim S (R.hom i) *
      contraction h S (assocLeft M t₀₂₃ t₀₃₄) (assocRight M t₂₃₄ (R.hom i)) (fun e₁ d₁ =>
        contraction h S (assocLeft M t₀₁₂ (R.hom i)) (assocRight M t₁₂₄ t₀₁₄) fun e₃ d₃ =>
          posValue h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ (R.hom i) t₀₃₄ a₄ a₂ a₀ d₃ d₁ *
            Φ (shortPath (toCell e₁) (toCell e₃))) =
      Φ (longPath (toCell a₄) (toCell a₂) (toCell a₀)) := by
  obtain ⟨L, hL⟩ := exists_heq_linearMap (k := k) (pentagon_assoc M a b c d) rfl
    (eval_sourceWord_heq t₀₁₂ t₀₂₃ t₀₃₄).symm (eval_targetWord_heq t₂₃₄ t₁₂₄ t₀₁₄).symm
  rw [show Φ (longPath (toCell a₄) (toCell a₂) (toCell a₀)) = (Φ.comp L)
    (composeLongPos M t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ a₄ a₂ a₀) from
    congrArg Φ (eq_of_heq ((composeLongPos_heq a₄ a₂ a₀).symm.trans (hL _).symm)),
    ← sum_posValue_mul h S t₀₁₂ t₁₂₃ t₂₃₄ t₀₁₃ t₀₂₃ t₁₂₄ t₁₃₄ t₀₁₄ t₀₃₄ R a₄ a₂ a₀ (Φ.comp L)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [contraction]
  refine congrArg _ (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_)
  refine congrArg _ (congrArg Φ (eq_of_heq ?_))
  exact (composeShortPos_heq _ _).symm.trans (hL _).symm

end Values

end DouglasReutter.Moves
