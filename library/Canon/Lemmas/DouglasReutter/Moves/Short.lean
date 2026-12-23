/-
Composites of two cells along the slide of two words.
-/
import Canon.Lemmas.Bicategory.Semistrict.Word.Slide
import Canon.Lemmas.DouglasReutter.Pentagon.ShortSide

/-!
# Composites along a slide

For words `p` and `q` on neighbouring lists, a cell into `q` followed by a word `F`, the inverse
slide of `p` and `q`, and a cell out of `p` followed by `F` compose, as do two cells in the
opposite directions and the slide.  The traces of such pairs are those of the short side of the
pentagon (Lemma 4.3.7 of Douglas and Reutter), for words of any length.

* `DouglasReutter.Moves.shortGen`, `DouglasReutter.Moves.shortGenBack`: the two composites.
* `DouglasReutter.Moves.cellTrace`: the trace of a cell, as a scalar.
* `DouglasReutter.Moves.dim_mul_cellTrace_shortGen`,
  `DouglasReutter.Moves.cellTrace_shortGen_eq_zero`: the traces of their composites.
-/

namespace DouglasReutter.Moves

open CategoryTheory Bicategory SemistrictMonoidal Word

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {a b c d z : List B} {p : M.Word a c} {q : M.Word b d} {A : M.Word (c ++ b) z}
  {C : M.Word (a ++ d) z} {F F' : M.Word (c ++ d) z}

/-- The composite along the inverse slide. -/
noncomputable def shortGen (x : Cell A ((q.tensL c).append F)) (y : Cell ((p.tensR d).append F) C) :
    Cell ((p.tensR b).append A) ((q.tensL a).append C) :=
  (x.pre (p.tensR b)).cast rfl (append_assoc _ _ _).symm ≫
    (unslide p q).post F ≫ (y.pre (q.tensL a)).cast (append_assoc _ _ _).symm rfl

/-- The composite along the slide. -/
noncomputable def shortGenBack (x : Cell ((q.tensL c).append F') A) (y : Cell C ((p.tensR d).append F')) :
    Cell ((q.tensL a).append C) ((p.tensR b).append A) :=
  (y.pre (q.tensL a)).cast rfl (append_assoc _ _ _).symm ≫
    (slide p q).post F' ≫ (x.pre (p.tensR b)).cast (append_assoc _ _ _).symm rfl

/-- An inverse slide is the inverse interchanger. -/
theorem unslide_heq (p : M.Word a c) (q : M.Word b d) :
    HEq (unslide p q) (M.interchange p.eval q.eval).inv := by
  simp only [unslide, slideIso, Iso.trans_inv, Category.assoc, eqToIso.inv,
    Functor.mapIso_inv]
  exact (eqToHom_conj_cell_heq _ _ _).trans (homCast_map _ _ _)

omit [Bicategory.Strict B] in
/-- A 2-morphism can be read along equalities of objects and of 1-morphisms. -/
theorem exists_heq_cell {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    {f' g' : X' ⟶ Y'} (hf : HEq f f') (hg : HEq g g') (α : f ⟶ g) :
    ∃ α' : f' ⟶ g', HEq α' α := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  exact ⟨α, HEq.rfl⟩

omit [Bicategory.Strict B] in
/-- A trailing equality between two composable 2-morphisms may be dropped. -/
theorem comp_eqToHom_comp_heq {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g g₁ i : X ⟶ Y}
    {f' g' i' : X' ⟶ Y'} (e : g = g₁) (hf : HEq f f') (hg : HEq g g') (hi : HEq i i')
    {α : f ⟶ g} {β : g₁ ⟶ i} {α' : f' ⟶ g'} {β' : g' ⟶ i'} (hα : HEq α α') (hβ : HEq β β') :
    HEq (α ≫ eqToHom e ≫ β) (α' ≫ β') := by
  subst e
  rw [eqToHom_refl, Category.id_comp]
  exact comp_cell_heq hX hY hf hg hi hα hβ

section Cross

variable {A' : M.tensorObj (M.tensorList c) (M.tensorList b) ⟶ M.tensorList z}
  {C' : M.tensorObj (M.tensorList a) (M.tensorList d) ⟶ M.tensorList z}
  {g : M.tensorObj (M.tensorList c) (M.tensorList d) ⟶ M.tensorList z}

/-- The composite along the inverse slide is the composite along the interchanger. -/
theorem shortGen_heq (hA : HEq A' A.eval) (hC : HEq C' C.eval) (hg : HEq g F.eval)
    {x : Cell A ((q.tensL c).append F)} {y : Cell ((p.tensR d).append F) C}
    {x' : A' ⟶ (M.tensorLeft (M.tensorList c)).obj q.eval ≫ g}
    {y' : (M.tensorRight (M.tensorList d)).obj p.eval ≫ g ⟶ C'} (hx : HEq x' x) (hy : HEq y' y) :
    HEq (shortGen x y) (crossPos (M.interchange p.eval q.eval) x' y') := by
  have hab := M.tensorList_append a b
  have hcb := M.tensorList_append c b
  have had := M.tensorList_append a d
  have hcd := M.tensorList_append c d
  have hpb := p.eval_tensR_heq b
  have hqa := q.eval_tensL_heq a
  have hs := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp hab hcd rfl (eval_slideTarget_heq p q) hg.symm)
  have ht := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp hab hcd rfl (eval_slideSource_heq p q) hg.symm)
  have hqF := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp hcb hcd rfl (q.eval_tensL_heq c) hg.symm)
  have hpF := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp had hcd rfl (p.eval_tensR_heq d) hg.symm)
  have hsrc := (heq_of_eq (eval_append _ A)).trans (comp_heq_comp hab hcb rfl hpb hA.symm)
  have htgt := (heq_of_eq (eval_append _ C)).trans (comp_heq_comp hab had rfl hqa hC.symm)
  have hsA : HEq ((M.tensorRight (M.tensorList b)).obj p.eval ≫
      (M.tensorLeft (M.tensorList c)).obj q.eval ≫ g)
      ((slideTarget p q).append F).eval :=
    (heq_of_eq (Strict.assoc _ _ _).symm).trans hs.symm
  have htC : HEq (((M.tensorLeft (M.tensorList a)).obj q.eval ≫
      (M.tensorRight (M.tensorList d)).obj p.eval) ≫ g)
      ((slideSource p q).append F).eval := ht.symm
  refine HEq.symm ?_
  simp [crossPos, bicategoricalComp, Strict.associator_eqToIso]
  show HEq _ ((x.pre (p.tensR b)).cast rfl (append_assoc _ _ _).symm ≫
    (unslide p q).post F ≫ (y.pre (q.tensL a)).cast (append_assoc _ _ _).symm rfl)
  refine comp_eqToHom_comp_heq hab.symm rfl _ hsrc.symm hsA htgt.symm
    ((HEq.trans (whiskerLeft_cell_heq hab.symm hcb.symm rfl hpb.symm hA hqF.symm hx)
      (Cell.pre_heq _ _).symm).trans (Cell.cast_heq _ _ _).symm) ?_
  refine comp_eqToHom_comp_heq hab.symm rfl _ hs.symm htC htgt.symm
    ((whiskerRight_cell_heq hab.symm hcd.symm rfl (eval_slideTarget_heq p q).symm
      (eval_slideSource_heq p q).symm (unslide_heq p q).symm hg).trans (Cell.post_heq _ _).symm) ?_
  exact (HEq.trans (whiskerLeft_cell_heq hab.symm had.symm rfl hqa.symm hpF.symm hC hy)
    (Cell.pre_heq _ _).symm).trans (Cell.cast_heq _ _ _).symm

/-- The composite along the slide is the composite along the interchanger. -/
theorem shortGenBack_heq (hA : HEq A' A.eval) (hC : HEq C' C.eval) (hg : HEq g F'.eval)
    {x : Cell ((q.tensL c).append F') A} {y : Cell C ((p.tensR d).append F')}
    {x' : (M.tensorLeft (M.tensorList c)).obj q.eval ≫ g ⟶ A'}
    {y' : C' ⟶ (M.tensorRight (M.tensorList d)).obj p.eval ≫ g} (hx : HEq x' x) (hy : HEq y' y) :
    HEq (shortGenBack x y) (crossNeg (M.interchange p.eval q.eval) x' y') := by
  have hab := M.tensorList_append a b
  have hcb := M.tensorList_append c b
  have had := M.tensorList_append a d
  have hcd := M.tensorList_append c d
  have hpb := p.eval_tensR_heq b
  have hqa := q.eval_tensL_heq a
  have hs := (heq_of_eq (eval_append _ F')).trans
    (comp_heq_comp hab hcd rfl (eval_slideTarget_heq p q) hg.symm)
  have ht := (heq_of_eq (eval_append _ F')).trans
    (comp_heq_comp hab hcd rfl (eval_slideSource_heq p q) hg.symm)
  have hqF := (heq_of_eq (eval_append _ F')).trans
    (comp_heq_comp hcb hcd rfl (q.eval_tensL_heq c) hg.symm)
  have hpF := (heq_of_eq (eval_append _ F')).trans
    (comp_heq_comp had hcd rfl (p.eval_tensR_heq d) hg.symm)
  have hsrc := (heq_of_eq (eval_append _ A)).trans (comp_heq_comp hab hcb rfl hpb hA.symm)
  have htgt := (heq_of_eq (eval_append _ C)).trans (comp_heq_comp hab had rfl hqa hC.symm)
  have htC : HEq ((M.tensorLeft (M.tensorList a)).obj q.eval ≫
      (M.tensorRight (M.tensorList d)).obj p.eval ≫ g)
      ((slideSource p q).append F').eval :=
    (heq_of_eq (Strict.assoc _ _ _).symm).trans ht.symm
  refine HEq.symm ?_
  simp [crossNeg, bicategoricalComp, Strict.associator_eqToIso]
  show HEq _ ((y.pre (q.tensL a)).cast rfl (append_assoc _ _ _).symm ≫
    (slide p q).post F' ≫ (x.pre (p.tensR b)).cast (append_assoc _ _ _).symm rfl)
  refine comp_eqToHom_comp_heq hab.symm rfl _ htgt.symm htC hsrc.symm
    ((HEq.trans (whiskerLeft_cell_heq hab.symm had.symm rfl hqa.symm hC hpF.symm hy)
      (Cell.pre_heq _ _).symm).trans (Cell.cast_heq _ _ _).symm) ?_
  refine comp_eqToHom_comp_heq hab.symm rfl _ ht.symm hs.symm hsrc.symm
    ((whiskerRight_cell_heq hab.symm hcd.symm rfl (eval_slideSource_heq p q).symm
      (eval_slideTarget_heq p q).symm (slide_heq p q).symm hg).trans (Cell.post_heq _ _).symm) ?_
  exact (HEq.trans (whiskerLeft_cell_heq hab.symm hcb.symm rfl hpb.symm hqF.symm hA hx)
    (Cell.pre_heq _ _).symm).trans (Cell.cast_heq _ _ _).symm

end Cross

/-- An isomorphism of transported 1-morphisms gives one of the 1-morphisms. -/
def isoOfHomCast {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f g : X ⟶ Y}
    (e : (homCast hX hY).obj f ≅ (homCast hX hY).obj g) : f ≅ g := by
  subst hX hY
  exact e

variable [∀ a b : B, Preadditive (a ⟶ b)] {k : Type w'} [Field k]
  [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k] (h : M.IsPrefusion k) {P : M.PlanarPivotal}
  (S : Pivotal P)

/-- The trace of a cell, as a scalar. -/
noncomputable def cellTrace {x y : List B} {w : M.Word x y} (α : Cell w w) : k :=
  h.endUnitEquiv (S.backTrace α)

omit [∀ a b : B, Preadditive (a ⟶ b)] in
/-- Equal 2-endomorphisms along equalities of objects have equal traces. -/
theorem backTrace_congr {X Y X' Y' : B} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y} {g : X' ⟶ Y'}
    (hf : HEq f g) {α : f ⟶ f} {β : g ⟶ g} (hα : HEq α β) : S.backTrace α = S.backTrace β := by
  subst hX hY
  obtain rfl := eq_of_heq hf
  rw [eq_of_heq hα]

omit [Bicategory.Strict B] in
/-- Simplicity along equalities of objects. -/
theorem simple_homCast {X Y X' Y' : B} (hX : X = X')
    (hY : Y = Y') (f : X ⟶ Y) [Simple f] : Simple ((homCast hX hY).obj f) := by
  subst hX hY
  assumption

include h in
/-- **Composites through one simple word** have the product of the two traces, divided by its
dimension, as trace. -/
theorem dim_mul_cellTrace_shortGen [Simple F.eval] (x : Cell A ((q.tensL c).append F))
    (y : Cell ((p.tensR d).append F) C) (x' : Cell ((q.tensL c).append F) A)
    (y' : Cell C ((p.tensR d).append F)) :
    h.dim S F.eval * cellTrace h S (shortGen x y ≫ shortGenBack x' y') =
      cellTrace h S (x ≫ x') * cellTrace h S (y ≫ y') := by
  have hab := M.tensorList_append a b
  have hcb := M.tensorList_append c b
  have had := M.tensorList_append a d
  have hcd := M.tensorList_append c d
  let A₁ := (homCast hcb rfl).obj A.eval
  let C₁ := (homCast had rfl).obj C.eval
  let g := (homCast hcd rfl).obj F.eval
  have : Simple g := simple_homCast hcd rfl F.eval
  have hA : HEq A₁ A.eval := homCast_obj _ _ _
  have hC : HEq C₁ C.eval := homCast_obj _ _ _
  have hg : HEq g F.eval := homCast_obj _ _ _
  have hqF := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp hcb hcd rfl (q.eval_tensL_heq c) hg.symm)
  have hpF := (heq_of_eq (eval_append _ F)).trans
    (comp_heq_comp had hcd rfl (p.eval_tensR_heq d) hg.symm)
  obtain ⟨x₁, hx⟩ := exists_heq_cell hcb rfl hA.symm hqF x
  obtain ⟨y₁, hy⟩ := exists_heq_cell had rfl hpF hC.symm y
  obtain ⟨x₂, hx'⟩ := exists_heq_cell hcb rfl hqF hA.symm x'
  obtain ⟨y₂, hy'⟩ := exists_heq_cell had rfl hC.symm hpF y'
  have key := dim_mul_backTrace_crossPos_comp_crossNeg h p.eval q.eval S x₁ y₁ x₂ y₂
  have hsrc := (heq_of_eq (eval_append _ A)).trans
    (comp_heq_comp hab hcb rfl (p.eval_tensR_heq b) hA.symm)
  have htgt := (heq_of_eq (eval_append _ C)).trans
    (comp_heq_comp hab had rfl (q.eval_tensL_heq a) hC.symm)
  have hd : h.dim S F.eval = h.dim S g := congrArg h.endUnitEquiv
    (backTrace_congr S hcd rfl hg.symm (id_cell_heq hcd rfl hg.symm))
  rw [hd]
  simp only [cellTrace]
  rw [backTrace_congr S hab rfl hsrc (comp_cell_heq hab rfl hsrc htgt hsrc
      (shortGen_heq hA hC hg hx hy) (shortGenBack_heq hA hC hg hx' hy')),
    backTrace_congr S hcb rfl hA.symm (comp_cell_heq hcb rfl hA.symm hqF hA.symm hx.symm hx'.symm),
    backTrace_congr S had rfl hpF (comp_cell_heq had rfl hpF hC.symm hpF hy.symm hy'.symm)]
  exact key

include h in
/-- **Composites through non-isomorphic simple words** have trace zero. -/
theorem cellTrace_shortGen_eq_zero [Simple F.eval] [Simple F'.eval]
    (hne : IsEmpty (F.eval ≅ F'.eval)) (x : Cell A ((q.tensL c).append F))
    (y : Cell ((p.tensR d).append F) C) (x' : Cell ((q.tensL c).append F') A)
    (y' : Cell C ((p.tensR d).append F')) :
    cellTrace h S (shortGen x y ≫ shortGenBack x' y') = 0 := by
  have hab := M.tensorList_append a b
  have hcb := M.tensorList_append c b
  have had := M.tensorList_append a d
  have hcd := M.tensorList_append c d
  have : Simple ((homCast hcd rfl).obj F.eval) := simple_homCast hcd rfl F.eval
  have : Simple ((homCast hcd rfl).obj F'.eval) := simple_homCast hcd rfl F'.eval
  have hA : HEq ((homCast hcb rfl).obj A.eval) A.eval := homCast_obj _ _ _
  have hC : HEq ((homCast had rfl).obj C.eval) C.eval := homCast_obj _ _ _
  have hg : ∀ G : M.Word (c ++ d) z, HEq ((homCast hcd rfl).obj G.eval) G.eval :=
    fun G => homCast_obj _ _ _
  have hqF := fun G : M.Word (c ++ d) z => (heq_of_eq (eval_append _ G)).trans
    (comp_heq_comp hcb hcd rfl (q.eval_tensL_heq c) (hg G).symm)
  have hpF := fun G : M.Word (c ++ d) z => (heq_of_eq (eval_append _ G)).trans
    (comp_heq_comp had hcd rfl (p.eval_tensR_heq d) (hg G).symm)
  obtain ⟨x₁, hx⟩ := exists_heq_cell hcb rfl hA.symm (hqF F) x
  obtain ⟨y₁, hy⟩ := exists_heq_cell had rfl (hpF F) hC.symm y
  obtain ⟨x₂, hx'⟩ := exists_heq_cell hcb rfl (hqF F') hA.symm x'
  obtain ⟨y₂, hy'⟩ := exists_heq_cell had rfl hC.symm (hpF F') y'
  have key := backTrace_crossPos_comp_crossNeg_eq_zero h p.eval q.eval S
    ⟨fun e => hne.false (isoOfHomCast hcd rfl e)⟩ x₁ y₁ x₂ y₂
  have hsrc := (heq_of_eq (eval_append _ A)).trans
    (comp_heq_comp hab hcb rfl (p.eval_tensR_heq b) hA.symm)
  have htgt := (heq_of_eq (eval_append _ C)).trans
    (comp_heq_comp hab had rfl (q.eval_tensL_heq a) hC.symm)
  simp only [cellTrace]
  rw [backTrace_congr S hab rfl hsrc (comp_cell_heq hab rfl hsrc htgt hsrc
      (shortGen_heq hA hC (hg F) hx hy) (shortGenBack_heq hA hC (hg F') hx' hy'))]
  exact key

end DouglasReutter.Moves
