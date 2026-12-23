import Canon.CategoryTheory.Bicategory.Monoidal.Spherical.Pairing
import Canon.Lemmas.Bicategory.Semistrict.PlanarTrace
import Canon.Lemmas.Bicategory.Semistrict.Word.Cell

/-!
# The chosen adjunctions as cells

When the chosen adjoint of the 1-morphism of a word `p` is the 1-morphism of a word `p'`, the
chosen unit and counit are cells between the concatenations and the empty words.

## Main definitions

* `CategoryTheory.Bicategory.SemistrictMonoidal.Word.IsDual`: the relation of two such words.
* `Word.IsDual.unit`, `Word.IsDual.counit`: the cells.
-/

noncomputable section

namespace CategoryTheory.Bicategory

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

/-- The chosen adjoint of the identity of an equality of objects is that of the inverse
equality. -/
theorem PlanarPivotal.dual_eqToHom (P : PlanarPivotal B) {a b : B} (h : a = b) :
    P.dual (eqToHom h) = eqToHom h.symm := by
  subst h
  exact P.dual_id a

/-- The chosen adjoints of equal 1-morphisms are equal. -/
theorem PlanarPivotal.dual_heq (P : PlanarPivotal B) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') : HEq (P.dual f) (P.dual f') := by
  subst ha hb
  rw [eq_of_heq hf]

/-- The chosen units of equal 1-morphisms are equal. -/
theorem PlanarPivotal.unit_heq (P : PlanarPivotal B) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (P.adj f).unit (P.adj f').unit := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

/-- The chosen counits of equal 1-morphisms are equal. -/
theorem PlanarPivotal.counit_heq (P : PlanarPivotal B) {a b a' b' : B} (ha : a = a') (hb : b = b')
    {f : a ⟶ b} {f' : a' ⟶ b'} (hf : HEq f f') :
    HEq (P.adj f).counit (P.adj f').counit := by
  subst ha hb
  obtain rfl := eq_of_heq hf
  rfl

/-- The unit law of a 2-morphism `α : f ⟶ g` and its mate, for the chosen adjunctions of the
chosen adjoints. -/
theorem PlanarPivotal.unit_comp_conjugate (P : PlanarPivotal B) {a b : B} {f g : a ⟶ b}
    (α : f ⟶ g) :
    (P.adj (P.dual f)).unit ≫
        P.dual f ◁ (eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm) =
      (P.adj (P.dual g)).unit ≫
        conjugateEquiv (P.adj g) (P.adj f) α ▷ P.dual (P.dual g) := by
  have hρ : conjugateEquiv (P.adj (P.dual f)) (P.adj (P.dual g))
      (conjugateEquiv (P.adj g) (P.adj f) α) =
        eqToHom (P.dual_dual f) ≫ α ≫ eqToHom (P.dual_dual g).symm := by
    rw [P.mate_eq α, Equiv.apply_symm_apply]
  rw [← hρ]
  exact unit_comp_whiskerLeft_conjugateEquiv _ _ _

namespace SemistrictMonoidal.Word

variable [Bicategory.Strict B] {M : SemistrictMonoidal B} (P : M.PlanarPivotal)
  {x y z : List B}

/-- The chosen adjoint of the 1-morphism of the word `p` is that of the word `p'`. -/
def IsDual (p : M.Word x z) (p' : M.Word z x) : Prop :=
  P.dual p.eval = p'.eval

variable {P}

/-- The relation is symmetric. -/
theorem IsDual.symm {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') : IsDual P p' p :=
  (congrArg P.dual h).symm.trans (P.dual_dual _)

/-- The empty word is its own dual. -/
theorem IsDual.nil (x : List B) : IsDual P (Word.nil x) (Word.nil x) :=
  P.dual_id _

/-- Duals concatenate in the opposite order. -/
theorem IsDual.append {p : M.Word x y} {p' : M.Word y x} {q : M.Word y z} {q' : M.Word z y}
    (hp : IsDual P p p') (hq : IsDual P q q') : IsDual P (p.append q) (q'.append p') := by
  unfold IsDual at *
  rw [eval_append, eval_append, P.dual_comp, hp, hq]

/-- Tensoring preserves duals. -/
theorem IsDual.tens {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') (l r : List B) :
    IsDual P (p.tens l r) (p'.tens l r) := by
  unfold IsDual at *
  rw [eval_tens, eval_tens]
  refine eq_of_heq ((P.toPlanarPivotal.dual_heq (M.tensorList_append₃ l x r).symm
    (M.tensorList_append₃ l z r).symm (M.tensorBetween_obj l r p.eval)).trans ?_)
  rw [P.dual_tensorLeft, P.dual_tensorRight, h]
  exact (M.tensorBetween_obj l r p'.eval).symm

/-- Words with equal 1-morphisms have the same duals. -/
theorem IsDual.congr {p q : M.Word x z} {p' q' : M.Word z x} (h : IsDual P p p')
    (hp : p.eval = q.eval) (hp' : p'.eval = q'.eval) : IsDual P q q' :=
  (congrArg P.dual hp).symm.trans (h.trans hp')

/-- The chosen unit, as a cell. -/
def IsDual.unit {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    Cell (Word.nil x) (p.append p') :=
  (P.adj p.eval).unit ≫ eqToHom ((congrArg (p.eval ≫ ·) h).trans (eval_append p p').symm)

/-- The chosen counit, as a cell. -/
def IsDual.counit {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    Cell (p'.append p) (Word.nil z) :=
  eqToHom ((eval_append p' p).trans (congrArg (· ≫ p.eval) h).symm) ≫ (P.adj p.eval).counit

/-- The 2-morphism of the unit cell is the chosen unit. -/
theorem IsDual.unit_heq {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    HEq h.unit (P.adj p.eval).unit :=
  comp_eqToHom_cell_heq _ _

/-- The 2-morphism of the counit cell is the chosen counit. -/
theorem IsDual.counit_heq {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    HEq h.counit (P.adj p.eval).counit :=
  eqToHom_comp_cell_heq _ _

/-- The zigzag of a unit and a counit cell on the first word. -/
theorem IsDual.zigzag_left {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    HEq ((h.unit.post p).cast rfl (append_assoc p p' p) ≫ h.counit.pre p)
      (𝟙 p.eval) := by
  have hz := (P.adj p.eval).left_triangle
  simp [leftZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso] at hz
  have e : (p.eval ≫ P.dual p.eval) ≫ p.eval = p.eval ≫ P.dual p.eval ≫ p.eval :=
    Strict.assoc _ _ _
  refine HEq.trans (b := (P.adj p.eval).unit ▷ p.eval ≫ eqToHom e ≫
    p.eval ◁ (P.adj p.eval).counit) ?_ ?_
  · refine comp_cell_heq rfl rfl (heq_of_eq ((eval_append _ _).trans (by rw [eval_nil]))) ?_ ?_
      ((Cell.cast_heq _ _ _).trans ((Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl
        HEq.rfl ?_ h.unit_heq HEq.rfl))) ?_
    · rw [eval_append, eval_append, ← h]
      exact heq_of_eq (Strict.assoc _ _ _).symm
    · rw [eval_append, eval_nil]
    · rw [eval_append, ← h]
    · refine ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq rfl rfl rfl HEq.rfl ?_ HEq.rfl
        h.counit_heq)).trans (eqToHom_comp_cell_heq e _).symm
      rw [eval_append, ← h]
  · rw [hz]
    exact eqToHom_cell_heq rfl rfl _ (heq_of_eq (Strict.id_comp p.eval))

/-- The zigzag of a unit and a counit cell on the second word. -/
theorem IsDual.zigzag_right {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p') :
    HEq ((h.unit.pre p').cast rfl (append_assoc p' p p').symm ≫ h.counit.post p')
      (𝟙 p'.eval) := by
  have hz := (P.adj p.eval).right_triangle
  simp [rightZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    Strict.rightUnitor_eqToIso] at hz
  have e : P.dual p.eval ≫ p.eval ≫ P.dual p.eval = (P.dual p.eval ≫ p.eval) ≫ P.dual p.eval :=
    (Strict.assoc _ _ _).symm
  refine HEq.trans (b := P.dual p.eval ◁ (P.adj p.eval).unit ≫ eqToHom e ≫
    (P.adj p.eval).counit ▷ P.dual p.eval) ?_ ?_
  · refine comp_cell_heq rfl rfl (heq_of_eq ((eval_append _ _).trans (by rw [eval_nil, ← h]))) ?_ ?_
      ((Cell.cast_heq _ _ _).trans ((Cell.pre_heq _ _).trans (whiskerLeft_cell_heq rfl rfl rfl
        (heq_of_eq (Eq.symm h)) HEq.rfl ?_ h.unit_heq))) ?_
    · rw [eval_append, eval_append, ← h]
      exact heq_of_eq (Strict.assoc _ _ _)
    · rw [eval_append, eval_nil, ← h]
    · rw [eval_append, ← h]
    · refine ((Cell.post_heq _ _).trans (whiskerRight_cell_heq rfl rfl rfl ?_ HEq.rfl
        h.counit_heq (heq_of_eq (Eq.symm h)))).trans (eqToHom_comp_cell_heq e _).symm
      rw [eval_append, ← h]
  · rw [hz]
    exact eqToHom_cell_heq rfl rfl _ (by
      rw [← h]
      exact heq_of_eq (Strict.comp_id _))

/-- The right planar trace, as a composite of cells. -/
theorem IsDual.rightTrace_heq {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p')
    (α : Cell p p) :
    HEq (P.rightTrace α) (h.symm.unit ≫ α.pre p' ≫ h.counit) := by
  have hd : HEq (P.dual p.eval) p'.eval := heq_of_eq h
  rw [Bicategory.PlanarPivotal.rightTrace_eq_loopTrace, loopTrace,
    Bicategory.PlanarPivotal.unitL]
  refine comp_cell_heq rfl rfl (heq_of_eq (eval_nil z).symm) ?_ (heq_of_eq (eval_nil z).symm)
    ((comp_eqToHom_cell_heq _ _).trans ((P.toPlanarPivotal.unit_heq rfl rfl hd).trans
      (IsDual.unit_heq h.symm).symm)) ?_
  · exact (comp_heq_comp rfl rfl rfl hd HEq.rfl).trans (heq_of_eq (eval_append p' p).symm)
  · exact comp_cell_heq rfl rfl
      ((comp_heq_comp rfl rfl rfl hd HEq.rfl).trans (heq_of_eq (eval_append p' p).symm))
      ((comp_heq_comp rfl rfl rfl hd HEq.rfl).trans (heq_of_eq (eval_append p' p).symm))
      (heq_of_eq (eval_nil z).symm)
      ((whiskerLeft_cell_heq rfl rfl rfl hd HEq.rfl HEq.rfl HEq.rfl).trans
        (Cell.pre_heq _ _).symm)
      h.counit_heq.symm

/-- The left planar trace, as a composite of cells. -/
theorem IsDual.leftTrace_heq {p : M.Word x z} {p' : M.Word z x} (h : IsDual P p p')
    (α : Cell p p) :
    HEq (P.leftTrace α) (h.unit ≫ α.post p' ≫ h.symm.counit) := by
  have hd : HEq (P.dual p.eval) p'.eval := heq_of_eq h
  have hdd : HEq (P.dual (P.dual p.eval)) p.eval := heq_of_eq (P.dual_dual _)
  rw [Bicategory.PlanarPivotal.leftTrace]
  have hm := (comp_heq_comp rfl rfl rfl (HEq.refl p.eval) hd).trans
    (heq_of_eq (eval_append p p').symm)
  refine comp_cell_heq rfl rfl (heq_of_eq (eval_nil x).symm) hm (heq_of_eq (eval_nil x).symm)
    h.unit_heq.symm ?_
  refine comp_cell_heq rfl rfl hm hm (heq_of_eq (eval_nil x).symm)
    ((whiskerRight_cell_heq rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl hd).trans
      (Cell.post_heq _ _).symm)
    ((eqToHom_comp_cell_heq _ _).trans ((P.toPlanarPivotal.counit_heq rfl rfl hd).trans
      (IsDual.counit_heq h.symm).symm))

end SemistrictMonoidal.Word

end CategoryTheory.Bicategory
