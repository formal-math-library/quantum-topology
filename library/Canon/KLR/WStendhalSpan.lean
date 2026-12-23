/-
The bimodule spanned by diagrams with crossing red strands, after Webster, Knot invariants and
higher representation theory, §6.1.
-/
import Canon.KLR.WStendhalSpan.FreeModule
import Canon.Lemmas.KLR.WStendhalDiagram
import Canon.GradedModule.GradedBimodule
import Canon.KLR.StendhalDegree
import Canon.KLR.StendhalDiagramAlgebra
import Canon.Lemmas.GradedModule.IdemModule
import Canon.QuantumGroup.InvariantForm
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Module.Opposite
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The bimodule `B̃̃_w` of `w`-Stendhal diagrams

The free module on the `w`-Stendhal diagrams is a bimodule over the algebra `T̃̃` of Stendhal
diagrams: a Stendhal diagram acts from the left by stacking it on the top and from the right by
attaching it at the bottom. It is graded by the complex numbers: a crossing of two red strands
with the weights `λ` and `λ'` has degree `-⟨λ, λ'⟩` for the invariant form of a realization of
the Cartan matrix.

## Main definitions

* `KLR.WStendhalModule.bimodule k lam w ν`: the free module on the `w`-Stendhal diagrams with red
  labels `lam` at the top and black labels `ν`, with its two actions of blocks of `T̃̃`.
* `KLR.RedWeights Rz lam`: the weights of the red strands.
* `KLR.WStendhalDiagram.pairDegree C pair`: the degree of a `w`-Stendhal diagram, for given
  degrees of the crossings of red strands.
* `KLR.wStendhalBimodule B k lam μ w ν`: the graded bimodule `B̃̃_w`.
-/

universe u v

open scoped TensorProduct

namespace KLR

open WStendhalDiagram (Piece IsStack IsReducedFor StackValue)

variable {I : Type u} (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ)
  (w : Equiv.Perm (Fin l)) (ν : Multiset I)

namespace WStendhalModule

variable {k lam w ν}

/-- The linear endomorphism with given values on the diagrams. -/
noncomputable def extend (f : Index lam w ν → WStendhalModule k lam w ν) :
    Module.End k (WStendhalModule k lam w ν) :=
  Finsupp.linearCombination k f

/-- The value of `extend f` on a diagram. -/
@[simp]
theorem extend_of (f : Index lam w ν → WStendhalModule k lam w ν) (x : Index lam w ν) :
    extend f (of x) = f x := by
  rw [extend, of]
  exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

/-- Endomorphisms that agree on all diagrams are equal. -/
theorem hom_ext {f g : Module.End k (WStendhalModule k lam w ν)} (h : ∀ x, f (of x) = g (of x)) :
    f = g :=
  Finsupp.lhom_ext fun x c => by
    have e : (Finsupp.single x c : WStendhalModule k lam w ν) = c • of x := by
      rw [of]; exact (Finsupp.smul_single_one x c).symm
    exact (congrArg f e).trans ((map_smul f c _).trans
      ((congrArg (c • ·) (h x)).trans ((map_smul g c _).symm.trans (congrArg g e).symm)))

/-- Induction along linear combinations of diagrams. -/
theorem induction_linear {P : WStendhalModule k lam w ν → Prop} (x : WStendhalModule k lam w ν)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a + b)) (smul : ∀ y (c : k), P (c • of y)) :
    P x :=
  Finsupp.induction_linear x zero add fun y c => by
    have e : (c • of y : WStendhalModule k lam w ν) = Finsupp.single y c :=
      Finsupp.smul_single_one y c
    exact e ▸ smul y c

open Classical in
/-- Stacking black pieces on the top: zero on the diagrams with another top. -/
noncomputable def stackTop (u : List (StendhalDiagram.Piece lam ν)) (a b : StendhalTriple lam ν)
    (hu : IsStack (u.map Sum.inl) a b) : Module.End k (WStendhalModule k lam w ν) :=
  extend fun x => if h : x.2.1 = a then
    of ⟨x.1, b, Quot.map (fun D => ⟨u.map Sum.inl ++ D.1, hu.append D.2.1, D.2.2.black_append u⟩)
      (fun _ _ h => h.append_left _) (cast (congrArg (WStendhalDiagram lam w x.1) h) x.2.2)⟩
    else 0

open Classical in
/-- Attaching black pieces at the bottom: zero on the diagrams with another bottom. -/
noncomputable def stackBottom (u : List (StendhalDiagram.Piece lam ν))
    (a b : StendhalTriple lam ν) (hu : IsStack (u.map Sum.inl) a b) :
    Module.End k (WStendhalModule k lam w ν) :=
  extend fun x => if h : x.1 = b.relabel _ then
    of ⟨a.relabel _, x.2.1, Quot.map
      (fun D => ⟨D.1 ++ u.map Sum.inl, D.2.1.append hu, D.2.2.append_black u⟩)
      (fun _ _ h => h.append_right _)
      (cast (congrArg (fun s => WStendhalDiagram lam w s x.2.1) h) x.2.2)⟩
    else 0

/-- The law `val_mul` of `topValue`. -/
theorem topValue_val_mul
    {u u' : List (StendhalDiagram.Piece lam ν)} {a b c : StendhalTriple lam ν}
    (h : IsStack (u.map Sum.inl) b c) (h' : IsStack (u'.map Sum.inl) a b) :
    (stackTop u b c h : Module.End k (WStendhalModule k lam w ν)) *
      (stackTop u' a b h' : Module.End k (WStendhalModule k lam w ν)) =
    (stackTop (u ++ u') a c (by simpa using h.append h') :
      Module.End k (WStendhalModule k lam w ν)) :=
  hom_ext fun ⟨s, t, D⟩ => by
    rw [Module.End.mul_apply, stackTop, stackTop, stackTop, extend_of, extend_of]
    by_cases e : t = a
    · subst e
      rw [dif_pos rfl, dif_pos rfl, extend_of, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨s, c, y⟩) ?_
        exact congrArg (Quot.mk _) (Subtype.ext (by simp [List.append_assoc]))
    · rw [dif_neg e, dif_neg e, map_zero]

/-- The law `val_mul_of_ne` of `topValue`. -/
theorem topValue_val_mul_of_ne
    {u u' : List (StendhalDiagram.Piece lam ν)} {a b b' c : StendhalTriple lam ν}
    (h : IsStack (u.map Sum.inl) b' c) (h' : IsStack (u'.map Sum.inl) a b) (hne : b' ≠ b) :
    (stackTop u b' c h : Module.End k (WStendhalModule k lam w ν)) *
      (stackTop u' a b h' : Module.End k (WStendhalModule k lam w ν)) = 0 :=
  hom_ext fun ⟨s, t, D⟩ => by
    rw [Module.End.mul_apply, stackTop, stackTop, extend_of]
    by_cases e : t = a
    · rw [dif_pos e, extend_of, dif_neg (fun e' => hne e'.symm), LinearMap.zero_apply]
    · rw [dif_neg e, map_zero, LinearMap.zero_apply]

/-- The law `sum_nil` of `topValue`. -/
theorem topValue_sum_nil :
    ∑ a, (stackTop [] a a rfl : Module.End k (WStendhalModule k lam w ν)) = 1 :=
  hom_ext fun ⟨s, t, D⟩ => by
    rw [LinearMap.sum_apply, Finset.sum_eq_single t]
    · show extend _ (of ⟨s, t, D⟩) = of ⟨s, t, D⟩
      rw [extend_of, dif_pos rfl]
      induction D using Quot.ind with | mk D => rfl
    · intro a _ hne
      show extend _ (of ⟨s, t, D⟩) = 0
      rw [extend_of, dif_neg (fun e => hne e.symm)]
    · exact fun h => (h (Finset.mem_univ t)).elim

/-- The law `val_exchange` of `topValue`. -/
theorem topValue_val_exchange
    {p q : List (StendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (hp : IsStack (p.map Sum.inl) a b) (hq : IsStack (q.map Sum.inl) a b)
    (he : StendhalDiagram.Exchange p q) :
    (stackTop p a b hp : Module.End k (WStendhalModule k lam w ν)) =
      (stackTop q a b hq : Module.End k (WStendhalModule k lam w ν)) := hom_ext fun ⟨s, t, D⟩ => by
    rw [stackTop, stackTop, extend_of, extend_of]
    by_cases e : t = a
    · subst e
      rw [dif_pos rfl, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨s, b, y⟩) (Quot.sound ?_)
        exact ⟨[], D.1, _, _, Or.inl ⟨p, q, he, rfl, rfl⟩, rfl, rfl⟩
    · rw [dif_neg e, dif_neg e]

variable (k lam w ν) in
/-- The values of stacks of black pieces as operators on the top. -/
noncomputable def topValue :
    StackValue (ν := ν) lam k (Module.End k (WStendhalModule k lam w ν)) where
  val := stackTop
  val_mul := topValue_val_mul
  val_mul_of_ne := topValue_val_mul_of_ne
  sum_nil := topValue_sum_nil
  val_exchange := topValue_val_exchange

/-- The law `val_mul` of `bottomValue`. -/
theorem bottomValue_val_mul
    {u u' : List (StendhalDiagram.Piece lam ν)} {a b c : StendhalTriple lam ν}
    (h : IsStack (u.map Sum.inl) b c) (h' : IsStack (u'.map Sum.inl) a b) :
    MulOpposite.op (stackBottom u b c h : Module.End k (WStendhalModule k lam w ν)) *
      MulOpposite.op (stackBottom u' a b h' : Module.End k (WStendhalModule k lam w ν)) =
    MulOpposite.op (stackBottom (u ++ u') a c (by simpa using h.append h') :
      Module.End k (WStendhalModule k lam w ν)) :=
  congrArg MulOpposite.op <| hom_ext fun ⟨s, t, D⟩ => by
    rw [MulOpposite.unop_op, MulOpposite.unop_op, Module.End.mul_apply, stackBottom, stackBottom,
      stackBottom, extend_of, extend_of]
    by_cases e : s = c.relabel _
    · subst e
      rw [dif_pos rfl, dif_pos rfl, extend_of, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨a.relabel _, t, y⟩) ?_
        exact congrArg (Quot.mk _) (Subtype.ext (by simp [List.append_assoc]))
    · rw [dif_neg e, dif_neg e, map_zero]

/-- The law `val_mul_of_ne` of `bottomValue`. -/
theorem bottomValue_val_mul_of_ne
    {u u' : List (StendhalDiagram.Piece lam ν)} {a b b' c : StendhalTriple lam ν}
    (h : IsStack (u.map Sum.inl) b' c) (h' : IsStack (u'.map Sum.inl) a b) (hne : b' ≠ b) :
    MulOpposite.op (stackBottom u b' c h : Module.End k (WStendhalModule k lam w ν)) *
      MulOpposite.op (stackBottom u' a b h' : Module.End k (WStendhalModule k lam w ν)) = 0 :=
  congrArg MulOpposite.op <| hom_ext fun ⟨s, t, D⟩ => by
    rw [MulOpposite.unop_op, MulOpposite.unop_op, Module.End.mul_apply, stackBottom, stackBottom,
      extend_of]
    by_cases e : s = c.relabel _
    · rw [dif_pos e, extend_of, dif_neg]
      · rfl
      · exact fun e' => hne (congrArg (StendhalTriple.relabel lam) e' :)
    · rw [dif_neg e, map_zero]; rfl

/-- The law `sum_nil` of `bottomValue`. -/
theorem bottomValue_sum_nil :
    ∑ a, MulOpposite.op (stackBottom [] a a rfl : Module.End k (WStendhalModule k lam w ν)) = 1 := by
    rw [← MulOpposite.op_one, ← Finset.op_sum]
    refine congrArg MulOpposite.op (hom_ext fun ⟨s, t, D⟩ => ?_)
    rw [LinearMap.sum_apply, Finset.sum_eq_single (s.relabel lam)]
    · show extend _ (of ⟨s, t, D⟩) = of ⟨s, t, D⟩
      rw [extend_of, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨s, t, y⟩) ?_
        exact congrArg (Quot.mk _) (Subtype.ext (List.append_nil D.1))
    · intro a _ hne
      show extend _ (of ⟨s, t, D⟩) = 0
      rw [extend_of, dif_neg]
      exact fun e => hne (congrArg (StendhalTriple.relabel lam) e).symm
    · exact fun h => (h (Finset.mem_univ _)).elim

/-- The law `val_exchange` of `bottomValue`. -/
theorem bottomValue_val_exchange
    {p q : List (StendhalDiagram.Piece lam ν)} {a b : StendhalTriple lam ν}
    (hp : IsStack (p.map Sum.inl) a b) (hq : IsStack (q.map Sum.inl) a b)
    (he : StendhalDiagram.Exchange p q) :
    MulOpposite.op (stackBottom p a b hp : Module.End k (WStendhalModule k lam w ν)) =
      MulOpposite.op (stackBottom q a b hq : Module.End k (WStendhalModule k lam w ν)) :=
  congrArg MulOpposite.op <| hom_ext fun ⟨s, t, D⟩ => by
    rw [stackBottom, stackBottom, extend_of, extend_of]
    by_cases e : s = b.relabel _
    · subst e
      rw [dif_pos rfl, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨a.relabel _, t, y⟩) (Quot.sound ?_)
        exact ⟨D.1, [], _, _, Or.inl ⟨p, q, he, rfl, rfl⟩, by simp, by simp⟩
    · rw [dif_neg e, dif_neg e]

variable (k lam w ν) in
/-- The values of stacks of black pieces as operators on the bottom, composed in the opposite
order. -/
noncomputable def bottomValue :
    StackValue (ν := ν) lam k (Module.End k (WStendhalModule k lam w ν))ᵐᵒᵖ where
  val u a b h := MulOpposite.op (stackBottom u a b h)
  val_mul := bottomValue_val_mul
  val_mul_of_ne := bottomValue_val_mul_of_ne
  sum_nil := bottomValue_sum_nil
  val_exchange := bottomValue_val_exchange

variable (k lam w ν) in
/-- The left action of `T̃̃`: stacking on the top. -/
noncomputable def topAction :
    StendhalDiagramAlgebra.Block k lam ν →ₐ[k] Module.End k (WStendhalModule k lam w ν) :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (topValue k lam w ν).gen,
    (topValue k lam w ν).lift_eq⟩

variable (k lam w ν) in
/-- The right action of `T̃̃`: attaching at the bottom. -/
noncomputable def bottomAction :
    StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν →ₐ[k]
      (Module.End k (WStendhalModule k lam w ν))ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k (bottomValue k lam w ν).gen,
    (bottomValue k lam w ν).lift_eq⟩

noncomputable instance instModuleTop : Module (StendhalDiagramAlgebra.Block k lam ν) (WStendhalModule k lam w ν) :=
  Module.compHom _ (topAction k lam w ν).toRingHom

noncomputable instance instModuleBottom :
    Module (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ (WStendhalModule k lam w ν) :=
  Module.compHom _ (AlgHom.opComm (bottomAction k lam w ν)).toRingHom


/-- The two actions commute: a diagram stacked on the top and one attached at the bottom. -/
theorem stackTop_mul_stackBottom (u v : List (StendhalDiagram.Piece lam ν))
    (a b c d : StendhalTriple lam ν) (hu : IsStack (u.map Sum.inl) a b)
    (hv : IsStack (v.map Sum.inl) c d) :
    (stackTop u a b hu * stackBottom v c d hv : Module.End k (WStendhalModule k lam w ν)) =
      stackBottom v c d hv * stackTop u a b hu :=
  hom_ext fun ⟨s, t, D⟩ => by
    show extend _ (extend _ (of ⟨s, t, D⟩)) = extend _ (extend _ (of ⟨s, t, D⟩))
    rw [extend_of, extend_of]
    by_cases e : t = a <;> by_cases e' : s = d.relabel _
    · subst e e'
      rw [dif_pos rfl, dif_pos rfl, extend_of, extend_of, dif_pos rfl, dif_pos rfl]
      induction D using Quot.ind with
      | mk D =>
        refine congrArg (fun y => of ⟨c.relabel _, b, y⟩) ?_
        exact congrArg (Quot.mk _) (Subtype.ext (List.append_assoc _ _ _).symm)
    · rw [dif_pos e, dif_neg e', map_zero, extend_of, dif_neg e']
    · rw [dif_neg e, dif_pos e', map_zero, extend_of, dif_neg e]
    · rw [dif_neg e, dif_neg e', map_zero, map_zero]

/-- The action at the top commutes with the action at the bottom. -/
theorem topAction_mul_bottomAction (x : StendhalDiagramAlgebra.Block k lam ν)
    (y : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν) :
    topAction k lam w ν x * (bottomAction k lam w ν y).unop =
      (bottomAction k lam w ν y).unop * topAction k lam w ν x := by
  obtain ⟨p, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  obtain ⟨q, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
  rw [show topAction k lam w ν (RingQuot.mkAlgHom k _ p) = FreeAlgebra.lift k _ p from
      RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _,
    show bottomAction k lam w ν (RingQuot.mkAlgHom k _ q) = FreeAlgebra.lift k _ q from
      RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _]
  change Commute _ _
  induction p using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r _
  | grade1 g =>
    induction q using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes]
      exact (Algebra.commutes r _).symm
    | grade1 g' =>
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      apply stackTop_mul_stackBottom
      all_goals exact WStendhalDiagram.isStack_genPieces lam _
    | mul a b ha hb => rw [map_mul, MulOpposite.unop_mul]; exact hb.mul_right ha
    | add a b ha hb => rw [map_add, MulOpposite.unop_add]; exact ha.add_right hb
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

instance : SMulCommClass (StendhalDiagramAlgebra.Block k lam ν)
    (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ (WStendhalModule k lam w ν) :=
  ⟨fun x y m => LinearMap.congr_fun (topAction_mul_bottomAction x y.unop) m⟩

instance : IsScalarTower k (StendhalDiagramAlgebra.Block k lam ν) (WStendhalModule k lam w ν) :=
  ⟨fun c x m => LinearMap.congr_fun (map_smul (topAction k lam w ν) c x) m⟩

end WStendhalModule

namespace WStendhalDiagram

open KLRAlgebra (lo hi)

variable {A : Type*} [AddCommGroupWithOne A] (C : QuantumGroup.CartanDatum I)
  (pair : Fin l → Fin l → A) {k : Type v} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The degree of the crossing of the `m`-th red strand of `s` with the black strand next to it
on its right, the red strand having the label `σ m` of the top. -/
def redBlackDegree (σ : Equiv.Perm (Fin l)) (m : Fin l) (s : StendhalTriple lam ν) : ℤ :=
  if h : (s.kappa m : ℕ) < Multiset.card ν then
    C.d (s.seq ⟨s.kappa m, h⟩) * lam (σ m) (s.seq ⟨s.kappa m, h⟩)
  else 0

/-- Exchanging the labels of two other strands keeps the label of a strand. -/
theorem seq_swap_of_ne {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (s : StendhalTriple lam ν) (h1 : b ≠ lo a) (h2 : b ≠ hi a) :
    (s.swap a).seq b = s.seq b :=
  congrArg s.seq.1 (Equiv.swap_apply_of_ne_of_ne h1 h2)

/-- A crossing of other black strands keeps the degree of a red and black crossing. -/
theorem redBlackDegree_swap (σ : Equiv.Perm (Fin l)) {m : Fin l} {s t : StendhalTriple lam ν}
    {a : Fin (Multiset.card ν - 1)} (h : s.Step m t) (hs : s.Adjacent a) (ht : t.Adjacent a) :
    redBlackDegree C σ m (s.swap a) = redBlackDegree C σ m s := by
  unfold redBlackDegree
  by_cases hn : (s.kappa m : ℕ) < Multiset.card ν
  · rw [dif_pos hn, dif_pos hn, seq_swap_of_ne]
    · intro e
      have h' := ht m
      have e1 := congrArg Fin.val e
      have := h.2.1
      simp only [lo, hi] at e1 h'
      omega
    · exact fun e => hs m (congrArg Fin.val e)
  · rw [dif_neg hn, dif_neg hn]

/-- A step at one red strand keeps the degree of a crossing at another one. -/
theorem redBlackDegree_step (σ : Equiv.Perm (Fin l)) {m m' : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) (hm : m' ≠ m) : redBlackDegree C σ m' t = redBlackDegree C σ m' s := by
  obtain ⟨h1, -, h3⟩ := h
  have e := h3 m' hm
  unfold redBlackDegree
  simp only [e, h1]

/-- Exchanging two other red strands keeps the degree of a red and black crossing. -/
theorem redBlackDegree_perm (σ : Equiv.Perm (Fin l)) {m : Fin l} {s : StendhalTriple lam ν}
    (x y : Fin l) (hx : m ≠ x) (hy : m ≠ y) :
    redBlackDegree C (σ * Equiv.swap x y) m s = redBlackDegree C σ m s := by
  simp only [redBlackDegree, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hx hy]

/-- The degree of a piece, when the red strand in the place `p` above it comes from the place
`σ p` of the top: a dot on a strand labelled `i` has degree `⟨α_i, α_i⟩`, a crossing of black
strands labelled `i`, `j` degree `-⟨α_i, α_j⟩`, a crossing of a black and a red strand labelled
`i` and `λ` degree `⟨α_i, λ⟩ = d_i λ^i`, and a crossing of the red strands from the places `a`
and `b` of the top degree `-pair a b`. -/
def Piece.degree (σ : Equiv.Perm (Fin l)) : Piece lam ν → A :=
  Sum.elim
    (Sum.elim (fun x => (C.pairing (x.2.seq x.1) (x.2.seq x.1) : A))
      (Sum.elim (fun x => ((-C.pairing (x.2.seq (lo x.1)) (x.2.seq (hi x.1)) : ℤ) : A))
        (Sum.elim (fun x => (redBlackDegree C σ x.1 x.2.1 : A))
          (fun x => (redBlackDegree C σ x.1 x.2.1 : A)))))
    (fun x => -pair (σ (lo x.1)) (σ (hi x.1)))

/-- The sum of the degrees of the pieces of a stack below red strands arranged by `σ`. -/
def stackDegree : Equiv.Perm (Fin l) → List (Piece lam ν) → A
  | _, [] => 0
  | σ, p :: D => p.degree C pair σ + stackDegree (σ * p.redPerm) D

/-- The degree of two stacks, one over the other. -/
theorem stackDegree_append (σ : Equiv.Perm (Fin l)) (D D' : List (Piece lam ν)) :
    stackDegree C pair σ (D ++ D') =
      stackDegree C pair σ D + stackDegree C pair (σ * redPerm D) D' := by
  induction D generalizing σ with
  | nil => simp [stackDegree, redPerm]
  | cons p D ih => simp [stackDegree, redPerm, ih, add_assoc, mul_assoc]

/-- Exchanging heights keeps the degree. -/
theorem stackDegree_exchange (σ : Equiv.Perm (Fin l)) {p q : List (Piece lam ν)}
    (he : Exchange p q) (hp : ∀ x ∈ p, x.IsValid) (hq : ∀ x ∈ q, x.IsValid) :
    stackDegree C pair σ p = stackDegree C pair σ q ∧ redPerm p = redPerm q := by
  have black : ∀ u : List (StendhalDiagram.Piece lam ν), redPerm (u.map Sum.inl) = 1 :=
    redPerm_map_inl
  rcases he with ⟨p', q', he, rfl, rfl⟩ | ⟨m, b, s, rfl, rfl⟩ | ⟨m, a, s, rfl, rfl⟩ |
    ⟨m, m', s, t, h1, h2, rfl, rfl⟩ | ⟨m, m', s, t, h1, h2, rfl, rfl⟩ |
    ⟨m, m', s, h1, h2, h3, rfl, rfl⟩
  · refine ⟨?_, by rw [black, black]⟩
    rcases he with ⟨a, b, s, hab, rfl, rfl⟩ | ⟨a, b, s, h1, h2, rfl, rfl⟩ |
      ⟨a, b, s, h1, h2, h3, rfl, rfl⟩ | ⟨b, m, s, t, hb, rfl, rfl⟩ |
      ⟨b, m, s, t, hb, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ | ⟨a, m, s, t, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ | ⟨m, m', s, t, t', u, hm, rfl, rfl⟩ |
      ⟨m, m', s, t, t', u, hm, rfl, rfl⟩
    all_goals
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq_or_imp, forall_eq] at hp hq
      simp only [List.map_cons, List.map_nil, stackDegree, Piece.degree, Piece.redPerm,
        Sum.elim_inl, Sum.elim_inr, StendhalDiagram.dot, StendhalDiagram.cross,
        StendhalDiagram.left, StendhalDiagram.right, mul_one, add_zero]
    · abel
    · rw [seq_swap_of_ne s h1 h2]
      abel
    · rw [seq_swap_of_ne s (b := lo a) (a := b), seq_swap_of_ne s (b := hi a) (a := b),
        seq_swap_of_ne s (b := lo b) (a := a), seq_swap_of_ne s (b := hi b) (a := a)]
      · abel
      all_goals simp only [lo, hi, ne_eq, Fin.ext_iff] at h1 h2 h3 ⊢
      all_goals omega
    · rw [hp.1.1]
      abel
    · rw [hp.1.1]
      abel
    · have ht := StendhalTriple.adjacent_of_neighbours hp.1
      have hs := StendhalTriple.adjacent_of_neighbours hq.2
      rw [redBlackDegree_swap C σ hp.2 hs ht, hp.2.1]
      abel
    · have hs := StendhalTriple.adjacent_of_neighbours hp.1
      have ht := StendhalTriple.adjacent_of_neighbours hq.2
      rw [redBlackDegree_swap C σ hp.2 hs ht, hp.2.1]
      abel
    · rw [redBlackDegree_step C σ hp.2 hm.symm, redBlackDegree_step C σ hq.2 hm]
      abel
    · rw [redBlackDegree_step C σ hp.1 hm.symm, redBlackDegree_step C σ hq.1 hm]
      abel
    · have e1 : redBlackDegree C σ m' u = redBlackDegree C σ m' t' :=
        redBlackDegree_step C σ hq.1 hm.symm
      have e2 : redBlackDegree C σ m s = redBlackDegree C σ m t' :=
        redBlackDegree_step C σ hq.2 hm
      rw [e1, e2]
      abel
  all_goals
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hp hq
    simp only [stackDegree, redPerm, Piece.degree, Piece.redPerm, redCross, Sum.elim_inl,
      Sum.elim_inr, StendhalDiagram.dot, StendhalDiagram.cross, StendhalDiagram.left,
      StendhalDiagram.right, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      one_mul, add_zero, and_true]
  · exact add_comm _ _
  · exact add_comm _ _
  · rw [redBlackDegree_perm C σ (lo m) (hi m) h1 h2]
    exact add_comm _ _
  · rw [redBlackDegree_perm C σ (lo m) (hi m) h1 h2]
    exact add_comm _ _
  · have e1 : ∀ x y : Fin (l - 1), x ≠ y → hi x ≠ lo y → hi y ≠ lo x →
        Equiv.swap (lo x) (hi x) (lo y) = lo y ∧ Equiv.swap (lo x) (hi x) (hi y) = hi y := by
      intro x y h h' h''
      constructor <;> apply Equiv.swap_apply_of_ne_of_ne
      all_goals simp only [lo, hi, ne_eq, Fin.ext_iff] at h h' h'' ⊢
      all_goals omega
    have d := e1 m m' h1 h2 h3
    have d' := e1 m' m (Ne.symm h1) h3 h2
    refine ⟨?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        d.1, d.2, d'.1, d'.2]
      exact add_comm _ _
    · refine (Equiv.Perm.Disjoint.commute fun z => ?_).eq
      by_cases h : z = lo m ∨ z = hi m
      · rcases h with rfl | rfl
        · exact Or.inr d'.1
        · exact Or.inr d'.2
      · rw [not_or] at h
        exact Or.inl (Equiv.swap_apply_of_ne_of_ne h.1 h.2)

/-- The pieces of a stack are local pictures. -/
theorem IsStack.isValid {D : List (Piece lam ν)} {a b : StendhalTriple lam ν}
    (h : IsStack D a b) {x : Piece lam ν} (hx : x ∈ D) : x.IsValid := by
  induction D generalizing b with
  | nil => simp at hx
  | cons p D ih =>
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact ih h.2.2 hx

/-- The degree of a `w`-Stendhal diagram: the sum of the degrees of its dots and crossings. A
crossing of the red strands that end at the places `a` and `b` of the top counts `-pair a b`. -/
def pairDegree {w : Equiv.Perm (Fin l)} {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν} {t : StendhalTriple lam ν}
    (D : WStendhalDiagram lam w s t) : A :=
  Quot.lift (fun D => stackDegree C pair 1 D.1) (fun D D' h => by
    obtain ⟨u, v, p, q, he, hD, hD'⟩ := h
    have e := fun σ => stackDegree_exchange C pair σ he
      (fun x hx => D.2.1.isValid (by rw [hD]; simp [hx]))
      (fun x hx => D'.2.1.isValid (by rw [hD']; simp [hx]))
    simp only [hD, hD', stackDegree_append, redPerm_append, (e _).1, (e 1).2]) D

/-- A generating diagram for the red labels at a height has there the degree of that
generator. -/
theorem stackDegree_genPieces (σ : Equiv.Perm (Fin l)) (g : StendhalAlgebra.Gen (lam ∘ ⇑σ) ν) :
    stackDegree C pair σ ((genPieces lam g).map Sum.inl) =
      (StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) (lam ∘ ⇑σ) g : A) := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · simp [genPieces, StendhalAlgebra.genDegree, stackDegree]
  · simp [genPieces, StendhalAlgebra.genDegree, stackDegree, Piece.degree, StendhalDiagram.dot,
      QuantumGroup.CartanDatum.pairing, C.cartan_diag, mul_comm]
  · simp [genPieces, StendhalAlgebra.genDegree, stackDegree, Piece.degree, StendhalDiagram.cross]
  all_goals
    have hs : (s.kappa m : ℕ) < Multiset.card ν := h.strand.isLt
    simp [genPieces, StendhalAlgebra.genDegree, stackDegree, Piece.degree, StendhalDiagram.left,
      StendhalDiagram.right, redBlackDegree, hs, StendhalTriple.Step.strand]

end WStendhalDiagram

/-- The piece of degree `n` of a block of `T̃̃`: the span of the Stendhal diagrams whose dots and
crossings have the total degree `n`. -/
noncomputable def StendhalDiagramAlgebra.blockGrading (C : QuantumGroup.CartanDatum I) (k : Type v)
    [CommRing k] (lam : Fin l → I → ℕ) (ν : Multiset I) (n : ℤ) :
    Submodule k (StendhalDiagramAlgebra.Block k lam ν) :=
  Submodule.span k {y | ∃ u : List (StendhalAlgebra.Gen lam ν),
    StendhalAlgebra.diagramDegree C lam u = n ∧
      y = (u.map fun g => StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)).prod}

namespace WStendhalModule

open WStendhalDiagram (pairDegree stackDegree)

variable {A : Type*} [AddCommGroupWithOne A] {k : Type v} [CommRing k] {lam : Fin l → I → ℕ}
  {w : Equiv.Perm (Fin l)} {ν : Multiset I} (C : QuantumGroup.CartanDatum I)
  (pair : Fin l → Fin l → A)

variable (k lam w ν) in
/-- The span of the diagrams of degree `z`, for the degree `d` of diagrams. -/
noncomputable def degreePiece (d : Index lam w ν → A) (z : A) :
    Submodule k (WStendhalModule k lam w ν) :=
  Submodule.span k (of '' {x | d x = z})

/-- A generating diagram stacked on the top adds its degree. -/
theorem topGen_mem_degreePiece (g : StendhalAlgebra.Gen lam ν) {z : A}
    {y : WStendhalModule k lam w ν} (hy : y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z) :
    (topValue k lam w ν).gen g y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2)
      ((StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) lam g : A) + z) := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p _ hp => rw [map_smul]; exact Submodule.smul_mem _ r hp
  | mem y h =>
    obtain ⟨⟨b, t, D⟩, hD, rfl⟩ := h
    classical
    induction D using Quot.ind with
    | mk D =>
      show extend _ (of _) ∈ _
      rw [extend_of]
      by_cases e : t = (StendhalAlgebra.genBottom g).relabel lam
      · subst e
        rw [dif_pos rfl]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        show stackDegree C pair 1 ((WStendhalDiagram.genPieces lam g).map Sum.inl ++ D.1) = _
        rw [WStendhalDiagram.stackDegree_append, WStendhalDiagram.redPerm_map_inl, mul_one]
        exact congrArg₂ (· + ·) (WStendhalDiagram.stackDegree_genPieces C pair 1 g) hD
      · rw [dif_neg e]
        exact zero_mem _

/-- A generating diagram attached at the bottom adds its degree. -/
theorem bottomGen_mem_degreePiece (g : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν) {z : A}
    {y : WStendhalModule k lam w ν} (hy : y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z) :
    ((bottomValue k lam w ν).gen g).unop y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2)
      (z + (StendhalAlgebra.genDegree C.pairing (fun i => (C.d i : ℤ)) (lam ∘ ⇑w⁻¹) g : A)) := by
  induction hy using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p _ hp => rw [map_smul]; exact Submodule.smul_mem _ r hp
  | mem y h =>
    obtain ⟨⟨b, t, D⟩, hD, rfl⟩ := h
    classical
    induction D using Quot.ind with
    | mk D =>
      show extend _ (of _) ∈ _
      rw [extend_of]
      by_cases e : b = ((StendhalAlgebra.genTop g).relabel lam).relabel (lam ∘ ⇑w⁻¹)
      · subst e
        rw [dif_pos rfl]
        refine Submodule.subset_span ⟨_, ?_, rfl⟩
        show stackDegree C pair 1 (D.1 ++ (WStendhalDiagram.genPieces lam g).map Sum.inl) = _
        rw [WStendhalDiagram.stackDegree_append, one_mul, D.2.2.1]
        exact congrArg₂ (· + ·) hD (WStendhalDiagram.stackDegree_genPieces C pair w⁻¹ g)
      · rw [dif_neg e]
        exact zero_mem _

/-- A product in a block at the top acts as the composite. -/
theorem top_mk_smul (g : StendhalAlgebra.Gen lam ν) (y : WStendhalModule k lam w ν) :
    StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) • y = (topValue k lam w ν).gen g y := by
  show topAction k lam w ν (StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)) y = _
  erw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- A generating diagram at the bottom acts by attaching it. -/
theorem bottom_mk_smul (g : StendhalAlgebra.Gen (lam ∘ ⇑w⁻¹) ν)
    (y : WStendhalModule k lam w ν) :
    MulOpposite.op (StendhalDiagramAlgebra.mk k (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g)) • y =
      ((bottomValue k lam w ν).gen g).unop y := by
  show (bottomAction k lam w ν (StendhalDiagramAlgebra.mk k _ (FreeAlgebra.ι k g))).unop y = _
  erw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- A homogeneous element at the top adds its degree. -/
theorem smul_mem_degreePiece {n : ℤ} {a : StendhalDiagramAlgebra.Block k lam ν}
    (ha : a ∈ StendhalDiagramAlgebra.blockGrading C k lam ν n) {z : A}
    {y : WStendhalModule k lam w ν} (hy : y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z) :
    a • y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) ((n : A) + z) := by
  induction ha using Submodule.span_induction with
  | zero => rw [zero_smul]; exact zero_mem _
  | add p q _ _ hp hq => rw [add_smul]; exact add_mem hp hq
  | smul r p _ hp => rw [smul_assoc]; exact Submodule.smul_mem _ r hp
  | mem b h =>
    obtain ⟨u, rfl, rfl⟩ := h
    induction u generalizing z y with
    | nil => simpa [StendhalAlgebra.diagramDegree] using hy
    | cons g u ih =>
      simp only [StendhalAlgebra.diagramDegree, List.map_cons, List.prod_cons, List.sum_cons,
        Int.cast_add] at ih ⊢
      rw [add_assoc]
      show topAction k lam w ν (_ * _) y ∈ _
      rw [map_mul, Module.End.mul_apply]
      show StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g) •
        (List.prod (u.map fun g => StendhalDiagramAlgebra.mk k lam (FreeAlgebra.ι k g)) • y) ∈ _
      rw [top_mk_smul]
      exact topGen_mem_degreePiece C pair g (ih hy)

/-- A homogeneous element at the bottom adds its degree. -/
theorem op_smul_mem_degreePiece {n : ℤ} {a : StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν}
    (ha : a ∈ StendhalDiagramAlgebra.blockGrading C k (lam ∘ ⇑w⁻¹) ν n) {z : A}
    {y : WStendhalModule k lam w ν} (hy : y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z) :
    MulOpposite.op a • y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) (z + (n : A)) := by
  induction ha using Submodule.span_induction with
  | zero => rw [MulOpposite.op_zero, zero_smul]; exact zero_mem _
  | add p q _ _ hp hq => rw [MulOpposite.op_add, add_smul]; exact add_mem hp hq
  | smul r p _ hp =>
    rw [show MulOpposite.op (r • p) • y = r • MulOpposite.op p • y from
      LinearMap.congr_fun (map_smul (AlgHom.opComm (bottomAction k lam w ν)) r
        (MulOpposite.op p)) y]
    exact Submodule.smul_mem _ r hp
  | mem b h =>
    obtain ⟨u, rfl, rfl⟩ := h
    induction u generalizing z y with
    | nil => simpa [StendhalAlgebra.diagramDegree] using hy
    | cons g u ih =>
      simp only [StendhalAlgebra.diagramDegree, List.map_cons, List.prod_cons, List.sum_cons,
        Int.cast_add] at ih ⊢
      rw [← add_assoc]
      show (bottomAction k lam w ν (_ * _)).unop y ∈ _
      rw [map_mul, MulOpposite.unop_mul, Module.End.mul_apply]
      show MulOpposite.op (List.prod (u.map fun g =>
          StendhalDiagramAlgebra.mk k (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g))) •
        (MulOpposite.op (StendhalDiagramAlgebra.mk k (lam ∘ ⇑w⁻¹) (FreeAlgebra.ι k g)) • y) ∈ _
      rw [bottom_mk_smul]
      exact ih (bottomGen_mem_degreePiece C pair g hy)

variable (k lam w ν) in
/-- An element as the formal sum of its parts in the degrees. -/
noncomputable def components :
    WStendhalModule k lam w ν →ₗ[k] A →₀ WStendhalModule k lam w ν :=
  Finsupp.linearCombination k fun x => Finsupp.single (pairDegree C pair x.2.2) (of x)

/-- An element of degree `z` is its only component. -/
theorem components_of_mem {z : A} {y : WStendhalModule k lam w ν}
    (hy : y ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z) :
    components k lam w ν C pair y = Finsupp.single z y := by
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨x, rfl, rfl⟩ := h
    exact (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)
  | zero => simp
  | add p q _ _ hp hq => rw [map_add, hp, hq, Finsupp.single_add]
  | smul r p _ hp => rw [map_smul, hp, Finsupp.smul_single]

/-- The span of the diagrams is the internal direct sum of its pieces. -/
theorem isInternal_degreePiece [DecidableEq A] :
    DirectSum.IsInternal fun z => (degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z).toAddSubgroup := by
  refine IdemModule.isInternal_of_proj _
    (fun z => ((Finsupp.lapply z).comp (components k lam w ν C pair)).toAddMonoidHom)
    (fun z x => ?_) (fun z x hx => ?_) (fun i j hij x hx => ?_) (fun x => ?_)
  · show components k lam w ν C pair x z ∈ degreePiece k lam w ν (fun x => pairDegree C pair x.2.2) z
    induction x using induction_linear with
    | zero => simp
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | smul y c =>
      rw [map_smul, components_of_mem C pair (Submodule.subset_span ⟨y, rfl, rfl⟩),
        Finsupp.smul_apply, Finsupp.single_apply]
      refine Submodule.smul_mem _ c ?_
      split_ifs with h
      · exact Submodule.subset_span ⟨y, h, rfl⟩
      · exact zero_mem _
  · show components k lam w ν C pair x z = x
    rw [components_of_mem C pair hx, Finsupp.single_eq_same]
  · show components k lam w ν C pair x j = 0
    rw [components_of_mem C pair hx, Finsupp.single_eq_of_ne hij.symm]
  · refine ⟨(components k lam w ν C pair x).support, ?_⟩
    have e : Finsupp.lsum k (fun _ : A => LinearMap.id) ∘ₗ components k lam w ν C pair =
        LinearMap.id := hom_ext fun y => by
      rw [LinearMap.comp_apply, components_of_mem C pair (Submodule.subset_span ⟨y, rfl, rfl⟩),
        Finsupp.lsum_single]
    exact LinearMap.congr_fun e x

/-- The scalars act through the block at the top. -/
theorem algebraMap_top_smul (r : k) (y : WStendhalModule k lam w ν) :
    algebraMap k (StendhalDiagramAlgebra.Block k lam ν) r • y = r • y :=
  LinearMap.congr_fun ((topAction k lam w ν).commutes r) y

/-- The scalars act through the block at the bottom. -/
theorem algebraMap_bottom_smul (r : k) (y : WStendhalModule k lam w ν) :
    MulOpposite.op (algebraMap k (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν) r) • y = r • y :=
  LinearMap.congr_fun ((AlgHom.opComm (bottomAction k lam w ν)).commutes r) y

variable (k lam w ν) in
/-- The two actions, as one of the tensor product. -/
noncomputable def action :
    StendhalDiagramAlgebra.Block k lam ν ⊗[k] (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ
      →ₐ[k] Module.End k (WStendhalModule k lam w ν) :=
  Algebra.TensorProduct.lift (topAction k lam w ν) (AlgHom.opComm (bottomAction k lam w ν))
    fun x y => LinearMap.ext (smul_comm x y)

variable (k lam w ν) in
/-- The span `B̃̃_w` of the `w`-Stendhal diagrams as a bimodule over the algebra `T̃̃` of Stendhal
diagrams: a diagram stacked on the top acts from the left and one attached at the bottom from
the right, a product being zero when the triples at the join differ. This is the bimodule of
Definition 6.2, before any local relation: both `B̃̃_w` and `T̃̃` are spanned by diagrams up to
isotopy, and the relations come only with the quotient `B̃_w` of Definition 6.3.

Convention: B̃̃_w and T̃̃ of Definition 6.2, with two tildes, so without the local relations of Definition 6.3; an A-B-bimodule is an A ⊗ Bᵐᵒᵖ-module; given by blocks, this being the summand of top red labels λ and black labels ν, both kept by the actions.

See more: webster-knot-invariants-higher-rep p.63 -/
noncomputable def bimodule : ModuleCat.{max u v}
    (StendhalDiagramAlgebra.Block k lam ν ⊗[k]
      (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ) :=
  letI := Module.compHom (WStendhalModule k lam w ν) (action k lam w ν).toRingHom
  ModuleCat.of _ (WStendhalModule k lam w ν)

/-- The left factor of a tensor acts at the top. -/
theorem includeLeft_smul (a : StendhalDiagramAlgebra.Block k lam ν)
    (y : WStendhalModule k lam w ν) :
    action k lam w ν (a ⊗ₜ 1) y = a • y := by
  show (topAction k lam w ν a * AlgHom.opComm (bottomAction k lam w ν) 1) y = _
  rw [map_one, mul_one]
  rfl

/-- The right factor of a tensor acts at the bottom. -/
theorem includeRight_smul (b : (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)
    (y : WStendhalModule k lam w ν) :
    action k lam w ν (1 ⊗ₜ b) y = b • y := by
  show (topAction k lam w ν 1 * AlgHom.opComm (bottomAction k lam w ν) b) y = _
  rw [map_one, one_mul]
  rfl

end WStendhalModule

section Bimodule

variable [Fintype I] {C : QuantumGroup.CartanDatum I} {h : Type*} [AddCommGroup h] [Module ℂ h]
  {Rz : QuantumGroup.Realization C h} (B : Rz.InvariantForm) {k : Type v} [CommRing k]

/-- The weights of the red strands: linear forms on `h` with the values `lam a i` on the simple
coroots. When the Cartan matrix is invertible they are determined by these values. -/
abbrev RedWeights (Rz : QuantumGroup.Realization C h) (lam : Fin l → I → ℕ) : Type _ :=
  {μ : Fin l → Module.Dual ℂ h // ∀ a i, μ a (Rz.coroot i) = lam a i}

/-- The pairings `⟨μ_a, μ_b⟩` of the weights of the red strands under the invariant form. -/
def weightPairing {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam) : Fin l → Fin l → ℂ :=
  fun a b => B.form (μ.1 a) (μ.1 b)

/-- The degree of a `w`-Stendhal diagram: the sum of the degrees of its dots and crossings as for
Stendhal diagrams, and `-⟨λ, λ'⟩` for each crossing of two red strands with the weights `λ` and
`λ'`; it is a complex number.

Convention: the pairing of weights coming from the Cartan matrix is an invariant form of a realization, unique when the matrix is invertible; μ gives the weights of the red strands at the top.

See more: webster-knot-invariants-higher-rep p.63 -/
def WStendhalDiagram.degree {lam : Fin l → I → ℕ} (μ : RedWeights Rz lam)
    {w : Equiv.Perm (Fin l)} {ν : Multiset I} {s : StendhalTriple (lam ∘ ⇑w⁻¹) ν}
    {t : StendhalTriple lam ν} (D : WStendhalDiagram lam w s t) : ℂ :=
  WStendhalDiagram.pairDegree C (weightPairing B μ) D

variable (k) in
/-- Webster's graded bimodule `B̃̃_w` of `w`-Stendhal diagrams: the free `k`-module with a basis of
all `w`-Stendhal diagrams, with the red weights `μ` at the top and `w · μ` at the bottom. The
algebra `T̃̃` of Stendhal diagrams acts on the left by stacking on the top and on the right by
attaching at the bottom, a product being zero when the triples at the join differ. The degree of
a diagram is the sum of those of its dots and crossings as for Stendhal diagrams, a crossing of
two red strands with the weights `λ` and `λ'` having the complex degree `-⟨λ, λ'⟩`.

Convention: given by blocks: this is the summand of λ and ν, kept by T̃̃, whose other blocks act on it by 0, so B̃̃_w is the sum of these; pairing: an invariant form of a realization, unique for invertible C; μ_a a linear form with dominant integral values lam a on simple coroots; w·μ = μ ∘ w⁻¹.

See more: webster-knot-invariants-higher-rep p.63
See more: webster-knot-invariants-higher-rep p.63 -/
noncomputable def wStendhalBimodule (lam : Fin l → I → ℕ) (μ : RedWeights Rz lam)
    (w : Equiv.Perm (Fin l)) (ν : Multiset I) :
    RightGradedModuleCat.GradedBimodule (StendhalDiagramAlgebra.blockGrading C k lam ν)
      (StendhalDiagramAlgebra.blockGrading C k (lam ∘ ⇑w⁻¹) ν) ℂ :=
  letI top : Module (StendhalDiagramAlgebra.Block k lam ν) (WStendhalModule.bimodule k lam w ν) :=
    Module.compHom _ (Algebra.TensorProduct.includeLeft (R := k) (S := k)
      (A := StendhalDiagramAlgebra.Block k lam ν)
      (B := (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)).toRingHom
  letI bottom : Module (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ
      (WStendhalModule.bimodule k lam w ν) :=
    Module.compHom _ (Algebra.TensorProduct.includeRight (R := k)
      (A := StendhalDiagramAlgebra.Block k lam ν)
      (B := (StendhalDiagramAlgebra.Block k (lam ∘ ⇑w⁻¹) ν)ᵐᵒᵖ)).toRingHom
  { carrier := WStendhalModule.bimodule k lam w ν
    isLeftModule := top
    isRightModule := bottom
    smulComm := ⟨fun a b (y : WStendhalModule k lam w ν) => by
      show WStendhalModule.action k lam w ν (a ⊗ₜ 1)
          (WStendhalModule.action k lam w ν (1 ⊗ₜ b) y) =
        WStendhalModule.action k lam w ν (1 ⊗ₜ b) (WStendhalModule.action k lam w ν (a ⊗ₜ 1) y)
      rw [WStendhalModule.includeRight_smul, WStendhalModule.includeLeft_smul,
        WStendhalModule.includeLeft_smul, WStendhalModule.includeRight_smul]
      exact smul_comm a b y⟩
    central := fun r y =>
      (WStendhalModule.includeLeft_smul _ y).trans <|
        ((WStendhalModule.algebraMap_top_smul r y).trans
          (WStendhalModule.algebraMap_bottom_smul r y).symm).trans
          (WStendhalModule.includeRight_smul _ y).symm
    deg := fun z => (WStendhalModule.degreePiece k lam w ν
      (fun x => WStendhalDiagram.degree B μ x.2.2) z).toAddSubgroup
    isInternal := WStendhalModule.isInternal_degreePiece C (weightPairing B μ)
    smul_mem := fun {n z a} {p : WStendhalModule k lam w ν} ha hp => by
      show WStendhalModule.action k lam w ν (a ⊗ₜ 1) p ∈ WStendhalModule.degreePiece k lam w ν _ _
      rw [WStendhalModule.includeLeft_smul]
      exact WStendhalModule.smul_mem_degreePiece C (weightPairing B μ) ha hp
    op_smul_mem := fun {n z b} {p : WStendhalModule k lam w ν} hb hp => by
      show WStendhalModule.action k lam w ν (1 ⊗ₜ MulOpposite.op b) p ∈
        WStendhalModule.degreePiece k lam w ν _ _
      rw [WStendhalModule.includeRight_smul]
      exact WStendhalModule.op_smul_mem_degreePiece C (weightPairing B μ) hb hp
    algebraMap_smul_mem := fun r {z} {p : WStendhalModule k lam w ν} hp => by
      show WStendhalModule.action k lam w ν (algebraMap k _ r ⊗ₜ 1) p ∈
        WStendhalModule.degreePiece k lam w ν _ _
      rw [WStendhalModule.includeLeft_smul, WStendhalModule.algebraMap_top_smul]
      exact Submodule.smul_mem _ r hp }

end Bimodule

end KLR
