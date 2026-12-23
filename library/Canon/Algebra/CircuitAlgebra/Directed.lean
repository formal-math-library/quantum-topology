import Canon.Algebra.CircuitAlgebra.WiringDiagram
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Equiv.Sum
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.SetTheory.Cardinal.Finite

universe u v

namespace DirectedCircuitAlgebra

namespace WiringDiagram

section Plumbing

variable {T U G : Type} [Fintype G]

omit [Fintype G] in
/-- A walk through glued points read backwards: if `k` steps from `F x` reach the head `u`, at most
`k` steps of `F.symm` from `u` reach `x`. Catalogue: qt-def-directed-wiring-diagram. -/
theorem walk_back (F : T ⊕ G ≃ U ⊕ G) (k : ℕ) (x : T ⊕ G) (u : U)
    (h : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[k] (F x) = Sum.inl u) :
    ∃ j ≤ k, (Sum.elim Sum.inl fun g => F.symm (Sum.inr g))^[j] (F.symm (Sum.inl u)) = x := by
  induction k generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply] at h
    exact ⟨0, le_rfl, by rw [Function.iterate_zero_apply, ← h, Equiv.symm_apply_apply]⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply] at h
    rcases hx : F x with u₀ | g
    · rw [hx] at h
      obtain ⟨j, hj, hj'⟩ := ih x (by rw [hx]; exact h)
      exact ⟨j, hj.trans k.le_succ, hj'⟩
    · rw [hx] at h
      obtain ⟨j, hj, hj'⟩ := ih (Sum.inr g) h
      refine ⟨j + 1, by omega, ?_⟩
      rw [Function.iterate_succ_apply', hj', Sum.elim_inr, ← hx, Equiv.symm_apply_apply]

/-- A walk from a tail leaves the finite set of glued points within `Fintype.card G` steps.
Catalogue: qt-def-directed-wiring-diagram. -/
theorem walk_ends (F : T ⊕ G ≃ U ⊕ G) (t : T) :
    ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (F (Sum.inl t))).isLeft := by
  set f : U ⊕ G → U ⊕ G := Sum.elim Sum.inl fun g => F (Sum.inr g)
  have f_inl : ∀ u, f (Sum.inl u) = Sum.inl u := fun _ => rfl
  have f_inr : ∀ g, f (Sum.inr g) = F (Sum.inr g) := fun _ => rfl
  obtain ⟨x, hx⟩ : ∃ x : ℕ → U ⊕ G, ∀ k, x k = f^[k] (F (Sum.inl t)) := ⟨_, fun _ => rfl⟩
  have succ : ∀ k, x (k + 1) = f (x k) := fun k => by rw [hx, hx, Function.iterate_succ_apply']
  have back : ∀ k, (x (k + 1)).isRight → ∃ g, x k = Sum.inr g ∧ x (k + 1) = F (Sum.inr g) := by
    intro k h
    rw [succ] at h ⊢
    rcases hk : x k with u | g
    · rw [hk, f_inl] at h; simp only [Sum.isRight_inl, Bool.false_eq_true] at h
    · exact ⟨g, rfl, f_inr g⟩
  have key : ∀ k m, (x (k + m + 1)).isRight → x k ≠ x (k + m + 1) := by
    intro k
    induction k with
    | zero =>
      intro m hr he
      obtain ⟨g, -, hg⟩ := back _ hr
      rw [hg, hx, Function.iterate_zero_apply] at he
      exact Sum.inl_ne_inr (F.injective he)
    | succ k ih =>
      intro m hr he
      rw [show k + 1 + m + 1 = (k + m + 1) + 1 by omega] at hr he
      obtain ⟨g', hg'1, hg'2⟩ := back _ hr
      rw [hg'2] at he hr
      rcases hk : x k with u | g
      · rw [succ, hk, f_inl] at he; rw [← he] at hr
        simp only [Sum.isRight_inl, Bool.false_eq_true] at hr
      · rw [succ, hk, f_inr] at he
        have hgg := Sum.inr_injective (F.injective he)
        exact ih m (by rw [hg'1]; rfl) (by rw [hk, hg'1, hgg])
  rw [← hx]
  by_contra hl
  have allr : ∀ k ≤ Fintype.card G, (x k).isRight := by
    intro k hk
    rcases hxk : x k with u | g
    · refine absurd ?_ hl
      obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hk
      rw [hi, hx, Nat.add_comm, Function.iterate_add_apply, ← hx, hxk,
        Function.iterate_fixed (f_inl u)]
      rfl
    · rfl
  have hR : ∀ k (h : (x k).isRight), x k = Sum.inr ((x k).getRight h) := by
    intro k h
    generalize x k = y at h ⊢
    cases y with
    | inl _ => simp only [Sum.isRight_inl, Bool.false_eq_true] at h
    | inr _ => rfl
  have inj : Function.Injective fun k : Fin (Fintype.card G + 1) =>
      (x k).getRight (allr k (Nat.lt_succ_iff.mp k.2)) := by
    intro a b hab
    have hab' : x a = x b := by
      rw [hR a (allr a (Nat.lt_succ_iff.mp a.2)), hR b (allr b (Nat.lt_succ_iff.mp b.2))]
      exact congrArg Sum.inr hab
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · obtain ⟨m, hm⟩ : ∃ m, (b : ℕ) = a + m + 1 := ⟨b - a - 1, by omega⟩
      rw [hm] at hab'
      exact key a m (by rw [← hm]; exact allr b (Nat.lt_succ_iff.mp b.2)) hab'
    · obtain ⟨m, hm⟩ : ∃ m, (a : ℕ) = b + m + 1 := ⟨a - b - 1, by omega⟩
      rw [hm] at hab'
      exact key b m (by rw [← hm]; exact allr a (Nat.lt_succ_iff.mp a.2)) hab'.symm
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin] at hc
  omega

/-- Walking back from the end of a walk returns to its start.
Catalogue: qt-def-directed-wiring-diagram. -/
theorem walk_inv (F : T ⊕ G ≃ U ⊕ G) (t : T) :
    ((Sum.elim Sum.inl fun g => F.symm (Sum.inr g))^[Fintype.card G]
      (F.symm (Sum.inl (((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G]
        (F (Sum.inl t))).getLeft (walk_ends F t))))).getLeft (walk_ends F.symm _) = t := by
  set u := ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G]
    (F (Sum.inl t))).getLeft (walk_ends F t)
  have h1 : (Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card G] (F (Sum.inl t)) =
      Sum.inl u := Sum.eq_left_iff_getLeft_eq.mpr ⟨walk_ends F t, rfl⟩
  obtain ⟨j, hj, h2⟩ := walk_back F _ _ u h1
  obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hj
  have h3 : (Sum.elim Sum.inl fun g => F.symm (Sum.inr g))^[Fintype.card G]
      (F.symm (Sum.inl u)) = Sum.inl t := by
    rw [hi, Nat.add_comm, Function.iterate_add_apply, h2]
    exact Function.iterate_fixed rfl i
  obtain ⟨_, h4⟩ := Sum.eq_left_iff_getLeft_eq.mp h3
  exact h4

end Plumbing

/-- The composition `D(D_1, …, D_m)`: the diagram `Ds j` glued into input `j` of `D`. An arc of the
result is followed from a tail (an outer incoming point of `D` or an outgoing point of an input of
some `Ds j`) along `D.arc` and the `(Ds j).arc` alternately through the glued points until a head is
reached; closed circles are those of `D`, of every `Ds j`, and the cycles made of glued points only
(the orbits of one step on the glued points that never leave them).
Bar-Natan and Dancso (pdf p. 12) describe composition as gluing the diagrams into the inputs and
following strands through the glued points.
See more: Dancso, Halacheva and Robertson, Circuit algebras are wheeled props, §2, Definition 2.2
(pdf p. 4); Bar-Natan and Dancso, w-knotted objects II, §2.4 (pdf pp. 12 to 13).
Catalogue: qt-def-directed-wiring-diagram. -/
noncomputable def comp {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, WiringDiagram (ins' j) (ins j)) :
    WiringDiagram (fun p : Σ j, κ j => ins' p.1 p.2) out :=
  let E : (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).2) ⊕ (Σ j, Fin (ins j).1) ≃
      (Σ p : Σ j, κ j, Fin (ins' p.1 p.2).1) ⊕ (Σ j, Fin (ins j).2) :=
    (Equiv.sumComm _ _).trans <|
      ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).2)).trans <|
      (Equiv.sigmaSumDistrib (fun j => Fin (ins j).1) fun j => Σ k, Fin (ins' j k).2).symm.trans <|
      (Equiv.sigmaCongrRight fun j => (Ds j).arc).trans <|
      (Equiv.sigmaSumDistrib (fun j => Fin (ins j).2) fun j => Σ k, Fin (ins' j k).1).trans <|
      ((Equiv.refl _).sumCongr (Equiv.sigmaAssoc fun j k => Fin (ins' j k).1).symm).trans
      (Equiv.sumComm _ _)
  let F := (Equiv.sumSumSumComm _ _ _ _).trans <| (D.arc.sumCongr E).trans <|
    (Equiv.sumSumSumComm _ _ _ _).trans ((Equiv.refl _).sumCongr (Equiv.sumComm _ _))
  { arc :=
      { toFun := fun t => ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card
          ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))] (F (Sum.inl t))).getLeft (walk_ends F t)
        invFun := fun t => ((Sum.elim Sum.inl fun g => F.symm (Sum.inr g))^[Fintype.card
          ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))] (F.symm (Sum.inl t))).getLeft
            (walk_ends F.symm t)
        left_inv := walk_inv F
        right_inv := walk_inv F.symm }
    circles := D.circles + ∑ j, (Ds j).circles + Nat.card (Quot fun a b :
      {g // ((Sum.elim Sum.inl fun g => F (Sum.inr g))^[Fintype.card
        ((Σ j, Fin (ins j).2) ⊕ (Σ j, Fin (ins j).1))] (Sum.inr g)).isRight} =>
        F (Sum.inr a.1) = Sum.inr b.1) }

/-- The identity wiring diagram of type `t`: one input of type `t`, each outer incoming point joined
to the input's incoming point of the same number, each outgoing point of the input to the outer
outgoing point of the same number, no closed circles. This is the identity diagram of
Definition 2.10.
See more: Dancso, Halacheva and Robertson, Circuit algebras are wheeled props, §2, Example 2.6
(pdf p. 6); Bar-Natan and Dancso, w-knotted objects II, Definition 2.10 (pdf p. 12).
Catalogue: qt-def-directed-wiring-diagram. -/
def id (t : ℕ × ℕ) : WiringDiagram (fun _ : Fin 1 => t) t where
  arc :=
    { toFun := fun
        | Sum.inl a => Sum.inr ⟨0, a⟩
        | Sum.inr ⟨_, b⟩ => Sum.inl b
      invFun := fun
        | Sum.inl b => Sum.inr ⟨0, b⟩
        | Sum.inr ⟨_, a⟩ => Sum.inl a
      left_inv := by
        rintro (a | ⟨i, b⟩)
        · rfl
        · obtain rfl : i = 0 := Subsingleton.elim _ _; rfl
      right_inv := by
        rintro (a | ⟨i, b⟩)
        · rfl
        · obtain rfl : i = 0 := Subsingleton.elim _ _; rfl }
  circles := 0

/-- The diagram `D` with its inputs renumbered along `e`, nothing else changed. The operators' form,
after the undirected kit's `CircuitAlgebra.WiringDiagram.reindex`; the later paper prints it for
permutations of the inputs only (`σD`, Definition 2.4 (2)). It is not printed in this generality. See more: Dancso, Halacheva and Robertson, Circuit algebras are wheeled props, §2,
Definition 2.4 (2) (pdf p. 6).
Catalogue: qt-def-directed-circuit-algebra. -/
def reindex {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : WiringDiagram ins out) : WiringDiagram (ins ∘ e.symm) out where
  arc := ((Equiv.refl _).sumCongr (Equiv.sigmaCongrLeft' e)).symm.trans
    (D.arc.trans ((Equiv.refl _).sumCongr (Equiv.sigmaCongrLeft' e)))
  circles := D.circles

end WiringDiagram

end DirectedCircuitAlgebra

/-- A directed circuit algebra: sets `C (p, q)` of circuits with `p` incoming and `q` outgoing
wires, and for every directed wiring diagram an operation, such that the identity diagrams act as
identities (`act_id`, Example 2.6), the actions are compatible with composition (`act_comp`,
Definition 2.4 (1)) and with renumbering the inputs (`act_reindex`, Definition 2.4 (2) at
`ι = ι' = Fin r`).
Dictionary: `V[S^out; S^in]` is `C (|S^in|, |S^out|)`. Morphisms and colours are not declared here.
See more: Dancso, Halacheva and Robertson, Circuit algebras are wheeled props, §2, Definitions 2.1,
2.2 and 2.4, Proposition 2.3, Example 2.6, Remark 2.8 (pdf pp. 3 to 6).
Catalogue: qt-def-directed-circuit-algebra. -/
structure DirectedCircuitAlgebra : Type (u + 1) where
  /-- The circuits of each boundary type. -/
  C : ℕ × ℕ → Type u
  /-- The action of wiring diagrams. -/
  act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ},
    DirectedCircuitAlgebra.WiringDiagram ins out → (∀ i, C (ins i)) → C out
  act_id : ∀ (t : ℕ × ℕ) (x : C t),
    act (DirectedCircuitAlgebra.WiringDiagram.id t) (fun _ => x) = x
  act_comp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : DirectedCircuitAlgebra.WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, DirectedCircuitAlgebra.WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
    act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩))
  act_reindex : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : DirectedCircuitAlgebra.WiringDiagram ins out) (x : ∀ i, C (ins i)),
    act (D.reindex e) (fun i' => x (e.symm i')) = act D x

/-- A directed circuit algebra of modules: each `C (p, q)` an `R`-module and each directed wiring
diagram acting by a multilinear map, with the laws of `DirectedCircuitAlgebra`. `R = ℤ` is the
printed case (Z-modules, pdf p. 12); a commutative ring `R` widens the source.
See more: Bar-Natan and Dancso, w-knotted objects II, §2.4, Definitions 2.9 and 2.10 and the directed
sentence (pdf pp. 12 to 13).
Catalogue: qt-def-linear-directed-circuit-algebra. -/
structure LinearDirectedCircuitAlgebra (R : Type v) [CommRing R] : Type (max v (u + 1)) where
  /-- The modules of circuits of each boundary type. -/
  C : ℕ × ℕ → Type u
  [addCommGroup : ∀ t, AddCommGroup (C t)]
  [module : ∀ t, Module R (C t)]
  /-- The multilinear action of wiring diagrams. -/
  act : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ},
    DirectedCircuitAlgebra.WiringDiagram ins out → MultilinearMap R (fun i => C (ins i)) (C out)
  act_id : ∀ (t : ℕ × ℕ) (x : C t),
    act (DirectedCircuitAlgebra.WiringDiagram.id t) (fun _ => x) = x
  act_comp : ∀ {ι : Type} [Fintype ι] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (D : DirectedCircuitAlgebra.WiringDiagram ins out) {κ : ι → Type} [∀ j, Fintype (κ j)]
    {ins' : ∀ j, κ j → ℕ × ℕ} (Ds : ∀ j, DirectedCircuitAlgebra.WiringDiagram (ins' j) (ins j))
    (x : ∀ p : Σ j, κ j, C (ins' p.1 p.2)),
    act (D.comp Ds) x = act D (fun j => act (Ds j) (fun i => x ⟨j, i⟩))
  act_reindex : ∀ {ι ι' : Type} [Fintype ι] [Fintype ι'] {ins : ι → ℕ × ℕ} {out : ℕ × ℕ}
    (e : ι ≃ ι') (D : DirectedCircuitAlgebra.WiringDiagram ins out) (x : ∀ i, C (ins i)),
    act (D.reindex e) (fun i' => x (e.symm i')) = act D x

attribute [instance] LinearDirectedCircuitAlgebra.addCommGroup LinearDirectedCircuitAlgebra.module
