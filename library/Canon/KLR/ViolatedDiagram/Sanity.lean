import Canon.KLR.ViolatedDiagram
import Canon.Lemmas.KLR.OneStrand
import Canon.Lemmas.KLR.ViolatedDiagram

/-!
# Tests for violated Stendhal diagrams

The bottom and the top of a generating diagram are the triples between which it is a diagram in
the algebra `T̃^λ`. The notion `KLR.StendhalAlgebra.IsViolated` is evaluated on the diagrams
with a single piece, is compatible with stacking, and says that the first red strand has a
black strand on its left at the bottom or at the top of some piece. A violated diagram vanishes
in Webster's algebra `T^λ`. For one red strand of weight two and one black strand: the straight
diagram and the dot with the black strand on the right are not violated and do not vanish in
`T^λ`, the crossing of the two strands is violated although the leftmost strand along its
bottom is red, and the diagram with two dots is not violated although it vanishes in `T^λ`.
-/

namespace KLR.ViolatedDiagramSanity

open StendhalAlgebra (Gen genBottom genTop IsViolated)

universe u v

variable {I : Type u}

/-! ### The generating diagrams -/

section Generators

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The diagram without dots and crossings whose strands are arranged as in `s`. -/
def idemG (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₀ s

/-- The diagram with a single dot, on the black strand `a`, over the arrangement `s`. -/
def dotG (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) : Gen lam ν :=
  Sum3.in₁ (a, s)

/-- The diagram with a single crossing, of the neighbouring black strands `a` and `a + 1`, over
the arrangement `s`. -/
def crossG (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    Gen lam ν :=
  Sum3.in₂ (Sum3.in₀ ⟨(a, s), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the right of the
`m`-th red strand to its left, from the arrangement `s` to `t`. -/
def upG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₁ ⟨(m, s, t), h⟩)

/-- The diagram with a single crossing, in which a black strand passes from the left of the
`m`-th red strand to its right, from the arrangement `t` to `s`. -/
def downG {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) : Gen lam ν :=
  Sum3.in₂ (Sum3.in₂ ⟨(m, s, t), h⟩)

/-- Every generating diagram is of one of these five kinds. -/
theorem gen_cases (g : Gen lam ν) :
    (∃ s, g = idemG s) ∨ (∃ a s, g = dotG a s) ∨ (∃ a s h, g = crossG a s h) ∨
      (∃ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), g = upG h) ∨
      ∃ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t), g = downG h := by
  rcases g with s | ⟨a, s⟩ | ⟨⟨a, s⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩ | ⟨⟨m, s, t⟩, h⟩
  · exact Or.inl ⟨s, rfl⟩
  · exact Or.inr (Or.inl ⟨a, s, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨a, s, h, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨m, s, t, h, rfl⟩)))

/-- In the algebra `T̃^λ` a generating diagram is a diagram from the triple along its bottom to
the triple along its top: it absorbs the straight diagram of its top on the left and the one of
its bottom on the right. -/
theorem idem_genTop_mul_mk_mul_idem_genBottom {k : Type v} [CommRing k]
    (Q : I → I → MvPolynomial (Fin 2) k) (g : Gen lam ν) :
    StendhalAlgebra.idem Q lam (genTop g) * StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g) *
        StendhalAlgebra.idem Q lam (genBottom g) =
      StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g) :=
  StendhalAlgebra.idem_genTop_mul_mk_mul_idem_genBottom Q lam g

end Generators

/-! ### Violated triples -/

section Triples

variable {l : ℕ}

/-- With a red strand, a triple is violated exactly when the first red strand has a black strand
on its left. -/
theorem triple_isViolated_iff {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple lam ν) : s.IsViolated ↔ 0 < (s.kappa 0 : ℕ) := by
  constructor
  · rintro ⟨a, ha⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  · intro h
    have hν : 0 < Multiset.card ν := lt_of_lt_of_le h (Nat.lt_succ_iff.1 (s.kappa 0).isLt)
    exact ⟨⟨0, hν⟩, fun m => lt_of_lt_of_le h (s.kappa.monotone (Fin.zero_le m))⟩

/-- A step moves a black strand to the left of a red strand, so it leads from a violated triple
to a violated triple. -/
theorem Step.isViolated {lam : Fin l → I → ℕ} {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (hs : s.IsViolated) : t.IsViolated := by
  obtain ⟨a, ha⟩ := hs
  refine ⟨a, fun m' => ?_⟩
  by_cases hm : m' = m
  · rw [hm, h.2.1]
    exact Nat.lt_succ_of_lt (ha m)
  · rw [h.2.2 m' hm]
    exact ha m'

end Triples

/-! ### Diagrams with few pieces, and stacking -/

section Small

variable {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}

/-- The empty stack is not violated. -/
theorem not_isViolated_nil : ¬ IsViolated ([] : List (Gen lam ν)) := by
  rintro ⟨g, hg, -⟩
  exact absurd hg List.not_mem_nil

/-- A stack of two diagrams is violated exactly when one of the two is. -/
theorem isViolated_append (D D' : List (Gen lam ν)) :
    IsViolated (D ++ D') ↔ IsViolated D ∨ IsViolated D' := by
  constructor
  · rintro ⟨g, hg, h⟩
    rcases List.mem_append.1 hg with hg | hg
    · exact Or.inl ⟨g, hg, h⟩
    · exact Or.inr ⟨g, hg, h⟩
  · rintro (⟨g, hg, h⟩ | ⟨g, hg, h⟩)
    · exact ⟨g, List.mem_append_left _ hg, h⟩
    · exact ⟨g, List.mem_append_right _ hg, h⟩

/-- A diagram with a single piece is violated exactly when the leftmost strand along its bottom
or along its top is black. -/
theorem isViolated_singleton (g : Gen lam ν) :
    IsViolated [g] ↔ (genBottom g).IsViolated ∨ (genTop g).IsViolated := by
  constructor
  · rintro ⟨g', hg, h⟩
    rwa [List.mem_singleton.1 hg] at h
  · exact fun h => ⟨g, List.mem_singleton.2 rfl, h⟩

/-- The straight diagram `e(s)` is violated exactly when the triple `s` is. -/
theorem isViolated_idemG_iff (s : StendhalTriple lam ν) : IsViolated [idemG s] ↔ s.IsViolated :=
  (isViolated_singleton _).trans (or_self_iff (a := s.IsViolated))

/-- A dot does not move the strands: the diagram with a dot on `e(s)` is violated exactly when
the triple `s` is. -/
theorem isViolated_dotG_iff (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    IsViolated [dotG a s] ↔ s.IsViolated :=
  (isViolated_singleton _).trans (or_self_iff (a := s.IsViolated))

/-- A crossing of two black strands does not change the colour of the leftmost strand: the
diagram is violated exactly when the triple along its bottom is. -/
theorem isViolated_crossG_iff (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) : IsViolated [crossG a s h] ↔ s.IsViolated :=
  (isViolated_singleton _).trans (or_self_iff (a := s.IsViolated))

/-- The crossing in which a black strand passes to the left of a red strand is violated exactly
when the triple along its top is: there the black strand is further to the left. -/
theorem isViolated_upG_iff {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    IsViolated [upG h] ↔ t.IsViolated :=
  (isViolated_singleton _).trans ⟨fun h' => h'.elim (Step.isViolated h) id, Or.inr⟩

/-- The crossing in which a black strand passes to the right of a red strand is violated exactly
when the triple along its bottom is: there the black strand is further to the left. -/
theorem isViolated_downG_iff {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    IsViolated [downG h] ↔ t.IsViolated :=
  (isViolated_singleton _).trans ⟨fun h' => h'.elim id (Step.isViolated h), Or.inl⟩

/-- Without black strands no diagram is violated. -/
theorem not_isViolated_of_no_black (D : List (Gen lam (0 : Multiset I))) : ¬ IsViolated D := by
  rintro ⟨g, -, ⟨a, -⟩ | ⟨a, -⟩⟩ <;> exact a.elim0

/-- Without red strands every diagram that has a piece and a black strand is violated. -/
theorem isViolated_iff_of_no_red {lam : Fin 0 → I → ℕ} (hν : ν ≠ 0) (D : List (Gen lam ν)) :
    IsViolated D ↔ D ≠ [] := by
  constructor
  · rintro ⟨g, hg, -⟩ rfl
    exact absurd hg List.not_mem_nil
  · intro hD
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil D hD
    exact ⟨g, hg, Or.inl ⟨⟨0, Multiset.card_pos.2 hν⟩, fun m => m.elim0⟩⟩

end Small

/-- With a red strand, a diagram is violated exactly when, along the bottom or the top of one of
its pieces, the first red strand has a black strand on its left. -/
theorem isViolated_iff_kappa_zero_pos {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I}
    (D : List (Gen lam ν)) :
    IsViolated D ↔
      ∃ g ∈ D, 0 < ((genBottom g).kappa 0 : ℕ) ∨ 0 < ((genTop g).kappa 0 : ℕ) := by
  constructor
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, h.imp (triple_isViolated_iff _).1 (triple_isViolated_iff _).1⟩
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, h.imp (triple_isViolated_iff _).2 (triple_isViolated_iff _).2⟩

/-! ### Two red strands and a black strand between them -/

section Between

/-- The triple with two red strands and one black strand, with label `i`, between them. -/
def between (lam : Fin 2 → I → ℕ) (i : I) : StendhalTriple lam ({i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩,
    ⟨fun m => ⟨m, by rw [Multiset.card_singleton]; exact m.isLt⟩, fun _ _ h => h⟩⟩

/-- With two red strands and a black strand between them, the black strand is on the left of
the second red strand, but it is not the leftmost strand: the straight diagram is not violated,
and neither is a dot on it. -/
theorem not_isViolated_idemG_between (lam : Fin 2 → I → ℕ) (i : I)
    (a : Fin (Multiset.card ({i} : Multiset I))) :
    ((0 : ℕ) < (between lam i).kappa 1) ∧ ¬ IsViolated [idemG (between lam i)] ∧
      ¬ IsViolated [dotG a (between lam i)] :=
  ⟨Nat.zero_lt_one,
    fun h => lt_irrefl 0 ((triple_isViolated_iff _).1 ((isViolated_idemG_iff _).1 h)),
    fun h => lt_irrefl 0 ((triple_isViolated_iff _).1 ((isViolated_dotG_iff a _).1 h))⟩

end Between

/-! ### Violated diagrams in the algebras `T̃^λ` and `T^λ` -/

section Algebra

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The class in `T̃^λ` of a Stendhal diagram: the product of its pieces, the upper ones on
the left. -/
noncomputable def classOf (D : List (Gen lam ν)) : StendhalAlgebra Q lam ν :=
  (D.map fun g => StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)).prod

/-- The class of a stack is the product of the classes. -/
theorem classOf_append (D D' : List (Gen lam ν)) :
    classOf Q lam (D ++ D') = classOf Q lam D * classOf Q lam D' := by
  unfold classOf
  rw [List.map_append, List.prod_append]

/-- A generating diagram whose bottom or top is violated vanishes in `T^λ`. -/
theorem mk_gen_eq_zero (g : Gen lam ν) (h : (genBottom g).IsViolated ∨ (genTop g).IsViolated) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k g)) = 0 := by
  have h1 := TensorProductAlgebra.mk_prod_eq_zero_of_isViolated Q lam (D := [g])
    ⟨g, List.mem_singleton.2 rfl, h⟩
  rwa [List.map_singleton, List.prod_singleton] at h1

/-- A violated Stendhal diagram vanishes in Webster's tensor product algebra `T^λ`, the quotient
of `T̃^λ` by the violated diagrams. -/
theorem mk_classOf_eq_zero {D : List (Gen lam ν)} (hD : IsViolated D) :
    TensorProductAlgebra.mk Q lam (classOf Q lam D) = 0 :=
  TensorProductAlgebra.mk_prod_eq_zero_of_isViolated Q lam hD

end Algebra

/-! ### One red strand and one black strand -/

section OneStrand

open StendhalTriple (oneRight oneLeft oneRight_step oneLeft_isViolated)

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (lam : Fin 1 → I → ℕ)
  (i : I)

/-- The triple with the black strand on the right of the red strand is not violated. -/
theorem not_isViolated_oneRight : ¬ (oneRight lam i).IsViolated := fun h =>
  lt_irrefl 0 ((triple_isViolated_iff _).1 h)

/-- The straight diagram with the black strand on the right of the red strand is not
violated, and neither is a dot on it. -/
theorem not_isViolated_idemG_oneRight (a : Fin (Multiset.card ({i} : Multiset I))) :
    ¬ IsViolated [idemG (oneRight lam i)] ∧ ¬ IsViolated [dotG a (oneRight lam i)] :=
  ⟨fun h => not_isViolated_oneRight lam i ((isViolated_idemG_iff _).1 h),
    fun h => not_isViolated_oneRight lam i ((isViolated_dotG_iff a _).1 h)⟩

/-- The crossing in which the black strand passes to the left of the red strand is violated,
at its top, although the leftmost strand along its bottom is red; so is the crossing back,
at its bottom. -/
theorem isViolated_upG_oneRight_step :
    IsViolated [upG (oneRight_step (lam := lam) (i := i))] ∧
      IsViolated [downG (oneRight_step (lam := lam) (i := i))] ∧
      ¬ (genBottom (upG (oneRight_step (lam := lam) (i := i)))).IsViolated :=
  ⟨(isViolated_upG_iff _).2 oneLeft_isViolated, (isViolated_downG_iff _).2 oneLeft_isViolated,
    not_isViolated_oneRight lam i⟩

/-- A stack that contains this crossing is violated, whatever the other pieces are. -/
theorem isViolated_of_mem_upG (D D' : List (Gen lam ({i} : Multiset I))) :
    IsViolated (D ++ upG (oneRight_step (lam := lam) (i := i)) :: D') :=
  (isViolated_append _ _).2 (Or.inr ((isViolated_append [_] D').2
    (Or.inl (isViolated_upG_oneRight_step lam i).1)))

/-- For a red strand of weight two, the straight diagram with the black strand on the right and
the dot on it, which are not violated, do not vanish in `T^λ`. -/
theorem mk_classOf_ne_zero [Nontrivial k] (hlam : lam 0 i = 2)
    (a : Fin (Multiset.card ({i} : Multiset I))) :
    TensorProductAlgebra.mk Q lam (classOf Q lam [idemG (oneRight lam i)]) ≠ 0 ∧
      TensorProductAlgebra.mk Q lam (classOf Q lam [dotG a (oneRight lam i)]) ≠ 0 := by
  have e1 : classOf Q lam [idemG (oneRight lam i)] =
      StendhalAlgebra.idem Q lam (oneRight lam i) := by
    unfold classOf
    rw [List.map_singleton, List.prod_singleton]
    rfl
  have e2 : classOf Q lam [dotG a (oneRight lam i)] =
      StendhalAlgebra.dot Q lam a (oneRight lam i) := by
    unfold classOf
    rw [List.map_singleton, List.prod_singleton]
    rfl
  rw [e1, e2]
  constructor
  · intro h
    have h1 := congrArg (TensorProductAlgebra.dualRep Q lam i hlam) h
    rw [TensorProductAlgebra.mk_idem, TensorProductAlgebra.dualRep_idem Q lam i hlam rfl,
      map_zero] at h1
    exact one_ne_zero h1
  · intro h
    have h1 := congrArg (TensorProductAlgebra.dualRep Q lam i hlam) h
    rw [TensorProductAlgebra.dualRep_dot Q lam i hlam a rfl, map_zero] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
    exact one_ne_zero h2

/-- For a red strand of weight two, the diagram with two dots on the black strand on the right
of the red strand is not violated, yet it vanishes in `T^λ`: the violated diagrams generate the
kernel of `T̃^λ → T^λ` as an ideal, they are not all of it. -/
theorem not_isViolated_and_mk_classOf_eq_zero (hlam : lam 0 i = 2) :
    ¬ IsViolated [dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i),
        dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i)] ∧
      TensorProductAlgebra.mk Q lam (classOf Q lam
        [dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i),
          dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i)]) = 0 := by
  constructor
  · intro h
    rcases (isViolated_append [_] [_]).1 h with h | h <;>
      exact not_isViolated_oneRight lam i ((isViolated_dotG_iff _ _).1 h)
  · have h := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam
      (oneRight_step (lam := lam) (i := i)) oneLeft_isViolated
    have hs : (oneRight lam i).seq (oneRight_step (lam := lam) (i := i)).strand = i := rfl
    rw [hs, hlam, pow_two, mul_assoc, StendhalAlgebra.dot_mul_idem] at h
    have e : classOf Q lam
        [dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i),
          dotG (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i)] =
        StendhalAlgebra.dot Q lam (oneRight_step (lam := lam) (i := i)).strand (oneRight lam i) *
          StendhalAlgebra.dot Q lam (oneRight_step (lam := lam) (i := i)).strand
            (oneRight lam i) := by
      unfold classOf
      rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton]
      rfl
    rw [e]
    exact h

end OneStrand

end KLR.ViolatedDiagramSanity
