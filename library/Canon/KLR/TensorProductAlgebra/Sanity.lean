import Canon.KLR.TensorProductAlgebra
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.OneStrand
import Canon.Lemmas.KLR.NilHeckeStrand
import Canon.Lemmas.KLR.TensorProductFlip
import Canon.Lemmas.KLR.TensorProductGrading
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Tests for Webster's tensor product algebras

Tests for `KLR.StendhalTriple`, `KLR.StendhalAlgebra`, `KLR.TensorProductAlgebra`, its
idempotents and its grading: the triples and their steps, Webster's representation of `T̃^λ` by
matrices over a representation of the Khovanov–Lauda–Rouquier algebra, the cases without red
strands and without black strands, the relations (4.1a), (4.1b), (4.2) and those of isotopy as
equations between diagrams, the cyclotomic relation, the truncated polynomial ring as
the algebra of one red strand and one black strand, the algebra of rank five of two red strands
and one black strand, the reflection of diagrams, the degrees of the generators, the direct
sum of the homogeneous components, and the nilHecke algebra of two black strands as a graded
representation.
-/

namespace KLR.TensorProductAlgebraTest

open KLRAlgebra (Seq lo hi)

universe u v w

variable {I : Type u}

/-! ### Stendhal triples -/

/-- For every list of weights of red strands and every multiset of labels there is a Stendhal
triple: all black strands may stand on the right of all red strands. -/
theorem nonempty_stendhalTriple {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Nonempty (StendhalTriple lam ν) := by
  obtain ⟨i⟩ := KLRAlgebra.Seq.nonempty ν
  exact ⟨⟨i, ⟨fun _ => 0, monotone_const⟩⟩⟩

/-- A triple is determined by the labels of its black strands and the positions of its red
strands. -/
theorem stendhalTriple_ext {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    {s t : StendhalTriple lam ν}
    (h1 : s.seq = t.seq) (h2 : ∀ m, s.kappa m = t.kappa m) : s = t :=
  StendhalTriple.ext h1 (OrderHom.ext _ _ (funext h2))

/-- There are finitely many triples for given red strands and labels. -/
theorem finite_stendhalTriple {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Finite (StendhalTriple lam ν) :=
  StendhalTriple.finite

/-- With one black strand and `l` red strands there are `l + 1` triples: the black strand has
`0`, `1`, …, or `l` red strands on its left. -/
theorem natCard_stendhalTriple_singleton {l : ℕ} (lam : Fin l → I → ℕ) (i : I) :
    Nat.card (StendhalTriple lam ({i} : Multiset I)) = l + 1 := by
  rw [← Nat.card_eq_of_bijective _ (TensorProductAlgebra.onePos_bijective lam i),
    Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The sequence `(i, j, i)` of labels. -/
def seqIJI (i j : I) : Seq ({i, j, i} : Multiset I) := ⟨![i, j, i], rfl⟩

/-- The triple `i = (i, j, i)`, `κ = (1 ↦ 0, 2 ↦ 1)` of the source (with positions counted from
`0`), for two red strands with any weights: the first red strand on the left of all black
strands, the second with one black strand on its left. -/
def sampleTriple (lam : Fin 2 → I → ℕ) (i j : I) : StendhalTriple lam ({i, j, i} : Multiset I) :=
  ⟨seqIJI i j, ⟨![0, 1], by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all⟩⟩

/-- The sample triple is not violated: its leftmost strand is red. -/
theorem sampleTriple_not_isViolated (lam : Fin 2 → I → ℕ) (i j : I) :
    ¬ (sampleTriple lam i j).IsViolated := by
  rintro ⟨a, ha⟩
  have h0 : (a : ℕ) < 0 := ha 0
  omega

/-- In the sample triple the second red strand stands between the first two black strands, so
only the last two black strands are neighbours. -/
theorem sampleTriple_adjacent_iff (lam : Fin 2 → I → ℕ) (i j : I)
    (a : Fin (Multiset.card ({i, j, i} : Multiset I) - 1)) :
    (sampleTriple lam i j).Adjacent a ↔ (a : ℕ) = 1 := by
  have ha : (a : ℕ) < 2 := a.isLt
  constructor
  · intro h
    have h1 : (1 : ℕ) ≠ (a : ℕ) + 1 := h 1
    omega
  · intro h m
    show ((sampleTriple lam i j).kappa m : ℕ) ≠ (a : ℕ) + 1
    fin_cases m
    · show (0 : ℕ) ≠ (a : ℕ) + 1
      omega
    · show (1 : ℕ) ≠ (a : ℕ) + 1
      omega

/-- The sequence `(i, i, j)` of labels. -/
def seqIIJ (i j : I) : Seq ({i, j, i} : Multiset I) :=
  ⟨![i, i, j], congrArg (i ::ₘ ·) (Multiset.pair_comm i j)⟩

/-- The triple `i = (i, i, j)`, `κ = (1 ↦ 0, 2 ↦ 0)` of the source: both red strands on the
left of all black strands. -/
def sampleTripleTop (lam : Fin 2 → I → ℕ) (i j : I) :
    StendhalTriple lam ({i, j, i} : Multiset I) :=
  ⟨seqIIJ i j, ⟨fun _ => 0, monotone_const⟩⟩

/-- In the second sample triple all black strands are neighbours, and it is not violated. -/
theorem sampleTripleTop_adjacent_and_not_isViolated (lam : Fin 2 → I → ℕ) (i j : I) :
    (∀ a, (sampleTripleTop lam i j).Adjacent a) ∧ ¬ (sampleTripleTop lam i j).IsViolated := by
  refine ⟨fun a m => ?_, ?_⟩
  · show (0 : ℕ) ≠ (a : ℕ) + 1
    omega
  · rintro ⟨a, ha⟩
    have h0 : (a : ℕ) < 0 := ha 0
    omega

/-- The two sample triples are the bottom and the top of a diagram, as in the source: from
`(i, j, i)`, `κ = (0, 1)` the first black strand crosses the second red strand towards the
right, which is a step backwards, and then the last two black strands cross. -/
theorem exists_step_sampleTriple (lam : Fin 2 → I → ℕ) (i j : I) :
    ∃ t : StendhalTriple lam ({i, j, i} : Multiset I),
      t.Step 1 (sampleTriple lam i j) ∧
        t.swap ⟨1, by exact Nat.one_lt_two⟩ = sampleTripleTop lam i j := by
  refine ⟨⟨seqIJI i j, ⟨fun _ => 0, monotone_const⟩⟩, ⟨rfl, rfl, fun m' hm' => ?_⟩, ?_⟩
  · fin_cases m'
    · rfl
    · exact absurd rfl hm'
  · refine StendhalTriple.ext (Subtype.ext (funext fun a => ?_)) rfl
    fin_cases a <;> rfl

/-- With at least one red strand, a triple is violated exactly when the first red strand has a
black strand on its left: `κ(1) > 0` in the numbering of the source. -/
theorem isViolated_iff_kappa_zero_pos {l : ℕ} {lam : Fin (l + 1) → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple lam ν) :
    s.IsViolated ↔ 0 < (s.kappa 0 : ℕ) := by
  constructor
  · rintro ⟨a, ha⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (ha 0)
  · intro h
    have hn : 0 < Multiset.card ν := by
      have := (s.kappa 0).isLt
      omega
    refine ⟨⟨0, hn⟩, fun m => ?_⟩
    have : s.kappa 0 ≤ s.kappa m := s.kappa.monotone (Fin.zero_le m)
    exact lt_of_lt_of_le h this

/-- Without red strands, a triple is violated exactly when there is a black strand. -/
theorem isViolated_iff_of_no_red {lam : Fin 0 → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple lam ν) :
    s.IsViolated ↔ 0 < Multiset.card ν := by
  constructor
  · rintro ⟨a, -⟩
    exact lt_of_le_of_lt (Nat.zero_le _) a.isLt
  · intro h
    exact ⟨⟨0, h⟩, fun m => m.elim0⟩

/-- A black strand can cross the `m`-th red strand towards the left exactly when the strand
next to the red strand on its right is black. -/
theorem exists_step_iff {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    (s : StendhalTriple lam ν) (m : Fin l) :
    (∃ t, s.Step m t) ↔
      (s.kappa m : ℕ) < Multiset.card ν ∧ ∀ m', m < m' → s.kappa m < s.kappa m' := by
  constructor
  · rintro ⟨t, h⟩
    have h1 := h.kappa_eq
    refine ⟨?_, fun m' hm' => ?_⟩
    · have := (t.kappa m).isLt
      omega
    · have h2 := t.kappa.monotone (le_of_lt hm')
      rw [h.kappa_eq_of_ne (ne_of_gt hm'), Fin.le_def] at h2
      rw [Fin.lt_def]
      omega
  · rintro ⟨h1, h2⟩
    exact s.exists_step m h1 h2

/-- The triple reached by a step at a given red strand is unique. -/
theorem step_unique {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    {s t t' : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) (h' : s.Step m t') : t = t' :=
  h.unique h'

/-- In a step the black strand that crosses the `m`-th red strand is the one with `κ(m)` black
strands on its left, and afterwards the red strand has one more black strand on its left. -/
theorem step_strand {l : ℕ} {lam : Fin l → I → ℕ} {ν : Multiset I}
    {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    (h.strand : ℕ) = s.kappa m ∧ (t.kappa m : ℕ) = s.kappa m + 1 :=
  ⟨rfl, h.kappa_eq⟩

/-! ### The algebra of Stendhal diagrams -/

section Stendhal

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- For one red strand and `n` black strands: `x` times the matrix unit of size `n + 1` that
leads from the triples with as many black strands on the left of the red strand as `t` to those
with as many as `s`. -/
abbrev matrixUnit {lam : Fin 1 → I → ℕ} {ν : Multiset I} {C : Type w} [Ring C]
    (s t : StendhalTriple lam ν) (x : C) :
    Matrix (Fin (Multiset.card ν + 1)) (Fin (Multiset.card ν + 1)) C :=
  Matrix.single (s.kappa 0) (t.kappa 0) x

/-- Webster's representation for one red strand of weight `λ`: for every representation `ρ` of
`R(ν)` the algebra `T̃^λ` acts by matrices of size `n + 1` over it, where the matrix unit
`E_{a b}` leads from the triples with `b` black strands on the left of the red strand to those
with `a`. A diagram without crossings of the red strand acts as in `R(ν)`, a black strand with
label `i` crossing the red strand towards the left by the identity, and crossing it towards the
right by `x^(λ^i)` for the dot `x` on that strand. -/
theorem exists_rep_of_klr (lam : Fin 1 → I → ℕ) (ν : Multiset I) {C : Type w} [Ring C]
    [Algebra k C] (ρ : KLRAlgebra Q ν →ₐ[k] C) :
    ∃ f : StendhalAlgebra Q lam ν →ₐ[k]
        Matrix (Fin (Multiset.card ν + 1)) (Fin (Multiset.card ν + 1)) C,
      (∀ s, f (StendhalAlgebra.idem Q lam s) = matrixUnit s s (ρ (KLRAlgebra.idem Q s.seq))) ∧
      (∀ a s, f (StendhalAlgebra.dot Q lam a s) =
        matrixUnit s s (ρ (KLRAlgebra.dot Q a s.seq))) ∧
      (∀ a s h, f (StendhalAlgebra.cross Q lam a s h) =
        matrixUnit s s (ρ (KLRAlgebra.cross Q a s.seq))) ∧
      (∀ (s t : StendhalTriple lam ν) (h : s.Step 0 t), f (StendhalAlgebra.up Q lam h) =
        matrixUnit t s (ρ (KLRAlgebra.idem Q s.seq))) ∧
      (∀ (s t : StendhalTriple lam ν) (h : s.Step 0 t), f (StendhalAlgebra.down Q lam h) =
        matrixUnit s t (ρ (KLRAlgebra.dot Q h.strand s.seq ^ lam 0 (s.seq h.strand) *
          KLRAlgebra.idem Q s.seq))) :=
  ⟨StendhalAlgebra.matrixRep Q lam ρ, StendhalAlgebra.matrixRep_idem Q lam ρ,
    StendhalAlgebra.matrixRep_dot Q lam ρ, StendhalAlgebra.matrixRep_cross Q lam ρ,
    fun _ _ h => StendhalAlgebra.matrixRep_up Q lam ρ h,
    fun _ _ h => StendhalAlgebra.matrixRep_down Q lam ρ h⟩

/-- Without red strands, `T̃^λ` is the Khovanov–Lauda–Rouquier algebra `R(ν)`, generator by
generator. -/
theorem exists_algEquiv_klr (lam : Fin 0 → I → ℕ) (ν : Multiset I) :
    ∃ e : StendhalAlgebra Q lam ν ≃ₐ[k] KLRAlgebra Q ν,
      (∀ s, e (StendhalAlgebra.idem Q lam s) = KLRAlgebra.idem Q s.seq) ∧
      (∀ a s, e (StendhalAlgebra.dot Q lam a s) = KLRAlgebra.dot Q a s.seq) ∧
      (∀ a s h, e (StendhalAlgebra.cross Q lam a s h) = KLRAlgebra.cross Q a s.seq) :=
  ⟨StendhalAlgebra.equivKLR Q lam, StendhalAlgebra.toKLR_idem Q lam,
    StendhalAlgebra.toKLR_dot Q lam, StendhalAlgebra.toKLR_cross Q lam⟩

/-- Without black strands, `T̃^λ` is the ground ring. -/
theorem stendhalAlgebra_zero_bijective {l : ℕ} (lam : Fin l → I → ℕ) :
    Function.Bijective (algebraMap k (StendhalAlgebra Q lam (0 : Multiset I))) :=
  StendhalAlgebra.algebraMap_zero_bijective Q lam

/-- A black strand with label `i` that crosses the `m`-th red strand to the left and comes back
is the straight strand with `λ_m^i` dots. -/
theorem down_mul_up {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra.down Q lam h * StendhalAlgebra.up Q lam h =
      StendhalAlgebra.dot Q lam h.strand s ^ lam m (s.seq h.strand) *
        StendhalAlgebra.idem Q lam s :=
  StendhalAlgebra.down_mul_up Q lam h

/-- The same on the other side of the red strand. -/
theorem up_mul_down {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra.up Q lam h * StendhalAlgebra.down Q lam h =
      StendhalAlgebra.dot Q lam h.strand t ^ lam m (s.seq h.strand) *
        StendhalAlgebra.idem Q lam t :=
  StendhalAlgebra.up_mul_down Q lam h

/-- Dots pass through crossings of black and red strands. -/
theorem up_mul_dot {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (b : Fin (Multiset.card ν)) {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra.up Q lam h * StendhalAlgebra.dot Q lam b s =
      StendhalAlgebra.dot Q lam b t * StendhalAlgebra.up Q lam h :=
  StendhalAlgebra.up_mul_dot Q lam b h

/-- Relation (4.1a) for different labels: a crossing of two black strands with different labels
passes through a red strand that stands between them. On the left the strands cross on the
right of the red strand, on the right they cross on its left. -/
theorem up_mul_cross_mul_down_of_ne {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {r s t : StendhalTriple lam ν}
    (h1 : r.Step m s) (h2 : s.Step m t) (h1' : (r.swap a).Step m (s.swap a))
    (h2' : (s.swap a).Step m (t.swap a)) (hr : r.Adjacent a) (ht : t.Adjacent a)
    (hc : h1.strand = lo a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    StendhalAlgebra.up Q lam h1' * StendhalAlgebra.cross Q lam a r hr *
        StendhalAlgebra.down Q lam h1 =
      StendhalAlgebra.down Q lam h2' * StendhalAlgebra.cross Q lam a t ht *
        StendhalAlgebra.up Q lam h2 :=
  StendhalAlgebra.up_mul_cross_mul_down_of_ne Q lam a h1 h2 hr ht hc hne

/-- Relation (4.1a) for equal labels: for two black strands with the same label `i` the two
sides differ by the sum over `j + j' + 1 = λ_m^i` of the straight diagrams with `j` dots on the
left black strand and `j'` dots on the right one. -/
theorem up_mul_cross_mul_down_of_eq {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {r s t : StendhalTriple lam ν}
    (h1 : r.Step m s) (h2 : s.Step m t) (h1' : (r.swap a).Step m (s.swap a))
    (h2' : (s.swap a).Step m (t.swap a)) (hr : r.Adjacent a) (ht : t.Adjacent a)
    (hc : h1.strand = lo a) (heq : s.seq (lo a) = s.seq (hi a)) :
    StendhalAlgebra.up Q lam h1' * StendhalAlgebra.cross Q lam a r hr *
        StendhalAlgebra.down Q lam h1 =
      StendhalAlgebra.down Q lam h2' * StendhalAlgebra.cross Q lam a t ht *
        StendhalAlgebra.up Q lam h2 +
      ∑ j ∈ Finset.range (lam m (s.seq (lo a))),
        StendhalAlgebra.idem Q lam s * StendhalAlgebra.dot Q lam (lo a) s ^ j *
          StendhalAlgebra.dot Q lam (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j) :=
  StendhalAlgebra.up_mul_cross_mul_down_of_eq Q lam a h1 h2 hr ht hc heq

/-- Relation (4.1b): a crossing of two black strands passes through a red strand that both
strands cross towards the left. -/
theorem up_mul_up_mul_cross {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t u : StendhalTriple lam ν}
    (h1 : s.Step m t) (h2 : t.Step m u) (h1' : (s.swap a).Step m (t.swap a))
    (h2' : (t.swap a).Step m (u.swap a)) (hs : s.Adjacent a) (hu : u.Adjacent a)
    (hc : h1.strand = lo a) :
    StendhalAlgebra.up Q lam h2' * StendhalAlgebra.up Q lam h1' *
        StendhalAlgebra.cross Q lam a s hs =
      StendhalAlgebra.cross Q lam a u hu * StendhalAlgebra.up Q lam h2 *
        StendhalAlgebra.up Q lam h1 :=
  StendhalAlgebra.up_mul_up_mul_cross Q lam a h1 h2 hs hu hc

/-- The mirror image of (4.1b): a crossing of two black strands passes through a red strand that
both strands cross towards the right. -/
theorem down_mul_down_mul_cross {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t u : StendhalTriple lam ν}
    (h1 : s.Step m t) (h2 : t.Step m u) (h1' : (s.swap a).Step m (t.swap a))
    (h2' : (t.swap a).Step m (u.swap a)) (hs : s.Adjacent a) (hu : u.Adjacent a)
    (hc : h1.strand = lo a) :
    StendhalAlgebra.down Q lam h1' * StendhalAlgebra.down Q lam h2' *
        StendhalAlgebra.cross Q lam a u hu =
      StendhalAlgebra.cross Q lam a s hs * StendhalAlgebra.down Q lam h1 *
        StendhalAlgebra.down Q lam h2 :=
  StendhalAlgebra.down_mul_down_mul_cross Q lam a h1 h2 hs hu hc

/-- Isotopy: a crossing of two black strands commutes with a crossing of another black strand
with a red strand, in either direction. -/
theorem cross_mul_up_and_cross_mul_down {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (h' : (s.swap a).Step m (t.swap a)) (hs : s.Adjacent a) (ht : t.Adjacent a) :
    StendhalAlgebra.cross Q lam a t ht * StendhalAlgebra.up Q lam h =
        StendhalAlgebra.up Q lam h' * StendhalAlgebra.cross Q lam a s hs ∧
      StendhalAlgebra.cross Q lam a s hs * StendhalAlgebra.down Q lam h =
        StendhalAlgebra.down Q lam h' * StendhalAlgebra.cross Q lam a t ht :=
  ⟨StendhalAlgebra.cross_mul_up Q lam a h hs ht, StendhalAlgebra.cross_mul_down Q lam a h hs ht⟩

/-- Isotopy: crossings of black strands with two different red strands commute, when both go
to the left, when both go to the right, and when one goes each way. -/
theorem up_mul_up_comm {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {m m' : Fin l}
    {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m' u) (h1' : s.Step m' t')
    (h2' : t'.Step m u) (hm : m ≠ m') :
    StendhalAlgebra.up Q lam h2 * StendhalAlgebra.up Q lam h1 =
        StendhalAlgebra.up Q lam h2' * StendhalAlgebra.up Q lam h1' ∧
      StendhalAlgebra.down Q lam h1 * StendhalAlgebra.down Q lam h2 =
        StendhalAlgebra.down Q lam h1' * StendhalAlgebra.down Q lam h2' ∧
      StendhalAlgebra.down Q lam h2' * StendhalAlgebra.up Q lam h2 =
        StendhalAlgebra.up Q lam h1' * StendhalAlgebra.down Q lam h1 :=
  ⟨StendhalAlgebra.up_mul_up_comm Q lam h1 h2 h1' h2' hm,
    StendhalAlgebra.down_mul_down_comm Q lam h1 h2 h1' h2' hm,
    StendhalAlgebra.down_mul_up_comm Q lam h2 h2' h1 h1' hm.symm⟩

/-- Two homomorphisms from `T̃^λ` that agree on the idempotents, the dots and the crossings are
equal: these diagrams generate the algebra. -/
theorem stendhalAlgebra_hom_ext {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {A : Type w}
    [Ring A] [Algebra k A] {f g : StendhalAlgebra Q lam ν →ₐ[k] A}
    (h1 : ∀ s, f (StendhalAlgebra.idem Q lam s) = g (StendhalAlgebra.idem Q lam s))
    (h2 : ∀ a s, f (StendhalAlgebra.dot Q lam a s) = g (StendhalAlgebra.dot Q lam a s))
    (h3 : ∀ a s h, f (StendhalAlgebra.cross Q lam a s h) = g (StendhalAlgebra.cross Q lam a s h))
    (h4 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (StendhalAlgebra.up Q lam h) = g (StendhalAlgebra.up Q lam h))
    (h5 : ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
      f (StendhalAlgebra.down Q lam h) = g (StendhalAlgebra.down Q lam h)) : f = g :=
  StendhalAlgebra.hom_ext Q lam h1 h2 h3 h4 h5

/-- The reflection of diagrams about a horizontal axis: an involution of `T̃^λ` that reverses
products, fixes the idempotents and the dots, turns the crossing of two black strands from `s`
to `s_a s` into the one from `s_a s` to `s`, and exchanges the two crossings of a black strand
with a red strand. -/
theorem exists_reflection {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    ∃ φ : StendhalAlgebra Q lam ν →ₗ[k] StendhalAlgebra Q lam ν,
      (∀ x y, φ (x * y) = φ y * φ x) ∧ (∀ x, φ (φ x) = x) ∧
      (∀ s, φ (StendhalAlgebra.idem Q lam s) = StendhalAlgebra.idem Q lam s) ∧
      (∀ a s, φ (StendhalAlgebra.dot Q lam a s) = StendhalAlgebra.dot Q lam a s) ∧
      (∀ a s h, φ (StendhalAlgebra.cross Q lam a s h) =
        StendhalAlgebra.cross Q lam a (s.swap a) h) ∧
      ∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
        φ (StendhalAlgebra.up Q lam h) = StendhalAlgebra.down Q lam h ∧
          φ (StendhalAlgebra.down Q lam h) = StendhalAlgebra.up Q lam h :=
  ⟨StendhalAlgebra.flip Q lam, StendhalAlgebra.flip_mul Q lam, StendhalAlgebra.flip_flip Q lam,
    StendhalAlgebra.flip_idem Q lam, StendhalAlgebra.flip_dot Q lam,
    StendhalAlgebra.flip_cross Q lam,
    fun _ _ _ h => ⟨StendhalAlgebra.flip_up Q lam h, StendhalAlgebra.flip_down Q lam h⟩⟩

end Stendhal

/-! ### The tensor product algebra and its idempotents -/

section Tensor

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-- `T^λ` is a quotient of `T̃^λ`. -/
theorem mk_surjective {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Function.Surjective
      (TensorProductAlgebra.mk Q lam : StendhalAlgebra Q lam ν → TensorProductAlgebra Q lam ν) :=
  TensorProductAlgebra.mk_surjective Q lam

/-- The idempotent of a violated triple is zero in `T^λ`. -/
theorem idem_eq_zero_of_isViolated {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    {s : StendhalTriple lam ν} (h : s.IsViolated) : TensorProductAlgebra.idem Q lam s = 0 :=
  TensorProductAlgebra.idem_eq_zero_of_isViolated Q lam h

/-- The `e(i, κ)` are idempotents. -/
theorem idem_mul_idem {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} (s : StendhalTriple lam ν) :
    TensorProductAlgebra.idem Q lam s * TensorProductAlgebra.idem Q lam s =
      TensorProductAlgebra.idem Q lam s :=
  TensorProductAlgebra.idem_mul_idem Q lam s

/-- The idempotents of different triples are orthogonal. -/
theorem idem_mul_idem_of_ne {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    {s t : StendhalTriple lam ν} (h : s ≠ t) :
    TensorProductAlgebra.idem Q lam s * TensorProductAlgebra.idem Q lam t = 0 :=
  TensorProductAlgebra.idem_mul_idem_of_ne Q lam h

/-- A diagram from `s` to `t` absorbs the idempotent of `s` at its bottom and that of `t` at its
top: a dot leads from `s` to `s`, a crossing of black strands from `s` to `s_a s`, and the two
crossings of a black strand with a red one lead from `s` to `t` and from `t` to `s`. -/
theorem idem_mul_mk_mul_idem {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s : StendhalTriple lam ν) :
    (∀ a, TensorProductAlgebra.idem Q lam s *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) *
          TensorProductAlgebra.idem Q lam s =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s)) ∧
      (∀ a h, TensorProductAlgebra.idem Q lam (s.swap a) *
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h) *
          TensorProductAlgebra.idem Q lam s =
        TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h)) ∧
      ∀ (m : Fin l) (t : StendhalTriple lam ν) (h : s.Step m t),
        TensorProductAlgebra.idem Q lam t *
            TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) *
            TensorProductAlgebra.idem Q lam s =
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) ∧
        TensorProductAlgebra.idem Q lam s *
            TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) *
            TensorProductAlgebra.idem Q lam t =
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) := by
  have key : ∀ (u v : StendhalTriple lam ν) (x : StendhalAlgebra Q lam ν),
      StendhalAlgebra.idem Q lam u * x * StendhalAlgebra.idem Q lam v = x →
      TensorProductAlgebra.idem Q lam u * TensorProductAlgebra.mk Q lam x *
          TensorProductAlgebra.idem Q lam v =
        TensorProductAlgebra.mk Q lam x := fun u v x hx => by
    conv_rhs => rw [← hx, map_mul, map_mul]
    rfl
  exact ⟨fun a => key _ _ _ (StendhalAlgebra.idem_mul_dot_mul_idem Q lam a s),
    fun a h => key _ _ _ (StendhalAlgebra.idem_mul_cross_mul_idem Q lam a s h),
    fun _ _ h => ⟨key _ _ _ (StendhalAlgebra.idem_mul_up_mul_idem Q lam h),
      key _ _ _ (StendhalAlgebra.idem_mul_down_mul_idem Q lam h)⟩⟩

/-- The idempotents add up to `1`. -/
theorem finsum_idem {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    ∑ᶠ s : StendhalTriple lam ν, TensorProductAlgebra.idem Q lam s = 1 := by
  rw [finsum_eq_sum_of_fintype]
  exact TensorProductAlgebra.sum_idem Q lam

/-- The cyclotomic relation: when a black strand with label `i` stands directly on the right of
the `m`-th red strand and moving it to the left gives a violated triple, the straight diagram
with `λ_m^i` dots on this strand is zero in `T^λ`. -/
theorem mk_dot_pow_mul_idem_eq_zero {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (ht : t.IsViolated) :
    TensorProductAlgebra.mk Q lam
      (StendhalAlgebra.dot Q lam h.strand s ^ lam m (s.seq h.strand) *
        StendhalAlgebra.idem Q lam s) = 0 :=
  TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam h ht

/-- If its label `i` has `λ_m^i = 0`, the idempotent of the triple is zero. With one red strand on
the left of all black strands, `e(i₁, …, iₙ)` thus vanishes when the label `i₁` of the leftmost
black strand has `λ^{i₁} = 0`. -/
theorem idem_eq_zero_of_weight_eq_zero {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {m : Fin l}
    {s t : StendhalTriple lam ν} (h : s.Step m t) (ht : t.IsViolated)
    (h0 : lam m (s.seq h.strand) = 0) : TensorProductAlgebra.idem Q lam s = 0 := by
  have h1 := TensorProductAlgebra.mk_dot_pow_mul_idem_eq_zero Q lam h ht
  rwa [h0, pow_zero, one_mul] at h1

/-- Without black strands, `T^λ` is the ground ring. -/
theorem tensorProductAlgebra_zero_bijective {l : ℕ} (lam : Fin l → I → ℕ) :
    Function.Bijective (algebraMap k (TensorProductAlgebra Q lam (0 : Multiset I))) :=
  TensorProductAlgebra.algebraMap_zero_bijective Q lam

/-- Without red strands, `T^λ` is zero as soon as there is a black strand. -/
theorem subsingleton_of_no_red (lam : Fin 0 → I → ℕ) {ν : Multiset I} (hν : ν ≠ 0) :
    Subsingleton (TensorProductAlgebra Q lam ν) :=
  TensorProductAlgebra.subsingleton_of_no_red Q lam hν

/-- One red strand with `λ^i = 2` and one black strand with label `i`: the algebra `T^λ` maps
onto the dual numbers `k[y]/(y²)`, the dot on the black strand on the right of the red strand
goes to `y`, and an element of degree `n` goes to a multiple of `1` if `n = 0`, to a multiple
of `y` if `n` is the degree `2 * d i` of the dot, and to `0` otherwise. -/
theorem exists_graded_rep_dualNumber (c : I → I → ℤ) (d : I → ℤ) (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 2) :
    ∃ f : TensorProductAlgebra Q lam ({i} : Multiset I) →ₐ[k] DualNumber k,
      (∀ a (s : StendhalTriple lam ({i} : Multiset I)), s.kappa 0 = 0 →
        f (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s)) = DualNumber.eps) ∧
      ∀ (n : ℤ) (x : TensorProductAlgebra Q lam ({i} : Multiset I)),
        x ∈ TensorProductAlgebra.grading c d Q lam ({i} : Multiset I) n →
          (n ≠ 0 → TrivSqZeroExt.fst (f x) = 0) ∧ (n ≠ 2 * d i → TrivSqZeroExt.snd (f x) = 0) :=
  ⟨TensorProductAlgebra.dualRep Q lam i hlam,
    fun a _ hs => TensorProductAlgebra.dualRep_dot Q lam i hlam a hs,
    fun _ _ hx => TensorProductAlgebra.dualRep_mem_dualGrading Q lam i hlam c d hx⟩

/-- In that algebra the idempotent of the triple with the black strand on the right of the red
strand is not zero, and neither is the dot on it, when `k` is not the zero ring. -/
theorem idem_ne_zero_and_dot_ne_zero [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 2) (a : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) (hs : s.kappa 0 = 0) :
    TensorProductAlgebra.idem Q lam s ≠ 0 ∧
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) ≠ 0 := by
  constructor
  · intro h
    have h1 := congrArg (TensorProductAlgebra.dualRep Q lam i hlam) h
    rw [TensorProductAlgebra.dualRep_idem Q lam i hlam hs, map_zero] at h1
    exact one_ne_zero h1
  · intro h
    have h1 := congrArg (TensorProductAlgebra.dualRep Q lam i hlam) h
    rw [TensorProductAlgebra.dualRep_dot Q lam i hlam a hs, map_zero] at h1
    have h2 := congrArg TrivSqZeroExt.snd h1
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
    exact one_ne_zero h2

/-- One red strand with weight `λ` and one black strand with label `i`: the algebra `T^λ` is
the truncated polynomial ring `k[X]/(X^n)` with `n = λ^i`. The idempotent of the triple with the
black strand on the right of the red strand is the unit, and the dot on it is the class of
`X`. -/
theorem exists_algEquiv_truncated (lam : Fin 1 → I → ℕ) (i : I) :
    ∃ e : TensorProductAlgebra Q lam ({i} : Multiset I) ≃ₐ[k]
        AdjoinRoot (Polynomial.X ^ lam 0 i : Polynomial k),
      ∀ s : StendhalTriple lam ({i} : Multiset I), s.kappa 0 = 0 →
        e (TensorProductAlgebra.idem Q lam s) = 1 ∧
          ∀ a, e (TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s)) =
            AdjoinRoot.root (Polynomial.X ^ lam 0 i : Polynomial k) :=
  ⟨TensorProductAlgebra.truncEquiv Q lam i, fun _ hs =>
    ⟨TensorProductAlgebra.truncRep_idem Q lam i hs,
      fun a => TensorProductAlgebra.truncRep_dot Q lam i a hs⟩⟩

/-- So for one red strand with weight `λ` and one black strand with label `i` the algebra
`T^λ` is free of rank `λ^i` over a ring `k` that is not zero. -/
theorem free_and_finrank_oneStrand [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I) :
    Module.Free k (TensorProductAlgebra Q lam ({i} : Multiset I)) ∧
      Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) = lam 0 i :=
  ⟨Module.Free.of_basis (TensorProductAlgebra.dotBasis Q lam i),
    TensorProductAlgebra.finrank_oneStrand Q lam i⟩

/-- The example `T_1^{(ω, ω)}` of the source for `sl₂`: two red strands whose weights have the
value `1` at `i`, and one black strand with label `i`. The algebra `T^λ` is free of rank `5`
over a ring `k` that is not zero: it is spanned by the two idempotents of the triples with a red
strand on the left, the dot on the black strand on the right of both red strands, and the two
crossings of the black strand with the second red strand. -/
theorem free_and_finrank_two_red [Nontrivial k] (lam : Fin 2 → I → ℕ) (i : I)
    (h0 : lam 0 i = 1) (h1 : lam 1 i = 1) :
    Module.Free k (TensorProductAlgebra Q lam ({i} : Multiset I)) ∧
      Module.finrank k (TensorProductAlgebra Q lam ({i} : Multiset I)) = 5 := by
  have h := TensorProductAlgebra.free_and_finrank_oneBlack Q lam i
  refine ⟨h.1, h.2.trans ?_⟩
  have e0 : TensorProductAlgebra.lamSum lam i 0 = 0 := TensorProductAlgebra.lamSum_zero lam i
  have e1 : TensorProductAlgebra.lamSum lam i 1 = 1 := by
    rw [TensorProductAlgebra.lamSum_succ lam i (p := 0) (by decide), e0, zero_add]
    exact h0
  have e2 : TensorProductAlgebra.lamSum lam i 2 = 2 := by
    rw [TensorProductAlgebra.lamSum_succ lam i (p := 1) (by decide), e1]
    exact congrArg (1 + ·) h1
  simp [Fin.sum_univ_three, e0, e1, e2]

end Tensor

/-! ### The local relations -/

section Relations

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

open StendhalAlgebra (idemF dotF crossF upF downF)

/-- The relations of composition: each `e(s)` is an idempotent and `e(s) e(t) = 0` for
different triples. -/
theorem rel_idemF_mul_idemF {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (s t : StendhalTriple lam ν) :
    StendhalAlgebra.Rel Q lam ν (idemF s * idemF s) (idemF s) ∧
      (s ≠ t → StendhalAlgebra.Rel Q lam ν (idemF s * idemF t) 0) :=
  ⟨Or.inl (Or.inl ⟨s, rfl, rfl⟩), fun h => Or.inl (Or.inr (Or.inl ⟨s, t, h, rfl, rfl⟩))⟩

/-- The relation (2.6e) of the Khovanov–Lauda–Rouquier algebra is among the relations: the
double crossing of two neighbouring black strands is `0` for equal labels and `Q_{ij}` of the
two dots for different labels `i`, `j`. -/
theorem rel_crossF_mul_crossF {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    (s.seq (lo a) = s.seq (hi a) →
      StendhalAlgebra.Rel Q lam ν (crossF a (s.swap a) h * crossF a s h) 0) ∧
      (s.seq (lo a) ≠ s.seq (hi a) →
        StendhalAlgebra.Rel Q lam ν (crossF a (s.swap a) h * crossF a s h)
          (KLRAlgebra.evalTwo (Q (s.seq (lo a)) (s.seq (hi a))) (idemF s) (dotF (lo a) s)
            (dotF (hi a) s))) :=
  ⟨fun heq => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨a, s, h, heq, rfl, rfl⟩))))))),
    fun hne => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl ⟨a, s, h, hne, rfl, rfl⟩))))))))⟩

/-- The relation (4.2), on both sides of the red strand: a black strand with label `i` that
crosses the `m`-th red strand and comes back is the straight strand with `λ_m^i` dots. -/
theorem rel_downF_mul_upF_and_upF_mul_downF {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra.Rel Q lam ν (downF h * upF h)
        (dotF h.strand s ^ lam m (s.seq h.strand) * idemF s) ∧
      StendhalAlgebra.Rel Q lam ν (upF h * downF h)
        (dotF h.strand t ^ lam m (s.seq h.strand) * idemF t) :=
  ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))))⟩

/-- The relation (4.1c) and its mirror image: a dot passes through a crossing of a black and a
red strand. -/
theorem rel_upF_mul_dotF_and_downF_mul_dotF {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (b : Fin (Multiset.card ν)) {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    StendhalAlgebra.Rel Q lam ν (upF h * dotF b s) (dotF b t * upF h) ∧
      StendhalAlgebra.Rel Q lam ν (downF h * dotF b t) (dotF b s * downF h) :=
  ⟨Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩))))),
    Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, m, s, t, h, rfl, rfl⟩))))))⟩

/-- The relation (4.1b): a crossing of two black strands passes through a red strand that
crosses both. -/
theorem rel_upF_mul_upF_mul_crossF {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {s t u : StendhalTriple lam ν}
    (h1 : s.Step m t) (h2 : t.Step m u) (h1' : (s.swap a).Step m (t.swap a))
    (h2' : (t.swap a).Step m (u.swap a)) (hs : s.Adjacent a) (hu : u.Adjacent a)
    (hstr : h1.strand = lo a) :
    StendhalAlgebra.Rel Q lam ν (upF h2' * upF h1' * crossF a s hs)
      (crossF a u hu * upF h2 * upF h1) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hstr, rfl, rfl⟩)))))

/-- The relation (4.1a) for two black strands with the same label `i`: the crossing on one side
of the red strand between them is the crossing on the other side plus the sum over
`a + b + 1 = λ_m^i` of the straight diagrams with `a` dots on the left strand and `b` dots on
the right one. -/
theorem rel_upF_mul_crossF_mul_downF_of_eq {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}
    (a : Fin (Multiset.card ν - 1)) {m : Fin l} {r s t : StendhalTriple lam ν}
    (h1 : r.Step m s) (h2 : s.Step m t) (h1' : (r.swap a).Step m (s.swap a))
    (h2' : (s.swap a).Step m (t.swap a)) (hr : r.Adjacent a) (ht : t.Adjacent a)
    (hstr : h1.strand = lo a) (heq : s.seq (lo a) = s.seq (hi a)) :
    StendhalAlgebra.Rel Q lam ν (upF h1' * crossF a r hr * downF h1)
      (downF h2' * crossF a t ht * upF h2 +
        ∑ j ∈ Finset.range (lam m (s.seq (lo a))),
          idemF s * dotF (lo a) s ^ j * dotF (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j)) :=
  Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hstr, heq, rfl, rfl⟩)))))))

/-- `T̃^λ` is the algebra presented by the generating diagrams and these relations: a family of
elements of an algebra indexed by the generators that satisfies the relations extends to
exactly one homomorphism from `T̃^λ`. -/
theorem existsUnique_algHom_of_rel {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I} {A : Type w}
    [Ring A] [Algebra k A] (g : StendhalAlgebra.Gen lam ν → A)
    (hg : ∀ p q, StendhalAlgebra.Rel Q lam ν p q →
      FreeAlgebra.lift k g p = FreeAlgebra.lift k g q) :
    ∃! f : StendhalAlgebra Q lam ν →ₐ[k] A,
      ∀ x, f (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k x)) = g x := by
  refine ⟨StendhalAlgebra.lift Q lam g (fun p q h => hg p q h), fun x => ?_, fun f hf => ?_⟩
  · rw [StendhalAlgebra.lift_mk, FreeAlgebra.lift_ι_apply]
  · refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
    have hx : StendhalAlgebra.lift Q lam g (fun p q h => hg p q h)
        (StendhalAlgebra.mk Q lam (FreeAlgebra.ι k x)) = g x := by
      rw [StendhalAlgebra.lift_mk, FreeAlgebra.lift_ι_apply]
    exact (hf x).trans hx.symm

/-- Without red strands the relations hold in the Khovanov–Lauda–Rouquier algebra `R(ν)`, for
the generators of `R(ν)` with the same pictures. -/
theorem exists_algHom_klr_of_rel (lam : Fin 0 → I → ℕ) (ν : Multiset I) :
    ∃ f : FreeAlgebra k (StendhalAlgebra.Gen lam ν) →ₐ[k] KLRAlgebra Q ν,
      (∀ p q, StendhalAlgebra.Rel Q lam ν p q → f p = f q) ∧
      (∀ s, f (idemF s) = KLRAlgebra.idem Q s.seq) ∧
      (∀ a s, f (dotF a s) = KLRAlgebra.dot Q a s.seq) ∧
      ∀ a s h, f (crossF a s h) = KLRAlgebra.cross Q a s.seq :=
  ⟨(StendhalAlgebra.toKLR Q lam).comp (StendhalAlgebra.mk Q lam),
    fun _ _ h => congrArg (StendhalAlgebra.toKLR Q lam) (StendhalAlgebra.mk_rel Q lam h),
    StendhalAlgebra.toKLR_idem Q lam, StendhalAlgebra.toKLR_dot Q lam,
    StendhalAlgebra.toKLR_cross Q lam⟩

/-- The relation (4.2) needs its exponent: for one red strand with `λ^i = 2` and one black
strand with label `i`, the black strand that crosses the red strand and comes back is not
related to the straight strand with one dot, and the dot is not related to `0`. -/
theorem not_rel_downF_mul_upF_dotF [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 2) {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step 0 t) :
    ¬ StendhalAlgebra.Rel Q lam ({i} : Multiset I) (downF h * upF h)
        (dotF h.strand s * idemF s) ∧
      ¬ StendhalAlgebra.Rel Q lam ({i} : Multiset I) (dotF h.strand s) 0 := by
  have hs : s.kappa 0 = 0 := by
    have h1 := h.kappa_eq
    have h2 := (t.kappa 0).isLt
    simp only [Multiset.card_singleton] at h2
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  have hε : (DualNumber.eps : DualNumber k) ≠ 0 := fun h0 => by
    have h2 := congrArg TrivSqZeroExt.snd h0
    rw [DualNumber.snd_eps, TrivSqZeroExt.snd_zero] at h2
    exact one_ne_zero h2
  constructor
  · intro hrel
    have h0 := StendhalAlgebra.mk_rel Q lam hrel
    rw [map_mul, map_mul, StendhalAlgebra.mk_downF, StendhalAlgebra.mk_upF,
      StendhalAlgebra.mk_dotF, StendhalAlgebra.mk_idemF, StendhalAlgebra.down_mul_up,
      TensorProductAlgebra.seq_singleton_apply, hlam, pow_two, mul_assoc,
      StendhalAlgebra.dot_mul_idem] at h0
    have h1 := congrArg (fun x => TensorProductAlgebra.dualRep Q lam i hlam
      (TensorProductAlgebra.mk Q lam x)) h0
    simp only [map_mul] at h1
    rw [TensorProductAlgebra.dualRep_dot Q lam i hlam _ hs, DualNumber.eps_mul_eps] at h1
    exact hε h1.symm
  · intro hrel
    have h0 := StendhalAlgebra.mk_rel Q lam hrel
    rw [map_zero, StendhalAlgebra.mk_dotF] at h0
    have h1 := congrArg (fun x => TensorProductAlgebra.dualRep Q lam i hlam
      (TensorProductAlgebra.mk Q lam x)) h0
    simp only [map_zero] at h1
    rw [TensorProductAlgebra.dualRep_dot Q lam i hlam _ hs] at h1
    exact hε h1

end Relations

/-! ### The grading -/

section Grading

variable {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) (c : I → I → ℤ)
  (d : I → ℤ) {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The unit has degree `0`. -/
theorem one_mem_grading :
    (1 : TensorProductAlgebra Q lam ν) ∈ TensorProductAlgebra.grading c d Q lam ν 0 :=
  TensorProductAlgebra.one_mem_grading Q lam c d

/-- An idempotent `e(i, κ)` has degree `0`. -/
theorem idem_mem_grading (s : StendhalTriple lam ν) :
    TensorProductAlgebra.idem Q lam s ∈ TensorProductAlgebra.grading c d Q lam ν 0 :=
  TensorProductAlgebra.mk_mem_grading Q lam c d (StendhalAlgebra.idem_mem_grading Q lam c d s)

/-- A dot on a black strand with label `i` has degree `2 * d i`. -/
theorem mk_dot_mem_grading (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) ∈
      TensorProductAlgebra.grading c d Q lam ν (2 * d (s.seq a)) :=
  TensorProductAlgebra.mk_mem_grading Q lam c d (StendhalAlgebra.dot_mem_grading Q lam c d a s)

/-- A crossing of black strands with labels `i`, `j` has degree `-c i j`. -/
theorem mk_cross_mem_grading (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h) ∈
      TensorProductAlgebra.grading c d Q lam ν (-c (s.seq (lo a)) (s.seq (hi a))) :=
  TensorProductAlgebra.mk_mem_grading Q lam c d
    (StendhalAlgebra.cross_mem_grading Q lam c d a s h)

/-- A crossing of a black strand with label `i` and the `m`-th red strand has degree
`d i * λ_m^i`, in both directions. -/
theorem mk_up_mem_grading_and_mk_down_mem_grading {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h) ∈
        TensorProductAlgebra.grading c d Q lam ν
          (d (s.seq h.strand) * lam m (s.seq h.strand)) ∧
      TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h) ∈
        TensorProductAlgebra.grading c d Q lam ν
          (d (s.seq h.strand) * lam m (s.seq h.strand)) :=
  ⟨TensorProductAlgebra.mk_mem_grading Q lam c d (StendhalAlgebra.up_mem_grading Q lam c d h),
    TensorProductAlgebra.mk_mem_grading Q lam c d (StendhalAlgebra.down_mem_grading Q lam c d h)⟩

/-- Degrees add under multiplication. -/
theorem mul_mem_grading {x y : TensorProductAlgebra Q lam ν} {m n : ℤ}
    (hx : x ∈ TensorProductAlgebra.grading c d Q lam ν m)
    (hy : y ∈ TensorProductAlgebra.grading c d Q lam ν n) :
    x * y ∈ TensorProductAlgebra.grading c d Q lam ν (m + n) :=
  TensorProductAlgebra.mul_mem_grading Q lam c d hx hy

/-- Every element of `T^λ` is a sum of homogeneous elements. -/
theorem iSup_grading : ⨆ n, TensorProductAlgebra.grading c d Q lam ν n = ⊤ :=
  TensorProductAlgebra.iSup_grading Q lam c d

/-- One red strand and one black strand with label `i`: the elements of degree `n` of `T^λ`
are the combinations of the powers `y^j` with `2 * d i * j = n` of the dot `y` on the triple
with the black strand on the right of the red strand. -/
theorem grading_oneStrand (lam : Fin 1 → I → ℕ) (i : I)
    (a : Fin (Multiset.card ({i} : Multiset I))) (s : StendhalTriple lam ({i} : Multiset I))
    (hs : s.kappa 0 = 0) (n : ℤ) :
    TensorProductAlgebra.grading c d Q lam ({i} : Multiset I) n =
      Submodule.span k {x | ∃ j : ℕ, 2 * d i * j = n ∧
        x = TensorProductAlgebra.mk Q lam (StendhalAlgebra.dot Q lam a s) ^ j} := by
  rw [TensorProductAlgebra.mk_dot_eq_oneDot Q lam i a hs]
  exact TensorProductAlgebra.grading_oneStrand Q lam i c d n

/-- For a homogeneous matrix `Q` (every monomial `u^r v^s` of `Q i j`, `i ≠ j`, has
`r (i · i) + s (j · j) = -(i · j + j · i)`) and `i · i = 2 * d i`, the algebra `T^λ` is the
direct sum of its homogeneous components: homogeneous elements of different degrees are
independent. -/
theorem isInternal_grading
    (hQ : ∀ i j : I, i ≠ j → ∀ m ∈ (Q i j).support,
      (m 0 : ℤ) * c i i + (m 1 : ℤ) * c j j = -(c i j + c j i))
    (hd : ∀ i, c i i = 2 * d i) :
    DirectSum.IsInternal (TensorProductAlgebra.grading c d Q lam ν) :=
  TensorProductAlgebra.isInternal_grading hQ hd

/-- One red strand with `λ^i = 2` and two black strands with label `i`, for `i · i = 2 * d i`:
the algebra `T^λ` acts on `k²` as the nilHecke algebra acts on the coinvariants of two
variables, the crossing of the two black strands on the right of the red strand by the matrix
unit `E₁₂`, and an element of degree `n` acts by a matrix whose diagonal entries vanish unless
`n = 0`, whose entry `(1, 2)` vanishes unless `n` is the degree `-(i · i)` of the crossing, and
whose entry `(2, 1)` vanishes unless `n` is the degree `2 * d i` of a dot. -/
theorem exists_graded_rep_nilHecke (lam : Fin 1 → I → ℕ) (i : I) (hlam : lam 0 i = 2)
    (hd : c i i = 2 * d i) :
    ∃ f : TensorProductAlgebra Q lam ({i, i} : Multiset I) →ₐ[k] Matrix (Fin 2) (Fin 2) k,
      (∀ a (s : StendhalTriple lam ({i, i} : Multiset I)) (h : s.Adjacent a), s.kappa 0 = 0 →
        f (TensorProductAlgebra.mk Q lam (StendhalAlgebra.cross Q lam a s h)) =
          !![0, 1; 0, 0]) ∧
      ∀ (n : ℤ) (x : TensorProductAlgebra Q lam ({i, i} : Multiset I)),
        x ∈ TensorProductAlgebra.grading c d Q lam ({i, i} : Multiset I) n →
          (n ≠ 0 → f x 0 0 = 0 ∧ f x 1 1 = 0) ∧ (n ≠ -c i i → f x 0 1 = 0) ∧
            (n ≠ 2 * d i → f x 1 0 = 0) :=
  ⟨TensorProductAlgebra.nilHeckeRep Q lam i hlam,
    fun a _ h hs => TensorProductAlgebra.nilHeckeRep_cross Q lam i hlam a h hs,
    fun _ _ hx => by
      have h := TensorProductAlgebra.nilHeckeRep_mem_nilGrading Q lam i hlam c d hd hx
      rw [hd]
      exact h⟩

/-- The reflection of diagrams about a horizontal axis on `T^λ`: an involution that reverses
products, fixes the idempotents, exchanges the two crossings of a black strand with a red
strand and, for a symmetric form `c`, preserves degrees. -/
theorem exists_reflection_grading (hc : ∀ i j, c i j = c j i) :
    ∃ φ : TensorProductAlgebra Q lam ν →ₗ[k] TensorProductAlgebra Q lam ν,
      (∀ x y, φ (x * y) = φ y * φ x) ∧ (∀ x, φ (φ x) = x) ∧
      (∀ s, φ (TensorProductAlgebra.idem Q lam s) = TensorProductAlgebra.idem Q lam s) ∧
      (∀ (m : Fin l) (s t : StendhalTriple lam ν) (h : s.Step m t),
        φ (TensorProductAlgebra.mk Q lam (StendhalAlgebra.up Q lam h)) =
          TensorProductAlgebra.mk Q lam (StendhalAlgebra.down Q lam h)) ∧
      ∀ n x, x ∈ TensorProductAlgebra.grading c d Q lam ν n →
        φ x ∈ TensorProductAlgebra.grading c d Q lam ν n :=
  ⟨TensorProductAlgebra.flip Q lam, TensorProductAlgebra.flip_mul Q lam,
    TensorProductAlgebra.flip_flip Q lam, TensorProductAlgebra.flip_idem Q lam,
    fun _ _ _ h => by rw [TensorProductAlgebra.flip_mk, StendhalAlgebra.flip_up],
    fun _ _ hx => TensorProductAlgebra.flip_mem_grading Q lam c d hc hx⟩

end Grading

end KLR.TensorProductAlgebraTest
