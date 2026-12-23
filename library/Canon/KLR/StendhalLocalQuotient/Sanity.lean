import Canon.KLR.StendhalLocalQuotient
import Canon.Lemmas.KLR.StendhalLocalQuotient
import Canon.Lemmas.KLR.OneBlackStrand
import Canon.Lemmas.KLR.NilHeckeStrand
import Canon.Lemmas.KLR.BlockSum
import Canon.KLR.StendhalDiagramAlgebra.Sanity

/-!
# Tests for Stendhal diagrams modulo local relations

The quotient map from the algebra `T̃̃` of Stendhal diagrams up to isotopy is onto, its kernel
is the ideal of the local relations, and it is universal among the homomorphisms in which the
local relations hold. The quotient is the algebra `T̃^λ` that `KLR.StendhalAlgebra` presents by
generators and relations, the class of a word going to its class; so the kernel of the map from
`T̃̃` onto `T̃^λ` is the ideal of the local relations.

Each local relation holds in the quotient: the double crossing of two black strands with the
same label vanishes; a dot passes through a crossing of its strand with a red strand, in both
directions; a black strand that crosses a red strand and comes back is the straight strand with
dots, on both sides; a crossing of two black strands passes through a red strand that crosses
both, in both directions; and the crossing of two black strands on the right of a red strand
between them is the crossing on its left, plus the sum of dotted straight diagrams when the
labels are the same and without a correction when they differ. The double crossing of equal
labels is not zero before the quotient is taken.

The quotient does not collapse, and the numbers in the relations are these and no others. For
one black strand, over a nontrivial ring, the straight diagrams with different numbers of dots
are different and not zero, the crossings with a red strand are not zero, and the strand that
crosses the red strand with weight `λ` and comes back is the straight strand with `a` dots only
for `a = λ^i`. For one red strand between two black strands with the same label `i`, the
crossing on the right is the crossing on the left plus `c` times the straight diagram only for
`c = 1` when `λ^i = 1`, and only for `c = 0` when `λ^i = 0`; and the crossing of the two black
strands below their crossings with the red strand is `c` times their crossing above these only
for `c = 1`. Without black strands the quotient is the ground ring, and without red strands it
is the Khovanov–Lauda–Rouquier algebra.

The algebra `T̃` of all diagrams: the quotient map from `T̃̃` is onto, and an element goes to
zero exactly when each of its components lies in the ideal of the local relations of its
block; the quotients of the blocks are embedded, and diagrams with different strands multiply
to zero; the local relations hold in `T̃`, between elements that are different in `T̃̃`; `T̃`
has no unit, and every element has a two-sided unit that is a finite sum of units of blocks.
-/

namespace KLR.StendhalLocalQuotientSanity

open StendhalAlgebra (Gen idemF dotF crossF upF downF)
open StendhalDiagramAlgebra (LocalRel localIdeal LocalBlock)
open KLRAlgebra (lo hi)

universe u v w

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k)

/-! ### The quotient map -/

section Quotient

variable {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- Every element of the quotient is the class of an element of `T̃̃`. -/
theorem mk_surjective : Function.Surjective (LocalBlock.mk Q lam ν) :=
  LocalBlock.mk_surjective Q lam ν

/-- The kernel of the quotient map is the ideal of the local relations. -/
theorem mk_eq_zero_iff (x : StendhalDiagramAlgebra.Block k lam ν) :
    LocalBlock.mk Q lam ν x = 0 ↔ x ∈ localIdeal Q lam ν :=
  LocalBlock.mk_eq_zero_iff Q lam ν x

/-- The universal property of the quotient: a homomorphism from `T̃̃` in which the local
relations hold factors through the quotient in exactly one way. -/
theorem existsUnique_algHom {A : Type w} [Ring A] [Algebra k A]
    (f : StendhalDiagramAlgebra.Block k lam ν →ₐ[k] A)
    (hf : ∀ p q, LocalRel Q lam p q →
      f (StendhalDiagramAlgebra.mk k lam p) = f (StendhalDiagramAlgebra.mk k lam q)) :
    ∃! g : LocalBlock Q lam ν →ₐ[k] A, g.comp (LocalBlock.mk Q lam ν) = f := by
  have hK : localIdeal Q lam ν ≤ TwoSidedIdeal.ker f := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro y ⟨p, q, h, rfl⟩
    exact (TwoSidedIdeal.mem_ker _).2 (by rw [map_sub, hf p q h, sub_self])
  have H : (localIdeal Q lam ν).ringCon ≤ RingCon.ker f.toRingHom := fun x y h => by
    have h1 := (TwoSidedIdeal.mem_ker _).1 (hK ((TwoSidedIdeal.rel_iff _ x y).1 h))
    rw [map_sub, sub_eq_zero] at h1
    exact h1
  refine ⟨RingCon.liftₐ _ f H, AlgHom.ext fun x => rfl, fun g hg => ?_⟩
  refine RingCon.Quotient.hom_extₐ (AlgHom.ext fun x => ?_)
  exact DFunLike.congr_fun hg x

/-- The quotient of the algebra of Stendhal diagrams up to isotopy by the local relations is
the algebra `T̃^λ` that `KLR.StendhalAlgebra` presents by generators and relations: there is an
isomorphism that takes the class of a word in the one to its class in the other. -/
theorem exists_algEquiv_stendhalAlgebra :
    ∃ e : LocalBlock Q lam ν ≃ₐ[k] StendhalAlgebra Q lam ν,
      ∀ p, e (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam p)) =
        StendhalAlgebra.mk Q lam p :=
  ⟨LocalBlock.equivStendhal Q lam ν, LocalBlock.equivStendhal_mk Q lam ν⟩

/-- The ideal of the local relations is the kernel of the map from `T̃̃` onto `T̃^λ`. -/
theorem mem_localIdeal_iff (x : StendhalDiagramAlgebra.Block k lam ν) :
    x ∈ localIdeal Q lam ν ↔ StendhalDiagramAlgebra.toStendhal k lam Q x = 0 := by
  rw [← mk_eq_zero_iff]
  have h : StendhalDiagramAlgebra.toStendhal k lam Q x =
      LocalBlock.equivStendhal Q lam ν (LocalBlock.mk Q lam ν x) := rfl
  rw [h, map_eq_zero_iff _ (LocalBlock.equivStendhal Q lam ν).injective]

end Quotient

/-! ### The local relations -/

section Relations

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- Relation (1), the double crossing: two neighbouring black strands with the same label that
cross twice give zero. -/
theorem cross_mul_cross_of_eq (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) (hs : s.seq (lo a) = s.seq (hi a)) :
    LocalBlock.mk Q lam ν
      (StendhalDiagramAlgebra.mk k lam (crossF a (s.swap a) h * crossF a s h)) = 0 := by
  rw [← map_zero (LocalBlock.mk Q lam ν), ← map_zero (StendhalDiagramAlgebra.mk k lam)]
  exact LocalBlock.mk_localRel Q lam
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, s, h, hs, rfl, rfl⟩))))))

/-- Before the quotient is taken, the double crossing of two black strands with the same label
is not zero: the quotient map is not injective. -/
theorem cross_mul_cross_ne_zero [Nontrivial k] (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (h : s.Adjacent a) :
    StendhalDiagramAlgebra.mk k lam (crossF a (s.swap a) h * crossF a s h) ≠ 0 := by
  rw [map_mul]
  exact StendhalDiagramAlgebra.cross_mul_cross_ne_zero k lam a s h

/-- Relation (2c): a dot passes through the crossing in which its strand passes to the left of
a red strand. -/
theorem up_mul_dot {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (upF h * dotF h.strand s)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (dotF h.strand t * upF h)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩)))

/-- The mirror image of relation (2c): a dot passes through the crossing in which its strand
passes to the right of a red strand. -/
theorem down_mul_dot {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (downF h * dotF h.strand t)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (dotF h.strand s * downF h)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inr (Or.inr ⟨m, s, t, h, rfl, rfl⟩)))

/-- Relation (3): a black strand with label `i` on the right of the red strand with weight `λ`
that crosses it and comes back is the straight strand with `λ^i` dots. -/
theorem down_mul_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (downF h * upF h)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (dotF h.strand s ^ lam m (s.seq h.strand) * idemF s)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inl ⟨m, s, t, h, rfl, rfl⟩)))

/-- Relation (3) on the other side: a black strand with label `i` on the left of the red strand
with weight `λ` that crosses it and comes back is the straight strand with `λ^i` dots. -/
theorem up_mul_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (upF h * downF h)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (dotF h.strand t ^ lam m (s.seq h.strand) * idemF t)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inr (Or.inl ⟨m, s, t, h, rfl, rfl⟩))))

/-- Relation (2b): a crossing of two black strands passes through a red strand that both cross
towards the left. -/
theorem up_mul_up_mul_cross (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u) (hs : s.Adjacent a)
    (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (upF (h2.swap a) * upF (h1.swap a) * crossF a s hs)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (crossF a u hu * upF h2 * upF h1)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl
    ⟨a, m, s, t, u, h1, h2, h1.swap a, h2.swap a, hs, hu, hc, rfl, rfl⟩)))))

/-- The mirror image of relation (2b): a crossing of two black strands passes through a red
strand that both cross towards the right. -/
theorem down_mul_down_mul_cross (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u) (hs : s.Adjacent a)
    (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (downF (h1.swap a) * downF (h2.swap a) * crossF a u hu)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (crossF a s hs * downF h1 * downF h2)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, m, s, t, u, h1, h2, h1.swap a, h2.swap a, hs, hu, hc, rfl, rfl⟩))))))

/-- Relation (2a) for different labels: with the red strand between two black strands with
different labels, their crossing on the right of the red strand is their crossing on its left,
without a correction. -/
theorem up_mul_cross_mul_down_of_ne (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {r s t : StendhalTriple lam ν} (h1 : r.Step m s) (h2 : s.Step m t) (hr : r.Adjacent a)
    (ht : t.Adjacent a) (hc : h1.strand = lo a) (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (upF (h1.swap a) * crossF a r hr * downF h1)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (downF (h2.swap a) * crossF a t ht * upF h2)) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ⟨a, m, r, s, t, h1, h2, h1.swap a, h2.swap a, hr, ht, hc, hne, rfl, rfl⟩)))))))

/-- Relation (2a) for equal labels: with the red strand of weight `λ` between two black strands
with the same label `i`, their crossing on the right of the red strand is their crossing on its
left plus the sum over `a + b + 1 = λ^i` of the straight diagrams with `a` dots on the left
black strand and `b` dots on the right one. -/
theorem up_mul_cross_mul_down_of_eq (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {r s t : StendhalTriple lam ν} (h1 : r.Step m s) (h2 : s.Step m t) (hr : r.Adjacent a)
    (ht : t.Adjacent a) (hc : h1.strand = lo a) (heq : s.seq (lo a) = s.seq (hi a)) :
    LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (upF (h1.swap a) * crossF a r hr * downF h1)) =
      LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam
        (downF (h2.swap a) * crossF a t ht * upF h2 +
          ∑ j ∈ Finset.range (lam m (s.seq (lo a))),
            idemF s * dotF (lo a) s ^ j * dotF (hi a) s ^ (lam m (s.seq (lo a)) - 1 - j))) :=
  LocalBlock.mk_localRel Q lam (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ⟨a, m, r, s, t, h1, h2, h1.swap a, h2.swap a, hr, ht, hc, heq, rfl, rfl⟩)))))))

end Relations

/-! ### One black strand -/

section OneBlack

open Polynomial

attribute [local instance] StendhalAlgebra.redPosFintype

variable {l : ℕ} (lam : Fin l → I → ℕ) (i : I)

/-- For one black strand, the representation `StendhalAlgebra.polyRep` of the algebra presented
by generators and relations, as a representation of the quotient: the value on the class of a
word. -/
theorem polyRep_mk (p : FreeAlgebra k (Gen lam ({i} : Multiset I))) :
    StendhalAlgebra.polyRep Q lam i (LocalBlock.equivStendhal Q lam _
      (LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam p))) =
      StendhalAlgebra.polyRep Q lam i (StendhalAlgebra.mk Q lam p) :=
  congrArg _ (LocalBlock.equivStendhal_mk Q lam _ p)

/-- The straight diagram with `a` dots acts as `X ^ a` at its place on the diagonal. -/
theorem polyRep_dot_pow_mul_idem (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) (a : ℕ) :
    StendhalAlgebra.polyRep Q lam i (StendhalAlgebra.mk Q lam (dotF b s ^ a * idemF s)) =
      Matrix.single s.kappa s.kappa (X ^ a) := by
  have hd : StendhalAlgebra.mk Q lam (dotF b s) = StendhalAlgebra.dot Q lam b s := rfl
  have hi : StendhalAlgebra.mk Q lam (idemF s) = StendhalAlgebra.idem Q lam s := rfl
  rw [map_mul, map_pow, hd, hi, map_mul, map_pow, StendhalAlgebra.polyRep_dot,
    StendhalAlgebra.polyRep_idem]
  induction a with
  | zero => rw [pow_zero, one_mul, pow_zero]
  | succ n ih => rw [pow_succ', mul_assoc, ih, Matrix.single_mul_single_same, pow_succ']

variable [Nontrivial k]

/-- For one black strand, the straight diagrams with different numbers of dots are different
in the quotient. -/
theorem dot_pow_mul_idem_eq_iff (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) (a c : ℕ) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (dotF b s ^ a * idemF s)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (dotF b s ^ c * idemF s)) ↔
      a = c := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
    (LocalBlock.equivStendhal Q lam _ x) s.kappa s.kappa) h
  simp only [polyRep_mk, polyRep_dot_pow_mul_idem, Matrix.single_apply_same] at h1
  by_contra hne
  have h2 := congrArg (fun f : k[X] => f.coeff a) h1
  simp only [coeff_X_pow, if_true, if_neg hne] at h2
  exact one_ne_zero h2

/-- For one black strand, a straight diagram with dots is not zero in the quotient. -/
theorem dot_pow_mul_idem_ne_zero (b : Fin (Multiset.card ({i} : Multiset I)))
    (s : StendhalTriple lam ({i} : Multiset I)) (a : ℕ) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (dotF b s ^ a * idemF s)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
    (LocalBlock.equivStendhal Q lam _ x) s.kappa s.kappa) h
  simp only [polyRep_mk, polyRep_dot_pow_mul_idem, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact (monic_X_pow a).ne_zero h1

/-- For one black strand, the crossing in which it passes to the left of a red strand is not
zero in the quotient. -/
theorem up_ne_zero {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (upF h)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
    (LocalBlock.equivStendhal Q lam _ x) t.kappa s.kappa) h0
  have hu : StendhalAlgebra.mk Q lam (upF h) = StendhalAlgebra.up Q lam h := rfl
  simp only [polyRep_mk, hu, StendhalAlgebra.polyRep_up, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact one_ne_zero h1

/-- For one black strand, the crossing in which it passes to the right of a red strand is not
zero in the quotient. -/
theorem down_ne_zero {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (downF h)) ≠ 0 := by
  intro h0
  have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
    (LocalBlock.equivStendhal Q lam _ x) s.kappa t.kappa) h0
  have hu : StendhalAlgebra.mk Q lam (downF h) = StendhalAlgebra.down Q lam h := rfl
  simp only [polyRep_mk, hu, StendhalAlgebra.polyRep_down, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h1
  exact (monic_X_pow _).ne_zero h1

/-- Relation (3) with its number of dots: for one black strand with label `i` on the right of
the red strand with weight `λ`, the strand that crosses the red strand and comes back is the
straight strand with `a` dots exactly when `a = λ^i`. -/
theorem down_mul_up_eq_iff {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) (a : ℕ) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (downF h * upF h)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (dotF h.strand s ^ a * idemF s)) ↔ a = lam m i := by
  have hs : s.seq h.strand = i := TensorProductAlgebra.seq_singleton_apply i s.seq h.strand
  constructor
  · intro h0
    have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
      (LocalBlock.equivStendhal Q lam _ x)) h0
    have hu : StendhalAlgebra.mk Q lam (upF h) = StendhalAlgebra.up Q lam h := rfl
    have hd : StendhalAlgebra.mk Q lam (downF h) = StendhalAlgebra.down Q lam h := rfl
    simp only [polyRep_mk] at h1
    rw [polyRep_dot_pow_mul_idem, map_mul, map_mul, hu, hd, StendhalAlgebra.polyRep_up,
      StendhalAlgebra.polyRep_down, Matrix.single_mul_single_same, mul_one] at h1
    have h2 := congrArg (fun M => (M s.kappa s.kappa).coeff a) h1
    simp only [Matrix.single_apply_same, coeff_X_pow, if_true] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact zero_ne_one h2
  · rintro rfl
    have h0 := down_mul_up Q lam h
    rw [hs] at h0
    exact h0

/-- Relation (3) on the other side, with its number of dots: for one black strand with label
`i` on the left of the red strand with weight `λ`, the strand that crosses the red strand and
comes back is the straight strand with `a` dots exactly when `a = λ^i`. -/
theorem up_mul_down_eq_iff {m : Fin l} {s t : StendhalTriple lam ({i} : Multiset I)}
    (h : s.Step m t) (a : ℕ) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam (upF h * downF h)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (dotF h.strand t ^ a * idemF t)) ↔ a = lam m i := by
  have hs : s.seq h.strand = i := TensorProductAlgebra.seq_singleton_apply i s.seq h.strand
  constructor
  · intro h0
    have h1 := congrArg (fun x => StendhalAlgebra.polyRep Q lam i
      (LocalBlock.equivStendhal Q lam _ x)) h0
    have hu : StendhalAlgebra.mk Q lam (upF h) = StendhalAlgebra.up Q lam h := rfl
    have hd : StendhalAlgebra.mk Q lam (downF h) = StendhalAlgebra.down Q lam h := rfl
    simp only [polyRep_mk] at h1
    rw [polyRep_dot_pow_mul_idem, map_mul, map_mul, hu, hd, StendhalAlgebra.polyRep_up,
      StendhalAlgebra.polyRep_down, Matrix.single_mul_single_same, one_mul] at h1
    have h2 := congrArg (fun M => (M t.kappa t.kappa).coeff a) h1
    simp only [Matrix.single_apply_same, coeff_X_pow, if_true] at h2
    by_contra hne
    rw [if_neg hne] at h2
    exact zero_ne_one h2
  · rintro rfl
    have h0 := up_mul_down Q lam h
    rw [hs] at h0
    exact h0

end OneBlack

/-! ### One red strand between two black strands with the same label -/

section TwoBlack

open KLRAlgebra (nilRep nilT nilX)

variable (lam : Fin 1 → I → ℕ) (i : I)

/-- The matrix representation of the quotient, for one red strand and two black strands with
the same label, over the representation of the nilHecke algebra on the coinvariants of two
variables: the crossing of the two black strands on the right of the red strand between them,
and its crossing on the left plus a multiple of the straight diagram. -/
theorem matrixRep_crossings (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {r s t : StendhalTriple lam ({i, i} : Multiset I)} (h1 : r.Step 0 s) (h2 : s.Step 0 t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    StendhalAlgebra.matrixRep Q lam (nilRep Q i) (LocalBlock.equivStendhal Q lam _
        (LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
          (upF (h1.swap a) * crossF a r hr * downF h1)))) =
        Matrix.single (s.kappa 0) (s.kappa 0) (nilT * nilX ^ lam 0 i) ∧
      StendhalAlgebra.matrixRep Q lam (nilRep Q i) (LocalBlock.equivStendhal Q lam _
        (LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
          (downF (h2.swap a) * crossF a t ht * upF h2 + c • idemF s)))) =
        Matrix.single (s.kappa 0) (s.kappa 0) ((-nilX) ^ lam 0 i * nilT + c • 1) := by
  have hu : ∀ {s t : StendhalTriple lam ({i, i} : Multiset I)} (h : s.Step 0 t),
      StendhalAlgebra.mk Q lam (upF h) = StendhalAlgebra.up Q lam h := fun _ => rfl
  have hd : ∀ {s t : StendhalTriple lam ({i, i} : Multiset I)} (h : s.Step 0 t),
      StendhalAlgebra.mk Q lam (downF h) = StendhalAlgebra.down Q lam h := fun _ => rfl
  have hx : ∀ (s : StendhalTriple lam ({i, i} : Multiset I)) (h : s.Adjacent a),
      StendhalAlgebra.mk Q lam (crossF a s h) = StendhalAlgebra.cross Q lam a s h :=
    fun _ _ => rfl
  have he : StendhalAlgebra.mk Q lam (idemF s) = StendhalAlgebra.idem Q lam s := rfl
  have h0 : (h1.strand : ℕ) = 0 := by
    rw [hc]
    have := a.2
    have hcard := KLRAlgebra.card_pair i
    simp only [KLRAlgebra.lo_val]
    omega
  have h3 : ((h2.swap a).strand : ℕ) ≠ 0 := by
    rw [StendhalTriple.Step.strand_swap h2 a, StendhalTriple.Step.strand_succ h1 h2]
    omega
  refine ⟨?_, ?_⟩
  · rw [LocalBlock.equivStendhal_mk, map_mul, map_mul, map_mul, map_mul, hu, hd, hx,
      StendhalAlgebra.matrixRep_up, StendhalAlgebra.matrixRep_cross,
      StendhalAlgebra.matrixRep_down, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, map_mul, map_pow, KLRAlgebra.nilRep_idem,
      KLRAlgebra.nilRep_idem, KLRAlgebra.nilRep_cross, KLRAlgebra.nilRep_dot, if_pos h0,
      TensorProductAlgebra.seq_pair_apply, one_mul, mul_one]
  · rw [LocalBlock.equivStendhal_mk, map_add, map_add, map_mul, map_mul, map_mul, map_mul,
      map_smul, map_smul, hu, hd, hx, he, StendhalAlgebra.matrixRep_up,
      StendhalAlgebra.matrixRep_cross, StendhalAlgebra.matrixRep_down,
      StendhalAlgebra.matrixRep_idem, Matrix.single_mul_single_same,
      Matrix.single_mul_single_same, map_mul, map_pow, KLRAlgebra.nilRep_idem,
      KLRAlgebra.nilRep_idem, KLRAlgebra.nilRep_cross, KLRAlgebra.nilRep_dot, if_neg h3,
      TensorProductAlgebra.seq_pair_apply, mul_one, mul_one, Matrix.smul_single,
      ← Matrix.single_add]

/-- Relation (2a) with its correction, for the weight `λ^i = 1`: with the red strand between two
black strands with the same label `i`, their crossing on the right of the red strand is their
crossing on its left plus `c` times the straight diagram exactly when `c = 1`. So the
correction is there, with this sign and on this side. -/
theorem up_mul_cross_mul_down_eq_iff_of_one (hlam : lam 0 i = 1)
    (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {r s t : StendhalTriple lam ({i, i} : Multiset I)} (h1 : r.Step 0 s) (h2 : s.Step 0 t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (upF (h1.swap a) * crossF a r hr * downF h1)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (downF (h2.swap a) * crossF a t ht * upF h2 + c • idemF s)) ↔ c = 1 := by
  constructor
  · intro h
    have h3 := congrArg (fun x => StendhalAlgebra.matrixRep Q lam (nilRep Q i)
      (LocalBlock.equivStendhal Q lam _ x) (s.kappa 0) (s.kappa 0) 0 0) h
    simp only [(matrixRep_crossings Q lam i a h1 h2 hr ht hc c).1,
      (matrixRep_crossings Q lam i a h1 h2 hr ht hc c).2, Matrix.single_apply_same, hlam,
      pow_one, KLRAlgebra.nilT_mul_nilX] at h3
    simpa [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] using h3.symm
  · rintro rfl
    have h := up_mul_cross_mul_down_of_eq Q lam a h1 h2 hr ht hc
      ((TensorProductAlgebra.seq_pair_apply i _ _).trans
        (TensorProductAlgebra.seq_pair_apply i _ _).symm)
    simp only [TensorProductAlgebra.seq_pair_apply, hlam, Finset.sum_range_one, pow_zero,
      mul_one, Nat.sub_self] at h
    rw [h, one_smul]

/-- Relation (2a) for the weight `λ^i = 0`: there is no correction. With the red strand between
two black strands with the same label `i`, their crossing on the right of the red strand is
their crossing on its left plus `c` times the straight diagram exactly when `c = 0`. -/
theorem up_mul_cross_mul_down_eq_iff_of_zero (hlam : lam 0 i = 0)
    (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {r s t : StendhalTriple lam ({i, i} : Multiset I)} (h1 : r.Step 0 s) (h2 : s.Step 0 t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (upF (h1.swap a) * crossF a r hr * downF h1)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (downF (h2.swap a) * crossF a t ht * upF h2 + c • idemF s)) ↔ c = 0 := by
  constructor
  · intro h
    have h3 := congrArg (fun x => StendhalAlgebra.matrixRep Q lam (nilRep Q i)
      (LocalBlock.equivStendhal Q lam _ x) (s.kappa 0) (s.kappa 0) 0 0) h
    simp only [(matrixRep_crossings Q lam i a h1 h2 hr ht hc c).1,
      (matrixRep_crossings Q lam i a h1 h2 hr ht hc c).2, Matrix.single_apply_same, hlam,
      pow_zero, mul_one, one_mul] at h3
    simpa [nilT, nilX, Matrix.mul_apply, Fin.sum_univ_two] using h3.symm
  · rintro rfl
    have h := up_mul_cross_mul_down_of_eq Q lam a h1 h2 hr ht hc
      ((TensorProductAlgebra.seq_pair_apply i _ _).trans
        (TensorProductAlgebra.seq_pair_apply i _ _).symm)
    simp only [TensorProductAlgebra.seq_pair_apply, hlam, Finset.range_zero,
      Finset.sum_empty] at h
    rw [h, zero_smul]

/-- Relation (2b) by its value, for one red strand and two black strands with the same label:
the crossing of the two black strands below their crossings with the red strand is `c` times
their crossing above these exactly when `c = 1`. So the crossing passes through the red strand
without a sign or a factor. -/
theorem up_mul_up_mul_cross_eq_smul_iff (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {s t u : StendhalTriple lam ({i, i} : Multiset I)} (h1 : s.Step 0 t) (h2 : t.Step 0 u)
    (hs : s.Adjacent a) (hu : u.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (upF (h2.swap a) * upF (h1.swap a) * crossF a s hs)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (c • (crossF a u hu * upF h2 * upF h1))) ↔ c = 1 := by
  have hup : ∀ {s t : StendhalTriple lam ({i, i} : Multiset I)} (h : s.Step 0 t),
      StendhalAlgebra.mk Q lam (upF h) = StendhalAlgebra.up Q lam h := fun _ => rfl
  have hx : ∀ (s : StendhalTriple lam ({i, i} : Multiset I)) (h : s.Adjacent a),
      StendhalAlgebra.mk Q lam (crossF a s h) = StendhalAlgebra.cross Q lam a s h :=
    fun _ _ => rfl
  constructor
  · intro h
    have h3 := congrArg (fun x => StendhalAlgebra.matrixRep Q lam (nilRep Q i)
      (LocalBlock.equivStendhal Q lam _ x) (u.kappa 0) (s.kappa 0) 0 1) h
    simp only [LocalBlock.equivStendhal_mk, map_mul, map_smul, hup, hx,
      StendhalAlgebra.matrixRep_up, StendhalAlgebra.matrixRep_cross,
      Matrix.single_mul_single_same, KLRAlgebra.nilRep_idem, KLRAlgebra.nilRep_cross, one_mul,
      mul_one, Matrix.smul_apply, Matrix.single_apply_same] at h3
    simpa [nilT] using h3.symm
  · rintro rfl
    rw [one_smul]
    exact up_mul_up_mul_cross Q lam a h1 h2 hs hu hc

/-- The mirror image of relation (2b) by its value, for the weight `λ^i = 0`, one red strand and
two black strands with the same label: the crossing of the two black strands below their
crossings with the red strand towards the right is `c` times their crossing above these exactly
when `c = 1`. -/
theorem down_mul_down_mul_cross_eq_smul_iff (hlam : lam 0 i = 0)
    (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {s t u : StendhalTriple lam ({i, i} : Multiset I)} (h1 : s.Step 0 t) (h2 : t.Step 0 u)
    (hs : s.Adjacent a) (hu : u.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (downF (h1.swap a) * downF (h2.swap a) * crossF a u hu)) =
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (c • (crossF a s hs * downF h1 * downF h2))) ↔ c = 1 := by
  have hdn : ∀ {s t : StendhalTriple lam ({i, i} : Multiset I)} (h : s.Step 0 t),
      StendhalAlgebra.mk Q lam (downF h) = StendhalAlgebra.down Q lam h := fun _ => rfl
  have hx : ∀ (s : StendhalTriple lam ({i, i} : Multiset I)) (h : s.Adjacent a),
      StendhalAlgebra.mk Q lam (crossF a s h) = StendhalAlgebra.cross Q lam a s h :=
    fun _ _ => rfl
  constructor
  · intro h
    have h3 := congrArg (fun x => StendhalAlgebra.matrixRep Q lam (nilRep Q i)
      (LocalBlock.equivStendhal Q lam _ x) (s.kappa 0) (u.kappa 0) 0 1) h
    simp only [LocalBlock.equivStendhal_mk, map_mul, map_smul, hdn, hx,
      StendhalAlgebra.matrixRep_down, StendhalAlgebra.matrixRep_cross,
      Matrix.single_mul_single_same, KLRAlgebra.nilRep_idem, KLRAlgebra.nilRep_cross,
      TensorProductAlgebra.seq_pair_apply, hlam, pow_zero, one_mul, mul_one,
      Matrix.smul_apply, Matrix.single_apply_same] at h3
    simpa [nilT] using h3.symm
  · rintro rfl
    rw [one_smul]
    exact down_mul_down_mul_cross Q lam a h1 h2 hs hu hc

/-- The triple with two black strands with label `i` of which `p` stand on the left of the one
red strand. -/
def pairTriple (p : Fin (Multiset.card ({i, i} : Multiset I) + 1)) :
    StendhalTriple lam ({i, i} : Multiset I) :=
  ⟨⟨fun _ => i, rfl⟩, ⟨fun _ => p, fun _ _ _ => le_rfl⟩⟩

/-- The first black strand passes from the right of the red strand to its left. -/
theorem pairTriple_step_zero : (pairTriple lam i 0).Step 0 (pairTriple lam i 1) :=
  ⟨rfl, rfl, fun m' h => absurd (Subsingleton.elim m' 0) h⟩

/-- The second black strand passes from the right of the red strand to its left. -/
theorem pairTriple_step_one : (pairTriple lam i 1).Step 0 (pairTriple lam i 2) :=
  ⟨rfl, rfl, fun m' h => absurd (Subsingleton.elim m' 0) h⟩

/-- The second of the two black strands is the strand number `1`. -/
theorem hi_pair (a : Fin (Multiset.card ({i, i} : Multiset I) - 1)) :
    ((hi a : Fin (Multiset.card ({i, i} : Multiset I))) : ℕ) = 1 := by
  have ha := a.2
  have hcard := KLRAlgebra.card_pair i
  simp only [KLRAlgebra.hi_val]
  omega

/-- With both black strands on the right of the red strand, they are neighbours. -/
theorem pairTriple_adjacent_zero (a : Fin (Multiset.card ({i, i} : Multiset I) - 1)) :
    (pairTriple lam i 0).Adjacent a := fun _ h =>
  absurd ((show (0 : ℕ) = _ from h).trans (hi_pair i a)) (by decide)

/-- With both black strands on the left of the red strand, they are neighbours. -/
theorem pairTriple_adjacent_two (a : Fin (Multiset.card ({i, i} : Multiset I) - 1)) :
    (pairTriple lam i 2).Adjacent a := fun _ h =>
  absurd ((show (2 : ℕ) = _ from h).trans (hi_pair i a)) (by decide)

/-- For the weight `λ^i = 1`, over a nontrivial ring, the crossing of two black strands with
the same label does not pass through the red strand between them: the crossing on the right of
the red strand is not the crossing on its left. -/
theorem up_mul_cross_mul_down_ne [Nontrivial k] (hlam : lam 0 i = 1)
    (a : Fin (Multiset.card ({i, i} : Multiset I) - 1)) :
    LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (upF ((pairTriple_step_zero lam i).swap a) *
          crossF a (pairTriple lam i 0) (pairTriple_adjacent_zero lam i a) *
          downF (pairTriple_step_zero lam i))) ≠
      LocalBlock.mk Q lam _ (StendhalDiagramAlgebra.mk k lam
        (downF ((pairTriple_step_one lam i).swap a) *
          crossF a (pairTriple lam i 2) (pairTriple_adjacent_two lam i a) *
          upF (pairTriple_step_one lam i))) := by
  intro h
  have h0 : (pairTriple_step_zero lam i).strand = lo a := Fin.ext (by
    have ha := a.2
    have hcard := KLRAlgebra.card_pair i
    simp only [KLRAlgebra.lo_val]
    show (0 : ℕ) = a
    omega)
  have h1 := (up_mul_cross_mul_down_eq_iff_of_one Q lam i hlam a (pairTriple_step_zero lam i)
    (pairTriple_step_one lam i) (pairTriple_adjacent_zero lam i a)
    (pairTriple_adjacent_two lam i a) h0 0).1 (by rw [zero_smul, add_zero]; exact h)
  exact zero_ne_one h1

end TwoBlack

/-! ### Values -/

section Values

/-- Without black strands the quotient is the ground ring. -/
theorem algebraMap_zero_bijective {l : ℕ} (lam : Fin l → I → ℕ) :
    Function.Bijective (algebraMap k (LocalBlock Q lam (0 : Multiset I))) := by
  have h := StendhalAlgebra.algebraMap_zero_bijective Q lam
  have h2 : (algebraMap k (StendhalAlgebra Q lam (0 : Multiset I)) : k → _) =
      LocalBlock.equivStendhal Q lam (0 : Multiset I) ∘
        algebraMap k (LocalBlock Q lam (0 : Multiset I)) :=
    funext fun r => ((LocalBlock.equivStendhal Q lam (0 : Multiset I)).commutes r).symm
  rw [h2] at h
  exact (Function.Bijective.of_comp_iff'
    (LocalBlock.equivStendhal Q lam (0 : Multiset I)).bijective _).1 h

/-- Without red strands the quotient is the Khovanov–Lauda–Rouquier algebra of the labels of
the black strands: the diagrams without crossings, the dots and the crossings go to the
generators of the same names. -/
theorem exists_algEquiv_klrAlgebra (lam : Fin 0 → I → ℕ) (ν : Multiset I) :
    ∃ e : LocalBlock Q lam ν ≃ₐ[k] KLRAlgebra Q ν,
      (∀ s : StendhalTriple lam ν,
        e (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (idemF s))) =
          KLRAlgebra.idem Q s.seq) ∧
      (∀ (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν),
        e (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (dotF a s))) =
          KLRAlgebra.dot Q a s.seq) ∧
      ∀ (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a),
        e (LocalBlock.mk Q lam ν (StendhalDiagramAlgebra.mk k lam (crossF a s h))) =
          KLRAlgebra.cross Q a s.seq := by
  refine ⟨(LocalBlock.equivStendhal Q lam ν).trans (StendhalAlgebra.equivKLR Q lam),
    fun s => ?_, fun a s => ?_, fun a s h => ?_⟩
  · rw [AlgEquiv.trans_apply, LocalBlock.equivStendhal_mk]
    exact StendhalAlgebra.toKLR_idem Q lam s
  · rw [AlgEquiv.trans_apply, LocalBlock.equivStendhal_mk]
    exact StendhalAlgebra.toKLR_dot Q lam a s
  · rw [AlgEquiv.trans_apply, LocalBlock.equivStendhal_mk]
    exact StendhalAlgebra.toKLR_cross Q lam a s h

end Values

/-! ### All diagrams -/

section Total

open StendhalDiagramAlgebra (Index)

variable {C : QuantumGroup.CartanDatum I}
  (Q : {Q : I → I → MvPolynomial (Fin 2) k // IsParameterPolynomials C Q})

/-- The component of the class of an element of `T̃̃` in a block is the class of its
component. -/
theorem mk_apply (x : StendhalDiagramAlgebra k I) (b : Index I) :
    (StendhalLocalAlgebra.mk Q x : ∀ b : Index I, LocalBlock Q.1 b.1.2 b.2) b =
      LocalBlock.mk Q.1 b.1.2 b.2
        ((x : ∀ b : Index I, StendhalDiagramAlgebra.Block k b.1.2 b.2) b) :=
  rfl

/-- `T̃` is a quotient of `T̃̃`: every element of `T̃` is the class of an element of `T̃̃`. -/
theorem stendhalLocalAlgebra_mk_surjective : Function.Surjective (StendhalLocalAlgebra.mk Q) :=
  blockSum.map_surjective (fun b : Index I => LocalBlock.mk Q.1 b.1.2 b.2)
    fun b => LocalBlock.mk_surjective Q.1 b.1.2 b.2

/-- The kernel of the quotient map from `T̃̃` is given by the local relations: an element goes
to zero exactly when each of its components lies in the ideal of the local relations of its
block. -/
theorem stendhalLocalAlgebra_mk_eq_zero_iff (x : StendhalDiagramAlgebra k I) :
    StendhalLocalAlgebra.mk Q x = 0 ↔ ∀ b : Index I,
      (x : ∀ b : Index I, StendhalDiagramAlgebra.Block k b.1.2 b.2) b ∈
        localIdeal Q.1 b.1.2 b.2 := by
  rw [show StendhalLocalAlgebra.mk Q x = 0 ↔ ∀ b : Index I, LocalBlock.mk Q.1 b.1.2 b.2
      ((x : ∀ b : Index I, StendhalDiagramAlgebra.Block k b.1.2 b.2) b) = 0 from
    blockSum.map_eq_zero_iff (fun b : Index I => LocalBlock.mk Q.1 b.1.2 b.2) x]
  exact forall_congr' fun b => LocalBlock.mk_eq_zero_iff Q.1 b.1.2 b.2 _

variable {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The inclusion into `T̃` of the quotient of a block: an element of the quotient of the block
of the diagrams with red weights `lam` and black labels `ν` is the family with this element in
its place and zero in the others. -/
noncomputable def ofBlock : LocalBlock Q.1 lam ν →ₙₐ[k] StendhalLocalAlgebra Q :=
  blockSum.single k (fun b : Index I => LocalBlock Q.1 b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I)

/-- The inclusion of a block of `T̃̃` is the inclusion of a summand. -/
theorem diagram_ofBlock_eq (x : StendhalDiagramAlgebra.Block k lam ν) :
    StendhalDiagramAlgebra.ofBlock k lam ν x =
      blockSum.single k (fun b : Index I => StendhalDiagramAlgebra.Block k b.1.2 b.2)
        (⟨⟨l, lam⟩, ν⟩ : Index I) x := by
  refine Subtype.ext (funext fun c => ?_)
  by_cases hc : c = (⟨⟨l, lam⟩, ν⟩ : Index I)
  · subst hc
    rw [blockSum.single_apply_self]
    exact StendhalDiagramAlgebraSanity.ofBlock_apply_self k lam ν x
  · rw [blockSum.single_apply_of_ne k hc]
    exact StendhalDiagramAlgebraSanity.ofBlock_apply_of_ne k lam ν x hc

/-- The class of an element of a block of `T̃̃` lies in the quotient of the block. -/
theorem mk_ofBlock (x : StendhalDiagramAlgebra.Block k lam ν) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν x) =
      ofBlock Q lam ν (LocalBlock.mk Q.1 lam ν x) := by
  rw [diagram_ofBlock_eq]
  exact blockSum.map_single (fun b : Index I => LocalBlock.mk Q.1 b.1.2 b.2)
    (⟨⟨l, lam⟩, ν⟩ : Index I) x

/-- The quotient of a block is a part of `T̃`: its inclusion is injective. -/
theorem ofBlock_injective : Function.Injective (ofBlock Q lam ν) :=
  blockSum.single_injective k (A := fun b : Index I => LocalBlock Q.1 b.1.2 b.2)
    (⟨⟨l, lam⟩, ν⟩ : Index I)

/-- Diagrams whose strands are not the same multiply to zero in `T̃`. -/
theorem ofBlock_mul_ofBlock_of_ne {l' : ℕ} (lam' : Fin l' → I → ℕ) (ν' : Multiset I)
    (h : (⟨⟨l, lam⟩, ν⟩ : Index I) ≠ ⟨⟨l', lam'⟩, ν'⟩) (x : LocalBlock Q.1 lam ν)
    (y : LocalBlock Q.1 lam' ν') : ofBlock Q lam ν x * ofBlock Q lam' ν' y = 0 :=
  blockSum.single_mul_single_of_ne k (A := fun b : Index I => LocalBlock Q.1 b.1.2 b.2) h x y

/-- Two elements of a block of `T̃̃` have the same class in `T̃` exactly when they have the same
class in the quotient of the block. -/
theorem mk_ofBlock_eq_iff (x y : StendhalDiagramAlgebra.Block k lam ν) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν x) =
        StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν y) ↔
      LocalBlock.mk Q.1 lam ν x = LocalBlock.mk Q.1 lam ν y := by
  classical
  exact Subtype.ext_iff.trans (blockSum.apply_single_eq_iff
    (fun b : Index I => LocalBlock.mk Q.1 b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) x y)

variable {ν}

/-- Relation (2c) in `T̃`: a dot passes through the crossing in which its strand passes to the
left of a red strand. -/
theorem stendhalLocalAlgebra_up_mul_dot {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (upF h * dotF h.strand s))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (dotF h.strand t * upF h))) := by
  rw [mk_ofBlock, mk_ofBlock, up_mul_dot]

/-- Relation (1) in `T̃`: two neighbouring black strands with the same label that cross twice
give zero, and the double crossing is not zero in `T̃̃`. -/
theorem stendhalLocalAlgebra_cross_mul_cross [Nontrivial k] (a : Fin (Multiset.card ν - 1))
    (s : StendhalTriple lam ν) (h : s.Adjacent a) (hs : s.seq (lo a) = s.seq (hi a)) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (crossF a (s.swap a) h * crossF a s h))) = 0 ∧
      StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (crossF a (s.swap a) h * crossF a s h)) ≠ 0 := by
  refine ⟨?_, fun h0 => cross_mul_cross_ne_zero (k := k) lam a s h ?_⟩
  · rw [mk_ofBlock, cross_mul_cross_of_eq Q.1 lam a s h hs, map_zero]
  · rw [diagram_ofBlock_eq] at h0
    exact blockSum.single_injective k
      (A := fun b : Index I => StendhalDiagramAlgebra.Block k b.1.2 b.2)
      (⟨⟨l, lam⟩, ν⟩ : Index I) (h0.trans (map_zero _).symm)

/-- Relation (3) in `T̃`: a black strand with label `i` on the right of the red strand with
weight `λ` that crosses it and comes back is the straight strand with `λ^i` dots. -/
theorem stendhalLocalAlgebra_down_mul_up {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (downF h * upF h))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam
          (dotF h.strand s ^ lam m (s.seq h.strand) * idemF s))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (down_mul_up Q.1 lam h)

/-- Relation (3) in `T̃` with its number of dots: over a nontrivial ring, for one black strand
with label `i` on the right of the red strand with weight `λ`, the strand that crosses the red
strand and comes back is the straight strand with `a` dots exactly when `a = λ^i`. -/
theorem stendhalLocalAlgebra_down_mul_up_eq_iff [Nontrivial k] (i : I) {m : Fin l}
    {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t) (a : ℕ) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (downF h * upF h))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (dotF h.strand s ^ a * idemF s))) ↔ a = lam m i :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans (down_mul_up_eq_iff Q.1 lam i h a)

/-- Relation (2a) in `T̃` with its correction, for the weight `λ^i = 1`: with the red strand
between two black strands with the same label `i`, their crossing on the right of the red
strand is their crossing on its left plus `c` times the diagram without crossings exactly when
`c = 1`. -/
theorem stendhalLocalAlgebra_up_mul_cross_mul_down_eq_iff_of_one (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 1) (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {r s t : StendhalTriple lam ({i, i} : Multiset I)} (h1 : r.Step 0 s) (h2 : s.Step 0 t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (upF (h1.swap a) * crossF a r hr * downF h1))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam
          (downF (h2.swap a) * crossF a t ht * upF h2 + c • idemF s))) ↔ c = 1 :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans
    (up_mul_cross_mul_down_eq_iff_of_one Q.1 lam i hlam a h1 h2 hr ht hc c)

/-- Relation (2a) in `T̃` for the weight `λ^i = 0`, where there is no correction: with the red
strand between two black strands with the same label `i`, their crossing on the right of the
red strand is their crossing on its left plus `c` times the diagram without crossings exactly
when `c = 0`. -/
theorem stendhalLocalAlgebra_up_mul_cross_mul_down_eq_iff_of_zero (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 0) (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {r s t : StendhalTriple lam ({i, i} : Multiset I)} (h1 : r.Step 0 s) (h2 : s.Step 0 t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (upF (h1.swap a) * crossF a r hr * downF h1))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam
          (downF (h2.swap a) * crossF a t ht * upF h2 + c • idemF s))) ↔ c = 0 :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans
    (up_mul_cross_mul_down_eq_iff_of_zero Q.1 lam i hlam a h1 h2 hr ht hc c)

/-- The mirror image of relation (2c) in `T̃`: a dot passes through the crossing in which its
strand passes to the right of a red strand. -/
theorem stendhalLocalAlgebra_down_mul_dot {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (downF h * dotF h.strand t))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (dotF h.strand s * downF h))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (down_mul_dot Q.1 lam h)

/-- Relation (3) in `T̃` on the other side: a black strand with label `i` on the left of the
red strand with weight `λ` that crosses it and comes back is the straight strand with `λ^i`
dots. -/
theorem stendhalLocalAlgebra_up_mul_down {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (upF h * downF h))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam
          (dotF h.strand t ^ lam m (s.seq h.strand) * idemF t))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (up_mul_down Q.1 lam h)

/-- Relation (3) in `T̃` on the other side, with its number of dots: over a nontrivial ring, for
one black strand with label `i` on the left of the red strand with weight `λ`, the strand that
crosses the red strand and comes back is the straight strand with `a` dots exactly when
`a = λ^i`. -/
theorem stendhalLocalAlgebra_up_mul_down_eq_iff [Nontrivial k] (i : I) {m : Fin l}
    {s t : StendhalTriple lam ({i} : Multiset I)} (h : s.Step m t) (a : ℕ) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (upF h * downF h))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (dotF h.strand t ^ a * idemF t))) ↔ a = lam m i :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans (up_mul_down_eq_iff Q.1 lam i h a)

/-- Relation (2b) in `T̃`: a crossing of two black strands passes through a red strand that
both cross towards the left. -/
theorem stendhalLocalAlgebra_up_mul_up_mul_cross (a : Fin (Multiset.card ν - 1)) {m : Fin l}
    {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u) (hs : s.Adjacent a)
    (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam
          (upF (h2.swap a) * upF (h1.swap a) * crossF a s hs))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (crossF a u hu * upF h2 * upF h1))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (up_mul_up_mul_cross Q.1 lam a h1 h2 hs hu hc)

/-- Relation (2b) in `T̃` by its value, for one red strand and two black strands with the same
label: the crossing of the two black strands below their crossings with the red strand is `c`
times their crossing above these exactly when `c = 1`. -/
theorem stendhalLocalAlgebra_up_mul_up_mul_cross_eq_smul_iff (lam : Fin 1 → I → ℕ) (i : I)
    (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {s t u : StendhalTriple lam ({i, i} : Multiset I)} (h1 : s.Step 0 t) (h2 : t.Step 0 u)
    (hs : s.Adjacent a) (hu : u.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam
          (upF (h2.swap a) * upF (h1.swap a) * crossF a s hs))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (c • (crossF a u hu * upF h2 * upF h1)))) ↔ c = 1 :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans
    (up_mul_up_mul_cross_eq_smul_iff Q.1 lam i a h1 h2 hs hu hc c)

/-- The mirror image of relation (2b) in `T̃`: a crossing of two black strands passes through a
red strand that both cross towards the right. -/
theorem stendhalLocalAlgebra_down_mul_down_mul_cross (a : Fin (Multiset.card ν - 1))
    {m : Fin l} {s t u : StendhalTriple lam ν} (h1 : s.Step m t) (h2 : t.Step m u)
    (hs : s.Adjacent a) (hu : u.Adjacent a) (hc : h1.strand = lo a) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam
          (downF (h1.swap a) * downF (h2.swap a) * crossF a u hu))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (crossF a s hs * downF h1 * downF h2))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (down_mul_down_mul_cross Q.1 lam a h1 h2 hs hu hc)

/-- The mirror image of relation (2b) in `T̃` by its value, for the weight `λ^i = 0`, one red
strand and two black strands with the same label: the crossing of the two black strands below
their crossings with the red strand towards the right is `c` times their crossing above these
exactly when `c = 1`. -/
theorem stendhalLocalAlgebra_down_mul_down_mul_cross_eq_smul_iff (lam : Fin 1 → I → ℕ) (i : I)
    (hlam : lam 0 i = 0) (a : Fin (Multiset.card ({i, i} : Multiset I) - 1))
    {s t u : StendhalTriple lam ({i, i} : Multiset I)} (h1 : s.Step 0 t) (h2 : t.Step 0 u)
    (hs : s.Adjacent a) (hu : u.Adjacent a) (hc : h1.strand = lo a) (c : k) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam
          (downF (h1.swap a) * downF (h2.swap a) * crossF a u hu))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam _
        (StendhalDiagramAlgebra.mk k lam (c • (crossF a s hs * downF h1 * downF h2)))) ↔
      c = 1 :=
  (mk_ofBlock_eq_iff Q lam _ _ _).trans
    (down_mul_down_mul_cross_eq_smul_iff Q.1 lam i hlam a h1 h2 hs hu hc c)

/-- Relation (2a) in `T̃` for different labels: with the red strand between two black strands
with different labels, their crossing on the right of the red strand is their crossing on its
left, without a correction. -/
theorem stendhalLocalAlgebra_up_mul_cross_mul_down_of_ne (a : Fin (Multiset.card ν - 1))
    {m : Fin l} {r s t : StendhalTriple lam ν} (h1 : r.Step m s) (h2 : s.Step m t)
    (hr : r.Adjacent a) (ht : t.Adjacent a) (hc : h1.strand = lo a)
    (hne : s.seq (lo a) ≠ s.seq (hi a)) :
    StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (upF (h1.swap a) * crossF a r hr * downF h1))) =
      StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
        (StendhalDiagramAlgebra.mk k lam (downF (h2.swap a) * crossF a t ht * upF h2))) :=
  (mk_ofBlock_eq_iff Q lam ν _ _).2 (up_mul_cross_mul_down_of_ne Q.1 lam a h1 h2 hr ht hc hne)

/-- The Khovanov–Lauda–Rouquier algebra of the labels `ν` is a part of `T̃`, as the diagrams
without red strands: an injective homomorphism from it into `T̃` takes its generators to the
classes of the diagrams without crossings, of the dots and of the crossings. So the relations
among the black strands in `T̃` are those of the Khovanov–Lauda–Rouquier algebra and no
others. -/
theorem stendhalLocalAlgebra_exists_klrAlgebra_hom (lam : Fin 0 → I → ℕ) (ν : Multiset I) :
    ∃ f : KLRAlgebra Q.1 ν →ₙₐ[k] StendhalLocalAlgebra Q, Function.Injective f ∧
      (∀ s : StendhalTriple lam ν, f (KLRAlgebra.idem Q.1 s.seq) =
        StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
          (StendhalDiagramAlgebra.mk k lam (idemF s)))) ∧
      (∀ (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν),
        f (KLRAlgebra.dot Q.1 a s.seq) =
          StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
            (StendhalDiagramAlgebra.mk k lam (dotF a s)))) ∧
      ∀ (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a),
        f (KLRAlgebra.cross Q.1 a s.seq) =
          StendhalLocalAlgebra.mk Q (StendhalDiagramAlgebra.ofBlock k lam ν
            (StendhalDiagramAlgebra.mk k lam (crossF a s h))) := by
  obtain ⟨e, he, hd, hx⟩ := exists_algEquiv_klrAlgebra Q.1 lam ν
  refine ⟨(ofBlock Q lam ν).comp
      ((e.symm : KLRAlgebra Q.1 ν →ₐ[k] LocalBlock Q.1 lam ν) :
        KLRAlgebra Q.1 ν →ₙₐ[k] LocalBlock Q.1 lam ν),
    (ofBlock_injective Q lam ν).comp e.symm.injective, fun s => ?_, fun a s => ?_,
    fun a s h => ?_⟩
  · rw [mk_ofBlock, ← he s]
    exact congrArg (ofBlock Q lam ν) (e.symm_apply_apply _)
  · rw [mk_ofBlock, ← hd a s]
    exact congrArg (ofBlock Q lam ν) (e.symm_apply_apply _)
  · rw [mk_ofBlock, ← hx a s h]
    exact congrArg (ofBlock Q lam ν) (e.symm_apply_apply _)

/-- `T̃` has no unit, over a nontrivial ring: there are infinitely many blocks that are not
zero, and an element has components in finitely many of them. -/
theorem not_exists_unit [Nontrivial k] :
    ¬ ∃ u : StendhalLocalAlgebra Q, ∀ x : StendhalLocalAlgebra Q, u * x = x := by
  refine blockSum.not_exists_unit (A := fun b : Index I => LocalBlock Q.1 b.1.2 b.2) ?_
  have hinj : Function.Injective fun l : ℕ => ((⟨⟨l, fun _ _ => 0⟩, 0⟩ : Index I)) := by
    intro l l' h
    exact congrArg (fun b : Index I => b.1.1) h
  refine Set.infinite_of_injective_forall_mem hinj fun l => ?_
  exact (algebraMap_zero_bijective Q.1 (fun _ _ => 0 : Fin l → I → ℕ)).1.nontrivial

/-- `T̃` is locally unital: every element has a two-sided unit that is the sum of the units of
finitely many blocks. -/
theorem exists_sum_ofBlock_one_mul_eq (x : StendhalLocalAlgebra Q) :
    ∃ S : Finset (Index I),
      (∑ b ∈ S, ofBlock Q b.1.2 b.2 1) * x = x ∧ x * (∑ b ∈ S, ofBlock Q b.1.2 b.2 1) = x :=
  blockSum.exists_sum_single_one_mul_eq (A := fun b : Index I => LocalBlock Q.1 b.1.2 b.2) x

end Total

end KLR.StendhalLocalQuotientSanity
