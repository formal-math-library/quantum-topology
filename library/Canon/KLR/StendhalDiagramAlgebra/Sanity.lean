import Canon.KLR.StendhalDiagramAlgebra
import Canon.Lemmas.KLR.StendhalDiagramAlgebra

/-!
# Tests for the algebra of Stendhal diagrams up to isotopy

In a block of `T̃̃` the straight diagrams `e(s)` are orthogonal idempotents; multiplying a
generating piece by `e(s)` on the left gives the piece back when `s` is the triple along its top
and zero otherwise, and likewise on the right with its bottom; two pieces whose triples do not
match multiply to zero; a sum of the `e(s)` over a set of triples is a unit for the pieces with
top or bottom in the set, and the sum over all triples of a block is its unit.

Dots and crossings on different strands exchange their heights. Nothing else is identified: a
dot does not pass through the crossing of its own strand with a red strand, the double crossing
of two black strands is never zero, a black strand that crosses a red strand twice is not the
straight strand with dots, and the straight diagrams with different numbers of dots are
different. All of these become equalities in the quotient `T̃^λ` of `KLR.StendhalAlgebra`, onto
which a block maps. Without black strands a block is the ground ring.

In `T̃̃` itself the blocks are embedded, and diagrams with different strands multiply to zero.
The diagrams `e(i, λ, κ)` are orthogonal idempotents, not zero, and act on the generating
pieces as in the blocks. `T̃̃` is spanned by the stacks of generating pieces. It has no unit,
and every element has a two-sided unit that is a finite sum of idempotents `e(i, λ, κ)`.
-/

namespace KLR.StendhalDiagramAlgebraSanity

open StendhalAlgebra (Gen idemF dotF crossF upF downF genTop genBottom)
open StendhalDiagramAlgebra (Block Index mk idem ofBlock idempotent)
open KLRAlgebra (lo hi)

universe u v

variable {I : Type u} (k : Type v) [CommRing k]

/-! ### Composition of diagrams -/

section Composition

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The straight diagram `e(s)` is an idempotent. -/
theorem idem_mul_idem (s : StendhalTriple lam ν) : idem k lam s * idem k lam s = idem k lam s :=
  StendhalDiagramAlgebra.idem_mul_idem k lam s

/-- The straight diagrams of different triples are orthogonal. -/
theorem idem_mul_idem_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    idem k lam s * idem k lam t = 0 :=
  StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h

/-- Left multiplication by `e(s)` gives a generating piece back when `s` is the triple along
its top. -/
theorem idem_mul_mk_ι (g : Gen lam ν) :
    idem k lam (genTop g) * mk k lam (FreeAlgebra.ι k g) = mk k lam (FreeAlgebra.ι k g) :=
  StendhalDiagramAlgebra.idem_genTop_mul_mk k lam g

/-- Left multiplication by `e(s)` kills a generating piece when `s` is not the triple along its
top. -/
theorem idem_mul_mk_ι_of_ne (g : Gen lam ν) {s : StendhalTriple lam ν} (h : s ≠ genTop g) :
    idem k lam s * mk k lam (FreeAlgebra.ι k g) = 0 := by
  rw [← StendhalDiagramAlgebra.idem_genTop_mul_mk k lam g, ← mul_assoc,
    StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h, zero_mul]

/-- Right multiplication by `e(s)` gives a generating piece back when `s` is the triple along
its bottom. -/
theorem mk_ι_mul_idem (g : Gen lam ν) :
    mk k lam (FreeAlgebra.ι k g) * idem k lam (genBottom g) = mk k lam (FreeAlgebra.ι k g) :=
  StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam g

/-- Right multiplication by `e(s)` kills a generating piece when `s` is not the triple along
its bottom. -/
theorem mk_ι_mul_idem_of_ne (g : Gen lam ν) {s : StendhalTriple lam ν} (h : genBottom g ≠ s) :
    mk k lam (FreeAlgebra.ι k g) * idem k lam s = 0 := by
  rw [← StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam g, mul_assoc,
    StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h, mul_zero]

/-- Two generating pieces multiply to zero when the triple along the bottom of the upper one is
not the triple along the top of the lower one. -/
theorem mk_ι_mul_mk_ι_of_ne (g g' : Gen lam ν) (h : genBottom g ≠ genTop g') :
    mk k lam (FreeAlgebra.ι k g) * mk k lam (FreeAlgebra.ι k g') = 0 := by
  rw [← StendhalDiagramAlgebra.idem_genTop_mul_mk k lam g', ← mul_assoc,
    mk_ι_mul_idem_of_ne k lam g h, zero_mul]

/-- The sum of the `e(s)` over a finite set of triples is a left unit for the generating pieces
whose top triple is in the set. -/
theorem sum_idem_mul_mk_ι (S : Finset (StendhalTriple lam ν)) (g : Gen lam ν)
    (hg : genTop g ∈ S) :
    (∑ s ∈ S, idem k lam s) * mk k lam (FreeAlgebra.ι k g) = mk k lam (FreeAlgebra.ι k g) := by
  exact ((Finset.sum_mul _ _ _).trans (Finset.sum_eq_single (genTop g)
    (fun s _ hs => idem_mul_mk_ι_of_ne k lam g hs) (fun h => absurd hg h))).trans
    (idem_mul_mk_ι k lam g)

/-- The sum of the `e(s)` over a finite set of triples is a right unit for the generating pieces
whose bottom triple is in the set. -/
theorem mk_ι_mul_sum_idem (S : Finset (StendhalTriple lam ν)) (g : Gen lam ν)
    (hg : genBottom g ∈ S) :
    mk k lam (FreeAlgebra.ι k g) * (∑ s ∈ S, idem k lam s) = mk k lam (FreeAlgebra.ι k g) := by
  exact ((Finset.mul_sum _ _ _).trans (Finset.sum_eq_single (genBottom g)
    (fun s _ hs => mk_ι_mul_idem_of_ne k lam g (Ne.symm hs)) (fun h => absurd hg h))).trans
    (mk_ι_mul_idem k lam g)

/-- A block has finitely many triples, and the sum of all its `e(s)` is its unit. -/
theorem sum_idem : ∑ s : StendhalTriple lam ν, idem k lam s = 1 :=
  StendhalDiagramAlgebra.sum_idem k lam

end Composition

/-! ### Isotopies -/

section Isotopy

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- An exchange of heights whose lower piece is not a dot holds in `T̃̃`. -/
theorem mk_eq_of_last_ne_dot {p q : FreeAlgebra k (Gen lam ν)}
    (h : StendhalAlgebra.IsotopyRel p q) {x y : Gen lam ν}
    (hp : p = FreeAlgebra.ι k x * FreeAlgebra.ι k y) (hy : ¬ ∃ z, y = Sum.inr (Sum.inl z)) :
    mk k lam p = mk k lam q := by
  rcases subsingleton_or_nontrivial k with hk | hk
  · exact (StendhalDiagramAlgebra.subsingleton_of_subsingleton k lam).elim _ _
  subst hp
  refine StendhalDiagramAlgebra.mk_isotopyRel k lam h ?_
  rintro (⟨m, s', t', h', hp, -⟩ | ⟨m, s', t', h', hp, -⟩) <;>
    exact hy ⟨_, (ι_mul_ι_inj.1 hp).2⟩

/-- Crossings of two pairs of black strands with no strand in common change their heights. -/
theorem cross_mul_cross_far {a b : Fin (Multiset.card ν - 1)} (s : StendhalTriple lam ν)
    (ha : s.Adjacent a) (hb : s.Adjacent b) (h1 : a ≠ b) (h2 : hi a ≠ lo b) (h3 : hi b ≠ lo a) :
    mk k lam (crossF a (s.swap b) ha) * mk k lam (crossF b s hb) =
      mk k lam (crossF b (s.swap a) hb) * mk k lam (crossF a s ha) := by
  rw [← map_mul, ← map_mul]
  exact mk_eq_of_last_ne_dot k lam
    (.inr <| .inr <| .inl ⟨a, b, s, ha, hb, h1, h2, h3, rfl, rfl⟩) rfl (by rintro ⟨z, ⟨⟩⟩)

/-- A crossing of two black strands changes its height with the crossing of another black
strand with a red strand, in either direction. -/
theorem cross_mul_red {a : Fin (Multiset.card ν - 1)} {m : Fin l} {s t : StendhalTriple lam ν}
    (h : s.Step m t) (h' : (s.swap a).Step m (t.swap a)) (hs : s.Adjacent a)
    (ht : t.Adjacent a) :
    mk k lam (crossF a t ht) * mk k lam (upF h) = mk k lam (upF h') * mk k lam (crossF a s hs) ∧
      mk k lam (crossF a s hs) * mk k lam (downF h) =
        mk k lam (downF h') * mk k lam (crossF a t ht) := by
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact ⟨mk_eq_of_last_ne_dot k lam
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inl ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩) rfl
      (by rintro ⟨z, ⟨⟩⟩),
    mk_eq_of_last_ne_dot k lam
      (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
        ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩) rfl
      (by rintro ⟨z, ⟨⟩⟩)⟩

/-- Two crossings in which black strands pass two different red strands towards the left change
their heights. -/
theorem up_mul_up_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (upF h2) * mk k lam (upF h1) = mk k lam (upF h2') * mk k lam (upF h1') := by
  rw [← map_mul, ← map_mul]
  exact mk_eq_of_last_ne_dot k lam
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩) rfl (by rintro ⟨z, ⟨⟩⟩)

/-- The same for two crossings towards the right. -/
theorem down_mul_down_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : t.Step m' u) (h1' : s.Step m' t') (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (downF h1) * mk k lam (downF h2) = mk k lam (downF h1') * mk k lam (downF h2') := by
  rw [← map_mul, ← map_mul]
  exact mk_eq_of_last_ne_dot k lam
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩) rfl (by rintro ⟨z, ⟨⟩⟩)

/-- The same for a crossing towards the left and one towards the right. -/
theorem down_mul_up_comm {m m' : Fin l} {s t t' u : StendhalTriple lam ν} (h1 : s.Step m t)
    (h2 : u.Step m' t) (h1' : t'.Step m' s) (h2' : t'.Step m u) (hm : m ≠ m') :
    mk k lam (downF h2) * mk k lam (upF h1) = mk k lam (upF h2') * mk k lam (downF h1') := by
  rw [← map_mul, ← map_mul]
  exact mk_eq_of_last_ne_dot k lam
    (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr
      ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩) rfl (by rintro ⟨z, ⟨⟩⟩)

/-- Dots on the strands of a straight diagram may change their heights. -/
theorem dot_mul_dot_comm (a b : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    mk k lam (dotF a s) * mk k lam (dotF b s) = mk k lam (dotF b s) * mk k lam (dotF a s) :=
  StendhalDiagramAlgebra.dot_mul_dot_comm k lam a b s

/-- A dot passes a crossing of two other black strands. -/
theorem cross_mul_dot_far {a : Fin (Multiset.card ν - 1)} {b : Fin (Multiset.card ν)}
    (s : StendhalTriple lam ν) (h : s.Adjacent a) (hb1 : b ≠ lo a) (hb2 : b ≠ hi a) :
    mk k lam (crossF a s h) * mk k lam (dotF b s) =
      mk k lam (dotF b (s.swap a)) * mk k lam (crossF a s h) :=
  StendhalDiagramAlgebra.cross_mul_dot_far k lam s h hb1 hb2

/-- A dot passes the crossing of another black strand with a red strand, towards the left. -/
theorem up_mul_dot_far {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    {b : Fin (Multiset.card ν)} (hb : b ≠ h.strand) :
    mk k lam (upF h) * mk k lam (dotF b s) = mk k lam (dotF b t) * mk k lam (upF h) :=
  StendhalDiagramAlgebra.up_mul_dot_far k lam h hb

/-- A dot passes the crossing of another black strand with a red strand, towards the right. -/
theorem down_mul_dot_far {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    {b : Fin (Multiset.card ν)} (hb : b ≠ h.strand) :
    mk k lam (downF h) * mk k lam (dotF b t) = mk k lam (dotF b s) * mk k lam (downF h) :=
  StendhalDiagramAlgebra.down_mul_dot_far k lam h hb

end Isotopy

/-! ### No local relation holds -/

section NoLocalRelation

open StendhalTriple (oneRight oneLeft oneRight_step)

/-- One red strand and one black strand: a dot below the crossing in which the black strand
passes to the left of the red strand is not the dot above it. In `T̃^λ` the two are equal. -/
theorem up_mul_dot_ne [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    (b : Fin (Multiset.card ({i} : Multiset I))) :
    mk k lam (upF (oneRight_step (lam := lam) (i := i))) * mk k lam (dotF b (oneRight lam i)) ≠
      mk k lam (dotF b (oneLeft lam i)) * mk k lam (upF (oneRight_step (lam := lam) (i := i))) :=
  StendhalDiagramAlgebra.up_mul_dot_ne k lam i b

/-- One red strand and one black strand: a dot below the crossing in which the black strand
passes to the right of the red strand is not the dot above it. In `T̃^λ` the two are equal. -/
theorem down_mul_dot_ne [Nontrivial k] (lam : Fin 1 → I → ℕ) (i : I)
    (b : Fin (Multiset.card ({i} : Multiset I))) :
    mk k lam (downF (oneRight_step (lam := lam) (i := i))) * mk k lam (dotF b (oneLeft lam i)) ≠
      mk k lam (dotF b (oneRight lam i)) *
        mk k lam (downF (oneRight_step (lam := lam) (i := i))) :=
  StendhalDiagramAlgebra.down_mul_dot_ne k lam i b

variable {l : ℕ} (lam : Fin l → I → ℕ) {ν : Multiset I}

/-- The double crossing of two neighbouring black strands is not zero in `T̃̃`, whatever their
labels, while for equal labels it is zero in `T̃^λ`. -/
theorem cross_mul_cross_ne_zero [Nontrivial k] (Q : I → I → MvPolynomial (Fin 2) k)
    (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν) (h : s.Adjacent a)
    (hs : s.seq (lo a) = s.seq (hi a)) :
    mk k lam (crossF a (s.swap a) h * crossF a s h) ≠ 0 ∧
      StendhalAlgebra.mk Q lam (crossF a (s.swap a) h * crossF a s h) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [map_mul]
    exact StendhalDiagramAlgebra.cross_mul_cross_ne_zero k lam a s h
  · rw [map_mul]
    exact StendhalAlgebra.cross_mul_cross_of_eq Q lam h hs

/-- A black strand that crosses a red strand and comes back is not the straight strand with a
positive number of dots. -/
theorem down_mul_up_ne [Nontrivial k] {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t)
    (a : Fin (Multiset.card ν)) {n : ℕ} (hn : n ≠ 0) :
    mk k lam (downF h) * mk k lam (upF h) ≠ mk k lam (dotF a s) ^ n * idem k lam s :=
  StendhalDiagramAlgebra.down_mul_up_ne k lam h a hn

/-- The straight diagrams with different numbers of dots on a strand are different: nothing
bounds the number of dots. -/
theorem dot_pow_mul_idem_injective [Nontrivial k] (a : Fin (Multiset.card ν))
    (s : StendhalTriple lam ν) :
    Function.Injective fun n : ℕ => mk k lam (dotF a s) ^ n * idem k lam s :=
  StendhalDiagramAlgebra.dot_pow_mul_idem_injective k lam a s

end NoLocalRelation

/-! ### The quotient by the local relations, and a value -/

section Quotient

variable {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The algebra `T̃^λ` of Stendhal diagrams modulo local relations is a quotient of `T̃̃`: the
class of a word in `T̃̃` goes to its class in `T̃^λ`. -/
theorem exists_algHom_stendhalAlgebra (Q : I → I → MvPolynomial (Fin 2) k) :
    ∃ f : StendhalDiagramAlgebra.Block k lam ν →ₐ[k] StendhalAlgebra Q lam ν,
      Function.Surjective f ∧ ∀ p, f (mk k lam p) = StendhalAlgebra.mk Q lam p := by
  refine ⟨StendhalDiagramAlgebra.toStendhal k lam Q, fun y => ?_,
    StendhalDiagramAlgebra.toStendhal_mk k lam Q⟩
  obtain ⟨p, rfl⟩ := StendhalAlgebra.mk_surjective Q lam y
  exact ⟨mk k lam p, StendhalDiagramAlgebra.toStendhal_mk k lam Q p⟩

/-- Without black strands the only diagram is the straight one, and `T̃̃` is the ground ring. -/
theorem algebraMap_zero_bijective :
    Function.Bijective (algebraMap k (StendhalDiagramAlgebra.Block k lam (0 : Multiset I))) :=
  StendhalDiagramAlgebra.algebraMap_zero_bijective k lam

end Quotient

/-! ### All diagrams -/

section Total

variable {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I)

/-- The component in its own block of an element of a block. -/
theorem ofBlock_apply_self (x : Block k lam ν) :
    (ofBlock k lam ν x : ∀ b : Index I, Block k b.1.2 b.2) (⟨⟨l, lam⟩, ν⟩ : Index I) = x := by
  classical
  exact Pi.single_eq_same (M := fun b : Index I => Block k b.1.2 b.2)
    (⟨⟨l, lam⟩, ν⟩ : Index I) x

/-- The components in the other blocks of an element of a block are zero. -/
theorem ofBlock_apply_of_ne (x : Block k lam ν) {b : Index I}
    (h : b ≠ (⟨⟨l, lam⟩, ν⟩ : Index I)) :
    (ofBlock k lam ν x : ∀ b : Index I, Block k b.1.2 b.2) b = 0 := by
  classical
  exact Pi.single_eq_of_ne (M := fun b : Index I => Block k b.1.2 b.2) h x

/-- A block is a part of `T̃̃`: its inclusion is injective. -/
theorem ofBlock_injective : Function.Injective (ofBlock (I := I) k lam ν) := by
  intro x y h
  rw [← ofBlock_apply_self k lam ν x, ← ofBlock_apply_self k lam ν y, h]

/-- Diagrams whose strands are not the same multiply to zero: the product of elements of two
different blocks is zero. -/
theorem ofBlock_mul_ofBlock_of_ne {l' : ℕ} (lam' : Fin l' → I → ℕ) (ν' : Multiset I)
    (h : (⟨⟨l, lam⟩, ν⟩ : Index I) ≠ ⟨⟨l', lam'⟩, ν'⟩) (x : Block k lam ν)
    (y : Block k lam' ν') : ofBlock k lam ν x * ofBlock k lam' ν' y = 0 := by
  refine Subtype.ext (funext fun b => ?_)
  show (ofBlock k lam ν x : ∀ b : Index I, Block k b.1.2 b.2) b *
    (ofBlock k lam' ν' y : ∀ b : Index I, Block k b.1.2 b.2) b = 0
  by_cases hb : b = (⟨⟨l, lam⟩, ν⟩ : Index I)
  · rw [ofBlock_apply_of_ne k lam' ν' y (hb ▸ h), mul_zero]
  · rw [ofBlock_apply_of_ne k lam ν x hb, zero_mul]

variable {ν}

/-- The diagram `e(i, λ, κ)` without dots and crossings is an idempotent of `T̃̃`. -/
theorem idempotent_mul_idempotent (s : StendhalTriple lam ν) :
    idempotent k lam s * idempotent k lam s = idempotent k lam s := by
  rw [idempotent, ← map_mul, StendhalDiagramAlgebra.idem_mul_idem]

/-- The idempotents of two different triples with the same strands are orthogonal. -/
theorem idempotent_mul_idempotent_of_ne {s t : StendhalTriple lam ν} (h : s ≠ t) :
    idempotent k lam s * idempotent k lam t = 0 := by
  rw [idempotent, idempotent, ← map_mul, StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h,
    map_zero]

/-- The idempotents of two triples with different strands are orthogonal. -/
theorem idempotent_mul_idempotent_of_index_ne {l' : ℕ} (lam' : Fin l' → I → ℕ)
    {ν' : Multiset I} (h : (⟨⟨l, lam⟩, ν⟩ : Index I) ≠ ⟨⟨l', lam'⟩, ν'⟩)
    (s : StendhalTriple lam ν) (t : StendhalTriple lam' ν') :
    idempotent k lam s * idempotent k lam' t = 0 :=
  ofBlock_mul_ofBlock_of_ne k lam ν lam' ν' h _ _

/-- Over a nontrivial ring the idempotents `e(i, λ, κ)` are not zero. -/
theorem idempotent_ne_zero [Nontrivial k] (s : StendhalTriple lam ν) :
    idempotent k lam s ≠ 0 := by
  classical
  intro h
  have h1 : idem k lam s = 0 := ofBlock_injective k lam ν (by rw [map_zero]; exact h)
  have h2 := congrArg (fun x => StendhalDiagramAlgebra.dotRep k lam x s s) h1
  simp only [StendhalDiagramAlgebra.dotRep_idem, Matrix.single_apply_same, map_zero,
    Matrix.zero_apply] at h2
  exact one_ne_zero h2

/-- Left multiplication by `e(i, λ, κ)` gives a generating piece back when `(i, λ, κ)` is the
triple along its top. -/
theorem idempotent_mul_ofBlock_mk_ι (g : Gen lam ν) :
    idempotent k lam (genTop g) * ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) =
      ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) := by
  rw [idempotent, ← map_mul, StendhalDiagramAlgebra.idem_genTop_mul_mk]

/-- Left multiplication by `e(i, λ, κ)` kills a generating piece when `(i, λ, κ)` is not the
triple along its top. -/
theorem idempotent_mul_ofBlock_mk_ι_of_ne (g : Gen lam ν) {s : StendhalTriple lam ν}
    (h : s ≠ genTop g) :
    idempotent k lam s * ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) = 0 := by
  rw [idempotent, ← map_mul, ← StendhalDiagramAlgebra.idem_genTop_mul_mk k lam g, ← mul_assoc,
    StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h, zero_mul, map_zero]

/-- Right multiplication by `e(i, λ, κ)` gives a generating piece back when `(i, λ, κ)` is the
triple along its bottom. -/
theorem ofBlock_mk_ι_mul_idempotent (g : Gen lam ν) :
    ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) * idempotent k lam (genBottom g) =
      ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) := by
  rw [idempotent, ← map_mul, StendhalDiagramAlgebra.mk_mul_idem_genBottom]

/-- Right multiplication by `e(i, λ, κ)` kills a generating piece when `(i, λ, κ)` is not the
triple along its bottom. -/
theorem ofBlock_mk_ι_mul_idempotent_of_ne (g : Gen lam ν) {s : StendhalTriple lam ν}
    (h : genBottom g ≠ s) :
    ofBlock k lam ν (mk k lam (FreeAlgebra.ι k g)) * idempotent k lam s = 0 := by
  rw [idempotent, ← map_mul, ← StendhalDiagramAlgebra.mk_mul_idem_genBottom k lam g, mul_assoc,
    StendhalDiagramAlgebra.idem_mul_idem_of_ne k lam h, mul_zero, map_zero]

/-- The component of a product in a block is the product of the components. -/
theorem mul_apply (x y : StendhalDiagramAlgebra k I) (b : Index I) :
    ((x * y : StendhalDiagramAlgebra k I) : ∀ b : Index I, Block k b.1.2 b.2) b =
      (x : ∀ b : Index I, Block k b.1.2 b.2) b * (y : ∀ b : Index I, Block k b.1.2 b.2) b :=
  rfl

/-- `T̃̃` has no unit, over a nontrivial ring: there are infinitely many blocks, each with its
own unit, and an element has components in finitely many of them. -/
theorem not_exists_unit [Nontrivial k] :
    ¬ ∃ u : StendhalDiagramAlgebra k I, ∀ x : StendhalDiagramAlgebra k I, u * x = x := by
  rintro ⟨u, hu⟩
  have hfin : {b | (u : ∀ b : Index I, Block k b.1.2 b.2) b ≠ 0}.Finite := u.2
  have hinj : Function.Injective fun l : ℕ => ((⟨⟨l, fun _ _ => 0⟩, 0⟩ : Index I)) := by
    intro l l' h
    exact congrArg (fun b : Index I => b.1.1) h
  obtain ⟨l, hl⟩ : ∃ l : ℕ,
      (u : ∀ b : Index I, Block k b.1.2 b.2) (⟨⟨l, fun _ _ => 0⟩, 0⟩ : Index I) = 0 := by
    by_contra hcon
    rw [not_exists] at hcon
    exact (Set.infinite_of_injective_forall_mem hinj hcon) hfin
  have h1 := congrArg (fun x : StendhalDiagramAlgebra k I =>
    (x : ∀ b : Index I, Block k b.1.2 b.2) (⟨⟨l, fun _ _ => 0⟩, 0⟩ : Index I))
    (hu (ofBlock k (fun _ _ => 0 : Fin l → I → ℕ) 0 1))
  simp only [mul_apply, hl, zero_mul, ofBlock_apply_self] at h1
  have h2 := (StendhalDiagramAlgebra.algebraMap_zero_bijective k
    (fun _ _ => 0 : Fin l → I → ℕ)).1 (a₁ := 0) (a₂ := 1) (by rw [map_zero, map_one, h1])
  exact zero_ne_one h2

/-- `T̃̃` is locally unital: every element has a two-sided unit that is the sum of the
idempotents `e(i, λ, κ)` over a finite set of triples. -/
theorem exists_sum_idempotent_mul_eq (x : StendhalDiagramAlgebra k I) :
    ∃ S : Finset ((b : Index I) × StendhalTriple b.1.2 b.2),
      (∑ s ∈ S, idempotent k s.1.1.2 s.2) * x = x ∧
        x * (∑ s ∈ S, idempotent k s.1.1.2 s.2) = x := by
  classical
  have hfin : {b | (x : ∀ b : Index I, Block k b.1.2 b.2) b ≠ 0}.Finite := x.2
  have key : ∀ c : Index I,
      ((∑ s ∈ hfin.toFinset.sigma fun b => (Finset.univ : Finset (StendhalTriple b.1.2 b.2)),
        idempotent k s.1.1.2 s.2 : StendhalDiagramAlgebra k I) :
        ∀ b : Index I, Block k b.1.2 b.2) c = if c ∈ hfin.toFinset then 1 else 0 := by
    intro c
    rw [Finset.sum_sigma, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    have h1 : ∀ b : Index I, ((∑ s : StendhalTriple b.1.2 b.2, idempotent k b.1.2 s :
        StendhalDiagramAlgebra k I) : ∀ b : Index I, Block k b.1.2 b.2) c =
        if b = c then 1 else 0 := by
      intro b
      have h2 : (∑ s : StendhalTriple b.1.2 b.2, idempotent k b.1.2 s :
          StendhalDiagramAlgebra k I) = ofBlock k b.1.2 b.2 1 := by
        simp only [idempotent]
        rw [← map_sum, StendhalDiagramAlgebra.sum_idem]
      rw [h2]
      split_ifs with h
      · subst h
        exact ofBlock_apply_self k b.1.2 b.2 1
      · exact ofBlock_apply_of_ne k b.1.2 b.2 1 (Ne.symm h)
    simp only [h1]
    rw [Finset.sum_ite_eq']
  refine ⟨hfin.toFinset.sigma fun b => Finset.univ, Subtype.ext (funext fun c => ?_),
    Subtype.ext (funext fun c => ?_)⟩
  · rw [mul_apply, key]
    split_ifs with h
    · rw [one_mul]
    · rw [zero_mul]
      exact (not_not.1 fun h' => h (hfin.mem_toFinset.2 h')).symm
  · rw [mul_apply, key]
    split_ifs with h
    · rw [mul_one]
    · rw [mul_zero]
      exact (not_not.1 fun h' => h (hfin.mem_toFinset.2 h')).symm

/-- A block is spanned by its diagrams: the classes of the stacks of generating pieces, the
empty stack being the unit of the block, which is the sum of its straight diagrams. -/
theorem span_mk_prod {l : ℕ} (lam : Fin l → I → ℕ) (ν : Multiset I) :
    Submodule.span k (Set.range fun w : List (Gen lam ν) =>
      mk k lam (w.map (FreeAlgebra.ι k)).prod) = ⊤ := by
  refine (Submodule.eq_top_iff').2 fun y => ?_
  have hmul : ∀ a ∈ Submodule.span k (Set.range fun w : List (Gen lam ν) =>
      mk k lam (w.map (FreeAlgebra.ι k)).prod), ∀ b ∈ Submodule.span k
      (Set.range fun w : List (Gen lam ν) => mk k lam (w.map (FreeAlgebra.ι k)).prod),
      a * b ∈ Submodule.span k (Set.range fun w : List (Gen lam ν) =>
        mk k lam (w.map (FreeAlgebra.ι k)).prod) := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨w, rfl⟩ := ha
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨w', rfl⟩ := hb
        refine Submodule.subset_span ⟨w ++ w', ?_⟩
        simp only [List.map_append, List.prod_append, map_mul]
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add b b' _ _ hb hb' => rw [mul_add]; exact Submodule.add_mem _ hb hb'
      | smul c b _ hb => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hb
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a a' _ _ ha ha' => rw [add_mul]; exact Submodule.add_mem _ ha ha'
    | smul c a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ha
  obtain ⟨p, rfl⟩ := StendhalDiagramAlgebra.mk_surjective k lam y
  induction p using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r (Submodule.subset_span ⟨[], by simp⟩)
  | grade1 g => exact Submodule.subset_span ⟨[g], by simp⟩
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul p q hp hq => rw [map_mul]; exact hmul _ hp _ hq

/-- `T̃̃` is spanned by the Stendhal diagrams: the stacks of generating pieces, for all red
weights and all black labels. -/
theorem span_ofBlock_mk_prod :
    Submodule.span k {x : StendhalDiagramAlgebra k I | ∃ (l : ℕ) (lam : Fin l → I → ℕ)
      (ν : Multiset I) (w : List (Gen lam ν)),
      x = ofBlock k lam ν (mk k lam (w.map (FreeAlgebra.ι k)).prod)} = ⊤ := by
  classical
  refine (Submodule.eq_top_iff').2 fun x => ?_
  have hfin : {b | (x : ∀ b : Index I, Block k b.1.2 b.2) b ≠ 0}.Finite := x.2
  have hx : x = ∑ b ∈ hfin.toFinset,
      ofBlock k b.1.2 b.2 ((x : ∀ b : Index I, Block k b.1.2 b.2) b) := by
    refine Subtype.ext (funext fun c => ?_)
    rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
    by_cases hc : c ∈ hfin.toFinset
    · rw [Finset.sum_eq_single c (fun b _ hb => ofBlock_apply_of_ne k b.1.2 b.2 _ (Ne.symm hb))
        (fun h => absurd hc h)]
      exact (ofBlock_apply_self k c.1.2 c.2 _).symm
    · rw [Finset.sum_eq_zero fun b hb => ofBlock_apply_of_ne k b.1.2 b.2 _
        (fun h => hc (by rw [h]; exact hb))]
      exact not_not.1 fun h' => hc (hfin.mem_toFinset.2 h')
  rw [hx]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hb : (x : ∀ b : Index I, Block k b.1.2 b.2) b ∈ Submodule.span k
      (Set.range fun w : List (Gen b.1.2 b.2) => mk k b.1.2 (w.map (FreeAlgebra.ι k)).prod) := by
    rw [span_mk_prod]
    exact Submodule.mem_top
  generalize (x : ∀ b : Index I, Block k b.1.2 b.2) b = y at hb
  induction hb using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨w, rfl⟩ := hy
    exact Submodule.subset_span ⟨b.1.1, b.1.2, b.2, w, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y y' _ _ hy hy' => rw [map_add]; exact Submodule.add_mem _ hy hy'
  | smul c y _ hy => rw [map_smul]; exact Submodule.smul_mem _ c hy

end Total

end KLR.StendhalDiagramAlgebraSanity
