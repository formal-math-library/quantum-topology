/-
The map from the Stendhal algebras of this library to those of the other one.
-/
import Canon.Bridge.Proofs.KLR.Parameters
import Canon.Bridge.Proofs.Stendhal.Word
import Canon.Lemmas.KLR.StendhalBlock
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Relations

/-!
# The map from the Stendhal algebras of this library to those of the other one

A dot or crossing of this library, which stands at given black or red strands of a triple, is the
dot or crossing at their position in the word of the triple. This respects the relations.

## Main definitions

* `KLR.StendhalAlgebra.toOther`: the map of algebras.
-/

noncomputable section

universe u v

open Finset

namespace KLR

open KLRAlgebra (Seq lo hi evalTwo divDiff)

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [CommRing k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : IsParameterPolynomials C Q) {l : ℕ}
  (lam : Fin l → I → ℕ) {ν : Multiset I} {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν)

open StendhalTriple Canon.StendhalAlgebra

namespace StendhalTriple

variable {lam}

/-- A word split at two known neighbouring letters. -/
theorem exists_split_pair {L : List (Option I)} {p : ℕ} {x y : Option I}
    (hx : L[p]? = some x) (hy : L[p + 1]? = some y) :
    ∃ l₁ l₂, L = l₁ ++ x :: y :: l₂ ∧ p = l₁.length ∧ l₁ = L.take p := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  refine ⟨L.take p, L.drop (p + 2), ?_, by simp; omega, rfl⟩
  conv_lhs => rw [← List.take_append_drop p L, List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2]

/-- A word split at three known neighbouring letters. -/
theorem exists_split_triple {L : List (Option I)} {p : ℕ} {x y z : Option I}
    (hx : L[p]? = some x) (hy : L[p + 1]? = some y) (hz : L[p + 2]? = some z) :
    ∃ l₁ l₂, L = l₁ ++ x :: y :: z :: l₂ ∧ p = l₁.length ∧ l₁ = L.take p := by
  obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  obtain ⟨h2, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  obtain ⟨h3, rfl⟩ := List.getElem?_eq_some_iff.1 hz
  refine ⟨L.take p, L.drop (p + 3), ?_, by simp; omega, rfl⟩
  conv_lhs => rw [← List.take_append_drop p L, List.drop_eq_getElem_cons h1,
    List.drop_eq_getElem_cons h2, List.drop_eq_getElem_cons h3]

/-- Exchanging neighbouring black strands exchanges their letters. -/
theorem toTriple_swap {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) :
    (s.swap a).toTriple hν = (s.toTriple hν).swap (blackPos s.kappa (lo a)) :=
  Canon.Stendhal.Triple.ext (word_swap h)

/-- A step exchanges the letters of the red and the black strand. -/
theorem toTriple_step {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    t.toTriple hν = (s.toTriple hν).swap (redPos s.kappa m) :=
  Canon.Stendhal.Triple.ext h.word_eq

/-- A step is undone by the same exchange. -/
theorem toTriple_step' {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    s.toTriple hν = (t.toTriple hν).swap (redPos s.kappa m) :=
  Canon.Stendhal.Triple.ext <| by
    show s.word = Canon.KLR.swapAt t.word _
    rw [h.word_eq, Canon.KLR.swapAt_swapAt]

/-- Two steps from one triple at different red strands are far apart. -/
theorem Step.redPos_far {s t t' : StendhalTriple lam ν} {m m' : Fin l} (h : s.Step m t)
    (h' : s.Step m' t') (hm : m ≠ m') :
    redPos s.kappa m + 1 < redPos s.kappa m' ∨ redPos s.kappa m' + 1 < redPos s.kappa m := by
  have := (redPos_strictMono s.kappa).injective.ne hm
  have := h.blackPos_strand ▸ blackPos_ne_redPos s.kappa h.strand m'
  have := h'.blackPos_strand ▸ blackPos_ne_redPos s.kappa h'.strand m
  omega

/-- A step keeps two neighbouring black strands, if it keeps them neighbours, and is far from
them. -/
theorem Step.cross_far {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t)
    {a : Fin (Multiset.card ν - 1)} (hs : s.Adjacent a) (ht : t.Adjacent a) :
    (blackPos s.kappa (lo a) + 1 < redPos s.kappa m ∨
      redPos s.kappa m + 1 < blackPos s.kappa (lo a)) ∧
      blackPos t.kappa (lo a) = blackPos s.kappa (lo a) := by
  have h1 : h.strand ≠ lo a := fun e => by
    have := congrArg Fin.val e
    rw [h.strand_val, KLRAlgebra.lo_val] at this
    exact ht m (by rw [h.kappa_eq, this, KLRAlgebra.hi_val])
  have h2 : h.strand ≠ hi a := fun e => hs m (by rw [← h.strand_val, e])
  refine ⟨?_, h.blackPos_of_ne h1.symm⟩
  have := blackPos_ne_redPos s.kappa (lo a) m
  have := hs.blackPos_hi ▸ blackPos_ne_redPos s.kappa (hi a) m
  have := h.blackPos_strand ▸ (blackPos_strictMono s.kappa).injective.ne h1
  omega

/-- Two disjoint pairs of neighbouring black strands are far apart. -/
theorem Adjacent.far {s : StendhalTriple lam ν} {a b : Fin (Multiset.card ν - 1)}
    (ha : s.Adjacent a) (hb : s.Adjacent b) (h : a ≠ b) (h1 : hi a ≠ lo b) (h2 : hi b ≠ lo a) :
    blackPos s.kappa (lo a) + 1 < blackPos s.kappa (lo b) ∨
      blackPos s.kappa (lo b) + 1 < blackPos s.kappa (lo a) := by
  have := (blackPos_strictMono s.kappa).injective.ne
    (show lo a ≠ lo b from fun e => h (Fin.ext (by simpa using congrArg Fin.val e)))
  have := ha.blackPos_hi ▸ (blackPos_strictMono s.kappa).injective.ne h1
  have := hb.blackPos_hi ▸ (blackPos_strictMono s.kappa).injective.ne h2
  omega

/-- The letters of two neighbouring black strands. -/
theorem Adjacent.exists_split {s : StendhalTriple lam ν} {a : Fin (Multiset.card ν - 1)}
    (h : s.Adjacent a) :
    ∃ l₁ l₂, (s.toTriple hν).1 = l₁ ++ some (s.seq (lo a)) :: some (s.seq (hi a)) :: l₂ ∧
      blackPos s.kappa (lo a) = l₁.length := by
  obtain ⟨l₁, l₂, h1, h2, -⟩ := exists_split_pair (getElem?_blackPos s (lo a))
    (h.blackPos_hi ▸ getElem?_blackPos s (hi a))
  exact ⟨l₁, l₂, h1, h2⟩

/-- The letters before a step. -/
theorem Step.exists_split {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    ∃ l₁ l₂, (s.toTriple hν).1 = l₁ ++ none :: some (s.seq h.strand) :: l₂ ∧
      Canon.Stendhal.redCount l₁ = m ∧ redPos s.kappa m = l₁.length := by
  obtain ⟨l₁, l₂, h1, h2, h3⟩ := exists_split_pair (getElem?_redPos s m)
    (h.blackPos_strand ▸ getElem?_blackPos s h.strand)
  exact ⟨l₁, l₂, h1, h3 ▸ redCount_take_redPos s m, h2⟩

/-- The letters after a step. -/
theorem Step.exists_split' {s t : StendhalTriple lam ν} {m : Fin l} (h : s.Step m t) :
    ∃ l₁ l₂, (t.toTriple hν).1 = l₁ ++ some (s.seq h.strand) :: none :: l₂ ∧
      Canon.Stendhal.redCount l₁ = m ∧ redPos s.kappa m = l₁.length := by
  obtain ⟨l₁, l₂, h1, h3, h2⟩ := h.exists_split hν
  refine ⟨l₁, l₂, ?_, h3, h2⟩
  rw [toTriple_step hν h]
  exact Canon.Stendhal.Triple.swap_val_append h1 h2

end StendhalTriple

namespace StendhalAlgebra

variable {lam}

/-- The values of the generators in the other part of the library. -/
def otherGen : Gen lam ν → Canon.StendhalAlgebra hQ.toOther lam μ :=
  genMap (fun s => e _ lam (s.toTriple hν))
    (fun a s => x _ lam μ (blackPos s.kappa a) * e _ lam (s.toTriple hν))
    (fun a s _ => tau _ lam μ (blackPos s.kappa (lo a)) * e _ lam (s.toTriple hν))
    (fun m s _ _ => tau _ lam μ (redPos s.kappa m) * e _ lam (s.toTriple hν))
    (fun m s t _ => tau _ lam μ (redPos s.kappa m) * e _ lam (t.toTriple hν))


/-- The value of an idempotent. -/
@[simp]
theorem otherGen_idemF (s : StendhalTriple lam ν) :
    FreeAlgebra.lift k (otherGen hQ hν) (idemF s : FreeAlgebra k (Gen lam ν)) =
      e _ lam (s.toTriple hν) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value of a dot. -/
@[simp]
theorem otherGen_dotF (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    FreeAlgebra.lift k (otherGen hQ hν) (dotF a s : FreeAlgebra k (Gen lam ν)) =
      x _ lam μ (blackPos s.kappa a) * e _ lam (s.toTriple hν) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value of a crossing of black strands. -/
@[simp]
theorem otherGen_crossF (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    FreeAlgebra.lift k (otherGen hQ hν) (crossF a s h : FreeAlgebra k (Gen lam ν)) =
      tau _ lam μ (blackPos s.kappa (lo a)) * e _ lam (s.toTriple hν) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value of the crossing of a step towards the left. -/
@[simp]
theorem otherGen_upF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    FreeAlgebra.lift k (otherGen hQ hν) (upF h : FreeAlgebra k (Gen lam ν)) =
      tau _ lam μ (redPos s.kappa m) * e _ lam (s.toTriple hν) :=
  FreeAlgebra.lift_ι_apply _ _

/-- The value of the crossing of a step towards the right. -/
@[simp]
theorem otherGen_downF {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    FreeAlgebra.lift k (otherGen hQ hν) (downF h : FreeAlgebra k (Gen lam ν)) =
      tau _ lam μ (redPos s.kappa m) * e _ lam (t.toTriple hν) :=
  FreeAlgebra.lift_ι_apply _ _

section Other

variable {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k) {w u : Canon.Stendhal.Triple μ l}

/-- A vertical part before a crossing is absorbed. -/
theorem mul_e_mul_tau {p : ℕ} (h : u = w.swap p) (y : Canon.StendhalAlgebra P lam μ) :
    y * e P lam u * (tau P lam μ p * e P lam w) = y * tau P lam μ p * e P lam w := by
  rw [mul_assoc y, ← mul_assoc (e P lam u), h, ← tau_mul_e P lam p w, mul_assoc (tau P lam μ p),
    e_mul_self, ← mul_assoc]

/-- A vertical part before a dot is absorbed. -/
theorem mul_e_mul_x (p : ℕ) (y : Canon.StendhalAlgebra P lam μ) :
    y * e P lam w * (x P lam μ p * e P lam w) = y * x P lam μ p * e P lam w := by
  rw [mul_assoc y, ← mul_assoc (e P lam w), ← x_mul_e P lam p w, mul_assoc (x P lam μ p),
    e_mul_self, ← mul_assoc]

/-- Powers of a dot commute with the vertical strands. -/
theorem commute_e_x_pow (p n : ℕ) : Commute (e P lam w) (x P lam μ p ^ n) :=
  (show Commute (e P lam w) (x P lam μ p) from (x_mul_e P lam p w).symm).pow_right n

/-- A dot may be cut by the vertical strands of a triple in each factor of a power. -/
theorem x_mul_e_pow_mul_e (p n : ℕ) :
    (x P lam μ p * e P lam w) ^ n * e P lam w = x P lam μ p ^ n * e P lam w := by
  have hc : Commute (e P lam w) (x P lam μ p * e P lam w) := by
    show e P lam w * (x P lam μ p * e P lam w) = x P lam μ p * e P lam w * e P lam w
    rw [← mul_assoc, ← x_mul_e]
  rw [← (hc.pow_right n).eq, KLRAlgebra.mul_cut_pow (e_mul_self P lam w) (x_mul_e P lam p w),
    (commute_e_x_pow P p n).eq]

/-- A polynomial in two cut dots is the polynomial in the dots, cut once. -/
theorem evalTwo_other (f : MvPolynomial (Fin 2) k) (p q : ℕ) :
    evalTwo f (e P lam w) (x P lam μ p * e P lam w) (x P lam μ q * e P lam w) =
      Canon.KLR.evalPair f (x P lam μ p) (x P lam μ q) * e P lam w := by
  rw [KLRAlgebra.evalTwo_cut f (e_mul_self P lam w) (x_mul_e P lam p w) (x_mul_e P lam q w),
    Canon.KLR.evalPair, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_assoc (e P lam w),
    ((commute_e_x_pow P p (i 0)).mul_right (commute_e_x_pow P q (i 1))).eq]

/-- A divided difference in three cut dots is the divided difference in the dots, cut once. -/
theorem divDiff_other (f : MvPolynomial (Fin 2) k) (p q r : ℕ) :
    divDiff f (e P lam w) (x P lam μ p * e P lam w) (x P lam μ q * e P lam w)
        (x P lam μ r * e P lam w) =
      Canon.KLR.dividedDiff f (x P lam μ p) (x P lam μ q) (x P lam μ r) * e P lam w := by
  rw [KLRAlgebra.divDiff_cut f (e_mul_self P lam w) (x_mul_e P lam p w) (x_mul_e P lam q w)
    (x_mul_e P lam r w), Canon.KLR.dividedDiff, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, Finset.sum_mul, Finset.sum_mul]
  refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
  rw [mul_assoc (e P lam w), mul_assoc (e P lam w), (((commute_e_x_pow P p j).mul_right
    (commute_e_x_pow P r (i 0 - 1 - j))).mul_right (commute_e_x_pow P q (i 1))).eq]

end Other

/-- The values respect the composition of diagrams. -/
theorem otherGen_idemRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : IdemRel p q) :
    FreeAlgebra.lift k (otherGen hQ hν) p = FreeAlgebra.lift k (otherGen hQ hν) q := by
  rcases h with ⟨s, rfl, rfl⟩ | ⟨s, t, hst, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, s, rfl, rfl⟩ |
    ⟨a, s, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩
  · simp only [map_mul, otherGen_idemF, e_mul_self]
  · simp only [map_mul, map_zero, otherGen_idemF]
    exact e_mul_of_ne _ lam fun he => hst (word_injective (congrArg Canon.Stendhal.Triple.val he))
  · rw [finsum_eq_sum_of_fintype, map_sum, map_one, ← sum_e hQ.toOther lam (ν := μ)]
    simp only [otherGen_idemF]
    exact (tripleEquiv (lam := lam) hν).sum_comp (fun w => e hQ.toOther lam w)
  · simp only [map_mul, otherGen_idemF, otherGen_dotF]
    rw [← mul_assoc (e _ lam _), ← x_mul_e, mul_assoc _ _ (e _ lam _), e_mul_self,
      mul_assoc, e_mul_self]
  · simp only [map_mul, otherGen_idemF, otherGen_crossF]
    rw [toTriple_swap hν h, ← mul_assoc (e _ lam _), ← tau_mul_e, mul_assoc _ _ (e _ lam _),
      e_mul_self, mul_assoc, e_mul_self]
  · simp only [map_mul, otherGen_idemF, otherGen_upF]
    rw [toTriple_step hν h, ← mul_assoc (e _ lam _), ← tau_mul_e, mul_assoc _ _ (e _ lam _),
      e_mul_self, mul_assoc, e_mul_self]
  · simp only [map_mul, otherGen_idemF, otherGen_downF]
    rw [toTriple_step' hν h, ← mul_assoc (e _ lam _), ← tau_mul_e, mul_assoc _ _ (e _ lam _),
      e_mul_self, mul_assoc, e_mul_self]

/-- Distant crossings commute, in either order. -/
theorem tau_comm_of_far {D : Canon.CartanDatum I} (P : Canon.KLRParameters D k) {p q : ℕ}
    (h : p + 1 < q ∨ q + 1 < p) :
    tau P lam μ p * tau P lam μ q = tau P lam μ q * tau P lam μ p := by
  rcases h with h | h
  · exact tau_mul_tau P lam h
  · exact (tau_mul_tau P lam h).symm

/-- The values respect the isotopies of diagrams. -/
theorem otherGen_isotopyRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : IsotopyRel p q) :
    FreeAlgebra.lift k (otherGen hQ hν) p = FreeAlgebra.lift k (otherGen hQ hν) q := by
  rcases h with ⟨a, b, s, rfl, rfl⟩ | ⟨a, b, s, h, h1, h2, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩ | ⟨b, m, s, t, h, rfl, rfl⟩ |
    ⟨b, m, s, t, h, rfl, rfl⟩ | ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨a, m, s, t, h, h', hs, ht, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩ |
    ⟨m, m', s, t, t', u, h1, h2, h1', h2', hm, rfl, rfl⟩
  · simp only [map_mul, otherGen_dotF]
    rw [mul_e_mul_x, mul_e_mul_x, x_mul_x]
  · simp only [map_mul, otherGen_dotF, otherGen_crossF]
    rw [mul_e_mul_x, mul_e_mul_tau _ (toTriple_swap hν h), tau_mul_x _ lam
      ((blackPos_strictMono s.kappa).injective.ne h1)
      (h.blackPos_hi ▸ (blackPos_strictMono s.kappa).injective.ne h2)]
  · simp only [map_mul, otherGen_crossF]
    rw [mul_e_mul_tau _ (toTriple_swap hν hb), mul_e_mul_tau _ (toTriple_swap hν ha),
      tau_comm_of_far _ (ha.far hb hab h1 h2)]
  · simp only [map_mul, otherGen_dotF, otherGen_upF]
    rw [mul_e_mul_x, mul_e_mul_tau _ (toTriple_step hν h)]
    by_cases hb : b = h.strand
    · subst hb
      obtain ⟨l₁, l₂, hw, -, hl⟩ := h.exists_split hν
      have := x_mul_tau_left hQ.toOther lam hw hl
      rw [if_neg (by simp), sub_mul, sub_eq_zero] at this
      rw [h.blackPos_strand, h.blackPos_strand_target, this]
    · rw [h.blackPos_of_ne hb, tau_mul_x _ lam (blackPos_ne_redPos s.kappa b m)
        (h.blackPos_strand ▸ (blackPos_strictMono s.kappa).injective.ne hb)]
  · simp only [map_mul, otherGen_dotF, otherGen_downF]
    rw [mul_e_mul_x, mul_e_mul_tau _ (toTriple_step' hν h)]
    by_cases hb : b = h.strand
    · subst hb
      obtain ⟨l₁, l₂, hw, -, hl⟩ := h.exists_split' hν
      have := tau_mul_x_left hQ.toOther lam hw hl
      rw [if_neg (by simp), sub_mul, sub_eq_zero] at this
      rw [h.blackPos_strand, h.blackPos_strand_target, this]
    · rw [h.blackPos_of_ne hb, tau_mul_x _ lam (blackPos_ne_redPos s.kappa b m)
        (h.blackPos_strand ▸ (blackPos_strictMono s.kappa).injective.ne hb)]
  · obtain ⟨hf, hp⟩ := h.cross_far hs ht
    simp only [map_mul, otherGen_crossF, otherGen_upF, hp]
    rw [mul_e_mul_tau _ (toTriple_step hν h), mul_e_mul_tau _ (toTriple_swap hν hs),
      tau_comm_of_far _ hf]
  · obtain ⟨hf, hp⟩ := h.cross_far hs ht
    simp only [map_mul, otherGen_crossF, otherGen_downF, hp]
    rw [mul_e_mul_tau _ (toTriple_step' hν h),
      mul_e_mul_tau _ ((toTriple_swap hν ht).trans (by rw [hp])), tau_comm_of_far _ hf]
  · simp only [map_mul, otherGen_upF]
    rw [mul_e_mul_tau _ (toTriple_step hν h1), mul_e_mul_tau _ (toTriple_step hν h1'),
      h1.redPos_of_ne hm.symm, h1'.redPos_of_ne hm, tau_comm_of_far _ (h1'.redPos_far h1 hm.symm)]
  · simp only [map_mul, otherGen_downF]
    rw [mul_e_mul_tau _ (toTriple_step' hν h2), mul_e_mul_tau _ (toTriple_step' hν h2'),
      h1.redPos_of_ne hm.symm, h1'.redPos_of_ne hm, tau_comm_of_far _ (h1.redPos_far h1' hm)]
  · have e1 : redPos s.kappa m = redPos t'.kappa m := h1'.redPos_of_ne hm
    have e2 : redPos u.kappa m' = redPos t'.kappa m' := h2'.redPos_of_ne hm.symm
    simp only [map_mul, otherGen_downF, otherGen_upF]
    rw [mul_e_mul_tau _ (toTriple_step hν h1), mul_e_mul_tau _ (toTriple_step' hν h1'),
      e1, e2, tau_comm_of_far _ (h1'.redPos_far h2' hm.symm)]

/-- The values respect the relations of the black strands. -/
theorem otherGen_blackRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : BlackRel Q p q) :
    FreeAlgebra.lift k (otherGen hQ hν) p = FreeAlgebra.lift k (otherGen hQ hν) q := by
  rcases h with ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ |
    ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, heq, rfl, rfl⟩ | ⟨a, s, h, hne, rfl, rfl⟩ |
    ⟨a, b, s, ha, hb, hab, hcond, rfl, rfl⟩ | ⟨a, b, s, ha, hb, hab, h1, h2, rfl, rfl⟩
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := tau_mul_x_left hQ.toOther lam hw hl
    rw [if_neg (by simp [hne]), sub_mul, sub_eq_zero, ← h.blackPos_hi] at this
    simp only [map_mul, otherGen_dotF, otherGen_crossF]
    rw [mul_e_mul_x, mul_e_mul_tau _ (toTriple_swap hν h), this]
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := x_mul_tau_left hQ.toOther lam hw hl
    rw [if_neg (by simp [hne]), sub_mul, sub_eq_zero, ← h.blackPos_hi] at this
    simp only [map_mul, otherGen_dotF, otherGen_crossF]
    rw [mul_e_mul_x, mul_e_mul_tau _ (toTriple_swap hν h), this]
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := tau_mul_x_left hQ.toOther lam hw hl
    rw [if_pos (by simp [heq]), sub_mul, sub_eq_iff_eq_add', ← h.blackPos_hi] at this
    simp only [map_mul, map_add, otherGen_idemF, otherGen_dotF, otherGen_crossF]
    rw [mul_e_mul_x, mul_e_mul_tau _
      ((congrArg (toTriple hν) (swap_eq_self heq).symm).trans (toTriple_swap hν h)), this]
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := x_mul_tau_left hQ.toOther lam hw hl
    rw [if_pos (by simp [heq]), sub_mul, sub_eq_iff_eq_add', ← h.blackPos_hi] at this
    simp only [map_mul, map_add, otherGen_idemF, otherGen_dotF, otherGen_crossF]
    rw [mul_e_mul_x, mul_e_mul_tau _
      ((congrArg (toTriple hν) (swap_eq_self heq).symm).trans (toTriple_swap hν h)), this]
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := tau_sq_black hQ.toOther lam hw hl
    rw [heq, hQ.toOther.Q_self, Canon.KLR.evalPair_zero, zero_mul] at this
    simp only [map_mul, map_zero, otherGen_crossF]
    rw [mul_e_mul_tau _ (toTriple_swap hν h), this]
  · obtain ⟨l₁, l₂, hw, hl⟩ := Adjacent.exists_split hν h
    have := tau_sq_black hQ.toOther lam hw hl
    simp only [map_mul, otherGen_crossF, KLRAlgebra.map_evalTwo, otherGen_idemF, otherGen_dotF]
    rw [mul_e_mul_tau _ (toTriple_swap hν h), evalTwo_other, h.blackPos_hi, this]
    rfl
  all_goals
    have hpb : blackPos s.kappa (lo b) = blackPos s.kappa (lo a) + 1 := by
      rw [← hab, ha.blackPos_hi]
    obtain ⟨l₁, l₂, hw, hl, -⟩ := exists_split_triple (getElem?_blackPos s (lo a))
      (ha.blackPos_hi ▸ getElem?_blackPos s (hi a))
      (show s.word[blackPos s.kappa (lo a) + 2]? = some (some (s.seq (hi b))) by
        have := getElem?_blackPos s (hi b)
        rwa [hb.blackPos_hi, hpb] at this)
    have := braid_black hQ.toOther lam (w := s.toTriple hν) hw hl
    simp only [map_mul, map_add, otherGen_crossF, KLRAlgebra.map_divDiff, otherGen_idemF,
      otherGen_dotF]
    rw [mul_e_mul_tau _ (toTriple_swap hν (s := s.swap a) hb),
      mul_e_mul_tau _ (toTriple_swap hν ha),
      mul_e_mul_tau _ (toTriple_swap hν (s := s.swap b) ha),
      mul_e_mul_tau _ (toTriple_swap hν hb), hpb]
  · by_cases h1 : s.seq (lo a) = s.seq (hi b)
    · have h2 : s.seq (lo a) = s.seq (hi a) := by by_contra hc; exact hcond ⟨h1, hc⟩
      rw [if_pos h1, ← h2, hQ.toOther.Q_self, Canon.KLR.dividedDiff_zero, zero_mul, sub_mul,
        sub_eq_zero] at this
      exact this
    · rw [if_neg h1, sub_mul, sub_eq_zero] at this
      exact this
  · rw [if_pos h1, sub_mul, sub_eq_iff_eq_add'] at this
    rw [divDiff_other, ha.blackPos_hi, hb.blackPos_hi, hpb, this]
    rfl

/-- The values respect the relations of the red strands. -/
theorem otherGen_redRel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : RedRel lam p q) :
    FreeAlgebra.lift k (otherGen hQ hν) p = FreeAlgebra.lift k (otherGen hQ hν) q := by
  rcases h with ⟨m, s, t, h, rfl, rfl⟩ | ⟨m, s, t, h, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hc, rfl, rfl⟩ |
    ⟨a, m, s, t, u, h1, h2, h1', h2', hs, hu, hc, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hc, hne, rfl, rfl⟩ |
    ⟨a, m, r, s, t, h1, h2, h1', h2', hr, ht, hc, heq, rfl, rfl⟩
  · obtain ⟨l₁, l₂, hw, hm, hl⟩ := h.exists_split hν
    have := tau_sq_red_black hQ.toOther lam hw hm hl
    simp only [map_mul, map_pow, otherGen_downF, otherGen_upF, otherGen_dotF, otherGen_idemF]
    rw [mul_e_mul_tau _ (toTriple_step hν h), x_mul_e_pow_mul_e, h.blackPos_strand, this]
  · obtain ⟨l₁, l₂, hw, hm, hl⟩ := h.exists_split' hν
    have := tau_sq_black_red hQ.toOther lam hw hm hl
    simp only [map_mul, map_pow, otherGen_downF, otherGen_upF, otherGen_dotF, otherGen_idemF]
    rw [mul_e_mul_tau _ (toTriple_step' hν h), x_mul_e_pow_mul_e, h.blackPos_strand_target, this]
  · have hpa : blackPos s.kappa (lo a) = redPos s.kappa m + 1 := hc ▸ h1.blackPos_strand
    have hpu : blackPos u.kappa (lo a) = redPos s.kappa m := by
      rw [h2.blackPos_of_ne, ← hc, h1.blackPos_strand_target]
      rw [← hc]
      exact fun e => by have := congrArg Fin.val e; simp [h1.kappa_eq] at this
    obtain ⟨l₁, l₂, hw, hl, -⟩ := exists_split_triple (getElem?_redPos s m)
      (hpa ▸ getElem?_blackPos s (lo a))
      (show s.word[redPos s.kappa m + 2]? = some (some (s.seq (hi a))) by
        have := getElem?_blackPos s (hi a)
        rwa [hs.blackPos_hi, hpa] at this)
    have := braid_red_outer hQ.toOther lam (w := s.toTriple hν) hw (.inl rfl) hl
    rw [sub_mul, sub_eq_zero] at this
    simp only [map_mul, otherGen_upF, otherGen_crossF, hpu]
    rw [mul_e_mul_tau _ (toTriple_step hν h1'), mul_e_mul_tau _ (toTriple_swap hν hs),
      mul_e_mul_tau _ (toTriple_step hν h2), mul_e_mul_tau _ (toTriple_step hν h1),
      h1.redPos_target, hpa, this]
  · have hpu : blackPos u.kappa (lo a) = redPos s.kappa m := by
      rw [h2.blackPos_of_ne, ← hc, h1.blackPos_strand_target]
      rw [← hc]
      exact fun e => by have := congrArg Fin.val e; simp [h1.kappa_eq] at this
    have hpa : blackPos s.kappa (lo a) = redPos s.kappa m + 1 := hc ▸ h1.blackPos_strand
    have hru : redPos u.kappa m = redPos s.kappa m + 2 := by
      rw [h2.redPos_target, h1.redPos_target]
    obtain ⟨l₁, l₂, hw, hl, -⟩ := exists_split_triple (hpu ▸ getElem?_blackPos u (lo a))
      (show u.word[redPos s.kappa m + 1]? = some (some (u.seq (hi a))) by
        have := getElem?_blackPos u (hi a)
        rwa [hu.blackPos_hi, hpu] at this)
      (hru ▸ getElem?_redPos u m)
    have := braid_red_outer hQ.toOther lam (w := u.toTriple hν) hw (.inr rfl) hl
    rw [sub_mul, sub_eq_zero] at this
    simp only [map_mul, otherGen_downF, otherGen_crossF, hpu, hpa, h1.redPos_target]
    rw [mul_e_mul_tau _ ((toTriple_step' hν h2').trans (by rw [swap_kappa, h1.redPos_target])),
      mul_e_mul_tau _ ((toTriple_swap hν hu).trans (by rw [hpu])),
      mul_e_mul_tau _ (toTriple_step' hν h1),
      mul_e_mul_tau _ ((toTriple_step' hν h2).trans (by rw [h1.redPos_target])), this]
  all_goals
    have hs : blackPos s.kappa (lo a) = redPos r.kappa m := hc ▸ h1.blackPos_strand_target
    have hrs : redPos s.kappa m = redPos r.kappa m + 1 := h1.redPos_target
    have hst : h2.strand = hi a := by
      ext
      have := congrArg Fin.val hc
      simp [h1.kappa_eq] at this ⊢
      omega
    have hsh : blackPos s.kappa (hi a) = redPos r.kappa m + 2 := by
      rw [← hst, h2.blackPos_strand, hrs]
    have hra : blackPos r.kappa (lo a) = redPos r.kappa m + 1 := hc ▸ h1.blackPos_strand
    have hta : blackPos t.kappa (lo a) = redPos r.kappa m := by
      rw [h2.blackPos_of_ne, hs]
      rw [hst]
      exact KLRAlgebra.lo_ne_hi a
    obtain ⟨l₁, l₂, hw, hl, htake⟩ := exists_split_triple (hs ▸ getElem?_blackPos s (lo a))
      (hrs ▸ getElem?_redPos s m) (hsh ▸ getElem?_blackPos s (hi a))
    have hm : Canon.Stendhal.redCount l₁ = m := by
      rw [htake, redCount_take_word, show (Finset.univ.filter fun m' =>
        redPos s.kappa m' < redPos r.kappa m) = Finset.Iio m from ?_, Fin.card_Iio]
      ext m'
      have := blackPos_ne_redPos s.kappa (lo a) m'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      rw [← (redPos_strictMono s.kappa).lt_iff_lt, hrs]
      omega
    have := braid_red_middle hQ.toOther lam (w := s.toTriple hν) hw hm hl
    simp only [map_mul, map_add, map_sum, map_pow, otherGen_upF, otherGen_downF, otherGen_crossF,
      otherGen_idemF, otherGen_dotF, hra, hta, hrs]
    rw [mul_e_mul_tau _ ((toTriple_swap hν hr).trans (by rw [hra])),
      mul_e_mul_tau _ (toTriple_step' hν h1),
      mul_e_mul_tau _ ((toTriple_swap hν ht).trans (by rw [hta])),
      mul_e_mul_tau _ ((toTriple_step hν h2).trans (by rw [hrs]))]
  · rw [if_neg hne, sub_mul, sub_eq_zero] at this
    exact this
  · rw [if_pos heq, sub_mul, sub_eq_iff_eq_add'] at this
    rw [this, Finset.sum_mul, hs, hsh]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [KLRAlgebra.mul_cut_pow (e_mul_self _ lam _) (x_mul_e _ lam _ _),
      (commute_e_x_pow _ _ _).eq, mul_assoc _ (e _ lam _),
      KLRAlgebra.mul_cut_pow (e_mul_self _ lam _) (x_mul_e _ lam _ _), (commute_e_x_pow _ _ _).eq,
      mul_assoc]

/-- The values respect all relations. -/
theorem otherGen_rel ⦃p q : FreeAlgebra k (Gen lam ν)⦄ (h : Rel Q lam ν p q) :
    FreeAlgebra.lift k (otherGen hQ hν) p = FreeAlgebra.lift k (otherGen hQ hν) q := by
  rcases h with h | h | h | h
  · exact otherGen_idemRel hQ hν h
  · exact otherGen_isotopyRel hQ hν h
  · exact otherGen_blackRel hQ hν h
  · exact otherGen_redRel hQ hν h

variable (lam) in
/-- The map from the algebra of Stendhal diagrams of this library to that of the other one. -/
def toOther : StendhalAlgebra Q lam ν →ₐ[k] Canon.StendhalAlgebra hQ.toOther lam μ :=
  lift Q lam (otherGen hQ hν) (otherGen_rel hQ hν)

/-- The image of an idempotent. -/
@[simp]
theorem toOther_idem (s : StendhalTriple lam ν) :
    toOther hQ lam hν (idem Q lam s) = e _ lam (s.toTriple hν) :=
  lift_idem Q lam _ _ s

/-- The image of a dot. -/
@[simp]
theorem toOther_dot (a : Fin (Multiset.card ν)) (s : StendhalTriple lam ν) :
    toOther hQ lam hν (dot Q lam a s) =
      x _ lam μ (blackPos s.kappa a) * e _ lam (s.toTriple hν) :=
  lift_dot Q lam _ _ a s

/-- The image of a crossing of black strands. -/
@[simp]
theorem toOther_cross (a : Fin (Multiset.card ν - 1)) (s : StendhalTriple lam ν)
    (h : s.Adjacent a) :
    toOther hQ lam hν (cross Q lam a s h) =
      tau _ lam μ (blackPos s.kappa (lo a)) * e _ lam (s.toTriple hν) :=
  lift_cross Q lam _ _ a s h

/-- The image of the crossing of a step towards the left. -/
@[simp]
theorem toOther_up {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    toOther hQ lam hν (up Q lam h) =
      tau _ lam μ (redPos s.kappa m) * e _ lam (s.toTriple hν) :=
  lift_up Q lam _ _ h

/-- The image of the crossing of a step towards the right. -/
@[simp]
theorem toOther_down {m : Fin l} {s t : StendhalTriple lam ν} (h : s.Step m t) :
    toOther hQ lam hν (down Q lam h) =
      tau _ lam μ (redPos s.kappa m) * e _ lam (t.toTriple hν) :=
  lift_down Q lam _ _ h

end StendhalAlgebra

end KLR

end
