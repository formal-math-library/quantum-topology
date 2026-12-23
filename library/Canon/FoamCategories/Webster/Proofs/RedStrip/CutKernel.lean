/-
The kernel of the map of the coloured algebra onto the block, below given sequences.
-/
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.FoamCategories.Webster.Proofs.RedKLR.SlideMove
import Canon.FoamCategories.Webster.Proofs.RedKLR.MoveModulo

/-!
# What the cut of the coloured algebra kills below given sequences

Below a sequence the kernel of the map onto the block is spanned by diagrams through a red dot at
that sequence and through sequences with a black colour in front and the other colours in the
order at the bottom. So a move above a set of sequences that is closed under taking a black
strand to the front holds in the block.

## Main definitions

* `FloerLinks.Webster.RedStrip.cutGenerators`: the elements factored through.

## Main results

* `FloerLinks.Webster.RedStrip.mul_e_mem_span_cutGenerators`: the kernel.
* `FloerLinks.Webster.RedStrip.IsFrontClosed.mem_map_of_mem_map`: moves in the block.
-/

noncomputable section

namespace FloerLinks.Webster.RedStrip

universe u v

open Canon.Stendhal (RedAlgebra redIdeal redDot redQuotientMap extParams redContent blackFirst)
open Canon.KLR (KLRAlgebra)
open RedKLR
open scoped Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {n : ℕ} {D : Canon.CartanDatum I}
  {P : Canon.KLRParameters D k} {lam : Fin n → I → ℕ} {N : I →₀ ℕ} {μ : I ⊕ ℕ →₀ ℕ}

/-- A set of sequences with every sequence that takes one of their black strands to the front. -/
def IsFrontClosed (S : Set (Canon.KLR.Seq μ)) : Prop :=
  ∀ s ∈ S, ∀ v : Canon.KLR.Seq μ, ∀ (a : I) (l₁ l₂ : List (I ⊕ ℕ)),
    s.1 = l₁ ++ Sum.inl a :: l₂ → v.1 = Sum.inl a :: (l₁ ++ l₂) → v ∈ S

variable (P lam) in
/-- The red dots at sequences of a set and its idempotents with a black colour in front. -/
def cutGenerators (h : μ = redContent N n) (S : Set (Canon.KLR.Seq μ)) :
    Set (KLRAlgebra (extParams P lam) μ) :=
  {y | ∃ t ∈ S, (∃ m : Fin n, y = (Canon.KLR.weightCast (extParams P lam) h).symm
      (redDot P lam N m) * Canon.KLR.e _ t) ∨
    (∃ (a : I) (L : List (I ⊕ ℕ)), t.1 = Sum.inl a :: L) ∧ y = Canon.KLR.e _ t}

variable (P lam) in
/-- The map onto the block, through an identification of contents. -/
def castColourValue (h : μ = redContent N n) :
    KLRAlgebra (extParams P lam) μ →ₐ[k] CutBlock P lam N :=
  (colourValue P lam N).comp (Canon.KLR.weightCast (extParams P lam) h).toAlgHom

/-- The generators are killed and have their tops in the set. -/
theorem cutGenerators_spec {h : μ = redContent N n} {S : Set (Canon.KLR.Seq μ)}
    {g : KLRAlgebra (extParams P lam) μ} (hg : g ∈ cutGenerators P lam h S) :
    castColourValue P lam h g = 0 ∧ ∃ t ∈ S, Canon.KLR.e _ t * g = g := by
  subst h
  obtain ⟨t, ht, ⟨m, rfl⟩ | ⟨⟨a, L, hL⟩, rfl⟩⟩ := hg
  · refine ⟨?_, t, ht, ?_⟩
    · show blockMap P lam N (redQuotientMap P lam N (redDot P lam N m * Canon.KLR.e _ t)) = 0
      have hred : redQuotientMap P lam N (redDot P lam N m * Canon.KLR.e _ t) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨m, rfl⟩))
      rw [hred, map_zero]
    · show Canon.KLR.e _ t * (redDot P lam N m * Canon.KLR.e _ t) = _
      rw [← mul_assoc, ← (Canon.Stendhal.commute_redDot _ (Canon.KLR.e _ t)).eq, mul_assoc,
        Canon.KLR.e_mul_self]
      rfl
  · refine ⟨?_, t, ht, Canon.KLR.e_mul_self _ _⟩
    show blockMap P lam N (redQuotientMap P lam N (Canon.KLR.e _ t)) = 0
    exact blockMap_eq_zero.2 ⟨_, Submodule.subset_span ⟨1, 1, t, a, L, hL, by
      rw [one_mul, mul_one]⟩, rfl⟩

/-- **The kernel below the sequences of a front closed set** factors through the generators. -/
theorem mul_e_mem_span_cutGenerators {h : μ = redContent N n} {S : Set (Canon.KLR.Seq μ)}
    (hS : IsFrontClosed S) {y : KLRAlgebra (extParams P lam) μ}
    (hy : castColourValue P lam h y = 0) {s : Canon.KLR.Seq μ} (hs : s ∈ S) :
    y * Canon.KLR.e _ s ∈ Submodule.span k
      {z | ∃ r, ∃ g ∈ cutGenerators P lam h S, ∃ r',
        z = r * g * r' * Canon.KLR.e _ s} := by
  subst h
  replace hy : blockMap P lam N (redQuotientMap P lam N y) = 0 := hy
  obtain ⟨b, hb, hby⟩ := blockMap_eq_zero.1 hy
  have hsub : y - b ∈ redIdeal P lam N := Ideal.Quotient.eq.1 hby.symm
  have hdots : (y - b) * Canon.KLR.e _ s ∈ Submodule.span k {z | ∃ r,
      ∃ g ∈ cutGenerators P lam rfl S, ∃ r', z = r * g * r' * Canon.KLR.e _ s} := by
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.1 hsub
    rw [← hc, Finset.sum_mul]
    exact sum_mem fun m _ => Submodule.subset_span ⟨c m, _, ⟨s, hs, .inl ⟨m, rfl⟩⟩, 1, by
      show c m * redDot P lam N m * _ = c m * (redDot P lam N m * Canon.KLR.e _ s) * 1 * _
      rw [mul_one, mul_assoc (c m), mul_assoc (c m), mul_assoc (redDot P lam N m),
        Canon.KLR.e_mul_self]⟩
  rw [← sub_add_cancel y b, add_mul]
  refine add_mem hdots ?_
  clear hby hsub hdots hy
  induction hb using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨p, q, f, i, L, hf, rfl⟩ := hz
    rw [mul_assoc p, mul_assoc p, mul_assoc (Canon.KLR.e _ f)]
    have key := e_mul_mul_e_mem_span (P := extParams P lam) (s := s) hf q
    rw [mul_assoc (Canon.KLR.e _ f)] at key
    generalize Canon.KLR.e (extParams P lam) f * (q * Canon.KLR.e _ s) = u at key
    induction key using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨r, r', v, ⟨l₁, l₂, hl, hv⟩, rfl⟩ := hu
      exact Submodule.subset_span ⟨p * r, _, ⟨v, hS s hs v i l₁ l₂ hl hv,
        .inr ⟨⟨i, _, hv⟩, rfl⟩⟩, r', by simp only [mul_assoc]⟩
    | zero => simp
    | add u v _ _ hu hv => rw [mul_add]; exact add_mem hu hv
    | smul a u _ hu => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu
  | zero => simp
  | add u v _ _ hu hv => rw [add_mul]; exact add_mem hu hv
  | smul a u _ hu => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu

/-- **A move above a front closed set holds in the block.** -/
theorem IsFrontClosed.mem_map_of_mem_map {S : Set (Canon.KLR.Seq μ)} (hS : IsFrontClosed S)
    (h : μ = redContent N n) {e₀ e₀' ψ : KLRAlgebra (extParams P lam) μ}
    {X X' : Submodule k (KLRAlgebra (extParams P lam) μ)}
    (hX : ∀ x ∈ X, ∀ r, x * r ∈ X) (hleft : ∀ x ∈ X, e₀ * x ∈ X)
    (hψ : e₀ * (ψ * e₀') = ψ * e₀') (hmove : ∀ t ∈ S, IsMove e₀ e₀' ψ X X' t)
    {s : Canon.KLR.Seq μ} (hs : s ∈ S) {z : KLRAlgebra (extParams P lam) μ}
    (hz : castColourValue P lam h (ψ * (e₀' * z * Canon.KLR.e _ s)) ∈
      X.map (castColourValue P lam h).toLinearMap) :
    castColourValue P lam h (e₀' * z * Canon.KLR.e _ s) ∈
      X'.map (castColourValue P lam h).toLinearMap :=
  IsMove.mem_map_of_mem_map _ hX hleft hψ hmove (fun _ hg => cutGenerators_spec hg)
    (fun _ hy _ ht => mul_e_mem_span_cutGenerators hS hy ht) hs hz

end FloerLinks.Webster.RedStrip

end
