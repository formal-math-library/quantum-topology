import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Spanning
import Canon.Other.Proofs.DiagramAlgebra.KLR.Reflection

/-!
# Windows of strands and what factors through a bad one

A window is an interval of positions among the strands of Stendhal diagrams. This file studies
what factors, inside a window, through a triple with a black strand in a given position `q`, as
happens below a cap when a black strand stands outside the box of the cap, and the words of
crossings that take one strand across a window.

## Main definitions

* `FloerLinks.Webster.Stendhal.windowAlg`: the dots and crossings inside a window.
* `FloerLinks.Webster.Stendhal.badSpan`: what factors in a window through a triple with a given
  black position.
* `FloerLinks.Webster.Stendhal.slide`, `FloerLinks.Webster.Stendhal.slideBack`: one strand
  taken across a window.

## Main statements

* `FloerLinks.Webster.Stendhal.e_mul_slide_mem`,
  `FloerLinks.Webster.Stendhal.e_mul_slideBack_mem`: sliding past a black
  strand makes it stand at the edge of the window.
-/

noncomputable section

namespace FloerLinks.Webster.Stendhal

open Canon Canon.Stendhal

universe u v

open StendhalAlgebra (e x tau)

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) (ν : I →₀ ℕ)

/-- The dots and crossings of the strands in the positions `a ≤ b < a + n`. -/
def windowAlg (a n : ℕ) : Subalgebra k (StendhalAlgebra P lam ν) :=
  Algebra.adjoin k (x P lam ν '' {b | a ≤ b ∧ b < a + n} ∪
    tau P lam ν '' {b | a ≤ b ∧ b + 1 < a + n})

variable {ν}

/-- The strand in the position `q` is black. -/
def IsBlackAt (q : ℕ) (w : Triple ν ℓ) : Prop := ∃ i : I, w.1[q]? = some (some i)

variable {P lam}

/-- The combinations of elements that factor, by an element of `U`, through a triple with a
black strand in the position `q`. -/
def badSpan (U : Subalgebra k (StendhalAlgebra P lam ν)) (q : ℕ) :
    Submodule k (StendhalAlgebra P lam ν) :=
  Submodule.span k {y | ∃ u ∈ U, ∃ w, IsBlackAt q w ∧ ∃ z, y = u * e P lam w * z}

variable {U U' : Subalgebra k (StendhalAlgebra P lam ν)} {a b c m n p q r : ℕ}
  {y h : StendhalAlgebra P lam ν} {w : Triple ν ℓ}

/-- The products that span. -/
lemma mem_badSpan {u : StendhalAlgebra P lam ν} (hu : u ∈ U) (hw : IsBlackAt q w)
    (z : StendhalAlgebra P lam ν) : u * e P lam w * z ∈ badSpan U q :=
  Submodule.subset_span ⟨u, hu, w, hw, z, rfl⟩

/-- To prove a property closed under combinations it is enough to do so on the products. -/
lemma badSpan_induction {S : Submodule k (StendhalAlgebra P lam ν)}
    (f : StendhalAlgebra P lam ν →ₗ[k] StendhalAlgebra P lam ν)
    (H : ∀ u ∈ U, ∀ w, IsBlackAt q w → ∀ z, f (u * e P lam w * z) ∈ S) (hy : y ∈ badSpan U q) :
    f y ∈ S :=
  Submodule.span_induction (p := fun y _ => f y ∈ S)
    (fun y hy => by obtain ⟨u, hu, w, hw, z, rfl⟩ := hy; exact H u hu w hw z)
    (by rw [map_zero]; exact zero_mem _)
    (fun _ _ _ _ h h' => by rw [map_add]; exact add_mem h h')
    (fun r _ _ h => by rw [map_smul]; exact Submodule.smul_mem _ r h) hy

/-- The span is stable on the right. -/
lemma mul_mem_badSpan_right (hy : y ∈ badSpan U q) (z : StendhalAlgebra P lam ν) :
    y * z ∈ badSpan U q :=
  badSpan_induction (LinearMap.mulRight k z) (fun u hu w hw z' => by
    rw [LinearMap.mulRight_apply, mul_assoc _ z']
    exact mem_badSpan hu hw _) hy

/-- The span is stable on the left under the window. -/
lemma mul_mem_badSpan_left (hh : h ∈ U) (hy : y ∈ badSpan U q) : h * y ∈ badSpan U q :=
  badSpan_induction (LinearMap.mulLeft k h) (fun u hu w hw z => by
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc]
    exact mem_badSpan (mul_mem hh hu) hw z) hy

/-- A larger window has a larger span. -/
lemma badSpan_mono (hU : U ≤ U') : badSpan U q ≤ badSpan U' q :=
  Submodule.span_mono fun _ ⟨u, hu, w, hw, z, hy⟩ => ⟨u, hU hu, w, hw, z, hy⟩

/-- A window inside another one. -/
lemma windowAlg_mono (ha : a ≤ c) (hn : c + m ≤ a + n) :
    windowAlg P lam ν c m ≤ windowAlg P lam ν a n := by
  refine Algebra.adjoin_mono (Set.union_subset_union (Set.image_mono ?_) (Set.image_mono ?_)) <;>
  · rintro b ⟨h1, h2⟩
    exact ⟨le_trans ha h1, by omega⟩

/-- A dot in a window. -/
lemma x_mem_windowAlg (ha : a ≤ b) (hb : b < a + n) : x P lam ν b ∈ windowAlg P lam ν a n :=
  Algebra.subset_adjoin (.inl ⟨b, ⟨ha, hb⟩, rfl⟩)

/-- A crossing in a window. -/
lemma tau_mem_windowAlg (ha : a ≤ b) (hb : b + 1 < a + n) :
    tau P lam ν b ∈ windowAlg P lam ν a n :=
  Algebra.subset_adjoin (.inr ⟨b, ⟨ha, hb⟩, rfl⟩)

/-- Elements of windows without a common position commute. -/
lemma commute_windowAlg (hd : c + m ≤ a ∨ a + n ≤ c) {u : StendhalAlgebra P lam ν}
    (hh : h ∈ windowAlg P lam ν c m) (hu : u ∈ windowAlg P lam ν a n) : Commute h u := by
  refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute hu fun g hg => ?_
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute hh fun g' hg' => ?_).symm
  rcases hg with ⟨i, ⟨hi, hi'⟩, rfl⟩ | ⟨i, ⟨hi, hi'⟩, rfl⟩ <;>
    rcases hg' with ⟨i', ⟨hj, hj'⟩, rfl⟩ | ⟨i', ⟨hj, hj'⟩, rfl⟩
  · exact StendhalAlgebra.x_mul_x P lam i i'
  · exact (StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)).symm
  · exact StendhalAlgebra.tau_mul_x P lam (by omega) (by omega)
  · rcases hd with hd | hd
    · exact (StendhalAlgebra.tau_mul_tau P lam (by omega)).symm
    · exact StendhalAlgebra.tau_mul_tau P lam (by omega)

/-- A swap elsewhere keeps a black position. -/
lemma IsBlackAt.swap (hw : IsBlackAt q w) (h₁ : q ≠ b) (h₂ : q ≠ b + 1) :
    IsBlackAt q (w.swap b) := by
  obtain ⟨i, hi⟩ := hw
  exact ⟨i, by rw [Triple.swap, KLR.swapAt_getElem? _ h₁ h₂, hi]⟩

/-- A swap moves a black strand of its pair. -/
lemma IsBlackAt.swap_succ (hw : IsBlackAt b w) (hb : b + 1 < KLR.size ν + ℓ) :
    IsBlackAt (b + 1) (w.swap b) := by
  obtain ⟨i, hi⟩ := hw
  rcases KLR.swapAt_getElem?_self w.1 b with ⟨-, h⟩ | ⟨-, h⟩
  · exact ⟨i, by rw [Triple.swap, h, hi]⟩
  · rw [List.getElem?_eq_none_iff, Triple.length_eq] at h; omega

/-- A swap moves a black strand of its pair, to the left. -/
lemma IsBlackAt.swap_pred (hw : IsBlackAt (b + 1) w) : IsBlackAt b (w.swap b) := by
  obtain ⟨i, hi⟩ := hw
  rcases KLR.swapAt_getElem?_self w.1 b with ⟨h, -⟩ | ⟨-, h⟩
  · exact ⟨i, by rw [Triple.swap, h, hi]⟩
  · simp [hi] at h

/-- Vertical strands pass crossings. -/
lemma e_mul_tau (b : ℕ) (w : Triple ν ℓ) :
    e P lam w * tau P lam ν b = tau P lam ν b * e P lam (w.swap b) := by
  rw [StendhalAlgebra.tau_mul_e, Triple.swap_swap]

/-- An element of a window away from the span and from its black position keeps the span. -/
lemma windowAlg_mul_mem_badSpan (hd : c + m ≤ a ∨ a + n ≤ c) (hq : c + m ≤ q ∨ q < c)
    (hh : h ∈ windowAlg P lam ν c m) (hy : y ∈ badSpan (windowAlg P lam ν a n) q) :
    h * y ∈ badSpan (windowAlg P lam ν a n) q := by
  induction hh using Algebra.adjoin_induction generalizing y with
  | mem g hg =>
    refine badSpan_induction (LinearMap.mulLeft k g) (fun u hu w hw z => ?_) hy
    rw [LinearMap.mulLeft_apply, ← mul_assoc, ← mul_assoc,
      (commute_windowAlg hd (Algebra.subset_adjoin hg) hu).eq, mul_assoc u g]
    rcases hg with ⟨i, -, rfl⟩ | ⟨i, hi, rfl⟩
    · rw [StendhalAlgebra.x_mul_e, ← mul_assoc, mul_assoc _ _ z]
      exact mem_badSpan hu hw _
    · rw [StendhalAlgebra.tau_mul_e, ← mul_assoc, mul_assoc _ _ z]
      obtain ⟨h₁, h₂⟩ := hi
      exact mem_badSpan hu (hw.swap (by omega) (by omega)) _
  | algebraMap r =>
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ r hy
  | add g g' _ _ hg hg' => rw [add_mul]; exact add_mem (hg hy) (hg' hy)
  | mul g g' _ _ hg hg' => rw [mul_assoc]; exact hg (hg' hy)

variable (P lam ν) in
/-- The crossings that take the strand in the position `a + n` at the bottom to the position `a`
at the top. -/
def slide (a : ℕ) : ℕ → StendhalAlgebra P lam ν
  | 0 => 1
  | n + 1 => slide a n * tau P lam ν (a + n)

variable (P lam ν) in
/-- The crossings that take the strand in the position `a` at the bottom to the position `a + n`
at the top. -/
def slideBack (a : ℕ) : ℕ → StendhalAlgebra P lam ν
  | 0 => 1
  | n + 1 => tau P lam ν (a + n) * slideBack a n

/-- A slide in two steps. -/
lemma slide_add (a m : ℕ) : ∀ n,
    slide P lam ν a (m + n) = slide P lam ν a m * slide P lam ν (a + m) n
  | 0 => by simp [slide]
  | n + 1 => by rw [← Nat.add_assoc, slide, slide_add a m n, slide, Nat.add_assoc, mul_assoc]

/-- A slide back in two steps. -/
lemma slideBack_add (a m : ℕ) : ∀ n,
    slideBack P lam ν a (m + n) = slideBack P lam ν (a + m) n * slideBack P lam ν a m
  | 0 => by simp [slideBack]
  | n + 1 => by
    rw [← Nat.add_assoc, slideBack, slideBack_add a m n, slideBack, Nat.add_assoc, mul_assoc]

/-- A slide is a product of crossings of its window. -/
lemma slide_mem_windowAlg (hc : c ≤ a) : ∀ n, a + n < c + m →
    slide P lam ν a n ∈ windowAlg P lam ν c m
  | 0, _ => one_mem _
  | n + 1, h => mul_mem (slide_mem_windowAlg hc n (by omega))
      (tau_mem_windowAlg (by omega) (by omega))

/-- A slide back is a product of crossings of its window. -/
lemma slideBack_mem_windowAlg (hc : c ≤ a) : ∀ n, a + n < c + m →
    slideBack P lam ν a n ∈ windowAlg P lam ν c m
  | 0, _ => one_mem _
  | n + 1, h => mul_mem (tau_mem_windowAlg (by omega) (by omega))
      (slideBack_mem_windowAlg hc n (by omega))

/-- Below a black strand in the position `q`, a slide from `q` makes a triple with a black strand
at its end. -/
lemma e_mul_slide_mem : ∀ (r q : ℕ) (w : Triple ν ℓ), IsBlackAt q w →
    e P lam w * slide P lam ν q r ∈ badSpan (windowAlg P lam ν q (r + 1)) (q + r)
  | 0, q, w, hw => by
    simpa [slide] using mem_badSpan (U := windowAlg P lam ν q 1) (one_mem _) hw
      (1 : StendhalAlgebra P lam ν)
  | r + 1, q, w, hw => by
    rw [Nat.add_comm r 1, slide_add, slide, slide, one_mul, ← mul_assoc, e_mul_tau, mul_assoc,
      Nat.add_zero q]
    rcases lt_or_ge (q + 1) (KLR.size ν + ℓ) with h | h
    · refine mul_mem_badSpan_left (tau_mem_windowAlg le_rfl (by omega)) ?_
      rw [show q + (1 + r) = q + 1 + r by omega]
      exact badSpan_mono (windowAlg_mono (by omega) (by omega))
        (e_mul_slide_mem r (q + 1) _ (hw.swap_succ h))
    · rw [StendhalAlgebra.tau_out P lam h, zero_mul]
      exact zero_mem _

/-- Below a black strand in the position `q + r`, a slide back to it makes a triple with a black
strand at its start. -/
lemma e_mul_slideBack_mem : ∀ (r q : ℕ) (w : Triple ν ℓ), IsBlackAt (q + r) w →
    e P lam w * slideBack P lam ν q r ∈ badSpan (windowAlg P lam ν q (r + 1)) q
  | 0, q, w, hw => by
    simpa [slideBack] using mem_badSpan (U := windowAlg P lam ν q 1) (one_mem _) hw
      (1 : StendhalAlgebra P lam ν)
  | r + 1, q, w, hw => by
    rw [slideBack, ← mul_assoc, e_mul_tau, mul_assoc]
    exact mul_mem_badSpan_left (tau_mem_windowAlg (by omega) (by omega))
      (badSpan_mono (windowAlg_mono le_rfl (by omega))
        (e_mul_slideBack_mem r q _ hw.swap_pred))

end FloerLinks.Webster.Stendhal

end
