import Canon.Lemmas.Braid.Positive
import Canon.Lemmas.Braid.PositiveEmbedding
import Canon.Lemmas.Braid.Dehornoy.Walk
import Canon.Lemmas.Braid.Dehornoy.HandleReduction
import Mathlib.Data.Set.Finite.List

/-!
# Divisors of powers of the half twist in the positive braid monoid

The arena of the handle reduction argument for the Dehornoy ordering: in the positive braid
monoid `B_n⁺` the left divisors of a power of the half twist `Δ` form a finite set, closed under
left divisors and under least common multiples of generators, and every element of `B_n⁺` lies
in such a set.

## Main results

* `Braid.PositiveBraidMonoid.delta`: the half twist `Δ` as an element of the monoid.
* `Braid.PositiveBraidMonoid.finite_dvd`: an element has finitely many left divisors.
* `Braid.PositiveBraidMonoid.σ_mul_eq_σ_mul_far`, `σ_mul_eq_σ_mul_adj`: Garside's lemma for two
  generators, and `mul_σ_eq_mul_σ_far`, `mul_σ_eq_mul_σ_adj`, its mirror image.
* `Braid.PositiveBraidMonoid.exists_mul_eq_delta_pow`: every element left-divides a power of `Δ`.
-/

namespace Braid

namespace PositiveBraidMonoid

variable {n : ℕ}

/-- The family of generators of the positive braid monoid indexed by the natural numbers
(trivial beyond `n - 2`) takes the value `σ i` at an index `i`. -/
theorem gen_val (i : Fin (n - 1)) :
    Garside.IsArtinRel.gen (artinMonoidRel n) i.val = σ i := by
  rw [Garside.IsArtinRel.gen_of_lt _ i.isLt]
  rfl

/-- Every element of the positive braid monoid is a product of generators. -/
theorem mem_genSubmonoid_gen (x : PositiveBraidMonoid n) :
    x ∈ Garside.genSubmonoid (Garside.IsArtinRel.gen (artinMonoidRel n)) (n - 1) := by
  rw [Garside.IsArtinRel.genSubmonoid_gen]
  exact Submonoid.mem_top x

/-- The half twist `Δ` of the positive braid monoid on `n` strands. -/
noncomputable def delta (n : ℕ) : PositiveBraidMonoid n :=
  Garside.halfTwist (Garside.IsArtinRel.gen (artinMonoidRel n)) (n - 1)

/-- Every generator divides the half twist on the right. -/
theorem delta_eq_mul_σ (i : Fin (n - 1)) : ∃ l, delta n = l * σ i := by
  obtain ⟨l, -, hl⟩ := (isArtinRel n).artinFamily_gen.halfTwist_eq_mul' i.isLt le_rfl
  exact ⟨l, by rw [← gen_val]; exact hl⟩

/-- Every element can be moved across a power of the half twist from right to left. -/
theorem exists_delta_pow_mul (j : ℕ) (x : PositiveBraidMonoid n) :
    ∃ y, delta n ^ j * x = y * delta n ^ j := by
  obtain ⟨y, -, hy⟩ :=
    (isArtinRel n).artinFamily_gen.exists_halfTwist_pow_mul le_rfl j (mem_genSubmonoid_gen x)
  exact ⟨y, hy⟩

/-- Every element can be moved across a power of the half twist from left to right. -/
theorem exists_mul_delta_pow (j : ℕ) (x : PositiveBraidMonoid n) :
    ∃ y, x * delta n ^ j = delta n ^ j * y := by
  obtain ⟨y, -, hy⟩ :=
    (isArtinRel n).artinFamily_gen.exists_mul_halfTwist_pow le_rfl j (mem_genSubmonoid_gen x)
  exact ⟨y, hy⟩

/-- Every element of the positive braid monoid left-divides a power of the half twist. -/
theorem exists_mul_eq_delta_pow (x : PositiveBraidMonoid n) : ∃ r j, x * r = delta n ^ j := by
  obtain ⟨r, -, j, hj⟩ :=
    (isArtinRel n).artinFamily_gen.exists_mul_eq_pow le_rfl (mem_genSubmonoid_gen x)
  exact ⟨r, j, hj⟩

/-- A power of the half twist left-divides every higher power. -/
theorem delta_pow_dvd_delta_pow {j k : ℕ} (h : j ≤ k) : delta n ^ j ∣ delta n ^ k :=
  pow_dvd_pow _ h

/-- Every element left-divides all sufficiently high powers of the half twist. -/
theorem exists_forall_dvd_delta_pow (x : PositiveBraidMonoid n) :
    ∃ j, ∀ k, j ≤ k → x ∣ delta n ^ k := by
  obtain ⟨r, j, hj⟩ := exists_mul_eq_delta_pow x
  exact ⟨j, fun k hk => (Dvd.intro r hj).trans (delta_pow_dvd_delta_pow hk)⟩

/-- There are finitely many positive braids of bounded length. -/
theorem finite_length_le (L : ℕ) :
    {a : PositiveBraidMonoid n | Multiplicative.toAdd (length n a) ≤ L}.Finite := by
  have hfin : {l : List (Fin (n - 1)) | l.length ≤ L}.Finite := List.finite_length_le _ _
  refine (hfin.image fun l => mk n (FreeMonoid.ofList l)).subset ?_
  intro a ha
  obtain ⟨u, rfl⟩ := mk_surjective n a
  refine ⟨FreeMonoid.toList u, ?_, rfl⟩
  change Multiplicative.toAdd (length n (mk n u)) ≤ L at ha
  rw [length_mk] at ha
  exact ha

/-- A positive braid has finitely many left divisors. -/
theorem finite_dvd (d : PositiveBraidMonoid n) : {a : PositiveBraidMonoid n | a ∣ d}.Finite := by
  refine (finite_length_le (Multiplicative.toAdd (length n d))).subset ?_
  rintro a ⟨c, rfl⟩
  simp [toAdd_mul]

/-- **Garside's lemma** for two generators that commute: if `σ i * X = σ j * Y` with
`i + 2 ≤ j`, then `X = σ j * Z` and `Y = σ i * Z` for some `Z`. -/
theorem σ_mul_eq_σ_mul_far {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    {X Y : PositiveBraidMonoid n} (hXY : σ i * X = σ j * Y) :
    ∃ Z, X = σ j * Z ∧ Y = σ i * Z := by
  obtain ⟨Z, hX, hY⟩ := (isArtinRel n).of_mul_eq_of_mul i j X Y hXY
  have hf := Garside.IsArtinRel.artinCompl_far (m := n - 1) h
  rw [hf.1] at hX
  rw [hf.2] at hY
  exact ⟨Z, hX, hY⟩

/-- **Garside's lemma** for two neighbouring generators: if `σ i * X = σ j * Y` with
`j = i + 1`, then `X = σ j * σ i * Z` and `Y = σ i * σ j * Z` for some `Z`. -/
theorem σ_mul_eq_σ_mul_adj {i j : Fin (n - 1)} (h : j.val = i.val + 1)
    {X Y : PositiveBraidMonoid n} (hXY : σ i * X = σ j * Y) :
    ∃ Z, X = σ j * σ i * Z ∧ Y = σ i * σ j * Z := by
  obtain ⟨Z, hX, hY⟩ := (isArtinRel n).of_mul_eq_of_mul i j X Y hXY
  have hf := Garside.IsArtinRel.artinCompl_near (m := n - 1) h.symm
  rw [hf.1] at hX
  rw [hf.2] at hY
  exact ⟨Z, hX, hY⟩

/-- Reversal of positive words, as a homomorphism from the positive braid monoid to its
opposite: it fixes every generator and reverses the order of products. -/
def rev (n : ℕ) : PositiveBraidMonoid n →* (PositiveBraidMonoid n)ᵐᵒᵖ :=
  PresentedMonoid.lift (fun i => MulOpposite.op (σ i)) (by
    rintro u v (⟨i, j, h, rfl, rfl⟩ | ⟨i, j, h, rfl, rfl⟩)
    · simp only [map_mul, FreeMonoid.lift_eval_of, ← MulOpposite.op_mul]
      rw [σ_mul_σ_of_add_two_le h]
    · simp only [map_mul, FreeMonoid.lift_eval_of, ← MulOpposite.op_mul]
      rw [← mul_assoc, σ_mul_σ_mul_σ h, mul_assoc])

/-- Reversal fixes every generator. -/
@[simp]
theorem rev_σ (i : Fin (n - 1)) : rev n (σ i) = MulOpposite.op (σ i) :=
  rfl

/-- Reversal is an involution. -/
theorem unop_rev_unop_rev (x : PositiveBraidMonoid n) :
    (rev n (rev n x).unop).unop = x := by
  induction x using induction_on with
  | _ u =>
    induction u using FreeMonoid.inductionOn' with
    | one => simp
    | of_mul a u ih =>
      rw [map_mul, mk_of, map_mul, MulOpposite.unop_mul, map_mul, MulOpposite.unop_mul, ih]
      rfl

/-- The mirror image of Garside's lemma for two generators that commute: if
`a * σ i = b * σ j` with `i + 2 ≤ j`, then `a = c * σ j` and `b = c * σ i` for some `c`. -/
theorem mul_σ_eq_mul_σ_far {i j : Fin (n - 1)} (h : i.val + 2 ≤ j.val)
    {a b : PositiveBraidMonoid n} (hab : a * σ i = b * σ j) :
    ∃ c, a = c * σ j ∧ b = c * σ i := by
  have h1 : σ i * (rev n a).unop = σ j * (rev n b).unop := by
    have := congrArg (fun x => (rev n x).unop) hab
    simpa using this
  obtain ⟨Z, hX, hY⟩ := σ_mul_eq_σ_mul_far h h1
  refine ⟨(rev n Z).unop, ?_, ?_⟩
  · have := congrArg (fun x => (rev n x).unop) hX
    simpa [unop_rev_unop_rev] using this
  · have := congrArg (fun x => (rev n x).unop) hY
    simpa [unop_rev_unop_rev] using this

/-- The mirror image of Garside's lemma for two neighbouring generators: if
`a * σ i = b * σ j` with `j = i + 1`, then `a = c * σ i * σ j` and `b = c * σ j * σ i` for
some `c`. -/
theorem mul_σ_eq_mul_σ_adj {i j : Fin (n - 1)} (h : j.val = i.val + 1)
    {a b : PositiveBraidMonoid n} (hab : a * σ i = b * σ j) :
    ∃ c, a = c * σ i * σ j ∧ b = c * σ j * σ i := by
  have h1 : σ i * (rev n a).unop = σ j * (rev n b).unop := by
    have := congrArg (fun x => (rev n x).unop) hab
    simpa using this
  obtain ⟨Z, hX, hY⟩ := σ_mul_eq_σ_mul_adj h h1
  refine ⟨(rev n Z).unop, ?_, ?_⟩
  · have := congrArg (fun x => (rev n x).unop) hX
    simpa [unop_rev_unop_rev, mul_assoc] using this
  · have := congrArg (fun x => (rev n x).unop) hY
    simpa [unop_rev_unop_rev, mul_assoc] using this

/-- The left divisors of a power of the half twist form an arena for handle reduction: the
generators satisfy Artin's relations and the mirror image of Garside's lemma, and the set is
closed under left divisors and under least common multiples of two generators. -/
theorem arena (n r : ℕ) :
    HandleReduction.Arena (σ : Fin (n - 1) → PositiveBraidMonoid n)
      {a : PositiveBraidMonoid n | a ∣ delta n ^ r} where
  comm := fun _ _ h => σ_mul_σ_of_add_two_le h
  braid := fun _ _ h => σ_mul_σ_mul_σ h.symm
  cancel := fun i a b h => right_cancel a b (σ i) h
  far := fun _ _ _ _ h hab => mul_σ_eq_mul_σ_far h hab
  adj := fun _ _ _ _ h hab => mul_σ_eq_mul_σ_adj h hab
  down := by
    rintro a b ⟨c, hc⟩
    exact ⟨b * c, by rw [hc, mul_assoc]⟩
  lcm_far := by
    rintro i j g h ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : σ i * x = σ j * y := by
      apply left_cancel g
      rw [← mul_assoc, ← mul_assoc, ← hx, ← hy]
    obtain ⟨Z, hX, -⟩ := σ_mul_eq_σ_mul_far h hxy
    exact ⟨Z, by rw [hx, hX, mul_assoc, mul_assoc, mul_assoc]⟩
  lcm_adj := by
    rintro i j g h ⟨x, hx⟩ ⟨y, hy⟩
    have hxy : σ i * x = σ j * y := by
      apply left_cancel g
      rw [← mul_assoc, ← mul_assoc, ← hx, ← hy]
    obtain ⟨Z, hX, -⟩ := σ_mul_eq_σ_mul_adj h hxy
    exact ⟨Z, by rw [hx, hX]; simp only [mul_assoc]⟩

/-- The left divisors of a power of the half twist are finite in number. -/
theorem finite_arena (n r : ℕ) : {a : PositiveBraidMonoid n | a ∣ delta n ^ r}.Finite :=
  finite_dvd _

/-- Without a constraint on the vertices, every signed word of length at most `k` can be
followed from `Δ ^ k * c`, for every `c`. -/
theorem exists_walk_univ (w : List (Fin (n - 1) × Bool)) :
    ∀ (k : ℕ) (c : PositiveBraidMonoid n), w.length ≤ k →
      ∃ b, HandleReduction.Walk σ Set.univ (delta n ^ k * c) w b := by
  induction w with
  | nil => exact fun k c _ => ⟨_, HandleReduction.Walk.nil (Set.mem_univ _)⟩
  | cons l w ih =>
    intro k c hk
    obtain ⟨i, e⟩ := l
    cases e with
    | true =>
      obtain ⟨b, hb⟩ := ih k (c * σ i) (by simp at hk; omega)
      exact ⟨b, HandleReduction.Walk.pos (Set.mem_univ _) (by rwa [mul_assoc])⟩
    | false =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
      obtain ⟨c₁, hc₁⟩ := exists_delta_pow_mul 1 c
      obtain ⟨l, hl⟩ := delta_eq_mul_σ (n := n) i
      obtain ⟨b, hb⟩ := ih k' (c₁ * l) (by simp at hk; omega)
      refine ⟨b, HandleReduction.Walk.neg (Set.mem_univ _) ?_ hb⟩
      rw [pow_one] at hc₁
      calc delta n ^ k' * (c₁ * l) * σ i = delta n ^ k' * (c₁ * (l * σ i)) := by
            simp only [mul_assoc]
        _ = delta n ^ k' * (delta n * c) := by rw [← hl, hc₁]
        _ = delta n ^ (k' + 1) * c := by rw [pow_succ, mul_assoc]

/-- A walk without constraint on the vertices stays among the left divisors of every
sufficiently high power of the half twist. -/
theorem exists_forall_walk {a b : PositiveBraidMonoid n} {w : List (Fin (n - 1) × Bool)}
    (h : HandleReduction.Walk σ Set.univ a w b) :
    ∃ j, ∀ k, j ≤ k →
      HandleReduction.Walk σ {a : PositiveBraidMonoid n | a ∣ delta n ^ k} a w b := by
  induction h with
  | @nil a _ =>
    obtain ⟨j, hj⟩ := exists_forall_dvd_delta_pow a
    exact ⟨j, fun k hk => HandleReduction.Walk.nil (hj k hk)⟩
  | @pos a b i w _ _ ih =>
    obtain ⟨j₁, hj₁⟩ := ih
    obtain ⟨j₂, hj₂⟩ := exists_forall_dvd_delta_pow a
    exact ⟨max j₁ j₂, fun k hk => HandleReduction.Walk.pos (hj₂ k (le_trans (le_max_right _ _) hk))
      (hj₁ k (le_trans (le_max_left _ _) hk))⟩
  | @neg a a' b i w _ ha' _ ih =>
    obtain ⟨j₁, hj₁⟩ := ih
    obtain ⟨j₂, hj₂⟩ := exists_forall_dvd_delta_pow a
    exact ⟨max j₁ j₂, fun k hk => HandleReduction.Walk.neg (hj₂ k (le_trans (le_max_right _ _) hk))
      ha' (hj₁ k (le_trans (le_max_left _ _) hk))⟩

/-- Every signed word in the generators can be followed, from a suitable starting point, inside
the set of left divisors of a power of the half twist. -/
theorem exists_walk (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    ∃ (r : ℕ) (a b : PositiveBraidMonoid n),
      HandleReduction.Walk σ {a : PositiveBraidMonoid n | a ∣ delta n ^ r} a w b := by
  obtain ⟨b, hb⟩ := exists_walk_univ w w.length 1 le_rfl
  obtain ⟨j, hj⟩ := exists_forall_walk hb
  exact ⟨j, _, b, hj j le_rfl⟩

end PositiveBraidMonoid

end Braid
