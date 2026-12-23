import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Data.Fin.VecNotation

/-!
# Strong flattenings are decorations

Tetrahedra are glued along sides by order-preserving maps, with pairwise determinants at their
vertices that agree across glued sides up to signs of the vectors. A strong flattening gives, by
the vanishing of log parameters along curves in vertex links, a potential on the pairs of a
tetrahedron and one of its vertices, and, by the vanishing of parities along normal paths, a sign
on each tetrahedron. These are the same as a decoration: logarithms of the determinants, up to
sign, that agree across glued sides and give back the log parameters.

For the tetrahedron `{0, 1, 2, 3}` the pairs of opposite edges are numbered `0` (`01`, `23`),
`1` (`02`, `13`) and `2` (`03`, `12`). The first log parameter belongs to the pair `0`, the
second to the pair `2` and the third to the pair `1`.

## Main results

* `StrongFlattening.exists_len`: the same for one tetrahedron with normalised potentials.
* `StrongFlattening.exists_lengths`: potentials give a decoration.
* `StrongFlattening.exists_potentials`: a decoration gives potentials.
* `StrongFlattening.exists_potential`: vanishing sums along closed walks give a potential.
-/

noncomputable section

open Complex

namespace StrongFlattening

/-- The pair of opposite edges containing the edge between two vertices. -/
def pair : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 2, 1], ![1, 2, 0, 0], ![2, 1, 0, 0]]

/-- Sums of logarithms over a pair of opposite edges, relative to the first pair. -/
def pairLog (w₀ w₁ : ℂ) : Fin 3 → ℂ :=
  ![0, w₁, w₀ + w₁]

/-- The sign of a pair of opposite edges. -/
def pairSign (p q : ℤ) : Fin 3 → ℂ :=
  ![1, (-1) ^ q, (-1) ^ (p + q)]

/-- The sign of a side, numbered by the omitted vertex. -/
def sideSign (p q : ℤ) : Fin 4 → ℂ :=
  ![(-1) ^ p, 1, (-1) ^ q, (-1) ^ (p + q)]

/-- The sign of a vertex. -/
def vertexSign (p q : ℤ) : Fin 4 → ℂ :=
  ![1, (-1) ^ p, (-1) ^ (p + q), (-1) ^ q]

/-- The products over pairs of opposite edges. -/
def pairProd (d : Fin 4 → Fin 4 → ℂ) : Fin 3 → ℂ :=
  ![d 0 1 * d 2 3, d 0 2 * d 1 3, d 0 3 * d 1 2]

/-- The products over the edges at a vertex. -/
def starProd (d : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![d 0 1 * d 0 2 * d 0 3, d 0 1 * d 1 2 * d 1 3, d 0 2 * d 1 2 * d 2 3, d 0 3 * d 1 3 * d 2 3]

/-- The products over the edges of a side. -/
def sideProd (d : Fin 4 → Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![d 1 2 * d 1 3 * d 2 3, d 0 2 * d 0 3 * d 2 3, d 0 1 * d 0 3 * d 1 3, d 0 1 * d 0 2 * d 1 2]

/-- In the side omitting `i`, the product of the two edges at the vertex `a` over the opposite
edge. -/
def cornerRatio (d : Fin 4 → Fin 4 → ℂ) (i a : Fin 4) : ℂ :=
  starProd d a / pairProd d (pair a i)

variable {d : Fin 4 → Fin 4 → ℂ}

/-- The products over pairs of opposite edges do not vanish. -/
theorem pairProd_ne_zero (hd : ∀ a b, a ≠ b → d a b ≠ 0) (k : Fin 3) : pairProd d k ≠ 0 := by
  fin_cases k <;> simp [pairProd, hd]

/-- The products over the edges at a vertex do not vanish. -/
theorem starProd_ne_zero (hd : ∀ a b, a ≠ b → d a b ≠ 0) (a : Fin 4) : starProd d a ≠ 0 := by
  fin_cases a <;> simp [starProd, hd]

/-- The three pairs at the edges of a triangle. -/
theorem pair_triangle (M : Fin 3 → ℂ) {a b i : Fin 4} (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    M (pair a b) + (M (pair a i) + M (pair b i)) = M 0 + M 1 + M 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp at hab hai hbi ⊢ <;> simp [pair] <;> ring

/-- The signs of a pair, a side and a vertex. -/
theorem pairSign_mul_sideSign (p q : ℤ) {a i : Fin 4} (h : a ≠ i) :
    pairSign p q (pair a i) * sideSign p q i = vertexSign p q a := by
  fin_cases a <;> fin_cases i <;> simp at h <;>
    simp [pair, pairSign, sideSign, vertexSign, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)] <;>
    rcases Int.even_or_odd p with hp | hp <;> rcases Int.even_or_odd q with hq | hq <;>
    simp [hp.neg_one_zpow, hq.neg_one_zpow]

/-- The squares of side signs are one. -/
theorem sideSign_sq (p q : ℤ) (i : Fin 4) : sideSign p q i * sideSign p q i = 1 := by
  have h : ∀ n : ℤ, ((-1 : ℂ) ^ n) * (-1) ^ n = 1 := fun n => by
    rw [← zpow_add₀ (by norm_num)]; exact Even.neg_one_zpow ⟨n, rfl⟩
  fin_cases i <;> simp [sideSign, h]

/-- Vertex signs are not zero. -/
theorem vertexSign_ne_zero (p q : ℤ) (a : Fin 4) : vertexSign p q a ≠ 0 := by
  fin_cases a <;> simp [vertexSign, zpow_ne_zero]

/-- The exponentials of the pair sums. -/
theorem exp_pairLog (hd : ∀ a b, a ≠ b → d a b ≠ 0) {w₀ w₁ : ℂ} {p q : ℤ}
    (h₀ : exp w₀ = (-1) ^ p * (d 0 3 * d 1 2 / (d 0 2 * d 1 3)))
    (h₁ : exp w₁ = (-1) ^ q * (d 0 2 * d 1 3 / (d 0 1 * d 2 3))) (k : Fin 3) :
    exp (pairLog w₀ w₁ k) = pairSign p q k * (pairProd d k / pairProd d 0) := by
  fin_cases k
  · simp [pairLog, pairSign, pairProd, hd]
  · simpa [pairLog, pairSign, pairProd] using h₁
  · simp only [pairLog, pairSign, pairProd, Fin.reduceFinMk, Matrix.cons_val, exp_add, h₀, h₁,
      zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
    field_simp [hd 0 2 (by decide), hd 1 3 (by decide)]

/-- Two corner ratios of one side multiply to the square of the edge between the corners. -/
theorem cornerRatio_mul (hd : ∀ a b, a ≠ b → d a b ≠ 0) (hsymm : ∀ a b, d a b = d b a)
    {a b i : Fin 4} (hab : a ≠ b) (hai : a ≠ i) (hbi : b ≠ i) :
    cornerRatio d i a * cornerRatio d i b = d a b ^ 2 := by
  fin_cases a <;> fin_cases b <;> fin_cases i <;> simp at hab hai hbi ⊢ <;>
    simp [cornerRatio, starProd, pairProd, pair, hsymm 1 0, hsymm 2 0, hsymm 3 0, hsymm 2 1,
      hsymm 3 1, hsymm 3 2] <;>
    field_simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide),
      hd 1 3 (by decide), hd 2 3 (by decide)]

/-- The three corner ratios of a side multiply to the product of its edges. -/
theorem cornerRatio_prod (hd : ∀ a b, a ≠ b → d a b ≠ 0) (i : Fin 4) :
    cornerRatio d i (i.succAbove 0) * cornerRatio d i (i.succAbove 1) *
      cornerRatio d i (i.succAbove 2) = sideProd d i := by
  fin_cases i <;> simp [cornerRatio, starProd, pairProd, sideProd, pair, Fin.succAbove] <;>
    field_simp [hd 0 1 (by decide), hd 0 2 (by decide), hd 0 3 (by decide), hd 1 2 (by decide),
      hd 1 3 (by decide), hd 2 3 (by decide)]

/-- The product of a corner ratio with the exponential of the pair sum and the sign of the side does
not depend on the side. -/
theorem exp_mul_cornerRatio (hd : ∀ a b, a ≠ b → d a b ≠ 0) {w₀ w₁ : ℂ} {p q : ℤ}
    (h₀ : exp w₀ = (-1) ^ p * (d 0 3 * d 1 2 / (d 0 2 * d 1 3)))
    (h₁ : exp w₁ = (-1) ^ q * (d 0 2 * d 1 3 / (d 0 1 * d 2 3))) (c s : ℂ) {i a : Fin 4}
    (h : a ≠ i) :
    exp (pairLog w₀ w₁ (pair a i) + c) * cornerRatio d i a * (s * sideSign p q i) =
      exp c * starProd d a * s * vertexSign p q a / pairProd d 0 := by
  have := pairProd_ne_zero hd (pair a i)
  simp only [exp_add, exp_pairLog hd h₀ h₁, cornerRatio, ← pairSign_mul_sideSign p q h]
  field_simp

/-- **Normalised potentials give the numbers of a tetrahedron.** In each side the number of an edge
is given by the potentials at its ends. -/
theorem exists_len (hd : ∀ a b, a ≠ b → d a b ≠ 0) (hsymm : ∀ a b, d a b = d b a) {p q : ℤ}
    {w₀ w₁ : ℂ} {c : Fin 4 → ℂ} {s : ℂ} (hs : s * s = 1)
    (hc : ∀ i a, a ≠ i → exp (pairLog w₀ w₁ (pair a i) + c a) *
      (cornerRatio d i a * (s * sideSign p q i)) = 1) :
    ∃ l : Fin 4 → Fin 4 → ℂ, (∀ a b, l a b = l b a) ∧ (∀ a, l a a = 0) ∧
      (∀ a b, a ≠ b → exp (2 * l a b) = d a b ^ 2) ∧
      w₀ = l 0 3 + l 1 2 - l 0 2 - l 1 3 ∧ w₁ = l 0 2 + l 1 3 - l 0 1 - l 2 3 ∧
      ∀ i a b, a ≠ b → a ≠ i → b ≠ i → l a b =
        -((pairLog w₀ w₁ (pair a i) + c a) + (pairLog w₀ w₁ (pair b i) + c b)) / 2 := by
  set M : Fin 3 → ℂ := pairLog w₀ w₁
  set l : Fin 4 → Fin 4 → ℂ := fun a b =>
    if a = b then 0 else -(M 0 + M 1 + M 2 - M (pair a b) + c a + c b) / 2
  have hl : ∀ i a b, a ≠ b → a ≠ i → b ≠ i →
      l a b = -((M (pair a i) + c a) + (M (pair b i) + c b)) / 2 := fun i a b hab hai hbi => by
    simp only [l, if_neg hab]
    rw [← pair_triangle M hab hai hbi]
    ring
  refine ⟨l, fun a b => ?_, fun a => if_pos rfl, fun a b hab => ?_, ?_, ?_, hl⟩
  · rcases eq_or_ne a b with rfl | h
    · rfl
    · have hp : pair a b = pair b a := by
        revert a b; decide
      simp only [l, if_neg h, if_neg h.symm, hp]
      ring
  · obtain ⟨i, hi⟩ : ∃ i, a ≠ i ∧ b ≠ i := by revert a b; decide
    have h1 := hc i a hi.1
    have h2 := hc i b hi.2
    have hs' : (s * sideSign p q i) * (s * sideSign p q i) = 1 := by
      linear_combination (sideSign p q i * sideSign p q i) * hs + sideSign_sq p q i
    set A := exp (M (pair a i) + c a)
    set B := exp (M (pair b i) + c b)
    have hAB : A * B * (cornerRatio d i a * cornerRatio d i b) = 1 := by
      calc A * B * (cornerRatio d i a * cornerRatio d i b)
          = A * B * (cornerRatio d i a * cornerRatio d i b) *
            ((s * sideSign p q i) * (s * sideSign p q i)) := by rw [hs', mul_one]
        _ = (A * (cornerRatio d i a * (s * sideSign p q i))) *
            (B * (cornerRatio d i b * (s * sideSign p q i))) := by ring
        _ = 1 := by rw [h1, h2, mul_one]
    rw [← cornerRatio_mul hd hsymm hab hi.1 hi.2, hl i a b hab hi.1 hi.2,
      mul_div_cancel₀ _ two_ne_zero, exp_neg, exp_add]
    exact inv_eq_of_mul_eq_one_right hAB
  · simp [l, M, pairLog, pair]
    ring
  · simp [l, M, pairLog, pair]
    ring

variable {ι : Type*} (G : ι → Fin 4 → ι → Fin 4 → Prop) (p q : ι → ℤ) (w₀ w₁ : ι → ℂ)
  {d : ι → Fin 4 → Fin 4 → ℂ}

/-- **Potentials give a decoration.** The numbers `c j a` are the potential of the vertex `a` in
the tetrahedron `j` and `g j` the sign of the tetrahedron. -/
theorem exists_lengths (hd : ∀ j a b, a ≠ b → d j a b ≠ 0) (hsymm : ∀ j a b, d j a b = d j b a)
    (h₀ : ∀ j, exp (w₀ j) = (-1) ^ p j * (d j 0 3 * d j 1 2 / (d j 0 2 * d j 1 3)))
    (h₁ : ∀ j, exp (w₁ j) = (-1) ^ q j * (d j 0 2 * d j 1 3 / (d j 0 1 * d j 2 3)))
    (hglue : ∀ j i j' i', G j i j' i' → ∀ k : Fin 3,
      cornerRatio (d j) i (i.succAbove k) = cornerRatio (d j') i' (i'.succAbove k))
    (c : ι → Fin 4 → ℂ) (hc : ∀ j i j' i', G j i j' i' → ∀ k : Fin 3,
      pairLog (w₀ j) (w₁ j) (pair (i.succAbove k) i) + c j (i.succAbove k) =
        pairLog (w₀ j') (w₁ j') (pair (i'.succAbove k) i') + c j' (i'.succAbove k))
    (g : ι → ℂ) (hg₂ : ∀ j, g j * g j = 1) (hg : ∀ j i j' i', G j i j' i' →
      g j * sideSign (p j) (q j) i = g j' * sideSign (p j') (q j') i') :
    ∃ l : ι → Fin 4 → Fin 4 → ℂ, (∀ j a b, l j a b = l j b a) ∧ (∀ j a, l j a a = 0) ∧
      (∀ j a b, a ≠ b → exp (2 * l j a b) = d j a b ^ 2) ∧
      (∀ j, w₀ j = l j 0 3 + l j 1 2 - l j 0 2 - l j 1 3) ∧
      (∀ j, w₁ j = l j 0 2 + l j 1 3 - l j 0 1 - l j 2 3) ∧
      ∀ j i j' i', G j i j' i' → ∀ k k' : Fin 3, k ≠ k' →
        l j (i.succAbove k) (i.succAbove k') = l j' (i'.succAbove k) (i'.succAbove k') := by
  set M : ι → Fin 3 → ℂ := fun j => pairLog (w₀ j) (w₁ j)
  set K : ι → Fin 4 → ℂ := fun j a =>
    exp (c j a) * starProd (d j) a * g j * vertexSign (p j) (q j) a / pairProd (d j) 0
  have hg0 : ∀ j, g j ≠ 0 := fun j h => by simpa [h] using hg₂ j
  have hK0 : ∀ j a, K j a ≠ 0 := fun j a => div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (exp_ne_zero _) (starProd_ne_zero (hd j) a)) (hg0 j)) (vertexSign_ne_zero _ _ a))
    (pairProd_ne_zero (hd j) 0)
  -- the quantity that is constant along the link of a vertex
  have hK : ∀ j i a, a ≠ i → exp (M j (pair a i) + c j a) * cornerRatio (d j) i a *
      (g j * sideSign (p j) (q j) i) = K j a := fun j i a h =>
    exp_mul_cornerRatio (hd j) (h₀ j) (h₁ j) (c j a) (g j) h
  set c' : ι → Fin 4 → ℂ := fun j a => c j a - log (K j a)
  have hc' : ∀ j i a, a ≠ i →
      exp (M j (pair a i) + c' j a) * (cornerRatio (d j) i a * (g j * sideSign (p j) (q j) i)) =
        1 := fun j i a h => by
    rw [show M j (pair a i) + c' j a = M j (pair a i) + c j a - log (K j a) by
      simp only [c']; ring, exp_sub, exp_log (hK0 j a), div_mul_eq_mul_div, ← mul_assoc, hK j i a h,
      div_self (hK0 j a)]
  choose l hls hl0 hlexp hlw₀ hlw₁ hl using fun j => exists_len (hd j) (hsymm j) (hg₂ j) (hc' j)
  refine ⟨l, hls, hl0, hlexp, hlw₀, hlw₁, fun j i j' i' hG k k' hk => ?_⟩
  have hne : ∀ (i : Fin 4) (k : Fin 3), i.succAbove k ≠ i := Fin.succAbove_ne
  rw [hl j i _ _ (fun h => hk (Fin.succAbove_right_injective h)) (hne i k) (hne i k'),
    hl j' i' _ _ (fun h => hk (Fin.succAbove_right_injective h)) (hne i' k) (hne i' k')]
  have e : ∀ k, M j (pair (i.succAbove k) i) + c' j (i.succAbove k) =
      M j' (pair (i'.succAbove k) i') + c' j' (i'.succAbove k) := fun k => by
    have h := hc j i j' i' hG k
    have hKe : K j (i.succAbove k) = K j' (i'.succAbove k) := by
      rw [← hK j i _ (hne i k), ← hK j' i' _ (hne i' k), hglue j i j' i' hG k, hg j i j' i' hG]
      simp only [M, h]
    simp only [c', hKe, M]
    linear_combination h
  rw [e k, e k']

/-- **A decoration gives potentials.** -/
theorem exists_potentials (hd : ∀ j a b, a ≠ b → d j a b ≠ 0)
    (h₀ : ∀ j, exp (w₀ j) = (-1) ^ p j * (d j 0 3 * d j 1 2 / (d j 0 2 * d j 1 3)))
    (h₁ : ∀ j, exp (w₁ j) = (-1) ^ q j * (d j 0 2 * d j 1 3 / (d j 0 1 * d j 2 3)))
    (hglue : ∀ j i j' i', G j i j' i' → ∀ k : Fin 3,
      cornerRatio (d j) i (i.succAbove k) = cornerRatio (d j') i' (i'.succAbove k))
    (l : ι → Fin 4 → Fin 4 → ℂ) (hls : ∀ j a b, l j a b = l j b a)
    (hexp : ∀ j a b, a ≠ b → exp (2 * l j a b) = d j a b ^ 2)
    (hw₀ : ∀ j, w₀ j = l j 0 3 + l j 1 2 - l j 0 2 - l j 1 3)
    (hw₁ : ∀ j, w₁ j = l j 0 2 + l j 1 3 - l j 0 1 - l j 2 3)
    (hl : ∀ j i j' i', G j i j' i' → ∀ k k' : Fin 3, k ≠ k' →
        l j (i.succAbove k) (i.succAbove k') = l j' (i'.succAbove k) (i'.succAbove k')) :
    ∃ (c : ι → Fin 4 → ℂ) (g : ι → ℂ), (∀ j, g j * g j = 1) ∧
      (∀ j i j' i', G j i j' i' → ∀ k : Fin 3,
        pairLog (w₀ j) (w₁ j) (pair (i.succAbove k) i) + c j (i.succAbove k) =
          pairLog (w₀ j') (w₁ j') (pair (i'.succAbove k) i') + c j' (i'.succAbove k)) ∧
      ∀ j i j' i', G j i j' i' →
        g j * sideSign (p j) (q j) i = g j' * sideSign (p j') (q j') i' := by
  set c : ι → Fin 4 → ℂ := fun j =>
    ![l j 2 3 - l j 0 2 - l j 0 3, l j 2 3 - l j 1 2 - l j 1 3,
      l j 0 1 - l j 0 2 - l j 1 2, l j 0 1 - l j 0 3 - l j 1 3]
  set t : ι → Fin 4 → Fin 4 → ℂ := fun j a b => exp (l j a b) / d j a b
  have ht : ∀ j a b, a ≠ b → t j a b * t j a b = 1 := fun j a b h => by
    rw [div_mul_div_comm, ← exp_add, ← two_mul, hexp j a b h, ← sq,
      div_self (pow_ne_zero 2 (hd j a b h))]
  set P : ι → Fin 4 → ℂ := fun j => sideProd (t j)
  have hP : ∀ j i, P j i = P j 1 * sideSign (p j) (q j) i := by
    intro j i
    have e0 : (-1 : ℂ) ^ p j = t j 0 3 * t j 1 2 * (t j 0 2 * t j 1 3) := by
      have h := h₀ j
      rw [hw₀ j, exp_sub, exp_sub, exp_add] at h
      have a1 : exp (l j 0 2) * exp (l j 0 2) = d j 0 2 * d j 0 2 := by
        rw [← exp_add, ← two_mul, hexp j 0 2 (by decide), sq]
      have a2 : exp (l j 1 3) * exp (l j 1 3) = d j 1 3 * d j 1 3 := by
        rw [← exp_add, ← two_mul, hexp j 1 3 (by decide), sq]
      simp only [t]
      field_simp [hd j 0 3 (by decide), hd j 1 2 (by decide), hd j 0 2 (by decide),
        hd j 1 3 (by decide), exp_ne_zero] at h ⊢
      apply mul_left_cancel₀ (mul_ne_zero (exp_ne_zero (l j 0 2)) (exp_ne_zero (l j 1 3)))
      linear_combination (-(d j 0 2 * d j 1 3)) * h -
        (exp (l j 0 3) * exp (l j 1 2) * (exp (l j 1 3) * exp (l j 1 3))) * a1 -
        (exp (l j 0 3) * exp (l j 1 2) * (d j 0 2 * d j 0 2)) * a2
    have e1 : (-1 : ℂ) ^ q j = t j 0 2 * t j 1 3 * (t j 0 1 * t j 2 3) := by
      have h := h₁ j
      rw [hw₁ j, exp_sub, exp_sub, exp_add] at h
      have a1 : exp (l j 0 1) * exp (l j 0 1) = d j 0 1 * d j 0 1 := by
        rw [← exp_add, ← two_mul, hexp j 0 1 (by decide), sq]
      have a2 : exp (l j 2 3) * exp (l j 2 3) = d j 2 3 * d j 2 3 := by
        rw [← exp_add, ← two_mul, hexp j 2 3 (by decide), sq]
      simp only [t]
      field_simp [hd j 0 1 (by decide), hd j 2 3 (by decide), hd j 0 2 (by decide),
        hd j 1 3 (by decide), exp_ne_zero] at h ⊢
      apply mul_left_cancel₀ (mul_ne_zero (exp_ne_zero (l j 0 1)) (exp_ne_zero (l j 2 3)))
      linear_combination (-(d j 0 1 * d j 2 3)) * h -
        (exp (l j 0 2) * exp (l j 1 3) * (exp (l j 2 3) * exp (l j 2 3))) * a1 -
        (exp (l j 0 2) * exp (l j 1 3) * (d j 0 1 * d j 0 1)) * a2
    have s02 := ht j 0 2 (by decide)
    have s03 := ht j 0 3 (by decide)
    have s23 := ht j 2 3 (by decide)
    have s13 := ht j 1 3 (by decide)
    fin_cases i
    · simp [P, sideProd, sideSign, e0]
      linear_combination (-(t j 1 2 * t j 1 3 * t j 2 3) * (t j 0 2 * t j 0 2)) * s03 -
        (t j 1 2 * t j 1 3 * t j 2 3) * s02
    · simp [P, sideSign]
    · simp [P, sideProd, sideSign, e1]
      linear_combination (-(t j 0 1 * t j 0 3 * t j 1 3) * (t j 2 3 * t j 2 3)) * s02 -
        (t j 0 1 * t j 0 3 * t j 1 3) * s23
    · simp [P, sideProd, sideSign, zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num), e0, e1]
      linear_combination (-(t j 0 1 * t j 0 2 * t j 1 2) *
        ((t j 0 2 * t j 0 2) * (t j 2 3 * t j 2 3) * (t j 1 3 * t j 1 3))) * s03 -
        (t j 0 1 * t j 0 2 * t j 1 2) * ((t j 2 3 * t j 2 3) * (t j 1 3 * t j 1 3)) * s02 -
        (t j 0 1 * t j 0 2 * t j 1 2) * (t j 1 3 * t j 1 3) * s23 -
        (t j 0 1 * t j 0 2 * t j 1 2) * s13
  refine ⟨c, fun j => P j 1, fun j => ?_, fun j i j' i' hG k => ?_, fun j i j' i' hG => ?_⟩
  · simp [P, sideProd]
    linear_combination (t j 0 3 * t j 0 3 * (t j 2 3 * t j 2 3)) * ht j 0 2 (by decide) +
      (t j 2 3 * t j 2 3) * ht j 0 3 (by decide) + ht j 2 3 (by decide)
  · have e : ∀ (j : ι) (i : Fin 4) (k : Fin 3),
        pairLog (w₀ j) (w₁ j) (pair (i.succAbove k) i) + c j (i.succAbove k) =
          l j (i.succAbove (k.succAbove 0)) (i.succAbove (k.succAbove 1)) -
            l j (i.succAbove k) (i.succAbove (k.succAbove 0)) -
            l j (i.succAbove k) (i.succAbove (k.succAbove 1)) := fun j i k => by
      fin_cases i <;> fin_cases k <;>
        simp [c, pairLog, pair, Fin.succAbove, hw₀ j, hw₁ j, hls j 1 0, hls j 2 0, hls j 3 0,
          hls j 2 1, hls j 3 1, hls j 3 2] <;> ring
    rw [e, e, hl j i j' i' hG _ _ (fun h => absurd (Fin.succAbove_right_injective h) (by decide)),
      hl j i j' i' hG k _ (Fin.succAbove_ne k 0).symm,
      hl j i j' i' hG k _ (Fin.succAbove_ne k 1).symm]
  · show P j 1 * _ = P j' 1 * _
    rw [← hP, ← hP]
    have e : ∀ j i, P j i = exp (l j (i.succAbove 0) (i.succAbove 1) +
        l j (i.succAbove 0) (i.succAbove 2) + l j (i.succAbove 1) (i.succAbove 2)) /
          sideProd (d j) i := fun j i => by
      fin_cases i <;> simp [P, t, sideProd, Fin.succAbove, exp_add] <;> ring
    rw [e, e, ← cornerRatio_prod (hd j), ← cornerRatio_prod (hd j'),
      hglue j i j' i' hG 0, hglue j i j' i' hG 1, hglue j i j' i' hG 2,
      hl j i j' i' hG 0 1 (by decide), hl j i j' i' hG 0 2 (by decide),
      hl j i j' i' hG 1 2 (by decide)]

/-- Walks along weighted steps, with the sum of their weights. -/
inductive Reach {X A : Type*} [AddCommGroup A] (step : X → X → A → Prop) : X → X → A → Prop
  | refl (x : X) : Reach step x x 0
  | tail {x y z : X} {s t : A} : Reach step x y s → step y z t → Reach step x z (s + t)

/-- Walks compose. -/
theorem Reach.trans {X A : Type*} [AddCommGroup A] {step : X → X → A → Prop} {x y z : X} {s t : A}
    (h : Reach step x y s) (h' : Reach step y z t) : Reach step x z (s + t) := by
  induction h' with
  | refl => rwa [add_zero]
  | tail _ hs ih => rw [← add_assoc]; exact ih.tail hs

/-- Walks can be reversed. -/
theorem Reach.symm {X A : Type*} [AddCommGroup A] {step : X → X → A → Prop}
    (hstep : ∀ x y s, step x y s → step y x (-s)) {x y : X} {s : A} (h : Reach step x y s) :
    Reach step y x (-s) := by
  induction h with
  | refl => rw [neg_zero]; exact .refl _
  | @tail _ z s t _ hs ih =>
    rw [neg_add_rev]
    have := (Reach.refl z).tail (hstep _ _ _ hs)
    rw [zero_add] at this
    exact this.trans ih

/-- If the weights along every closed walk add up to zero, they are differences of a potential. -/
theorem exists_potential {X A : Type*} [AddCommGroup A] (step : X → X → A → Prop)
    (hstep : ∀ x y s, step x y s → step y x (-s)) (h : ∀ x s, Reach step x x s → s = 0) :
    ∃ L : X → A, ∀ x y s, step x y s → L y - L x = s := by
  let S : Setoid X :=
    { r := fun x y => ∃ s, Reach step x y s
      iseqv := ⟨fun x => ⟨0, .refl x⟩, fun ⟨s, hs⟩ => ⟨-s, hs.symm hstep⟩,
        fun ⟨s, hs⟩ ⟨t, ht⟩ => ⟨s + t, hs.trans ht⟩⟩ }
  have hrep : ∀ x, ∃ s, Reach step (Quotient.out (Quotient.mk S x)) x s := fun x =>
    Quotient.mk_out (s := S) x
  choose L hL using hrep
  refine ⟨L, fun x y s hs => ?_⟩
  have hxy : Quotient.mk S x = Quotient.mk S y :=
    Quotient.sound ⟨0 + s, (Reach.refl x).tail hs⟩
  have hy := hL y
  rw [← hxy] at hy
  have := h _ _ ((hy.symm hstep).trans ((hL x).tail hs))
  rw [← sub_eq_zero, ← neg_eq_zero, ← this]
  abel

end StrongFlattening

end
