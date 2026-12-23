/-
The index of domains with twists at pairs of crossings.
-/
import Canon.Lemmas.FloerAnalysis.HAT.CodeGrading

/-!
# Twisted domains and their index

Let `(a j, b j)` be pairs of crossings of a code.  A twisted domain is constant on the regions,
vanishes at the basepoint and has, beside the boundary of a domain, the boundary
`w j * (a j - b j)` at every pair.  A domain of a code in which a lower circle is replaced by one
of its two resolutions is such a function, the pair being the ends of the first rung of the strip;
its index is the index sum corrected by `w j` for each end of a pair among the points of the two
generators.

The twisted index is additive up to the antisymmetric form of the pairs `(w j, excess j)`.  It
follows that the degree of a map between the two resolutions of one circle does not depend on the
term, and that on a square the degrees along the two sides have the same sum.

## Main results

* `FloerAnalysis.Gadget.twistedIndex_add`: additivity up to the form.
* `FloerAnalysis.Gadget.twistedIndex_eq_of_torsion_target`,
  `FloerAnalysis.Gadget.twistedIndex_eq_of_torsion_source`: two terms have one degree.
* `FloerAnalysis.Gadget.twistedIndex_square`: the two sides of a square have one degree.
-/

open Finset Function HeegaardFloer

namespace FloerAnalysis.Gadget

open CodeDarts (IsDartCode codeMap alternation cornerSum)

variable {m g : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {ι : Type*} [Fintype ι] {a b : ι → Fin m}
  {f h : Fin m × ZMod 4 → ℤ} {x y z : Finset (Fin m)} {v w : ι → ℤ}

/-- A function on corners whose boundary is that of a domain from `x` to `y` and `w j` times
`a j - b j` for every pair. -/
def IsTwisted (edge : Fin m × ZMod 4 → Fin m × ZMod 4) (P : Finset (Fin m × ZMod 4))
    (a b : ι → Fin m) (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) (w : ι → ℤ) : Prop :=
  (∀ d, f (faceNext edge d) = f d) ∧ (∀ d ∈ P, f d = 0) ∧
    ∀ p, alternation f p = (if p ∈ y then 1 else 0) - (if p ∈ x then 1 else 0) +
      ∑ j, w j * ((if p = a j then 1 else 0) - (if p = b j then 1 else 0))

/-- The number of ends of a pair among the points of a generator. -/
def endCount (a b : ι → Fin m) (x : Finset (Fin m)) (j : ι) : ℤ :=
  (if a j ∈ x then 1 else 0) + (if b j ∈ x then 1 else 0)

/-- The excess of a function at a pair: the difference of its corner sums at the two ends and
of the end counts of the two generators. -/
def excess (a b : ι → Fin m) (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) (j : ι) : ℤ :=
  cornerSum f (a j) - cornerSum f (b j) + endCount a b y j - endCount a b x j

/-- The index sum, corrected at the ends of the pairs. -/
noncomputable def twistedIndex (hc : IsDartCode edge circ) (a b : ι → Fin m)
    (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) (w : ι → ℤ) : ℤ :=
  DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) f +
    ∑ j, w j * (endCount a b x j + endCount a b y j)

/-- The antisymmetric form of the twists and the excesses. -/
def pairing (v η w θ : ι → ℤ) : ℤ :=
  ∑ j, (v j * θ j - w j * η j)

/-- A domain is twisted by zero. -/
theorem isTwisted_of_isDomain (hf : IsDomain edge P f x y) :
    IsTwisted edge P a b f x y (0 : ι → ℤ) :=
  ⟨hf.1, hf.2.1, fun p => by simpa [alternation] using hf.2.2 p⟩

/-- Without twist the twisted index is the index sum. -/
theorem twistedIndex_zero (hc : IsDartCode edge circ) (a b : ι → Fin m) :
    twistedIndex hc a b f x y (0 : ι → ℤ) =
      DartMap.indexSum (codeMap hc) (fun d => d.1 ∈ x) (fun d => d.1 ∈ y) f := by
  simp [twistedIndex]

theorem cornerSum_add (f h : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    cornerSum (f + h) p = cornerSum f p + cornerSum h p := by
  simp only [cornerSum, Pi.add_apply]
  ring

theorem alternation_add (f h : Fin m × ZMod 4 → ℤ) (p : Fin m) :
    alternation (f + h) p = alternation f p + alternation h p := by
  simp only [alternation, Pi.add_apply]
  ring

/-- The composition of twisted domains. -/
theorem IsTwisted.add (hf : IsTwisted edge P a b f x y v) (hh : IsTwisted edge P a b h y z w) :
    IsTwisted edge P a b (f + h) x z (v + w) := by
  refine ⟨fun d => by simp [hf.1, hh.1], fun d hd => by simp [hf.2.1 d hd, hh.2.1 d hd],
    fun p => ?_⟩
  rw [alternation_add, hf.2.2, hh.2.2]
  simp only [Pi.add_apply, add_mul, sum_add_distrib]
  ring

/-- The difference of two twisted domains between the same generators is periodic. -/
theorem IsTwisted.sub (hf : IsTwisted edge P a b f x y v) (hh : IsTwisted edge P a b h x y w) :
    IsTwisted edge P a b (f - h) ∅ ∅ (v - w) := by
  refine ⟨fun d => by simp [hf.1, hh.1], fun d hd => by simp [hf.2.1 d hd, hh.2.1 d hd],
    fun p => ?_⟩
  have e : alternation (f - h) p = alternation f p - alternation h p := by
    simp only [alternation, Pi.sub_apply]
    ring
  rw [e, hf.2.2, hh.2.2]
  simp only [notMem_empty, if_false, Pi.sub_apply, sub_mul, sum_sub_distrib]
  ring

/-- A periodic twisted domain starts and ends at any generator. -/
theorem IsTwisted.loop (hf : IsTwisted edge P a b f ∅ ∅ w) (x : Finset (Fin m)) :
    IsTwisted edge P a b f x x w :=
  ⟨hf.1, hf.2.1, fun p => by simpa using hf.2.2 p⟩

omit [Fintype ι] in
/-- The excess is additive. -/
theorem excess_add (f h : Fin m × ZMod 4 → ℤ) (x y z : Finset (Fin m)) (j : ι) :
    excess a b (f + h) x z j = excess a b f x y j + excess a b h y z j := by
  simp only [excess, cornerSum_add]
  ring

omit [Fintype ι] in
/-- The excess of a difference does not depend on the generators. -/
theorem excess_sub (f h : Fin m × ZMod 4 → ℤ) (x y z : Finset (Fin m)) (j : ι) :
    excess a b (f - h) z z j = excess a b f x y j - excess a b h x y j := by
  simp only [excess, cornerSum, Pi.sub_apply]
  ring

omit [Fintype ι] in
/-- The excess of a loop does not depend on its starting point. -/
theorem excess_self (f : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) :
    excess a b f x x = excess a b f y y := by
  funext j
  simp only [excess]
  ring

variable (hc : IsDartCode edge circ)

/-- **The twisted index is additive up to the form.** -/
theorem twistedIndex_add (hf : IsTwisted edge P a b f x y v)
    (hh : IsTwisted edge P a b h y z w) :
    twistedIndex hc a b (f + h) x z (v + w) =
      twistedIndex hc a b f x y v + twistedIndex hc a b h y z w +
        pairing v (excess a b f x y) w (excess a b h y z) := by
  classical
  have key := CodeDarts.sum_cornerSum_mul_alternation_comm hc hf.1 hh.1
  simp only [hf.2.2, hh.2.2, mul_add, mul_sub, mul_sum, sum_add_distrib, sum_sub_distrib] at key
  rw [sum_comm (γ := Fin m), sum_comm (γ := Fin m), sum_comm (γ := Fin m),
    sum_comm (γ := Fin m)] at key
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true] at key
  simp only [twistedIndex, pairing, excess, DartMap.indexSum, CodeDarts.sum_filter_fst_mem,
    sum_add_distrib, Pi.add_apply, add_mul, mul_add, mul_sub, sum_sub_distrib, mul_ite, mul_one,
    mul_zero]
  simp only [mul_comm (cornerSum h _) (v _), mul_comm (cornerSum f _) (w _)] at key
  linarith

/-- **Change of the starting point of a loop.** -/
theorem twistedIndex_loop (hf : IsTwisted edge P a b f x y v)
    (hh : IsTwisted edge P a b h ∅ ∅ w) :
    twistedIndex hc a b h x x w = twistedIndex hc a b h y y w +
      2 * pairing v (excess a b f x y) w (excess a b h x x) := by
  have e₁ := twistedIndex_add hc (hh.loop x) hf
  have e₂ := twistedIndex_add hc hf (hh.loop y)
  rw [add_comm h f, add_comm w v, e₂, excess_self h y x] at e₁
  have : pairing w (excess a b h x x) v (excess a b f x y) =
      -pairing v (excess a b f x y) w (excess a b h x x) := by
    rw [pairing, pairing, ← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  linarith

/-- The index of a twisted domain through that of another one with the same ends. -/
theorem twistedIndex_sub (hf : IsTwisted edge P a b f x y v)
    (hh : IsTwisted edge P a b h x y w) :
    twistedIndex hc a b f x y v = twistedIndex hc a b (f - h) x x (v - w) +
      twistedIndex hc a b h x y w +
        pairing (v - w) (excess a b (f - h) x x) w (excess a b h x y) := by
  have e := twistedIndex_add hc ((hf.sub hh).loop x) hh
  rwa [sub_add_cancel, sub_add_cancel] at e

/-! ### The degrees of terms across one pair -/

section Edge

variable {a b : Fin 1 → Fin m} {x x' y y' : Finset (Fin m)}
  {f f' s t : Fin m × ZMod 4 → ℤ} {v u : Fin 1 → ℤ}
  (hf : IsDomain edge P f x y) (hf' : IsDomain edge P f' x' y')
  (hηf : excess a b f x y 0 ^ 2 = 4) (hηf' : excess a b f' x' y' 0 ^ 2 = 4)
  (hs : IsTwisted edge P a b s x x' v) (hηs : excess a b s x x' 0 = 2 * v 0)
  (ht : IsTwisted edge P a b t y y' u) (hηt : excess a b t y y' 0 = -2 * u 0)

include hf hf' hηf hηf' hs hηs ht hηt

/-- **Two terms into a resolution with the periodic domains have one degree.**  Let `s` join the
sources and `t` the targets of the terms `f`, `f'`, each in its resolution.  If every periodic
twisted domain lives in the resolution of the targets and has index zero at the target, the
indices round the two ways agree. -/
theorem twistedIndex_eq_of_torsion_target
    (hper : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 1 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = -2 * c 0 ∧ twistedIndex hc a b q y' y' c = 0) :
    twistedIndex hc a b f x y 0 + twistedIndex hc a b t y y' u =
      twistedIndex hc a b s x x' v + twistedIndex hc a b f' x' y' 0 := by
  have h₁ := (isTwisted_of_isDomain (a := a) (b := b) hf).add ht
  have h₂ := hs.add (isTwisted_of_isDomain (a := a) (b := b) hf')
  obtain ⟨hη, htor⟩ := hper _ _ (h₂.sub h₁)
  rw [excess_self _ ∅ x] at hη
  have e₁ := twistedIndex_sub hc h₂ h₁
  rw [twistedIndex_loop hc h₁ (h₂.sub h₁), htor,
    twistedIndex_add hc (isTwisted_of_isDomain hf) ht,
    twistedIndex_add hc hs (isTwisted_of_isDomain hf')] at e₁
  have x₁ := excess_sub (a := a) (b := b) (s + f') (f + t) x y' x 0
  simp only [pairing, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply, Pi.sub_apply,
    excess_add s f' x x' y', excess_add f t x y y', hη, hηs, hηt] at e₁ x₁
  have h4 : 4 * v 0 = excess a b f x y 0 - excess a b f' x' y' 0 := by linarith
  have : 4 * (twistedIndex hc a b f x y 0 + twistedIndex hc a b t y y' u) =
      4 * (twistedIndex hc a b s x x' v + twistedIndex hc a b f' x' y' 0) := by
    linear_combination -4 * e₁ + (excess a b f x y 0 + excess a b f' x' y' 0) * h4 +
      hηf - hηf'
  linarith

/-- **Two terms out of a resolution with the periodic domains have one degree.** -/
theorem twistedIndex_eq_of_torsion_source
    (hper : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 1 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      excess a b q ∅ ∅ 0 = 2 * c 0 ∧ twistedIndex hc a b q x x c = 0) :
    twistedIndex hc a b f x y 0 + twistedIndex hc a b t y y' u =
      twistedIndex hc a b s x x' v + twistedIndex hc a b f' x' y' 0 := by
  have h₁ := (isTwisted_of_isDomain (a := a) (b := b) hf).add ht
  have h₂ := hs.add (isTwisted_of_isDomain (a := a) (b := b) hf')
  obtain ⟨hη, htor⟩ := hper _ _ (h₂.sub h₁)
  rw [excess_self _ ∅ x] at hη
  have e₁ := twistedIndex_sub hc h₂ h₁
  rw [htor, twistedIndex_add hc (isTwisted_of_isDomain hf) ht,
    twistedIndex_add hc hs (isTwisted_of_isDomain hf')] at e₁
  have x₁ := excess_sub (a := a) (b := b) (s + f') (f + t) x y' x 0
  simp only [pairing, Fin.sum_univ_one, Pi.add_apply, Pi.zero_apply, Pi.sub_apply,
    excess_add s f' x x' y', excess_add f t x y y', hη, hηs, hηt] at e₁ x₁
  have h4 : 4 * u 0 = excess a b f x y 0 - excess a b f' x' y' 0 := by linarith
  have : 4 * (twistedIndex hc a b f x y 0 + twistedIndex hc a b t y y' u) =
      4 * (twistedIndex hc a b s x x' v + twistedIndex hc a b f' x' y' 0) := by
    linear_combination -4 * e₁ +
      (excess a b f x y 0 + excess a b f' x' y' 0 + 4 * (v 0 - u 0)) * h4 + hηf - hηf'
  linarith

end Edge

/-! ### The degrees along the two sides of a square -/

/-- The twisted index of a sum of loops. -/
theorem twistedIndex_loop_add (q r : Fin m × ZMod 4 → ℤ) (x : Finset (Fin m)) (v w : ι → ℤ) :
    twistedIndex hc a b (q + r) x x (v + w) =
      twistedIndex hc a b q x x v + twistedIndex hc a b r x x w := by
  simp only [twistedIndex, DartMap.indexSum, Pi.add_apply, sum_add_distrib, add_mul]
  ring

/-- The twisted index of a multiple. -/
theorem twistedIndex_smul (k : ℤ) (q : Fin m × ZMod 4 → ℤ) (x y : Finset (Fin m)) (w : ι → ℤ) :
    twistedIndex hc a b (k • q) x y (k • w) = k * twistedIndex hc a b q x y w := by
  simp only [twistedIndex, DartMap.indexSum, Pi.smul_apply, smul_eq_mul, ← mul_sum, mul_assoc]
  ring

omit [Fintype ι] in
/-- The excess of a multiple of a loop. -/
theorem excess_smul (k : ℤ) (q : Fin m × ZMod 4 → ℤ) (x : Finset (Fin m)) (j : ι) :
    excess a b (k • q) x x j = k * excess a b q x x j := by
  simp only [excess, cornerSum, Pi.smul_apply, smul_eq_mul]
  ring

section Square

variable {a b : Fin 2 → Fin m} {x x' y y' u u' z z' : Finset (Fin m)}
  {f f' j j' g₁ g' s t : Fin m × ZMod 4 → ℤ} {vf vf' vj vj' vg vg' vs vt : Fin 2 → ℤ}

/-- **The two sides of a square have one degree.**  The pair `0` is crossed by `f` and by `g'`,
the pair `1` by `f'` and by `g₁`; `j`, `j'` join terms at the middle vertices and `s`, `t` at the
two others.  A multiple of every periodic twisted domain is a sum of periodic domains of the
middle vertices, of index zero at their points. -/
theorem twistedIndex_square
    (hf : IsTwisted edge P a b f x y vf) (hj : IsTwisted edge P a b j y y' vj)
    (hg : IsTwisted edge P a b g₁ y' z vg) (ht : IsTwisted edge P a b t z z' vt)
    (hs : IsTwisted edge P a b s x x' vs) (hf' : IsTwisted edge P a b f' x' u vf')
    (hj' : IsTwisted edge P a b j' u u' vj') (hg' : IsTwisted edge P a b g' u' z' vg')
    (hf₀ : vf 0 = 0 ∧ excess a b f x y 0 ^ 2 = 4) (hf₁ : excess a b f x y 1 = 2 * vf 1)
    (hj₀ : excess a b j y y' 0 = -2 * vj 0) (hj₁ : excess a b j y y' 1 = 2 * vj 1)
    (hg₀ : excess a b g₁ y' z 0 = -2 * vg 0) (hg₁ : vg 1 = 0 ∧ excess a b g₁ y' z 1 ^ 2 = 4)
    (ht₀ : excess a b t z z' 0 = -2 * vt 0) (ht₁ : excess a b t z z' 1 = -2 * vt 1)
    (hs₀ : excess a b s x x' 0 = 2 * vs 0) (hs₁ : excess a b s x x' 1 = 2 * vs 1)
    (hf'₀ : excess a b f' x' u 0 = 2 * vf' 0) (hf'₁ : vf' 1 = 0 ∧ excess a b f' x' u 1 ^ 2 = 4)
    (hj'₀ : excess a b j' u u' 0 = 2 * vj' 0) (hj'₁ : excess a b j' u u' 1 = -2 * vj' 1)
    (hg'₀ : vg' 0 = 0 ∧ excess a b g' u' z' 0 ^ 2 = 4)
    (hg'₁ : excess a b g' u' z' 1 = -2 * vg' 1)
    (hper : ∀ (q : Fin m × ZMod 4 → ℤ) (c : Fin 2 → ℤ), IsTwisted edge P a b q ∅ ∅ c →
      ∃ (k : ℤ) (q₁ q₂ : Fin m × ZMod 4 → ℤ) (c₁ c₂ : Fin 2 → ℤ), k ≠ 0 ∧
        k • q = q₁ + q₂ ∧ k • c = c₁ + c₂ ∧
        IsTwisted edge P a b q₁ ∅ ∅ c₁ ∧ IsTwisted edge P a b q₂ ∅ ∅ c₂ ∧
        excess a b q₁ ∅ ∅ 0 = -2 * c₁ 0 ∧ excess a b q₁ ∅ ∅ 1 = 2 * c₁ 1 ∧
        twistedIndex hc a b q₁ y' y' c₁ = 0 ∧
        excess a b q₂ ∅ ∅ 0 = 2 * c₂ 0 ∧ excess a b q₂ ∅ ∅ 1 = -2 * c₂ 1 ∧
        twistedIndex hc a b q₂ u' u' c₂ = 0) :
    twistedIndex hc a b f x y vf + twistedIndex hc a b j y y' vj +
        twistedIndex hc a b g₁ y' z vg + twistedIndex hc a b t z z' vt =
      twistedIndex hc a b s x x' vs + twistedIndex hc a b f' x' u vf' +
        twistedIndex hc a b j' u u' vj' + twistedIndex hc a b g' u' z' vg' := by
  have p₁ := hf.add hj
  have h₁ := (p₁.add hg).add ht
  have p₂ := (hs.add hf').add hj'
  have h₂ := p₂.add hg'
  obtain ⟨k, q₁, q₂, c₁, c₂, hk, hq, hw, hq₁, hq₂, a₁, b₁, i₁, a₂, b₂, i₂⟩ :=
    hper _ _ (h₁.sub h₂)
  rw [excess_self _ ∅ x] at a₁ b₁ a₂ b₂
  have e := twistedIndex_sub hc h₁ h₂
  have el := twistedIndex_smul hc (a := a) (b := b) k
    (f + j + g₁ + t - (s + f' + j' + g')) x x (vf + vj + vg + vt - (vs + vf' + vj' + vg'))
  have hη : ∀ i, k * excess a b (f + j + g₁ + t - (s + f' + j' + g')) x x i =
      excess a b q₁ x x i + excess a b q₂ x x i := fun i => by
    rw [← excess_smul, hq, excess_add q₁ q₂ x x x]
  rw [hq, hw, twistedIndex_loop_add, twistedIndex_loop hc p₁ hq₁, i₁,
    twistedIndex_loop hc p₂ hq₂, i₂] at el
  rw [twistedIndex_add hc (p₁.add hg) ht, twistedIndex_add hc p₁ hg, twistedIndex_add hc hf hj,
    twistedIndex_add hc p₂ hg', twistedIndex_add hc (hs.add hf') hj',
    twistedIndex_add hc hs hf'] at e
  have hL := twistedIndex_loop hc (hq₁.loop x) hq₂
  have hw0 := congrFun hw 0
  have hw1 := congrFun hw 1
  have hη0 := hη 0
  have hη1 := hη 1
  simp only [pairing, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    excess_sub (f + j + g₁ + t) (s + f' + j' + g') x z' x,
    excess_add (f + j + g₁) t x z z', excess_add (f + j) g₁ x y' z, excess_add f j x y y',
    excess_add (s + f' + j') g' x u' z', excess_add (s + f') j' x u u', excess_add s f' x x' u,
    hf₀.1, hf₁, hj₀, hj₁, hg₀, hg₁.1, ht₀, ht₁, hs₀, hs₁, hf'₀, hf'₁.1, hj'₀, hj'₁, hg'₀.1,
    hg'₁, a₁, b₁, a₂, b₂] at e el hL hw0 hw1 hη0 hη1
  set F := excess a b f x y 0
  set G := excess a b g₁ y' z 1
  set F' := excess a b f' x' u 1
  set G' := excess a b g' u' z' 0
  have ha₁ : 4 * c₁ 0 = k * (2 * (vj 0 + vg 0 + vt 0 - (vs 0 + vf' 0 + vj' 0)) -
      (F - 2 * vj 0 - 2 * vg 0 - 2 * vt 0 - (2 * vs 0 + 2 * vf' 0 + 2 * vj' 0 + G'))) := by
    linarith
  have ha₂ : 4 * c₁ 1 = k * (2 * (vf 1 + vj 1 + vt 1 - (vs 1 + vj' 1 + vg' 1)) +
      (2 * vf 1 + 2 * vj 1 + G - 2 * vt 1 - (2 * vs 1 + F' - 2 * vj' 1 - 2 * vg' 1))) := by
    linarith
  have hb₁ : 4 * c₂ 0 = k * (2 * (vj 0 + vg 0 + vt 0 - (vs 0 + vf' 0 + vj' 0)) +
      (F - 2 * vj 0 - 2 * vg 0 - 2 * vt 0 - (2 * vs 0 + 2 * vf' 0 + 2 * vj' 0 + G'))) := by
    linarith
  have hb₂ : 4 * c₂ 1 = k * (2 * (vf 1 + vj 1 + vt 1 - (vs 1 + vj' 1 + vg' 1)) -
      (2 * vf 1 + 2 * vj 1 + G - 2 * vt 1 - (2 * vs 1 + F' - 2 * vj' 1 - 2 * vg' 1))) := by
    linarith
  -- the periodic domains of the two middle vertices pair to zero
  have hk2 : k ^ 2 ≠ 0 := pow_ne_zero 2 hk
  have hsq : (4 * (vj 0 + vg 0 + vt 0 - (vs 0 + vf' 0 + vj' 0)) ^ 2 -
      (F - 2 * vj 0 - 2 * vg 0 - 2 * vt 0 - (2 * vs 0 + 2 * vf' 0 + 2 * vj' 0 + G')) ^ 2) -
      (4 * (vf 1 + vj 1 + vt 1 - (vs 1 + vj' 1 + vg' 1)) ^ 2 -
      (2 * vf 1 + 2 * vj 1 + G - 2 * vt 1 - (2 * vs 1 + F' - 2 * vj' 1 - 2 * vg' 1)) ^ 2) = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hk2
    have hp : 4 * c₁ 0 * (4 * c₂ 0) - 4 * c₁ 1 * (4 * c₂ 1) = 0 := by linear_combination -2 * hL
    rw [ha₁, hb₁, ha₂, hb₂] at hp
    linear_combination hp
  have h4 : 4 * k ≠ 0 := by simpa using hk
  refine mul_left_cancel₀ h4 ?_
  linear_combination 4 * k * e - 4 * el - 2 * F * ha₁ - (8 * vs 1 + 2 * F') * hb₂ - k * hsq +
    k * (hf₀.2 - hg'₀.2) + k * (hg₁.2 - hf'₁.2)

end Square

end FloerAnalysis.Gadget
