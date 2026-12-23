import Canon.Braid.Closure
import Canon.Braid.ExponentSum
import Canon.Hecke.BraidHom
import Canon.Hecke.MarkovTrace
import Canon.Hecke.Star
import Canon.Hecke.TraceRadical
import Canon.Homfly.Invariant
import Canon.Lemmas.Hecke.Bead.MarkovWeight
import Canon.Lemmas.Hecke.SkeinDescent
import Canon.Lemmas.Hecke.Tower
import Canon.Lemmas.Hecke.TraceRadical
import Canon.Lemmas.Homfly.ClosureInvariant
import Canon.Skein.Hecke.MarkovTrace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.LinearCombination

/-!
# Tests for the radical of the trace `tr_{N,K}` on the Hecke tower

For `q ≠ -1` it is the radical of the one Markov trace of weight `η_{N,K}`.  At `N = 1` that trace
is the character `g ↦ q`, so the radical contains `g - q`; at `N = 2`, `K = 1` it is the character
`g ↦ -1`, so the radical contains `g + 1`; at `N = 2`, `K = 2` the element `e - 1/2` has trace
zero and is not in the radical, and the unit never is.  The radical is a two-sided ideal and the
null space of the Gelfand–Naimark–Segal construction, and at `q = exp (2πi / ℓ)` the null space
of `x ↦ tr (x* x)`.

The definition of the source is given back: at its parameters a combination of braids is in the
radical exactly when its products with all braids close in the 3-sphere to combinations of links
whose framed HOMFLY-PT values add up to zero.
-/

namespace HeckeAlgebraB.TraceRadicalSanity

open scoped Manifold Real

variable {q : ℂ} {N n : ℕ}

/-- At `N = 1` the weight is `0` and the radical is the kernel of the character `g ↦ q`. -/
theorem mem_traceRadical_one (hq : 1 + q ≠ 0) (x : HeckeAlgebraB ℂ (q - 1) q n) :
    x ∈ traceRadical q 1 n ↔ character (q - 1) q q (by ring) n x = 0 := by
  rw [mem_traceRadical_iff hq (isMarkovTrace_limitCharacter q (by ring))
    (by rw [limitCharacter_idem]; simp)]
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · simpa [limitCharacter_toLimit] using h 1
  · simp [limitCharacter_toLimit, h]

/-- At `N = 1` the radical contains `g - q`. -/
theorem T_sub_mem_traceRadical (hq : 1 + q ≠ 0) (i : Fin (n - 1)) :
    T (q - 1) q i - q • 1 ∈ traceRadical q 1 n := by
  rw [mem_traceRadical_one hq]
  simp [character_T]

/-- At `N = 2`, `K = 1`, that is for `q` a primitive cube root of unity, the radical contains
`g + 1`: every generator acts as `-1` in the quotient. -/
theorem T_add_one_mem_traceRadical (h3 : q ^ 3 = 1) (h1 : q ≠ 1) (i : Fin (n - 1)) :
    T (q - 1) q i + 1 ∈ traceRadical q 2 n := by
  have hq : 1 + q ≠ 0 := fun h => by
    rw [eq_neg_of_add_eq_zero_right h] at h3
    norm_num at h3
  have hd : (1 + q) * (1 - q ^ 2) ≠ 0 := by
    refine mul_ne_zero hq fun h => h1 ?_
    linear_combination h3 + q * h
  have hw : (1 + q)⁻¹ * (q - -1) = (q - q ^ 2) / ((1 + q) * (1 - q ^ 2)) := by
    rw [eq_div_iff hd]
    field_simp
    linear_combination -h3
  rw [mem_traceRadical_iff hq (isMarkovTrace_limitCharacter (-1) (by ring))
    (by rw [limitCharacter_idem]; exact hw)]
  intro y
  simp [limitCharacter_toLimit, character_T]

/-- The unit is not in the radical, also on one strand. -/
theorem one_notMem_traceRadical (hq : 1 + q ≠ 0) :
    (1 : HeckeAlgebraB ℂ (q - 1) q n) ∉ traceRadical q N n := fun h => by
  obtain ⟨tr, ⟨htr, hw⟩, -⟩ :=
    existsUnique_isMarkovTrace_weight hq ((q - q ^ N) / ((1 + q) * (1 - q ^ N)))
  have h1 := h tr htr hw 1
  rw [mul_one, map_one, htr.1] at h1
  exact one_ne_zero h1

/-- At `N = 2`, `K = 2`, that is at `q = i`, the element `e - 1/2` on two strands has trace zero
and is not in the radical. -/
theorem idem_sub_half_notMem_traceRadical :
    (∀ tr : Limit ℂ (Complex.I - 1) Complex.I →ₗ[ℂ] ℂ, IsMarkovTrace Complex.I tr →
      tr (toLimit (Complex.I - 1) Complex.I 2 (idem Complex.I 0)) =
          (Complex.I - Complex.I ^ 2) / ((1 + Complex.I) * (1 - Complex.I ^ 2)) →
        tr (toLimit (Complex.I - 1) Complex.I 2 (idem Complex.I 0 - (1 / 2 : ℂ) • 1)) = 0) ∧
      idem Complex.I (0 : Fin (2 - 1)) - (1 / 2 : ℂ) • 1 ∉ traceRadical Complex.I 2 2 := by
  have hq : 1 + Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  have hη : (Complex.I - Complex.I ^ 2) / ((1 + Complex.I) * (1 - Complex.I ^ 2)) =
      (1 / 2 : ℂ) := by
    rw [Complex.I_sq]
    field_simp
    ring
  refine ⟨fun tr htr hw => ?_, fun h => ?_⟩
  · rw [map_sub, map_smul, map_one, map_sub, map_smul, hw, hη, htr.1]
    simp
  · obtain ⟨tr, ⟨htr, hw⟩, -⟩ := existsUnique_isMarkovTrace_weight hq
      ((Complex.I - Complex.I ^ 2) / ((1 + Complex.I) * (1 - Complex.I ^ 2)))
    have h1 := h tr htr hw (idem Complex.I 0)
    rw [sub_mul, smul_mul_assoc, one_mul, idem_mul_idem_self hq, map_sub, map_smul, map_sub,
      map_smul, hw, hη] at h1
    norm_num at h1

/-- The radical is a right ideal. -/
theorem mul_mem_traceRadical_right (x z : HeckeAlgebraB ℂ (q - 1) q n)
    (hx : x ∈ traceRadical q N n) : x * z ∈ traceRadical q N n := fun tr h h' y => by
  rw [mul_assoc]
  exact hx tr h h' (z * y)

/-- The radical is a left ideal. -/
theorem mul_mem_traceRadical_left (x z : HeckeAlgebraB ℂ (q - 1) q n)
    (hx : x ∈ traceRadical q N n) : z * x ∈ traceRadical q N n := fun tr h h' y => by
  rw [mul_assoc, map_mul, h.2.1, ← map_mul, mul_assoc]
  exact hx tr h h' (y * z)

/-- An element that is in the radical on more strands is in the radical. -/
theorem mem_traceRadical_of_incl {m : ℕ} (hm : n ≤ m) {x : HeckeAlgebraB ℂ (q - 1) q n}
    (hx : incl (q - 1) q hm x ∈ traceRadical q N m) : x ∈ traceRadical q N n :=
  fun tr htr hw y => by
    have h := hx tr htr hw (incl (q - 1) q hm y)
    rwa [← map_mul, toLimit_incl] at h

/-- The radical is the null space `{x | tr (y x) = 0 for all y}` of the Gelfand–Naimark–Segal
construction for the Markov trace of weight `η_{N,K}`. -/
theorem mem_traceRadical_iff_mem_gnsIdeal (hq : 1 + q ≠ 0) {tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ}
    (htr : IsMarkovTrace q tr)
    (hw : tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)))
    (x : HeckeAlgebraB ℂ (q - 1) q n) :
    x ∈ traceRadical q N n ↔ x ∈ gnsIdeal (tr.comp (toLimit (q - 1) q n).toLinearMap) := by
  rw [mem_traceRadical_iff hq htr hw]
  refine ⟨fun h c => ?_, fun h y => ?_⟩
  · rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, htr.2.1, ← map_mul]
    exact h c
  · have h1 := h y
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, htr.2.1, ← map_mul] at h1
    exact h1

/-- A real polynomial `t * a + t ^ 2 * c` that is nowhere negative, with `c ≥ 0`, has `a = 0`. -/
theorem eq_zero_of_nonneg_quadratic {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ t * a + t ^ 2 * c) : a = 0 := by
  have h1 := h (-a / (c + 1))
  have h2 : -a / (c + 1) * a + (-a / (c + 1)) ^ 2 * c = -(a / (c + 1)) ^ 2 := by
    field_simp
    ring
  rw [h2, neg_nonneg] at h1
  have h3 : a / (c + 1) = 0 := pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))
  rcases div_eq_zero_iff.1 h3 with h4 | h4
  · exact h4
  · linarith

/-- When the Markov trace of weight `η_{N,K}` is positive for a star structure of a stage, the
radical is the null space `{x | tr (x* x) = 0}`. -/
theorem mem_traceRadical_iff_star_mul_self (hq : 1 + q ≠ 0)
    {s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n} (hs : IsStarStructure q s)
    {Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ} (htr : IsMarkovTrace q Tr)
    (hw : Tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ N) / ((1 + q) * (1 - q ^ N)))
    (hpos : ∀ z, 0 ≤ (Tr (toLimit (q - 1) q n (s z * z))).re ∧
      (Tr (toLimit (q - 1) q n (s z * z))).im = 0)
    (x : HeckeAlgebraB ℂ (q - 1) q n) :
    x ∈ traceRadical q N n ↔ Tr (toLimit (q - 1) q n (s x * x)) = 0 := by
  obtain ⟨hadd, hsmul, -, hinv, -⟩ := hs
  rw [mem_traceRadical_iff hq htr hw]
  refine ⟨fun h => ?_, fun h y => ?_⟩
  · rw [map_mul, htr.2.1, ← map_mul]
    exact h (s x)
  · set φ : HeckeAlgebraB ℂ (q - 1) q n → ℂ := fun u => Tr (toLimit (q - 1) q n u) with hφ
    have hexp : ∀ (c : ℂ) (z : HeckeAlgebraB ℂ (q - 1) q n),
        φ (s (x + c • z) * (x + c • z)) =
          c * φ (s x * z) + (starRingEnd ℂ) c * φ (s z * x) +
            (starRingEnd ℂ) c * c * φ (s z * z) := by
      intro c z
      simp only [hφ, hadd, hsmul, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add,
        map_smul, smul_eq_mul, h]
      ring
    have key : ∀ (w : ℂ) (z : HeckeAlgebraB ℂ (q - 1) q n),
        w * φ (s x * z) + (starRingEnd ℂ) w * φ (s z * x) = 0 := by
      intro w z
      set A := w * φ (s x * z) + (starRingEnd ℂ) w * φ (s z * x) with hA
      set C := (starRingEnd ℂ) w * w * φ (s z * z) with hC
      have hC' : 0 ≤ C.re ∧ C.im = 0 := by
        rw [hC, ← Complex.normSq_eq_conj_mul_self, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
        exact ⟨mul_nonneg (Complex.normSq_nonneg w) (hpos z).1,
          mul_eq_zero_of_right _ (hpos z).2⟩
      have ht : ∀ t : ℝ, 0 ≤ t * A.re + t ^ 2 * C.re ∧ t * A.im + t ^ 2 * C.im = 0 := by
        intro t
        have h1 : φ (s (x + ((t : ℂ) * w) • z) * (x + ((t : ℂ) * w) • z)) =
            (t : ℂ) * A + ((t ^ 2 : ℝ) : ℂ) * C := by
          rw [hexp, hA, hC, map_mul, Complex.conj_ofReal]
          push_cast
          ring
        have h2 := hpos (x + ((t : ℂ) * w) • z)
        simp only [hφ] at h1
        rw [h1, Complex.add_re, Complex.add_im, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
          Complex.im_ofReal_mul, Complex.im_ofReal_mul] at h2
        exact h2
      refine Complex.ext (eq_zero_of_nonneg_quadratic hC'.1 fun t => (ht t).1) ?_
      have h1 := (ht 1).2
      rw [hC'.2] at h1
      simpa using h1
    have h1 := key 1 (s y)
    have h2 := key Complex.I (s y)
    rw [map_one] at h1
    rw [Complex.conj_I] at h2
    have h3 : φ (s (s y) * x) = 0 := by
      linear_combination (1 / 2 : ℂ) * h1 + (Complex.I / 2) * h2 +
        (-(φ (s x * s y)) / 2 + φ (s (s y) * x) / 2) * Complex.I_mul_I
    rw [hinv y] at h3
    rw [map_mul, htr.2.1, ← map_mul]
    exact h3

/-- The source's value: at `q = exp (2πi / ℓ)` the radical is the null space of
`x ↦ tr (x* x)` of the Markov trace of weight `(q - q^k) / ((1 + q) (1 - q^k))`. -/
theorem traceRadical_eq_nullSpace (k ℓ : ℕ) (hk : 2 ≤ k) (hkl : k < ℓ) :
    let q : ℂ := Complex.exp (2 * π * Complex.I / ℓ)
    ∃ Tr : Limit ℂ (q - 1) q →ₗ[ℂ] ℂ, IsMarkovTrace q Tr ∧
      Tr (toLimit (q - 1) q 2 (idem q 0)) = (q - q ^ k) / ((1 + q) * (1 - q ^ k)) ∧
      ∀ n, ∃ s : HeckeAlgebraB ℂ (q - 1) q n → HeckeAlgebraB ℂ (q - 1) q n,
        IsStarStructure q s ∧
          ∀ x, x ∈ traceRadical q k n ↔ Tr (toLimit (q - 1) q n (s x * x)) = 0 := by
  intro q
  have : NeZero ℓ := ⟨by omega⟩
  have hl : 3 ≤ ℓ := by omega
  have hk1 : 1 ≤ k := by omega
  have hq : q = Bead.root ℓ := Bead.exp_eq_root
  clear_value q
  subst hq
  obtain ⟨Tr, ⟨htr, hw⟩, -⟩ := Bead.existsUnique_markovTrace (k := k) hl hk1 hkl
  have hone := Bead.one_add_root_ne_zero (l := ℓ) hl
  have hη := htr.apply_mul_idem hw
  refine ⟨Tr, htr, hw, fun n => ⟨Bead.conjStar hl n, ⟨starAnti_add hone _, starAnti_smul hone _,
    starAnti_mul hone _, starAnti_starAnti hone _, starAnti_idem hone _⟩, fun x => ?_⟩⟩
  rw [map_mul, Bead.null_iff hl hk1 hkl htr.1 htr.2.1 hη x,
    ← Bead.radical_iff hl hk1 hkl htr.1 htr.2.1 hη x, mem_traceRadical_iff hone htr hw]
  simp only [← map_mul]

/-- The change of normalisation from braids with skein variable `s - s⁻¹` to the tower with
parameter `q = s ^ 2`: the class of a crossing goes to `s⁻¹` times the generator. -/
noncomputable def rescale (s : ℂˣ) (n : ℕ) :
    HeckeAlgebraB ℂ ((s : ℂ) - (s : ℂ)⁻¹) 1 n →ₐ[ℂ]
      HeckeAlgebraB ℂ ((s : ℂ) ^ 2 - 1) ((s : ℂ) ^ 2) n :=
  lift _ _ (fun i => (s : ℂ)⁻¹ • T ((s : ℂ) ^ 2 - 1) ((s : ℂ) ^ 2) i)
    (fun i => by
      have hs : (s : ℂ) ≠ 0 := s.ne_zero
      rw [smul_mul_smul_comm, T_mul_self, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one]
      match_scalars <;> field_simp)
    (fun i j h => by simp only [smul_mul_assoc, mul_smul_comm, T_braid _ _ i j h])
    (fun i j h => by simp only [smul_mul_assoc, mul_smul_comm, T_comm _ _ i j h])

/-- The change of normalisation on a generator. -/
theorem rescale_T (s : ℂˣ) (i : Fin (n - 1)) :
    rescale s n (T _ _ i) = (s : ℂ)⁻¹ • T ((s : ℂ) ^ 2 - 1) ((s : ℂ) ^ 2) i :=
  lift_T _ _ _ _ _ _ i

/-- The change of normalisation commutes with the maps of the towers. -/
theorem rescale_incl (s : ℂˣ) {m : ℕ} (h : n ≤ m)
    (x : HeckeAlgebraB ℂ ((s : ℂ) - (s : ℂ)⁻¹) 1 n) :
    rescale s m (incl _ _ h x) = incl _ _ h (rescale s n x) := by
  have e : (rescale s m).comp (incl _ _ h) = (incl _ _ h).comp (rescale s n) :=
    algHom_ext _ _ fun i => by simp [incl_T, rescale_T]
  exact congrArg (fun f => f x) e

/-- Every element is a change of normalisation. -/
theorem rescale_surjective (s : ℂˣ) (n : ℕ) : Function.Surjective (rescale s n) := fun x => by
  induction x using induction_on with
  | scalar r => exact ⟨algebraMap _ _ r, AlgHom.commutes _ r⟩
  | gen i =>
    refine ⟨(s : ℂ) • T _ _ i, ?_⟩
    rw [map_smul, rescale_T, smul_smul, mul_inv_cancel₀ s.ne_zero, one_smul]
  | add x y hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hx, hy
    exact ⟨a + b, map_add _ a b⟩
  | mul x y hx hy =>
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := hx, hy
    exact ⟨a * b, map_mul _ a b⟩

/-- **The source's definition is given back.**  For `s ^ 2 = q` and framing variable
`v = s ^ (-N)` a combination of braids, read with crossings `s⁻¹ g`, is in the radical exactly
when for every braid `β` the closures in the 3-sphere of its products with `β`, with the
blackboard framing, have framed HOMFLY-PT values `v ^ (-e) P` adding up to zero. -/
theorem mem_traceRadical_iff_closure [Invertible (1 : ℂ)] (s v : ℂˣ) (hq : 1 + (s : ℂ) ^ 2 ≠ 0)
    (hq1 : (s : ℂ) ^ 2 ≠ 1) (hN : ((s : ℂ) ^ 2) ^ N ≠ 1) (hv : (v : ℂ) = ((s : ℂ) ^ N)⁻¹)
    (P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → ℂ)
    (hP : Homfly.IsHomflyPolynomial v⁻¹ ((s : ℂ) - (s : ℂ)⁻¹) P) (hn : 1 ≤ n)
    (c : Braid.BraidGroup n →₀ ℂ) (size : Braid.BraidGroup n → ℕ)
    (L : ∀ γ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (size γ).succ)
    (hL : ∀ γ, Braid.IsClosure γ (L γ)) :
    rescale s n (c.sum fun α r => r • braidHom ((s : ℂ) - (s : ℂ)⁻¹) 1 n α) ∈
        traceRadical ((s : ℂ) ^ 2) N n ↔
      ∀ β, (c.sum fun α r => r *
        ((v : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (α * β))) *
          P (size (α * β)) (L (α * β)).toSphere)) = 0 := by
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  set q : ℂ := (s : ℂ) ^ 2 with hqdef
  set z : ℂ := (s : ℂ) - (s : ℂ)⁻¹ with hzdef
  have hz : z ≠ 0 := fun h => hq1 (by
    rw [hzdef] at h
    field_simp at h
    linear_combination h)
  set η : ℂ := (q - q ^ N) / ((1 + q) * (1 - q ^ N)) with hη
  obtain ⟨tr, ⟨htr, hw⟩, -⟩ := existsUnique_isMarkovTrace_weight hq η
  set τ : ℂ := (s : ℂ)⁻¹ * (q - (1 + q) * η) with hτdef
  set f : ∀ m, HeckeAlgebraB ℂ z 1 m →ₗ[ℂ] ℂ := fun m =>
    tr ∘ₗ (toLimit (q - 1) q m).toLinearMap ∘ₗ (rescale s m).toLinearMap with hf
  have hfa : ∀ m x, f m x = tr (toLimit (q - 1) q m (rescale s m x)) := fun _ _ => rfl
  have hocn : IsOcneanuTrace z 1 τ f := by
    refine IsOcneanuTrace.of_markov_right (fun m => ?_) (fun m x => ?_) (fun m x y => ?_)
      (fun m x => ?_)
    · rw [hfa, map_one, map_one, htr.1]
    · rw [hfa, hfa, rescale_incl, toLimit_incl]
    · rw [hfa, hfa, map_mul, map_mul, htr.2.1, ← map_mul, ← map_mul]
    · rw [hfa, hfa, map_mul, rescale_incl, rescale_T, map_mul, toLimit_incl, map_smul,
        mul_smul_comm, map_smul, smul_eq_mul,
        (apply_mul_idem_iff_apply_mul_T hq η tr m _).1 (htr.apply_mul_idem hw m _), hτdef,
        mul_assoc]
  have hvq : (v : ℂ) ^ 2 = (q ^ N)⁻¹ := by
    rw [hv, inv_pow, hqdef, ← pow_mul, ← pow_mul, mul_comm]
  have hqN : q ^ N ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hs)
  have hN' : 1 - q ^ N ≠ 0 := sub_ne_zero.2 (Ne.symm hN)
  have hτ : τ * (1 - (v : ℂ) ^ 2) = z := by
    have e : q - (1 + q) * η = q ^ N * (1 - q) / (1 - q ^ N) := by
      rw [hη]
      field_simp
      ring
    have e2 : (1 - q) / (1 - q ^ N) * (q ^ N - 1) = q - 1 := by
      field_simp
      ring
    rw [hτdef, e, hvq, hzdef]
    calc (s : ℂ)⁻¹ * (q ^ N * (1 - q) / (1 - q ^ N)) * (1 - (q ^ N)⁻¹)
        = (s : ℂ)⁻¹ * ((1 - q) / (1 - q ^ N) * (q ^ N - 1)) := by field_simp
      _ = (s : ℂ) - (s : ℂ)⁻¹ := by rw [e2, hqdef]; field_simp
  set δ : ℂ := (((v : ℂ)⁻¹ - (v : ℂ)) / z) ^ (n - 1) with hδ
  have hδ0 : δ ≠ 0 := by
    refine pow_ne_zero _ (div_ne_zero (sub_ne_zero.2 fun h => hN ?_) hz)
    have h1 : (v : ℂ) ^ 2 = 1 := by
      rw [sq]
      nth_rewrite 1 [← h]
      rw [inv_mul_cancel₀ v.ne_zero]
    rwa [hvq, inv_eq_one] at h1
  have hval : ∀ γ, (v : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n γ)) *
      P (size γ) (L γ).toSphere = δ * f n (braidHom z 1 n γ) := fun γ => by
    rw [Homfly.IsHomflyPolynomial.apply_closure hz hτ hP hocn hn (hL γ), zpow_neg, ← hδ]
    field_simp [zpow_ne_zero _ v.ne_zero]
  set x := c.sum fun α r => r • braidHom z 1 n α with hx
  have hsum : ∀ β, (c.sum fun α r => r *
      ((v : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (α * β))) *
        P (size (α * β)) (L (α * β)).toSphere)) = δ * f n (x * braidHom z 1 n β) := by
    intro β
    simp only [hx, hval, Finsupp.sum, Finset.sum_mul, smul_mul_assoc, ← map_mul, map_sum,
      map_smul, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun α _ => by ring
  simp only [hsum, mul_eq_zero, hδ0, false_or]
  rw [mem_traceRadical_iff hq htr hw]
  refine ⟨fun h β => ?_, fun h y => ?_⟩
  · rw [hfa, map_mul]
    exact h _
  · obtain ⟨y, rfl⟩ := rescale_surjective s n y
    have h1 := LinearMap.congr_fun (linearMap_ext_of_map_σ z n (braidHom z 1 n) (braidHom_σ z 1)
      (f := f n ∘ₗ LinearMap.mulLeft ℂ x) (g := 0) h) y
    rw [← map_mul]
    exact h1

/-- At the parameters of the source, `N ≥ 2`, `K ≥ 1`, `s = exp (πi / (K + N))`, so that
`q = s ^ 2 = exp (2πi / (K + N))` and the unknot has the value `[N]`, the radical consists of the
combinations of braids that are negligible for closure in the 3-sphere followed by the framed
HOMFLY-PT polynomial: it is the source's `N_n^{N,K}`. -/
theorem traceRadical_eq_closureNegligible [Invertible (1 : ℂ)] (N K : ℕ) (hN : 2 ≤ N)
    (hK : 1 ≤ K) (s v : ℂˣ) (hs : (s : ℂ) = Complex.exp (π * Complex.I / (K + N : ℕ)))
    (hv : (v : ℂ) = ((s : ℂ) ^ N)⁻¹)
    (P : (k : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) k.succ → ℂ)
    (hP : Homfly.IsHomflyPolynomial v⁻¹ ((s : ℂ) - (s : ℂ)⁻¹) P) (n : ℕ) (hn : 1 ≤ n)
    (c : Braid.BraidGroup n →₀ ℂ) (size : Braid.BraidGroup n → ℕ)
    (L : ∀ γ, Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (size γ).succ)
    (hL : ∀ γ, Braid.IsClosure γ (L γ)) :
    (s : ℂ) ^ 2 = Complex.exp (2 * π * Complex.I / (K + N : ℕ)) ∧
      (rescale s n (c.sum fun α r => r • braidHom ((s : ℂ) - (s : ℂ)⁻¹) 1 n α) ∈
          traceRadical ((s : ℂ) ^ 2) N n ↔
        ∀ β, (c.sum fun α r => r *
          ((v : ℂ) ^ (-Multiplicative.toAdd (Braid.BraidGroup.exponentSum n (α * β))) *
            P (size (α * β)) (L (α * β)).toSphere)) = 0) := by
  have hq : (s : ℂ) ^ 2 = Complex.exp (2 * π * Complex.I / (K + N : ℕ)) := by
    rw [hs, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hp : IsPrimitiveRoot ((s : ℂ) ^ 2) (K + N) :=
    hq ▸ Complex.isPrimitiveRoot_exp _ (by omega)
  refine ⟨hq, mem_traceRadical_iff_closure s v (fun h => ?_) ?_
    (hp.pow_ne_one_of_pos_of_lt (by omega) (by omega)) hv P hP hn c size L hL⟩
  · refine hp.pow_ne_one_of_pos_of_lt (l := 2) (by omega) (by omega) ?_
    linear_combination ((s : ℂ) ^ 2 - 1) * h
  · simpa using hp.pow_ne_one_of_pos_of_lt (l := 1) (by omega) (by omega)

end HeckeAlgebraB.TraceRadicalSanity
