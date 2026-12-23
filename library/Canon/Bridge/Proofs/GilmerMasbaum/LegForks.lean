/-
Paths of forks from a colour, and stable tangles of given degree.
-/
import Canon.Bridge.Proofs.GilmerMasbaum.LollipopForks
import Canon.Bridge.Proofs.GilmerMasbaum.PathBasis

/-!
# Forks starting at a colour, and rows of single bundles

A path of forks may start at any colour: it then joins single bundles, the legs, to that colour.
Such paths have coefficients in every subring with the quantum integers below the order and their
inverses, they absorb the idempotents of their bundles, and two of them pair through the idempotent
of their first colour to zero unless they agree.  At a loop value that is not zero a morphism is
determined by its stable tangle, so these facts about stable tangles are facts about morphisms.

## Main definitions

* `Canon.PlanarMatching.bundleSize`, `Canon.TL.bundleIdem`: a row of single bundles.
* `Canon.TL.stableSlice`: the morphism of given degree of a stable tangle.

## Main results

* `Canon.TL.stableOf_injective`
* `Canon.TL.exists_mergePath_mul_projection_mul_forkPath`
* `Canon.TL.stableOf_bundleIdem_mul`
-/

noncomputable section

open CategoryTheory Finset
open Canon.PlanarMatching (petalSize)

namespace Canon

/-- The number of points of a row of single bundles. -/
def PlanarMatching.bundleSize : ∀ {n : ℕ}, (Fin n → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, c => bundleSize (fun i => c i.castSucc) + c (Fin.last n)

open PlanarMatching (bundleSize)

theorem PlanarMatching.bundleSize_eq_sum : ∀ {n : ℕ} (c : Fin n → ℕ), bundleSize c = ∑ i, c i
  | 0, _ => rfl
  | n + 1, c => by rw [bundleSize, bundleSize_eq_sum, Fin.sum_univ_castSucc]

theorem PlanarMatching.sum_range_eq_bundleSize {b : ℕ → ℕ} {n : ℕ} (c : Fin n → ℕ)
    (hb : ∀ i : Fin n, b i = c i) : ∑ t ∈ range n, b t = bundleSize c := by
  rw [bundleSize_eq_sum, sum_range]
  exact sum_congr rfl fun i _ => hb i

open PlanarMatching (sum_range_eq_bundleSize)

namespace TL

variable {K : Type*} [Field K] {δ : K}

variable (δ) in
/-- The Jones–Wenzl idempotents on all the bundles of a row of single bundles. -/
def bundleIdem : ∀ {n : ℕ} (c : Fin n → ℕ),
    TLCat.of δ (bundleSize c) ⟶ TLCat.of δ (bundleSize c)
  | 0, _ => 𝟙 (TLCat.of δ 0)
  | n + 1, c => tensorHom δ (bundleIdem fun i => c i.castSucc)
      (jonesWenzl δ (c (Fin.last n))).asHom

/-- The last `j` strands closed, each for one loop value. -/
def closeSlice : ∀ (j : ℕ) {n m : ℕ},
    (TLCat.of δ (n + j) ⟶ TLCat.of δ (m + j)) →ₗ[K] (TLCat.of δ n ⟶ TLCat.of δ m)
  | 0, _, _ => LinearMap.id
  | j + 1, n, m => δ⁻¹ • (closeSlice j).comp (closeLast (n + j) (m + j))

/-- Strands added on the right and closed again. -/
theorem closeSlice_padRight (hδ : δ ≠ 0) : ∀ (j : ℕ) {n m : ℕ}
    (f : TLCat.of δ n ⟶ TLCat.of δ m), closeSlice j (padRight j rfl rfl f) = f
  | 0, _, _, f => by rw [show padRight 0 rfl rfl f = f from padRight_zero f]; rfl
  | j + 1, n, m, f => by
    rw [← padRight_padRight rfl rfl (l := 1) (add_assoc n j 1) (add_assoc m j 1) (f := f) (k := j),
      ← tensorHom_one_eq_padRight]
    show δ⁻¹ • closeSlice j (closeLast (n + j) (m + j) _) = f
    rw [closeLast_tensorHom_one, map_smul, smul_smul, inv_mul_cancel₀ hδ, one_smul,
      closeSlice_padRight hδ j f]

variable (δ) in
/-- The morphism from `n` to `m` that a morphism stands for, zero in other degrees. -/
def sliceAt (n m N M : ℕ) :
    (TLCat.of δ N ⟶ TLCat.of δ M) →ₗ[K] (TLCat.of δ n ⟶ TLCat.of δ m) :=
  if h : N + m = M + n then (closeSlice N).comp (padRight n (by omega) (by omega)) else 0

theorem sliceAt_tensorHom_one (hδ : δ ≠ 0) (n m : ℕ) {N M : ℕ}
    (f : TLCat.of δ N ⟶ TLCat.of δ M) :
    sliceAt δ n m (N + 1) (M + 1) (tensorHom δ f (𝟙 (TLCat.of δ 1))) = sliceAt δ n m N M f := by
  by_cases h : N + m = M + n
  · have hk : ∀ (k k' : ℕ) (e : k = k') {P Q : ℕ} (h₁ : N + k = P) (h₂ : M + k = Q)
        (h₁' : N + k' = P) (h₂' : M + k' = Q),
        padRight k h₁ h₂ f = padRight k' h₁' h₂' f := by
      rintro k _ rfl P Q h₁ h₂ h₁' h₂'
      rfl
    rw [sliceAt, sliceAt, dif_pos (by omega), dif_pos h, LinearMap.comp_apply,
      LinearMap.comp_apply, tensorHom_one_eq_padRight, padRight_padRight]
    show δ⁻¹ • closeSlice N (closeLast (n + N) (m + N) _) = _
    rw [hk (1 + n) (n + 1) (add_comm 1 n) _ _ (by omega) (by omega),
      ← padRight_padRight (show N + n = n + N by omega) (show M + n = m + N by omega) (l := 1)
        rfl rfl f,
      ← tensorHom_one_eq_padRight, closeLast_tensorHom_one, map_smul, smul_smul,
      inv_mul_cancel₀ hδ, one_smul]
  · rw [sliceAt, sliceAt, dif_neg h, dif_neg (by omega)]
    rfl

/-- The morphism from `n` to `m` of a stable tangle. -/
def stableSlice (hδ : δ ≠ 0) (n m : ℕ) : StableTangle δ →ₗ[K] (TLCat.of δ n ⟶ TLCat.of δ m) :=
  stableLift (sliceAt δ n m) fun _ _ => sliceAt_tensorHom_one hδ n m

variable {n m : ℕ}

theorem stableSlice_stableOf (hδ : δ ≠ 0) (f : TLCat.of δ n ⟶ TLCat.of δ m) :
    stableSlice hδ n m (stableOf f) = f := by
  rw [stableSlice, stableLift_stableOf, sliceAt, dif_pos (add_comm n m)]
  exact closeSlice_padRight hδ n f

/-- A morphism is determined by its stable tangle. -/
theorem stableOf_injective (hδ : δ ≠ 0) :
    Function.Injective (stableOf (δ := δ) (n := n) (m := m)) :=
  Function.LeftInverse.injective (stableSlice_stableOf hδ)

variable {R : Subring K}

/-- A morphism with an integral stable tangle of its degree is integral. -/
theorem mem_integralHoms_of_stableOf_mem (hδ : δ ≠ 0) {f : TLCat.of δ n ⟶ TLCat.of δ m}
    (hf : stableOf f ∈ stableIntegralHoms R δ n m) : f ∈ integralHoms R δ n m := by
  obtain ⟨g, hg, e⟩ := hf
  rwa [← stableOf_injective hδ e]

/-- An integral stable tangle of a degree is the stable tangle of an integral morphism. -/
theorem exists_integralHoms_stableOf_eq {n' m' : ℕ} (hn : n = n') (hm : m = m')
    {x : StableTangle δ} (hx : x ∈ stableIntegralHoms R δ n m) :
    ∃ f ∈ integralHoms R δ n' m', stableOf f = x := by
  subst hn hm
  exact hx

theorem mem_stableHoms_of_mem_stableIntegralHoms {x : StableTangle δ}
    (hx : x ∈ stableIntegralHoms R δ n m) : x ∈ stableHoms δ n m := by
  obtain ⟨f, -, e⟩ := hx
  exact ⟨f, e⟩

/-- Side by side, the right factor is shifted past the left one. -/
theorem stableOf_tensorHom {n' m' : ℕ} (f : TLCat.of δ n ⟶ TLCat.of δ m)
    (f' : TLCat.of δ n' ⟶ TLCat.of δ m') :
    stableOf (tensorHom δ f f') = (stableStrands δ).sh m (stableOf f') * stableOf f := by
  rw [sh_stableOf, ← stableOf_padRight (k := n') rfl rfl f, stableOf_mul, padRight_apply,
    castHom_rfl, tensorHom_comp, Category.comp_id, Category.id_comp]

variable {q : Kˣ} {r k N : ℕ} {b p p' : ℕ → ℕ}

section Integral

variable (hδR : δ ∈ R) (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) (hk : k < r)
  (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1)
include hδR hR hk hp

/-- A path of forks starting at a colour is integral. -/
theorem forkPath_mem_stableIntegralHoms_from :
    (stableStrands δ).forkPath q b p N ∈
      stableIntegralHoms R δ (p N) (p 0 + ∑ t ∈ range N, b t) := by
  induction N with
  | zero => exact one_mem_stableIntegralHoms (p 0)
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex (hp N (by omega))
    rw [StrandShift.forkPath, StrandShift.forkOf_eq q _ ha hb hd]
    exact mul_mem_stableIntegralHoms hδR
      (pad_mem_stableIntegralHoms (k := b N) rfl (by rw [sum_range_succ]; omega)
        (ih fun t ht => hp t (by omega)))
      (fork_mem_stableIntegralHoms hδR hR ha hb hd (by omega) (by omega) (by omega))

/-- A path of merges ending at a colour is integral. -/
theorem mergePath_mem_stableIntegralHoms_from :
    (stableStrands δ).mergePath q b p N ∈
      stableIntegralHoms R δ (p 0 + ∑ t ∈ range N, b t) (p N) := by
  induction N with
  | zero => exact one_mem_stableIntegralHoms (p 0)
  | succ N ih =>
    obtain ⟨x, y, z, ha, hb, hd, hl⟩ := exists_vertex (hp N (by omega))
    rw [StrandShift.mergePath, StrandShift.mergeOf_eq q _ ha hb hd]
    exact mul_mem_stableIntegralHoms hδR
      (merge_mem_stableIntegralHoms hδR hR ha hb hd (by omega) (by omega) (by omega))
      (pad_mem_stableIntegralHoms (k := b N) (by rw [sum_range_succ]; omega) rfl
        (ih fun t ht => hp t (by omega)))

end Integral

/-- The idempotent of a row of single bundles is idempotent. -/
theorem bundleIdem_comp_self
    (hu : ∀ j : ℕ, 1 ≤ j → j < k + 1 → (Polynomial.Chebyshev.S K j).eval δ ≠ 0) :
    ∀ {n : ℕ} (c : Fin n → ℕ), (∀ i, c i ≤ k) → bundleIdem δ c ≫ bundleIdem δ c = bundleIdem δ c
  | 0, _, _ => Category.id_comp _
  | n + 1, c, hc => (tensorHom_comp _ _ _ _).trans (congrArg₂ (tensorHom δ)
      (bundleIdem_comp_self hu _ fun i => hc i.castSucc)
      (isJonesWenzl_jonesWenzl_of_le hu (show c (Fin.last n) ≤ k + 1 by
        have := hc (Fin.last n); omega)).isIdempotentElem)

variable (hδ : δ = -qInt q 2)
include hδ

/-- The idempotent of a row of single bundles is integral. -/
theorem stableOf_bundleIdem_mem_stableIntegralHoms (hδR : δ ∈ R)
    (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) : ∀ {n : ℕ} (c : Fin n → ℕ),
    (∀ i, c i < r) →
      stableOf (bundleIdem δ c) ∈ stableIntegralHoms R δ (bundleSize c) (bundleSize c)
  | 0, _, _ => stableOf_mem_stableIntegralHoms (id_mem_integralHoms 0)
  | n + 1, c, hc => by
    rw [show stableOf (bundleIdem δ c) = stableOf (tensorHom δ
        (bundleIdem δ fun i => c i.castSucc) (jonesWenzl δ (c (Fin.last n))).asHom) from rfl,
      stableOf_tensorHom, ← projection_stableStrands q hδ]
    exact mul_mem_stableIntegralHoms hδR
      (sh_mem_stableIntegralHoms _ (projection_mem_stableIntegralHoms hδR hR (hc (Fin.last n))))
      (pad_mem_stableIntegralHoms (k := c (Fin.last n)) rfl rfl
        (stableOf_bundleIdem_mem_stableIntegralHoms hδR hR _ fun i => hc i.castSucc))

/-- A path of forks starting at a colour goes from its last colour. -/
theorem forkPath_mem_stableHoms_from
    (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1) :
    (stableStrands δ).forkPath q b p N ∈ stableHoms δ (p N) (p 0 + ∑ t ∈ range N, b t) := by
  induction N with
  | zero => exact ⟨𝟙 _, stableOf_id (p 0)⟩
  | succ N ih =>
    exact mul_mem_stableHoms
      (pad_mem_stableHoms (k := b N) rfl (by rw [sum_range_succ]; omega)
        (ih fun t ht => hp t (by omega))) (forkOf_mem_stableHoms hδ (hp N (by omega)))

/-- The idempotents of a row of single bundles fix what the idempotent of each fixes. -/
theorem stableOf_bundleIdem_mul : ∀ {n : ℕ} (c : Fin n → ℕ), (∀ i : Fin n, b i = c i) →
    ∀ (l : ℕ) (x : StableTangle δ), (∀ t < n, (stableStrands δ).sh (l + ∑ s ∈ range t, b s)
      ((stableStrands δ).projection q (b t)) * x = x) →
    (stableStrands δ).sh l (stableOf (bundleIdem δ c)) * x = x
  | 0, c, _, l, x, _ => by
    rw [show stableOf (bundleIdem δ c) = stableOf (𝟙 (TLCat.of δ 0)) from rfl, stableOf_id,
      map_one, one_mul]
  | n + 1, c, hb, l, x, h => by
    have e : stableOf (bundleIdem δ c) = stableOf (tensorHom δ
        (bundleIdem δ fun i => c i.castSucc) (jonesWenzl δ (c (Fin.last n))).asHom) := rfl
    have hlast := h n (by omega)
    rw [show b n = c (Fin.last n) from hb (Fin.last n),
      sum_range_eq_bundleSize (fun i => c i.castSucc) fun i => hb i.castSucc] at hlast
    rw [e, stableOf_tensorHom, map_mul, mul_assoc,
      stableOf_bundleIdem_mul (fun i => c i.castSucc) (fun i => hb i.castSucc) l x
        fun t ht => h t (by omega),
      ← projection_stableStrands q hδ, (stableStrands δ).sh_sh rfl]
    exact hlast

variable (hq : ∀ d : ℕ, 0 < d → d < k + 2 → qInt q d ≠ 0)
  (hp : ∀ t < N, truncatedCG k (p t) (b t) (p (t + 1)) = 1)
include hq hp

/-- A path of forks starting at a colour absorbs the idempotents of its bundles. -/
theorem sh_projection_mul_forkPath_from {t : ℕ} (ht : t < N) :
    (stableStrands δ).sh (p 0 + ∑ s ∈ range t, b s) ((stableStrands δ).projection q (b t)) *
      (stableStrands δ).forkPath q b p N = (stableStrands δ).forkPath q b p N := by
  induction N with
  | zero => omega
  | succ N ih =>
    rw [StrandShift.forkPath, ← mul_assoc]
    rcases Nat.lt_or_ge t N with h | h
    · rw [ih (fun s hs => hp s (by omega)) h]
    · obtain rfl : t = N := by omega
      obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hp t (by omega))
      rw [projection_stableStrands q hδ, sh_mul_of_mem_stableHoms
          (forkPath_mem_stableHoms_from hδ fun s hs => hp s (Nat.lt_succ_of_lt hs)),
        ← projection_stableStrands q hδ, mul_assoc, StrandShift.forkOf_eq q _ ha hb hc,
        (stableStrands δ).sh_projection_mul_fork hδ hq ha hb (by omega)]

/-- Paths from one colour, the merges after the forks through its idempotent, are zero unless the
paths agree, and then a unit of the subring times the idempotent of the last colour. -/
theorem exists_mergePath_mul_projection_mul_forkPath
    (hR : ∀ d : ℕ, d < r → qInt q d ∈ R ∧ (qInt q d)⁻¹ ∈ R) (hkr : k + 2 ≤ r)
    (h0 : p' 0 = p 0) (hp' : ∀ t < N, truncatedCG k (p' t) (b t) (p' (t + 1)) = 1) :
    ∃ u : K, (stableStrands δ).mergePath q b p' N * (stableStrands δ).projection q (p 0) *
        (stableStrands δ).forkPath q b p N = u • (stableStrands δ).projection q (p N) ∧
      ((¬∀ t ≤ N, p' t = p t) → u = 0) ∧
      ((∀ t ≤ N, p' t = p t) → u ≠ 0 ∧ u ∈ R ∧ u⁻¹ ∈ R) := by
  induction N with
  | zero =>
    refine ⟨1, ?_, fun h => (h fun t ht => by rw [Nat.le_zero.1 ht, h0]).elim,
      fun _ => ⟨one_ne_zero, one_mem _, by simp [one_mem]⟩⟩
    simp [StrandShift.mergePath, StrandShift.forkPath]
  | succ N ih =>
    obtain ⟨u, hu, hu0, hu1⟩ := ih (fun t ht => hp t (by omega)) fun t ht => hp' t (by omega)
    obtain ⟨x, y, z, ha, hb, hc, hl⟩ := exists_vertex (hp N (by omega))
    have hfix : (stableStrands δ).projection q (p N) *
        (stableStrands δ).forkOf q (p N) (b N) (p (N + 1)) =
          (stableStrands δ).forkOf q (p N) (b N) (p (N + 1)) := by
      rw [StrandShift.forkOf_eq q _ ha hb hc]
      exact (stableStrands δ).projection_mul_fork hδ hq ha (by omega)
    have hstep : (stableStrands δ).mergePath q b p' (N + 1) *
        (stableStrands δ).projection q (p 0) * (stableStrands δ).forkPath q b p (N + 1) =
        u • ((stableStrands δ).mergeOf q (p' N) (b N) (p' (N + 1)) *
          (stableStrands δ).forkOf q (p N) (b N) (p (N + 1))) := by
      calc _ = (stableStrands δ).mergeOf q (p' N) (b N) (p' (N + 1)) *
            (((stableStrands δ).mergePath q b p' N * (stableStrands δ).projection q (p 0) *
              (stableStrands δ).forkPath q b p N) *
                (stableStrands δ).forkOf q (p N) (b N) (p (N + 1))) := by
            simp only [StrandShift.mergePath, StrandShift.forkPath, mul_assoc]
        _ = _ := by rw [hu, smul_mul_assoc, hfix, mul_smul_comm]
    by_cases hold : ∀ t ≤ N, p' t = p t
    swap
    · refine ⟨0, ?_, fun _ => rfl, fun e => (hold fun t ht => e t (by omega)).elim⟩
      rw [hstep, hu0 hold, zero_smul, zero_smul]
    obtain ⟨v, hv, hv0, hv1⟩ := exists_mergeOf_mul_forkOf hR hδ hq hkr (hp N (by omega))
      (by rw [← hold N le_rfl]; exact hp' N (by omega) :
        truncatedCG k (p N) (b N) (p' (N + 1)) = 1)
    rw [hold N le_rfl, hv, smul_smul] at hstep
    refine ⟨u * v, hstep, fun hne => ?_, fun e => ?_⟩
    · rw [hv0 fun e => hne fun t ht => (Nat.le_succ_iff.1 ht).elim (hold t)
        (by rintro rfl; exact e), mul_zero]
    · obtain ⟨u0, uR, uR'⟩ := hu1 hold
      obtain ⟨v0, vR, vR'⟩ := hv1 (e (N + 1) le_rfl)
      exact ⟨mul_ne_zero u0 v0, mul_mem uR vR, by rw [mul_inv]; exact mul_mem uR' vR'⟩

end TL

end Canon

end
