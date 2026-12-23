/-
Sequences of holomorphic currents between two orbit sets have broken limits.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.Subsequences
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BrokenLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Energy
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FarSequence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LocalLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TiledCurrents

/-!
# Broken limits of currents

Holomorphic currents from the orbit set `p` to `m`, for contact forms and almost complex structures
that converge, have a subsequence that converges to a broken current. The closed orbits that are
short enough for `p` are the same for all the forms.

## Main result

* `EmbeddedContact.IsTamedCurrent.exists_isBrokenLimit`: the broken current.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
  {o : Manifold.Orientation (𝓡 3) M} {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p m : Set M →₀ ℕ} {L : ℝ}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **Broken limits**: a sequence of currents from `p` to `m` for structures that tend to `X` has a
subsequence that converges to a broken current. -/
theorem IsTamedCurrent.exists_isBrokenLimit
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hα : IsContactForm o α)
    (hn : IsNondegenerateReeb α) (hX : IsTamedStructure α X) (hα' : ∀ n, IsContactForm o (α' n))
    (hX' : ∀ n, IsTamedStructure (α' n) (X' n)) (hlim : TendstoStructure α X α' X')
    (hL : ∀ n γ T, T < L → (IsReebOrbit (α' n) γ T ↔ IsReebOrbit α γ T)) (hp : IsOrbitSet α p)
    (hpL : action α p < L) {𝒞 : ℕ → Set (ℝ × M) →₀ ℕ}
    (h : ∀ n, IsTamedCurrent (α' n) (X' n) p m (𝒞 n)) :
    ∃ (c : ℕ → (ℂ → ℝ × M) → ℤ) (χ : ℕ → ℕ) (k : ℕ) (a : ℕ → Fin k → ℝ)
      (𝒞' : Fin k → Set (ℝ × M) →₀ ℕ) (r : Fin (k + 1) → Set M →₀ ℕ),
      (∀ n, IsCurrentCount (α' n) (X' n) (𝒞 n) (c n)) ∧ StrictMono χ ∧ r 0 = m ∧
      r (Fin.last k) = p ∧
      IsBrokenLimit α X (fun n => {x | currentWeight (𝒞 (χ n)) x ≠ 0}) (c ∘ χ) a 𝒞' r ∧
      ∀ i, ∃ v, IsResolution α X (r i.succ) (r i.castSucc) (𝒞' i) v := by
  choose c N d A φ hcc ht hfar using fun n => (h n).exists_isTiledCurrent (hα' n) he (hX' n)
  have hc n := (ht n).isDiscCount
  have hp1 n := isOrbitSet_and_action_eq (hL n) hp hpL
  have hm1 : IsOrbitSet α m ∧ action α m < L := by
    have h1 : action (α' 0) m < L :=
      ((ht 0).action_le (hX' 0)).trans_lt ((hp1 0).2.trans_lt hpL)
    have h2 := isOrbitSet_and_action_eq (fun γ T hT => (hL 0 γ T hT).symm) (h 0).isOrbitSet.2 h1
    exact ⟨h2.1, h2.2.trans_lt h1⟩
  -- far up and far down
  have hshort {q : Set M →₀ ℕ} (hq : IsOrbitSet α q) (hqL : action α q < L) (n : ℕ) (γ : ℝ → M)
      (T : ℝ) (hγ : range γ ∈ q.support) : IsReebOrbit (α' n) γ T ↔ IsReebOrbit α γ T := by
    refine ⟨fun h1 => (hL n γ T ?_).1 h1, fun h1 => (hL n γ T ?_).2 h1⟩
    · rw [← sInf_period_eq (hα' n) h1]
      exact (sInf_period_le_action hγ).trans_lt
        ((isOrbitSet_and_action_eq (hL n) hq hqL).2.trans_lt hqL)
    · rw [← sInf_period_eq hα h1]
      exact (sInf_period_le_action hγ).trans_lt hqL
  have hfar' (σ : ℤˣ) : ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      TendstoCurve α X univ (fun n => {x | currentWeight (𝒞 n) x ≠ 0}) c (fun n => (σ : ℤ) * b n)
        (cylinderWeight (if σ = 1 then p else m)) := by
    refine exists_forall_tendstoCurve hα hX hα' hX' hc ?_ (hshort ?_ ?_) fun n a => hfar n σ a
    all_goals split_ifs
    exacts [hp, hm1.1, hp, hm1.1, hpL, hm1.2]
  obtain ⟨b₁, hb₁⟩ := hfar' 1
  obtain ⟨b₂, hb₂⟩ := hfar' (-1)
  -- the energy
  obtain ⟨e, he1, he2, he3⟩ := exists_energy hα hX hX' hlim ht fun n => (hp1 n).2.le
  obtain ⟨χ, k, a, 𝒞', r, hχ, h0, hl, hb⟩ := EmbeddedContact.exists_isBrokenLimit hα hX hc hn he1
    (fun ε hε => .of_forall fun n s t hst => (he2 n hst).trans (by linarith))
    (fun χ a hχ => exists_tendstoCurve_of_isThickAt hX (fun n => hc (χ n)) isOpen_univ
      (a := a) fun x _ => isThickAt_of_isTiledCurrent hα.1 hX (fun n => hX' (χ n)) (hlim.comp hχ)
        (fun n => ht (χ n)) (fun n => (hp1 (χ n)).2.le) a x)
    he3 ⟨hp, b₁, fun b hb => by simpa using hb₁ b hb⟩
    ⟨hm1.1, fun n => -b₂ n, fun b hb => by
      have h1 := hb₂ (fun n => -b n) fun n => le_neg_of_le_neg (hb n)
      simpa using h1⟩
  exact ⟨c, χ, k, a, 𝒞', r, hcc, hχ, h0, hl, hb⟩

end EmbeddedContact
