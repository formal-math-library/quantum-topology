/-
Holomorphic currents of thin changes have positive index.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentLimit
import Canon.Lemmas.EmbeddedContact.Nearby.CylinderIndex
import Canon.Lemmas.EmbeddedContact.Nearby.Cylinders
import Canon.Lemmas.EmbeddedContact.Nearby.ThinSequence

/-!
# The index of the currents of thin changes

Let the holomorphic curves of a nondegenerate contact form have a positive index, but for the
cylinders over closed orbits. Then so have the currents of all thin changes near these orbits.

## Main results

* `EmbeddedContact.HasTamedIndex.ne_one`: the index of cylinders is not one.
* `EmbeddedContact.eventually_one_le`: all other currents have a positive index.
-/

open EmbeddedContact.Ends EmbeddedContact.Flat FarFloer.Taubes Filter Manifold3 Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X' : M → ℝ × Space →L[ℝ] ℝ × Space}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {p m q : Set M →₀ ℕ} {L : ℝ} {I : ℤ}

/-- **The index of cylinders** over closed orbits is not one. -/
theorem HasTamedIndex.ne_one (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    (hα' : IsContactForm o α') (hX' : IsTamedStructure α' X')
    (hL : ∀ γ T, T < L → (IsReebOrbit α' γ T ↔ IsReebOrbit α γ T))
    (hq : ∀ C ∈ q.support, ∃ γ T, IsReebOrbit α γ T ∧ T < L ∧ range γ = C)
    (h : HasTamedIndex α J α' X' p m (cylinderCurrent q) I) : I ≠ 1 := by
  rintro rfl
  obtain ⟨u, -, hu0, hu1, -⟩ := ((h.hasECHIndex_of_cylinders hα hJ hα' hX' hL hq).nonneg_and_eq_one
    hα hn he hreg).2.2 rfl
  have h1 : u.image ∈ (cylinderCurrent q).support := by simp [hu1]
  classical
  obtain ⟨C, hC, h2⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
  obtain ⟨γ, T, hγ, -, rfl⟩ := hq C hC
  exact hu0 ⟨_, ⟨γ, T, hγ, rfl⟩, h2.symm⟩

variable {ι : Type*} [Finite ι] {T ρ : ι → ℝ} {Ψ : ι → ℝ × ℂ → M} {H : ι → ℝ × ℂ → ℝ}
  {B : ι → ℝ × ℝ → ℂ →L[ℝ] ℂ} {G : ι → ℝ × ℂ → ℝ × ℝ × ℂ} {r C : ℝ}

/-- **Currents of thin changes** have a positive index, but for cylinders over closed orbits. -/
theorem eventually_one_le (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hreg : ∀ u : Parametrisation M, u.IsCurve α J → ¬ IsOrbitCylinder α u → ∀ n,
      HasCurveIndex α J u n → 1 ≤ n)
    (hΨ : ∀ i, IsContactTube α (T i) (ρ i) (Ψ i) (H i))
    (hΨγ : ∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L)
    (hd : Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j}))
    (hB : ∀ i, ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t))
    (hB0 : ∀ i t, B i (0, t) = hessian (H i) t) (hr : 0 < r)
    (hG : ∀ i, HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C (G i)) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (X' : M → ℝ × Space →L[ℝ] ℝ × Space), IsThinChange o α J L T Ψ B G r C δ α' X' →
      ∀ (p m : Set M →₀ ℕ) (𝒞 : Set (ℝ × M) →₀ ℕ) (k : ℤ), action α p < L →
      HasTamedIndex α J α' X' p m 𝒞 k → p = m ∧ 𝒞 = cylinderCurrent p ∨ 1 ≤ k := by
  refine mem_nhdsGT_iff_exists_Ioc_subset.2 (exists_forall_of_forall_seq fun δ hδ0 hδ => ?_)
  by_contra hc
  simp only [not_exists, mem_ofPred_eq, not_forall] at hc
  choose α' X' h p m 𝒞 k hpL hI hnot using hc
  have hact (n : ℕ) : action α (m n) ≤ action α (p n) := by
    have h1 := isOrbitSet_and_action_eq (h n).isReebOrbit_iff (hI n).isOrbitSet.1 (hpL n)
    have h2 := (hI n).isTamedCurrent.action_le (h n).isContactForm (h n).isTamedStructure
    have h3 := isOrbitSet_and_action_eq (fun γ T' hT' => ((h n).isReebOrbit_iff γ T' hT').symm)
      (hI n).isTamedCurrent.isOrbitSet.2 (h2.trans_lt (h1.2.trans_lt (hpL n)))
    exact h3.2.trans_le (h2.trans_eq h1.2)
  -- the ends are constant for a subsequence
  have hF := finite_setOf_action_le hα hn L
  obtain ⟨φ, hφ, ⟨p₀, m₀⟩, -, hpm⟩ := exists_strictMono_forall_eq (hF.prod hF)
    (f := fun n => (p n, m n)) fun n => ⟨⟨(hI n).isOrbitSet.1, (hpL n).le⟩, (hI n).isOrbitSet.2,
      (hact n).trans (hpL n).le⟩
  simp only [Prod.mk.injEq] at hpm
  by_cases h0 : p₀ = m₀
  · have h1 : p (φ 0) = m (φ 0) := (hpm 0).1.trans (h0.trans (hpm 0).2.symm)
    exact hnot (φ 0) (.inl ⟨h1, (hI _).isTamedCurrent.eq_cylinderCurrent (h _).isContactForm
      (h _).isTamedStructure (congrArg _ h1.symm)⟩)
  obtain ⟨n₀, hs, -⟩ := IsThinChange.isNearSequence hα hJ hΨ hΨγ hd hB hB0 hr hG
    (fun n => hδ0 (φ n)) (hδ.comp hφ.tendsto_atTop) fun n => h (φ n)
  have hk (n : ℕ) : k n ≤ 0 := by
    by_contra hk
    exact hnot n (.inr (by omega))
  obtain ⟨-, χ, -, -, -, h1, -⟩ := hs.exists_isBrokenLimit hα hn hJ he hreg h0
    ((congrArg _ (hpm 0).1.symm).trans_lt (hpL _)) (I := fun n => k (φ (n + n₀)))
    (fun n => (hk _).trans zero_le_one) fun n => by
      have h1 := hI (φ (n + n₀))
      rwa [(hpm _).1, (hpm _).2] at h1
  obtain ⟨n, hn1⟩ := h1.exists
  exact absurd (hn1.symm.trans_le (hk _)) (by norm_num)

end EmbeddedContact
