/-
The ends of a sequence of currents in symplectisations.
-/
import Canon.Lemmas.EmbeddedContact.Index.SameOrientation
import Canon.Lemmas.EmbeddedContact.WeightedCurve.OrbitLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Far up a sequence of currents

Each current of a sequence tends far up, or far down, to the cylinders over one orbit set. Moved far
enough, the sequence tends to these cylinders.

## Main results

* `EmbeddedContact.exists_forall_tendstoCurve`: this statement.
-/

open Complex Filter Metric Set Topology Manifold3 FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {X : M → ℝ × Space →L[ℝ] ℝ × Space} {ϕ : ℝ → M → M}

/-- The cylinder over a closed orbit of two contact forms has one tangent map. -/
theorem pairDeriv_leafMap_eq {α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα : IsContactForm o α) (hα' : IsContactForm o α') {ϕ' : ℝ → M → M} (hϕ : IsReebFlow α ϕ)
    (hϕ' : IsReebFlow α' ϕ') {γ : ℝ → M} (hγ : IsReebTrajectory α γ)
    (hγ' : IsReebTrajectory α' γ) {q : ℝ × M} {t : ℝ} (hq : γ t = q.2) (v : ℂ) :
    pairDeriv (leafMap ϕ' q) 0 v = pairDeriv (leafMap ϕ q) 0 v := by
  obtain ⟨R, hR, h1⟩ := exists_curveDeriv_leafMap hϕ q 0
  obtain ⟨R', hR', h2⟩ := exists_curveDeriv_leafMap hϕ' q 0
  rw [zero_im, hϕ.2.1, ← hq] at hR
  rw [zero_im, hϕ'.2.1, ← hq] at hR'
  have h3 := (Reeb.existsUnique_isReebVector hα (γ t)).unique hR (hγ.2 t)
  have h4 := (Reeb.existsUnique_isReebVector hα' (γ t)).unique hR' (hγ'.2 t)
  refine (h2 v).trans (((congrArg (fun R => (v.re, v.im • R)) ?_)).trans (h1 v).symm)
  exact h4.trans h3.symm

/-- **Far up and far down** a sequence of currents tends to the cylinders over its ends. -/
theorem exists_forall_tendstoCurve [T2Space M] [CompactSpace M]
    {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space} {p : Set M →₀ ℕ} {Z : ℕ → Set (ℝ × M)}
    {c : ℕ → (ℂ → ℝ × M) → ℤ} (hα : IsContactForm o α) (hX : IsTamedStructure α X)
    (hα' : ∀ n, IsContactForm o (α' n)) (hX' : ∀ n, IsTamedStructure (α' n) (X' n))
    (hc : ∀ n, IsDiscCount (Z n) (c n)) (hp : IsOrbitSet α p)
    (hp' : ∀ n γ T, range γ ∈ p.support → (IsReebOrbit (α' n) γ T ↔ IsReebOrbit α γ T)) {σ : ℤˣ}
    (h : ∀ (n : ℕ) (a : ℕ → ℝ), Tendsto a atTop atTop → TendstoCurve (α' n) (X' n) univ
      (fun _ => Z n) (fun _ => c n) (fun k => (σ : ℤ) * a k) (cylinderWeight p)) :
    ∃ b₀ : ℕ → ℝ, ∀ b : ℕ → ℝ, (∀ n, b₀ n ≤ b n) →
      TendstoCurve α X univ Z c (fun n => (σ : ℤ) * b n) (cylinderWeight p) := by
  have hsec : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact Space M
  obtain ⟨ϕ, hϕ⟩ := Reeb.exists_isReebFlow hα
  choose ϕ' hϕ' using fun n => Reeb.exists_isReebFlow (hα' n)
  have hpn (n : ℕ) : IsOrbitSet (α' n) p := fun C hC => by
    obtain ⟨γ, T, hγ, rfl⟩ := hp C hC
    exact ⟨γ, T, (hp' n γ T hC).2 hγ, rfl⟩
  have hol {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {X : M → ℝ × Space →L[ℝ] ℝ × Space}
      {ϕ : ℝ → M → M} (hα : IsContactForm o α) (hX : IsTamedStructure α X) (hϕ : IsReebFlow α ϕ)
      (q : ℝ × M) : IsHolomorphicMap X (ball 0 1) (leafMap ϕ q) :=
    ⟨(isHolomorphicMap_leafMap hα hX hϕ q).1.mono (subset_univ _),
      fun z _ => (isHolomorphicMap_leafMap hα hX hϕ q).2 z (mem_univ z)⟩
  -- discs across the cylinders
  have hD (C : ↥p.support) : ∃ (x : M) (D : ℂ → ℝ × M), x ∈ (C : Set M) ∧
      ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D ∧ D 0 = (0, x) ∧
      intersectionSign α (leafMap ϕ (0, x)) D 0 0 = 1 ∧
        ∀ z ∈ closedBall (0 : ℂ) 1, cylinderWeight p (D z) ≠ 0 → z = 0 := by
    obtain ⟨x, hx⟩ : (C : Set M).Nonempty := by
      obtain ⟨γ, T, hγ, hC⟩ := hp C C.2
      exact hC ▸ range_nonempty γ
    obtain ⟨D, hD, hD0, h1, h2⟩ := (hol hα hX hϕ (0, x)).exists_disc_across_set hα hX
      (curveDeriv_leafMap_ne_zero hϕ _ _) (S := {q | cylinderWeight p q ≠ 0}) fun U hU =>
        (eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hp C.2 hx 0 hU).mono
          fun q hq h => (hq h).2
    exact ⟨x, D, hx, hD, by rw [hD0, leafMap_zero hϕ], h1, h2⟩
  choose x D hx hD hD0 hD1 hDp using hD
  have hcount (n : ℕ) (C : ↥p.support) :
      ∀ᶠ s : ℝ in atTop, c n (fun z => raise ((σ : ℤ) * s) (D C z)) = p C := by
    rw [eventually_iff_seq_eventually]
    intro a ha
    have h0 : leafMap (ϕ' n) (0, x C) 0 = (0, x C) := leafMap_zero (hϕ' n) _
    have h1 : cylinderWeight p (0, x C) = p C := cylinderWeight_eq hα hp (hp C C.2) (hx C)
    have h2 : intersectionSign (α' n) (leafMap (ϕ' n) (0, x C)) (D C) 0 0 = 1 := by
      obtain ⟨γ, T, hγ, hγC⟩ := hp C C.2
      obtain ⟨t, ht⟩ := hγC ▸ hx C
      rw [intersectionSign_congr hα (hα' n), ← hD1 C, intersectionSign, intersectionSign, h0,
        leafMap_zero hϕ, pairDeriv_leafMap_eq hα (hα' n) hϕ (hϕ' n) hγ.2.1
          ((hp' n γ T (hγC ▸ C.2)).2 hγ).2.1 ht, pairDeriv_leafMap_eq hα (hα' n) hϕ (hϕ' n) hγ.2.1
          ((hp' n γ T (hγC ▸ C.2)).2 hγ).2.1 ht]
    have h3 := (h n a ha).eventually_eq (leafMap (ϕ' n) (0, x C)) (D C)
      (hol (hα' n) (hX' n) (hϕ' n) _) (hD C) (mapsTo_univ _ _) ((hD0 C).trans h0.symm)
      (fun U hU => (eventually_exists_leafMap_eq_of_cylinderWeight (hα' n) (hϕ' n) (hpn n) C.2
        (hx C) 0 hU).mono fun q hq hq0 => ⟨by rw [(hq hq0).1, h0, h1], (hq hq0).2⟩)
      (fun z hz => ⟨hDp C z hz, ?_⟩) (by simp [h2])
    · rw [h0, h1, h2, one_mul] at h3
      exact h3
    · rintro rfl
      rw [hD0 C, h1]
      exact Finsupp.mem_support_iff.1 C.2
  -- compact sets off the cylinders
  have hS := isClosed_setOf_cylinderWeight_ne_zero hα hp
  have := hS.isOpen_compl.locallyCompactSpace
  let K := CompactExhaustion.choice ↥{q : ℝ × M | cylinderWeight p q ≠ 0}ᶜ
  have hoff (n : ℕ) : ∀ᶠ s : ℝ in atTop, ∀ q ∈ K n, raise ((σ : ℤ) * s) (q : ℝ × M) ∉ Z n := by
    rw [eventually_iff_seq_eventually]
    intro a ha
    exact ((h n a ha).eventually_notMem _ ((K.isCompact n).image continuous_subtype_val)
      (subset_univ _) (by rintro _ ⟨q, -, rfl⟩; exact not_not.1 q.2)).mono
        fun k hk q hq => hk _ (mem_image_of_mem _ hq)
  choose b₀ hb₀ using fun n =>
    ((eventually_all.2 (hcount n)).and (hoff n)).exists_forall_of_atTop
  refine ⟨b₀, fun b hb => ?_⟩
  let Z' (n : ℕ) : Set (ℝ × M) := raise (-((σ : ℤ) * b n)) '' Z n
  let c' (n : ℕ) (D : ℂ → ℝ × M) : ℤ := c n fun z => raise ((σ : ℤ) * b n) (D z)
  have hmem (n : ℕ) (q : ℝ × M) : q ∈ Z' n ↔ raise ((σ : ℤ) * b n) q ∈ Z n := by
    rw [mem_image_raise_iff, neg_neg]
  have hc' (n : ℕ) : IsDiscCount (Z' n) (c' n) := by
    simpa only [neg_neg] using (hc n).image_raise (-((σ : ℤ) * b n))
  have hS' : ∀ q ∈ limitSet Z', cylinderWeight p q ≠ 0 := fun q hq => by_contra fun h1 => by
    obtain ⟨j, hj⟩ := K.exists_mem_nhds ⟨q, h1⟩
    have h2 := hS.isOpen_compl.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨q, h1⟩ ▸ image_mem_map hj
    obtain ⟨n, ⟨_, ⟨q', hq', rfl⟩, hqZ⟩, hn⟩ :=
      ((hq _ h2).and_eventually (eventually_ge_atTop j)).exists
    exact (hb₀ n (b n) (hb n)).2 q' (K.subset hn hq') ((hmem n q').1 hqZ)
  have h1 := tendstoCurve_cylinderWeight_of_isRegularLimit hα hX hc' hp hS' fun C hC => by
    refine ⟨(0, x ⟨C, hC⟩), hx ⟨C, hC⟩, leafMap ϕ (0, x ⟨C, hC⟩), D ⟨C, hC⟩, hol hα hX hϕ _,
      leafMap_zero hϕ _, fun U hU => ?_, hD _, hD0 _, hD1 _, ?_⟩
    · have h2 := eventually_exists_leafMap_eq_of_cylinderWeight hα hϕ hp hC
        (q₀ := (0, x ⟨C, hC⟩)) (hx ⟨C, hC⟩) 0 hU
      rw [leafMap_zero hϕ] at h2
      exact h2.mono fun q hq hqZ => (hq (hS' q hqZ)).2
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
      filter_upwards [eventually_eq_comp_mul hc' (hD ⟨C, hC⟩)
        (fun z hz h => hDp ⟨C, hC⟩ z hz (hS' _ h)) hs] with n hn
      exact hn.symm.trans ((hb₀ n (b n) (hb n)).1 ⟨C, hC⟩)
  refine ⟨fun K hK hKΩ hK0 => (h1.eventually_notMem K hK hKΩ hK0).mono fun n hn q hq hqZ => ?_,
    fun φ D hφ hD hDΩ hD0 hr hm hs =>
      (h1.eventually_eq φ D hφ hD hDΩ hD0 hr hm hs).mono fun n hn => ?_⟩
  · refine hn q hq ((hmem n _).2 ?_)
    simpa [raise] using hqZ
  · simpa [c', raise] using hn

end EmbeddedContact
