/-
Good handles whose letters fix only central vectors in common.
-/
import Canon.Goldman.Ergodicity.Proofs.Compact.DensePair
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.CriticalNull
import Canon.Goldman.Ergodicity.Proofs.Compact.Orbit.GoodExchange
import Canon.Lemmas.Goldman.Symplectic.CentraliserOpen

/-!
# Good irreducible handles

The letters of almost every pair fix only central vectors in common, so the open sets of good
handles can be cut down to such pairs.  Both are invariant under conjugation, and the smaller one
is carried into the larger by the rotation of a handle.

## Main results

* `Goldman.CompactErgodicity.Orbit.exists_isOpen_goodHandle_irreducible`
-/

open Function MeasureTheory Set LieGroup LieGroup.ChartCalculus
open NormedSpace (exp)
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator

noncomputable section

namespace Goldman.CompactErgodicity.Orbit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [T2Space G] [CompactSpace G] [ConnectedSpace G]
  [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]
  {N : ℕ} {ι : G →* Matrix (Fin N) (Fin N) ℂ}

/-- Almost every pair fixes only central vectors. -/
theorem measure_setOf_fixed_notMem_center_eq_zero (μ : Measure G) [IsProbabilityMeasure μ]
    [μ.IsMulRightInvariant] :
    μ.prod μ {p : G × G | ∃ x, chartAd 𝓘(ℝ, E) p.1 x = x ∧ chartAd 𝓘(ℝ, E) p.2 x = x ∧
      x ∉ centerSubmodule 𝓘(ℝ, E) G} = 0 := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  refine measure_mono_null ?_ (ae_iff.1 (ae_pair_dense_mod_center_lieGroup E μ))
  rintro ⟨a, b⟩ ⟨x, ha, hb, hx⟩ hdense
  refine hx (invariants_chartAdRep_le_center 𝓘(ℝ, E) fun k => ?_)
  refine chartAd_eq_self_of_centraliser_subset_center (s := {a, b}) (fun h hh => ?_)
    (by simp [ha, hb]) k
  refine Subgroup.mem_center_iff.2 fun u => ?_
  have hu : u ∈ Subgroup.centralizer ({h} : Set G) := by
    rw [hdense _ (Set.isClosed_centralizer _) (Subgroup.center_le_centralizer _)
      (Subgroup.mem_centralizer_iff.2 fun _ hs => (mem_singleton_iff.1 hs) ▸ hh a (by simp))
      (Subgroup.mem_centralizer_iff.2 fun _ hs => (mem_singleton_iff.1 hs) ▸ hh b (by simp))]
    exact Subgroup.mem_top u
  exact (Subgroup.mem_centralizer_iff.1 hu h rfl).symm

/-- **Good irreducible handles to exchange.**  Open, conjugation invariant sets `O₁ ⊆ O` of good
handles fixing only central vectors, `O₁` of full measure and carried into `O` by the rotation
of a handle. -/
theorem exists_isOpen_goodHandle_irreducible (hι : Continuous ι) (hinj : Injective ι)
    (hunit : ∀ k, ι k ∈ Matrix.unitaryGroup (Fin N) ℂ) (Bc : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ (k : G) (a b : E), Bc (chartAd 𝓘(ℝ, E) k a) (chartAd 𝓘(ℝ, E) k b) = Bc a b)
    (hsym : ∀ a b : E, Bc a b = Bc b a) (hpos : ∀ a : E, a ≠ 0 → 0 < Bc a a)
    {F : Matrix (Fin N) (Fin N) ℂ → E →L[ℝ] E} (hFan : AnalyticOnNhd ℝ F univ)
    (hFfix : ∀ k w, chartAd 𝓘(ℝ, E) k (F (ι k) w) = F (ι k) w)
    (hFspan : ∀ k, (∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → ∀ y, chartAd 𝓘(ℝ, E) k y = y → ∃ w, F (ι k) w = y)
    (hFzero : ∀ k, ¬(∀ x y, chartAd 𝓘(ℝ, E) k x = x → chartAd 𝓘(ℝ, E) k y = y →
      structureForm 𝓘(ℝ, E) G x y = 0) → F (ι k) = 0)
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant] :
    ∃ O O₁ : Set (G × G), IsOpen O ∧ IsOpen O₁ ∧ O₁ ⊆ O ∧ μ.prod μ O₁ᶜ = 0 ∧
      (∀ a b K, (a, b) ∈ O → (K * a * K⁻¹, K * b * K⁻¹) ∈ O) ∧
      (∀ a b K, (a, b) ∈ O₁ → (K * a * K⁻¹, K * b * K⁻¹) ∈ O₁) ∧
      (∀ a b, (a, b) ∈ O₁ → (a * b * a⁻¹, a⁻¹) ∈ O) ∧
      (∀ a b, (a, b) ∈ O → ∀ x, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) b x = x →
        x ∈ centerSubmodule 𝓘(ℝ, E) G) ∧
      ∀ a b, (a, b) ∈ O →
        (∀ x y, chartAd 𝓘(ℝ, E) a x = x → chartAd 𝓘(ℝ, E) a y = y →
          structureForm 𝓘(ℝ, E) G x y = 0) ∧
        ∀ c, (∀ x, chartAd 𝓘(ℝ, E) a x = x → ∀ k, ι k = exp (repDeriv ι x) →
            ∀ w, Bc c (F (ι (b * k)) w) = 0) →
          ∃ h, chartAd 𝓘(ℝ, E) a h = h ∧ c = h - chartAd 𝓘(ℝ, E) b h := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  obtain ⟨O, O₁, hO, -, hsub, hnull, hconj, hrot, hgood⟩ :=
    exists_isOpen_goodHandle_exchange hι hinj hunit Bc hB hsym hpos hFan hFfix hFspan hFzero μ
  let I : Set (G × G) := {p | ∀ x, chartAd 𝓘(ℝ, E) p.1 x = x → chartAd 𝓘(ℝ, E) p.2 x = x →
    x ∈ centerSubmodule 𝓘(ℝ, E) G}
  have hmul : ∀ (s t : G) v, chartAd 𝓘(ℝ, E) (s * t) v =
      chartAd 𝓘(ℝ, E) s (chartAd 𝓘(ℝ, E) t v) := fun s t v => by rw [chartAd_mul]; rfl
  have hI : ∀ a b K, (a, b) ∈ I → (K * a * K⁻¹, K * b * K⁻¹) ∈ I := fun a b K h x ha hb =>
    mem_center_of_conj_fixed h K ha hb
  have hIrot : ∀ a b, (a, b) ∈ I → (a * b * a⁻¹, a⁻¹) ∈ I := fun a b h x hab ha => by
    have ha' : chartAd 𝓘(ℝ, E) a x = x := by
      conv_lhs => rw [← ha, ← hmul, mul_inv_cancel, chartAd_one]
      rfl
    refine h x ha' ?_
    rw [show b = a⁻¹ * (a * b * a⁻¹) * a by group, hmul, hmul, ha', hab, ha]
  let rot : G × G → G × G := fun p => (p.1 * p.2 * p.1⁻¹, p.1⁻¹)
  have hIo : IsOpen I := isOpen_setOf_forall_fixed_mem_center
  refine ⟨O ∩ I, O ∩ I ∩ rot ⁻¹' (O ∩ I), hO.inter hIo,
    (hO.inter hIo).inter ((hO.inter hIo).preimage (by fun_prop)), inter_subset_left, ?_,
    fun a b K h => ⟨hconj a b K h.1, hI a b K h.2⟩, ?_, fun a b h => h.2,
    fun a b h => h.2, fun a b h => hgood a b h.1⟩
  · refine measure_mono_null ?_ (measure_union_null hnull
      (measure_setOf_fixed_notMem_center_eq_zero (E := E) μ))
    rintro ⟨a, b⟩ hp
    by_contra h
    simp only [mem_union, mem_compl_iff, not_or, not_not, mem_ofPred_eq, not_exists, not_and]
      at h
    have hab : (a, b) ∈ I := fun x ha hb => h.2 x ha hb
    exact hp ⟨⟨hsub h.1, hab⟩, hrot a b h.1, hIrot a b hab⟩
  · rintro a b K ⟨⟨h1, h2⟩, h3, h4⟩
    refine ⟨⟨hconj a b K h1, hI a b K h2⟩, ?_⟩
    show (_, _) ∈ O ∩ I
    rw [show K * a * K⁻¹ * (K * b * K⁻¹) * (K * a * K⁻¹)⁻¹ = K * (a * b * a⁻¹) * K⁻¹ by group,
      show (K * a * K⁻¹)⁻¹ = K * a⁻¹ * K⁻¹ by group]
    exact ⟨hconj _ _ K h3, hI _ _ K h4⟩

end Goldman.CompactErgodicity.Orbit
