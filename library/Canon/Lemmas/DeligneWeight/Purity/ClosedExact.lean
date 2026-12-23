/-
Holomorphic and smooth forms on a closed complex manifold over a space have the same cohomology.
-/
import Canon.Lemmas.DeligneWeight.Dolbeault.Manifold
import Canon.Lemmas.DeligneWeight.Forms.Glue
import Canon.Lemmas.DeligneWeight.Purity.Closed
import Canon.Lemmas.DeligneWeight.Purity.Diagonal

/-!
# Holomorphic and smooth forms on a closed complex manifold over a space

The inclusion of the holomorphic forms in the smooth ones is a local quasi-isomorphism on each step
of the Hodge filtration.

## Main results

* `FurtherNotions.DeligneWeight.exists_sub_deriv_mem_vanishing`: the Poincaré lemma near the points over
  a point.
* `FurtherNotions.DeligneWeight.isLocalQuasiIso_inclusion`
-/

open Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure CommutesWithCharts)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u v

variable {d : ℕ} {N : Type v} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) N] [IsManifold (𝓡 (2 * d)) ∞ N]

section Degree

variable {S : Set N} {a b : ℕ → ℤ} {n : ℤ} {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)}

/-- The steps decrease, and the steps up to `0` consist of all forms.  For a form of one degree only
the step in this degree matters. -/
theorem mem_hodgeNear_of_mem_ofDegree (hα : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ n)
    (h : α ∈ hodgeNear S a) (hab : ∀ k : ℕ, (k : ℤ) = n → b k ≤ max (a k) 0) :
    α ∈ hodgeNear S b := fun k p hp => by
  by_cases hk : (k : ℤ) = n
  · filter_upwards [h k p hp] with q hq
    rcases le_or_gt (b k) 0 with hb | hb
    · rw [holFiltration_eq_top hb]
      exact Submodule.mem_top (M := EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ)
    · exact holFiltration_anti _ k (by have := hab k hk; omega) hq
  · refine Eventually.of_forall fun q => ?_
    rw [hα k hk]
    exact zero_mem (holFiltration (complexStructure d) (b k) k)

variable {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N] [Fintype G]
  {χ : G →* ℤˣ}

theorem signAverage_mem_vanishing (hS : ∀ g : G, ∀ p ∈ S, g • p ∈ S)
    (hα : α ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ S) :
    signAverage d χ α ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ S := by
  rw [← hodgeNear_of_lt (a := fun k => k + 1) fun k => by simp] at hα ⊢
  exact signAverage_mem_hodgeNear hS hα

end Degree

variable {G : Type*} [Group G] [MulAction G N] [IsHolomorphicAction d G N] [Fintype G]
  {χ : G →* ℤˣ} {X : Type u} [TopologicalSpace X] {π : N → X} {m : ℕ} [T2Space N]

/-- **The Poincaré lemma near the points over a point**: a closed form that changes by the signs and
belongs to a step of the Hodge filtration below its degree is the derivative of such a form. -/
theorem exists_sub_deriv_mem_vanishing (hN : CommutesWithCharts (complexStructure d) N)
    (hπ : IsClosedMap π) (hπf : ∀ x, (π ⁻¹' {x}).Finite) (hπG : ∀ (g : G) p, π (g • p) = π p)
    {x : X} {V : Set X} (hV : V ∈ 𝓝 x) {k : ℕ} {a : ℤ} (ha : a ≤ k)
    {α : openForms (𝓡 (2 * d)) (⊤ : Opens N)} (hα : α ∈ signForms d χ)
    (hαk : α ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ (k + 1))
    (hαa : α ∈ hodgeNear (π ⁻¹' V) fun _ => a)
    (hdα : openForms.deriv ⊤ α ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ (π ⁻¹' V)) :
    ∃ V' ∈ 𝓝 x, ∃ β ∈ signForms d χ, β ∈ openForms.ofDegree (𝓡 (2 * d)) ⊤ k ∧
      β ∈ hodgeNear (π ⁻¹' V') (fun _ => a) ∧
      α - openForms.deriv ⊤ β ∈ openForms.vanishing (𝓡 (2 * d)) ⊤ (π ⁻¹' V') := by
  have h1 (p : N) : ∃ θ : (x : N) → TangentSpace (𝓡 (2 * d)) x [⋀^Fin k]→L[ℝ] ℂ, p ∈ π ⁻¹' {x} →
      ∀ᶠ x in 𝓝 p, IsSmoothFormAt (𝓡 (2 * d)) θ x ∧ θ x ∈ holFiltration (complexStructure d) a k ∧
        Manifold.extDeriv (𝓡 (2 * d)) θ x = α.1 (k + 1) x := by
    by_cases hp : p ∈ π ⁻¹' {x}
    · have hpV : p ∈ π ⁻¹' V := by
        rw [mem_preimage, show π p = x from hp]
        exact mem_of_mem_nhds hV
      obtain ⟨θ, hθ⟩ := exists_extDeriv_eventuallyEq hN ha (α := α.1 (k + 1)) (p := p) <| by
        filter_upwards [hdα (k + 2) p hpV, hαa (k + 1) p hpV] with q hq hq'
        exact ⟨(α.2 (k + 1) q).1 trivial, (openForms.deriv_apply α trivial).symm.trans hq, hq'⟩
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose θ hθ using h1
  obtain ⟨γ, hγ, hγθ⟩ := openForms.exists_eventuallyEq (hπf x) fun p hp =>
    (hθ p hp).mono fun _ h => h.1
  obtain ⟨V', hV', h2⟩ := eventually_iff_exists_mem.1 <| hπ.eventually_nhds_fiber
      (p := fun p => (∀ᶠ q in 𝓝 p, (γ.1 k q : EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ) ∈
        holFiltration (complexStructure d) a k) ∧
      ∀ᶠ q in 𝓝 p, α.1 (k + 1) q - (openForms.deriv ⊤ γ).1 (k + 1) q = 0) x fun p hp => by
    have h3 := hγθ p hp
    refine (eventually_eventually_nhds.2 ?_).and (eventually_eventually_nhds.2 ?_)
    · filter_upwards [h3, hθ p hp] with q hq hq'
      rw [hq]
      exact hq'.2.1
    · filter_upwards [eventually_eventually_nhds.2 h3, hθ p hp] with q hq hq'
      rw [openForms.deriv_apply γ trivial, Manifold.extDeriv_congr_of_eventuallyEq hq, hq'.2.2]
      exact sub_self (α.1 (k + 1) q)
  have hinv : ∀ g : G, ∀ p ∈ π ⁻¹' V', g • p ∈ π ⁻¹' V' := fun g p hp => by
    rw [mem_preimage, hπG]
    exact hp
  refine ⟨V', hV', signAverage d χ γ, signAverage_mem γ, signAverage_mem_ofDegree hγ,
    signAverage_mem_hodgeNear hinv fun j p hp => ?_, ?_⟩
  · by_cases hj : j = k
    · subst hj
      exact (h2 _ hp p rfl).1
    · refine Eventually.of_forall fun q => ?_
      rw [hγ j (by exact_mod_cast hj)]
      exact zero_mem (holFiltration (complexStructure d) a j)
  · rw [deriv_signAverage, ← signAverage_of_mem hα, ← map_sub]
    refine signAverage_mem_vanishing hinv fun j p hp => ?_
    by_cases hj : j = k + 1
    · subst hj
      exact (h2 _ hp p rfl).2
    · refine Eventually.of_forall fun q => ?_
      have h3 : (j : ℤ) ≠ k + 1 := by exact_mod_cast hj
      change α.1 j q - (openForms.deriv ⊤ γ).1 j q = 0
      rw [hαk j h3, openForms.deriv_mem_ofDegree hγ j h3]
      exact sub_self _

omit [Fintype G] [TopologicalSpace X] [T2Space N] in
/-- The holomorphic forms of degree `n` are the forms of this degree in the step `n` of the Hodge
filtration whose derivative belongs to the next step. -/
theorem mem_holFormsOver_iff (hN : CommutesWithCharts (complexStructure d) N) {V : Set X} {n k : ℤ}
    {α : signForms (N := N) d χ} : α ∈ (holFormsOver d π χ m).P V n k ↔
      α ∈ (formsOver d π χ m).P V n k ∧ α ∈ (hodgeOver π χ m hN).Q n V ∧
        (formsOver d π χ m).d α ∈ (hodgeOver π χ m hN).Q (n + 1) V := by
  refine and_congr_right fun h => and_congr ?_ ?_
  · exact ⟨fun h' => mem_hodgeNear_of_mem_ofDegree h.1 h' fun _ h => h ▸ le_max_left _ _,
      fun h' => mem_hodgeNear_of_mem_ofDegree h.1 h' fun _ h => h ▸ le_max_left _ _⟩
  · have h1 := openForms.deriv_mem_ofDegree h.1
    exact ⟨fun h' => mem_hodgeNear_of_mem_ofDegree h1 h' fun _ h => by omega,
      fun h' => mem_hodgeNear_of_mem_ofDegree h1 h' fun _ h => by omega⟩

/-- **Holomorphic and smooth forms**: on each step of the Hodge filtration the inclusion of the
holomorphic forms is a local quasi-isomorphism. -/
theorem isLocalQuasiIso_inclusion (hN : CommutesWithCharts (complexStructure d) N)
    (hπ : IsClosedMap π) (hπf : ∀ x, (π ⁻¹' {x}).Finite) (hπG : ∀ (g : G) p, π (g • p) = π p)
    (a : ℤ) : (LocalComplex.LocalFiltration.mapStep (φ := holFormsOver.inclusion)
      (Q := holHodgeOver π χ m hN) (R := hodgeOver π χ m hN) (fun h => h) a).IsLocalQuasiIso m := by
  refine LocalComplex.LocalFiltration.isLocalQuasiIso_mapStep Function.surjective_id .rfl
    (mem_holFormsOver_iff hN) (fun V => ?_) (fun {V n a} α h => ?_) (fun {V n a α} hn h h' => ?_)
    (fun {x V n a α} hV hn h h' hd => ?_) a
  · refine top_unique fun α _ k p _ => Eventually.of_forall fun q => ?_
    rw [holFiltration_eq_top (by simp)]
    exact Submodule.mem_top (M := EuclideanSpace ℝ (Fin (2 * d)) [⋀^Fin k]→L[ℝ] ℂ)
  · exact vanishing_le_hodgeNear (h.2 (sub_one_lt _))
  · refine ⟨h.1, fun _ => ?_⟩
    rw [← hodgeNear_of_lt (a := fun k => k + 1) fun k => by simp]
    exact mem_hodgeNear_of_mem_ofDegree h.1 h' fun k hk => by omega
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + m := ⟨(n - m).toNat, by omega⟩
    have h0 : (k : ℤ) + m + 1 - m = k + 1 := by omega
    obtain ⟨V', hV', β, hβ, hβk, hβa, hαβ⟩ := exists_sub_deriv_mem_vanishing hN hπ hπf hπG hV
      (k := k) (a := a - m) (by omega) α.2 (h0 ▸ h.1) h' (hd.2 (sub_one_lt _))
    have h1 : (⟨β, hβ⟩ : signForms (N := N) d χ) ∈ (formsOver d π χ m).P V' (k + m) m :=
      ⟨by simpa using hβk, fun hk => (lt_irrefl _ hk).elim⟩
    exact ⟨V', hV', ⟨β, hβ⟩, h1, hβa, sub_mem h.1 ((formsOver d π χ m).d_mem h1).1, fun _ => hαβ⟩

end FurtherNotions.DeligneWeight
