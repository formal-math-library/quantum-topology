/-
The Hodge filtration of logarithmic forms and of their residues.
-/
import Canon.Lemmas.DeligneWeight.Comparison.GradedMap
import Canon.Lemmas.DeligneWeight.Log.ResidueLift
import Canon.Lemmas.DeligneWeight.Purity.ResiduePairs

/-!
# Residues and the Hodge filtration

The logarithmic forms with `m` poles, modulo those with fewer, are the holomorphic forms on the
manifold of the multiple points of the divisor that change by the sign when the branches are
permuted.  This holds in each step of the Hodge filtration.

## Main definitions

* `FurtherNotions.DeligneWeight.residueHodge hD m`: the Hodge filtration of the logarithmic forms with
  their residues.

## Main results

* `FurtherNotions.DeligneWeight.isLocalQuasiIso_log`,
  `FurtherNotions.DeligneWeight.isLocalQuasiIso_holResidue`: near each point the steps of the Hodge
  filtrations of the logarithmic forms, of those with their residues and of the residues have the
  same cohomology.
-/

open Equiv Filter Set Topology TopologicalSpace
open scoped ContDiff Manifold
open FurtherNotions.WeightFiltration (complexStructure)

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.DeligneWeight

universe u

open LocalComplex LocalComplex.LocalFiltration

variable {d : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin (2 * d))) M] {D : Set M} {m : ℕ}

variable (d D m) in
/-- The complex of the **holomorphic forms on the manifold of the multiple points** that change by
the sign when the branches are permuted. -/
abbrev holMultipleForms : LocalComplex M :=
  holFormsOver (d - m) (MultiplePoint.point : MultiplePoint d D m → M) (Perm.sign (α := Fin m)) m

variable (d D m) in
/-- The **Hodge filtration** of the forms on the manifold of the multiple points. -/
abbrev multipleHodge : (multipleForms d D m).LocalFiltration :=
  hodgeOver MultiplePoint.point _ m MultiplePoint.commutesWithCharts

variable (d D m) in
/-- The Hodge filtration of the holomorphic forms. -/
abbrev holMultipleHodge : (holMultipleForms d D m).LocalFiltration :=
  holHodgeOver MultiplePoint.point _ m MultiplePoint.commutesWithCharts

variable [IsManifold (𝓡 (2 * d)) ∞ M] (hD : IsNormalCrossings d D)

/-- The **Hodge filtration** of the logarithmic forms with their residues. -/
def residueHodge (m : ℕ) : (residuePairs hD m).LocalFiltration where
  Q a V := ((logForms.hodge hD).Q a V).prod ((multipleHodge d D m).Q a V)
  antitone_Q V _ _ h _ hz := ⟨(logForms.hodge hD).antitone_Q V h hz.1,
    (multipleHodge d D m).antitone_Q V h hz.2⟩
  Q_zero V := by
    rw [(logForms.hodge hD).Q_zero, (multipleHodge d D m).Q_zero]
    exact AddSubgroup.top_prod_top
  anti h _ hz := ⟨(logForms.hodge hD).anti h hz.1, (multipleHodge d D m).anti h hz.2⟩
  d_mem hz := ⟨(logForms.hodge hD).d_mem hz.1, (multipleHodge d D m).d_mem hz.2⟩

variable {hD} {a : ℤ} {V : Set M}

/-- The residue of a form in a step of the Hodge filtration. -/
theorem mem_multipleHodge {η : (logForms hD).A} {α : (multipleForms d D m).A}
    (hη : η ∈ (logForms.hodge hD).Q a V) (h : (η, α) ∈ residuesOver hD m V) :
    α ∈ (multipleHodge d D m).Q a V := fun k p hp => by
  show ∀ᶠ q in 𝓝 p, (α.1.1 k q : EuclideanSpace ℝ (Fin (2 * (d - m))) [⋀^Fin k]→L[ℝ] ℂ) ∈
    holFiltration (complexStructure (d - m)) (a - m) k
  have h := h p hp k
  have hα := eventually_isSmoothFormAt α k p
  rcases lt_or_ge ((m + k : ℕ) : ℤ) a with hk | hk
  · have h0 : η.1 (m + k) = 0 := hη _ hk
    refine (h.eventually_eq_zero (h0 ▸ zero_mem (logFormsOver hD univ (m - 1)) p.point trivial _)
      hα).mono fun q hq => ?_
    rw [hq]
    exact zero_mem (holFiltration (complexStructure (d - m)) (a - m) k)
  · exact (h.eventually_mem_holFiltration hα).mono fun _ hq => holFiltration_anti _ k (by omega) hq

variable (hD) in
/-- The residues are holomorphic. -/
def holResidue (m : ℕ) : (residuePairs hD m).Hom (holMultipleForms d D m) where
  f := AddMonoidHom.snd _ _
  f_d _ := rfl
  f_mem hz := ⟨snd_mem_of_mem_residuePairs hz,
    fun k p hp => (hz.2 p hp k).eventually_mem_holFiltration (eventually_isSmoothFormAt _ k p),
    fun k p hp => (((residuePairs hD m).d_mem hz).2 p hp k).eventually_mem_holFiltration
      (eventually_isSmoothFormAt _ k p)⟩

theorem holResidue_mem_hodge {z : (residuePairs hD m).A} (hz : z ∈ (residueHodge hD m).Q a V) :
    (holResidue hD m).f z ∈ (holMultipleHodge d D m).Q a V :=
  hz.2

variable [CompactSpace M] [T2Space M]

theorem log_mem_hodge {z : (residuePairs hD m).A} (hz : z ∈ (residueHodge hD m).Q a V) :
    (logResidues hD m).log.f z ∈ (logForms.hodge hD).Q a V :=
  hz.1

/-- The residues do not change the cohomology of the steps of the Hodge filtration. -/
theorem isLocalQuasiIso_log (a : ℤ) :
    (mapStep (log_mem_hodge (hD := hD) (m := m)) a).IsLocalQuasiIso m := by
  refine Hom.isLocalQuasiIso_of_bijective (fun x N hN n η hη => ?_) fun x N hN n z hz h => ?_
  · have hη₁ : η ∈ (logForms.hodge hD).Q a N := hη.1
    have hη₂ : η ∈ (logForms hD).P N n m := hη.2
    obtain ⟨N', hN', α, hα, hn, h⟩ := exists_residue_of_mem_logForms hN hη₂
    have h' : (η, ⟨α, hα⟩) ∈ residuesOver hD m (N ∩ N') := fun p hp => h p hp.2
    refine ⟨N ∩ N', inter_mem hN hN', (η, ⟨α, hα⟩), ⟨⟨hη₁, mem_multipleHodge hη₁ h'⟩,
      ⟨⟨(logForms hD).anti inter_subset_left (by rwa [min_self]), hn, by simp⟩, h'⟩⟩, ?_⟩
    show η - η ∈ _
    rw [sub_self]
    exact zero_mem _
  · have h : z.1 ∈ (logForms hD).P N n (m - 1) := h.2
    exact ⟨N, hN, hz.1, ⟨by simpa using h, hz.2.1.2⟩, hz.2.2⟩

/-- **The residues as an isomorphism** from the logarithmic forms with `m` poles, modulo those with
fewer, to the holomorphic forms on the multiple points, in each step of the Hodge filtration. -/
theorem isLocalQuasiIso_holResidue (a : ℤ) :
    (mapStep (holResidue_mem_hodge (hD := hD) (m := m)) a).IsLocalQuasiIso m := by
  refine Hom.isLocalQuasiIso_of_bijective (fun x N hN n α hα => ?_) fun x N hN n z hz h => ?_
  · obtain ⟨hα₁, hα₂⟩ := hα
    rcases le_or_gt a n with hn | hn
    · obtain ⟨N', hN', η, hη, h⟩ :=
        exists_form_of_mem_signForms (hD := hD) hN α.2 hα₂.1.1 hα₂.2.1 hα₂.2.2
      refine ⟨N ∩ N', inter_mem hN hN', (η, α),
        ⟨⟨fun k hk => hη.1 k (by omega), (multipleHodge d D m).anti inter_subset_left hα₁⟩,
          ⟨⟨(logForms hD).anti inter_subset_right (by rwa [min_self]), hα₂.1.1, by simp⟩,
            fun p hp => h p hp.2⟩⟩, ?_⟩
      show α - α ∈ _
      rw [sub_self]
      exact zero_mem _
    · refine ⟨N, hN, 0, zero_mem _, ?_⟩
      rw [map_zero, sub_zero]
      refine ⟨hα₁, ⟨hα₂.1.1, fun _ k p hp => ?_⟩, hα₂.2⟩
      by_cases hk : (k : ℤ) = n - m
      · exact (hα₁ k p hp).mono fun q hq => (Submodule.mem_bot
          (M := EuclideanSpace ℝ (Fin (2 * (d - m))) [⋀^Fin k]→L[ℝ] ℂ) ℂ).1 <|
            (holFiltration_eq_bot (show (k : ℤ) < a - m by omega)).le hq
      · exact Eventually.of_forall fun q => congrFun (hα₂.1.1 k hk) q
  · obtain ⟨hz₁, hz₂⟩ := hz
    have h0 : z.2 ∈ (multipleForms d D m).P N n (m - 1) := h.2.1
    refine ⟨N, hN, hz₁, ⟨⟨hz₂.1.1.1, fun y hy i => ?_⟩, hz₂.1.2⟩, hz₂.2⟩
    have h1 := hz₂.1.1.2 y hy i
    rw [min_self] at h1
    rw [min_eq_left (by simp)]
    rcases lt_or_ge i m with hi | hi
    · exact h1.of_le (by omega)
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      exact h1.sub_one fun p hp => (hz₂.2 p (hp ▸ hy) k).congr (Eventually.of_forall fun _ _ => rfl)
        (h0.2 (by simp) k p (by rwa [mem_preimage, hp]))

end FurtherNotions.DeligneWeight

end
