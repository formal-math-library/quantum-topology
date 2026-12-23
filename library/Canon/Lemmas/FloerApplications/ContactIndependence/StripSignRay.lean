/-
The sign of a strip, by the orientations of determinant lines.
-/
import Canon.FloerApplications.ContactIndependence.OrientationTransport
import Canon.Lemmas.FloerAnalysis.Orientation.StripFraming
import Canon.Lemmas.Supplements.DeterminantLine.Transport

/-!
# The sign of a strip and determinant lines

## Main result

* `FarFloer.ContactIndependence.hasStripSign_iff_exists_ray`: the sign of a rigid strip of a family
  compares the orientation of its determinant line that the system carries there with the canonical
  one.
-/

open scoped Manifold ContDiff
open Set SingularInstanton HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open Supplements.DeterminantLine

noncomputable section

namespace FarFloer.ContactIndependence

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The operator of a representative for a family over the strip is linear on the sections. -/
theorem isLinearMap_familyOperator (r : StripRep d X) (K : StripFamily 𝓘(ℝ, Fin d → ℂ) X) :
    IsLinearMap ℝ fun u : sectionSubmodule d => familyOperator r K u :=
  ⟨fun u v => funext fun p => congrFun ((isLinearMap_operator r fun s => K s p.2).map_add u v) p,
    fun c u => funext fun p => congrFun ((isLinearMap_operator r fun s => K s p.2).map_smul c u) p⟩

/-- The border with no unknown and no equation frames the isomorphisms. -/
theorem isFraming_emptyBorder_iff {D : (ℝ × ℝ → Fin d → ℂ) → ℝ × ℝ → Fin d → ℂ} :
    (emptyBorder d).IsFraming D (stripSections d) (stripTargets d) (stripForms d) ↔
      ∀ η ∈ stripTargets d, ∃! ξ, ξ ∈ stripSections d ∧ D ξ = η := by
  have e (ξ : ℝ × ℝ → Fin d → ℂ) (q : Fin 0 → ℝ) (η : ℝ × ℝ → Fin d → ℂ) (y : Fin 0 → ℝ) :
      Border.extend D (emptyBorder d).ψ (emptyBorder d).Q (emptyBorder d).M (ξ, q) = (η, y) ↔
        D ξ = η := by
    refine ⟨fun h => ?_, fun h => Prod.ext ?_ (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩
    · exact (add_zero _).symm.trans (congrArg Prod.fst h)
    · exact (add_zero _).trans h
  refine ⟨fun h η hη => ?_, fun h => ⟨fun j => Fin.elim0 j, fun i => Fin.elim0 i,
    fun _ _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _,
    fun _ _ _ => Subsingleton.elim (α := Fin 0 → ℝ) _ _, fun η hη y => ?_⟩⟩
  · obtain ⟨⟨ξ, q⟩, ⟨hξ, hx⟩, hu⟩ := h.2.2.2.2 η hη Fin.elim0
    exact ⟨ξ, ⟨hξ, (e _ _ _ _).1 hx⟩, fun ξ' h' => congrArg Prod.fst
      (hu (ξ', q) ⟨h'.1, (e _ _ _ _).2 h'.2⟩)⟩
  · obtain ⟨ξ, ⟨hξ, hx⟩, hu⟩ := h η hη
    exact ⟨(ξ, Fin.elim0), ⟨hξ, (e _ _ _ _).2 hx⟩, fun x hx' => Prod.ext
      (hu _ ⟨hx'.1, (e _ _ _ _).1 hx'.2⟩) (Subsingleton.elim (α := Fin 0 → ℝ) _ _)⟩

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {Tα Tβ : Set X} {o : CoherentOrientation 𝒥 Tα Tβ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {K : StripFamily 𝓘(ℝ, Fin d → ℂ) X} {T : ℝ} {x y : ↥(Tα ∩ Tβ)}
  {φ : WhitneyClass Tα Tβ (x : X) y} {u : C(Metric.closedBall (0 : ℂ) 1, X)}

/-- **The sign of a strip by orientations of determinant lines.** Let the family be `J` before the
time `-T` and constant after `T`. A strip has the sign `ε` if and only if a linearisation along it
is an isomorphism and, for its operators for the cut families, there is a continuous family `ν` of
orientations of the determinant lines which at the one end is the orientation that the system `o`
gives to the operator of `J`, and at the other end is `ε` times the canonical orientation of an
isomorphism. -/
theorem hasStripSign_iff_exists_ray (hJ : ∀ t ≤ -T, ∀ s, K s t = J s)
    (hT : ∀ t, T ≤ t → ∀ s, K s t = K s T) (ε : ℤˣ) :
    HasStripSign o J K T φ u ε ↔
      J ∈ 𝒥 ∧ u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K Tα Tβ (x : X) y φ ∧
        ∃ r : StripRep d X, r.IsOver φ ∧
          (∀ p ∈ HeegaardFloer.strip, r.map p = diskExtension u (stripPoint p)) ∧
          IsFamilyLinearization r K ∧
          (∀ η ∈ stripTargets d, ∃! ξ, ξ ∈ stripSections d ∧ familyOperator r K ξ = η) ∧
          ∃ ν : ∀ τ ∈ Icc (0 : ℝ) 1,
              Module.Ray ℝ
                (Line (isLinearMap_familyOperator r (cutPath K T τ)) (targetSubmodule d)),
            IsContinuousOrientation (stripForms d) ν ∧
              (∀ f : StripBorder d,
                f.IsFraming (r.operator J) (stripSections d) (stripTargets d) (stripForms d) →
                  (o.sign φ J r f = 1 ↔ IsInducedBy f (ν 0 (by simp)))) ∧
              IsInducedBy (emptyBorder d) (ε • ν 1 (by simp)) := by
  have hT' := le_abs_self T
  have h0 (r : StripRep d X) : familyOperator r (cutPath K T 0) = r.operator J := by
    have h (t : ℝ) : (fun s => cutPath K T 0 s t) = J := funext fun s => hJ _ (by
      rw [sweepTime]
      rcases le_total ((2 * 0 - 1) * (|T| + 2) + 1) t with h | h
      · rw [Real.smoothTransition.one_of_one_le (by linarith)]
        linarith
      · nlinarith [Real.smoothTransition.nonneg (t - (2 * 0 - 1) * (|T| + 2)),
          mul_nonneg (sub_nonneg.2 (Real.smoothTransition.le_one (t - (2 * 0 - 1) * (|T| + 2))))
            (sub_nonneg.2 h)]) s
    exact funext fun ξ => funext fun p => congrArg (fun L => r.operator L ξ p) (h p.2)
  have h1 : cutPath K T 1 = K := funext fun s => funext fun t => by
    rcases le_total t ((2 * 1 - 1) * (|T| + 2)) with h | h
    · change K s (t + Real.smoothTransition (t - (2 * 1 - 1) * (|T| + 2)) * _) = K s t
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, add_zero]
    · refine (hT _ ?_ s).trans (hT t (by linarith) s).symm
      rw [sweepTime]
      nlinarith [Real.smoothTransition.le_one (t - (2 * 1 - 1) * (|T| + 2))]
  have hsign (τ ρ : ℤˣ) : (τ : ℤ) * ρ = 1 ↔ (ρ : ℤ) = τ := by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rcases Int.units_eq_one_or ρ with rfl | rfl <;>
      simp
  constructor
  · rintro ⟨hJm, hu, r, f, s, hr, hmap, hlin, he, hf, hs, hε⟩
    obtain ⟨σ, rfl⟩ : IsUnit s := isUnit_of_mul_isUnit_left (hε ▸ ε.isUnit)
    obtain ⟨τ, hτ⟩ : ∃ τ : ℤˣ, o.sign φ J r f = τ := by
      rcases o.sign_eq_one_or φ J r f hJm hr hf with h | h
      exacts [⟨1, h⟩, ⟨-1, h⟩]
    rw [hτ, ← Units.val_mul, Units.val_inj] at hε
    obtain ⟨hf', -, hD, ν, hν, hν₀, hν₁⟩ := (transportSign_iff_exists_ray
      (U0 := sectionSubmodule d) (T0 := targetSubmodule d) σ).1 hs
    refine ⟨hJm, hu, r, hr, hmap, hlin, isFraming_emptyBorder_iff.1 he, fun t ht => τ • ν t ht,
      hν.smul τ, fun g hg => ?_, ?_⟩
    · obtain ⟨ρ, hρ⟩ := isUnit_relSign (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
        (isLinearMap_operator r J) hf hg
      rw [isInducedBy_smul_iff hf' (by rwa [h0]) hν₀, o.sign_mul_relSign φ J r f g hJm hr hf hg, hτ,
        h0]
      exact hρ ▸ hsign τ ρ
    · rw [hε, smul_smul, mul_assoc, Int.units_mul_self, mul_one]
      exact hν₁
  · rintro ⟨hJm, hu, r, hr, hmap, hlin, he, ν, hν, hν₀, hν₁⟩
    obtain ⟨N, t, g, ht₀, -, hm, hg⟩ := id hν
    obtain ⟨hg', σ, hσ⟩ := hg 0
    have hI : (0 : ℝ) ∈ Icc (t (Fin.castSucc 0)) (t (Fin.succ 0)) :=
      ⟨ht₀.le, ht₀.ge.trans (hm.monotone (Fin.castSucc_le_succ (0 : Fin (N + 1))))⟩
    have hf := hg'.1 0 hI
    have hf₀ : (g 0).IsFraming (r.operator J) (stripSections d) (stripTargets d)
        (stripForms d) := by rwa [← h0]
    have hσ₀ := hσ 0 (by simp) hI
    have hs : o.sign φ J r (g 0) = σ := by
      rcases Int.units_eq_one_or σ with rfl | rfl
      · exact (hν₀ (g 0) hf₀).2 (by rwa [one_smul] at hσ₀)
      · refine (o.sign_eq_one_or φ J r (g 0) hJm hr hf₀).resolve_left fun h => ?_
        have h' := (isInducedBy_smul_iff hf hf ((hν₀ (g 0) hf₀).1 h) (-1)).1 hσ₀
        rw [relSign_self hf (sectionSubmodule d).zero_mem (targetSubmodule d).zero_mem
          (isLinearMap_familyOperator r _).map_zero] at h'
        exact absurd h' (by decide)
    refine ⟨hJm, hu, r, g 0, (ε * σ : ℤˣ), hr, hmap, hlin, isFraming_emptyBorder_iff.2 he, hf₀,
      (transportSign_iff_exists_ray (U0 := sectionSubmodule d) (T0 := targetSubmodule d) _).2
        ⟨hf, ?_, fun t _ => isLinearMap_familyOperator r _, fun t ht => σ • ν t ht, hν.smul σ, hσ₀,
          ?_⟩, ?_⟩
    · rw [h1]
      exact isFraming_emptyBorder_iff.2 he
    · rwa [smul_smul, mul_assoc, Int.units_mul_self, mul_one]
    · rw [hs, ← Units.val_mul, mul_assoc, Int.units_mul_self, mul_one]

end FarFloer.ContactIndependence
