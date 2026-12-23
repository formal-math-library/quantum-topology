/-
Generalized framed links: the ends of the arcs over the punctures.
-/
import Canon.Skein.RogerYang.Link
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Generalized framed links by the conditions of Roger and Yang

Roger and Yang ask that the two ends of the strip of an arc be embedded in `V × [0, 1]` with their
orientation, where `V` is the finite set of punctures, and that the rest of the strip be embedded
over the complement of `V`.  The library asks for ends which are vertical segments and are run
through upwards.  For finitely many punctures the two conditions agree.

## Main definition

* `Checks.GeneralizedFramedLink.IsEmbeddedOver V c a`: the conditions of the source on annuli `c`
  and strips `a`.

## Main result

* `Checks.GeneralizedFramedLink.isLinkParam_iff`: they are those of the library.
-/

open Set Function Skein Skein.RogerYang
open scoped Manifold ContDiff

namespace Checks.GeneralizedFramedLink

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {V : Set Sbar}

/-- The conditions of Roger and Yang on a map from a disjoint union of annuli and strips to the
thickened surface. -/
structure IsEmbeddedOver (V : Set Sbar) {n m : ℕ} (c : Fin n → ℝ × ℝ → Sbar × ℝ)
    (a : Fin m → ℝ × ℝ → Sbar × ℝ) : Prop where
  /-- The annuli are disjoint and embedded. -/
  annuli : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c
  /-- They lie over the punctured surface. -/
  annuli_notMem : ∀ p ∈ bandSet c, p.1 ∉ V
  /-- The strips are smooth, up to their boundary. -/
  smooth : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (a j) bandRect
  /-- They are immersed. -/
  immersed : ∀ j, ∀ p ∈ bandRect, Injective
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (a j) bandRect p)
  /-- They are disjoint and injective. -/
  eq_of_apply_eq : ∀ j j', ∀ p ∈ bandRect, ∀ p' ∈ bandRect, a j p = a j' p' → j = j' ∧ p = p'
  /-- They do not meet the annuli. -/
  disjoint : Disjoint (bandSet c) (arcBandSet a)
  /-- Between its ends a strip lies over the punctured surface. -/
  between_notMem : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∉ V
  /-- Its ends lie over punctures. -/
  end_mem : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1, (a j (t, s)).1 ∈ V
  /-- They are embedded there with their orientation: the height has a positive derivative. -/
  end_pos : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s ∈ Icc (-1 : ℝ) 1,
    0 < derivWithin (fun r => (a j (t, r)).2) (Icc (-1) 1) s

/-- The height is smooth along a segment across a strip. -/
theorem contDiffOn_height {a : ℝ × ℝ → Sbar × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) :
    ContDiffOn ℝ ∞ (fun r => (a (t, r)).2) (Icc (-1) 1) :=
  contMDiffOn_iff_contDiffOn.1 (contMDiff_snd.comp_contMDiffOn (ha.comp
    (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ hr => ⟨ht, hr⟩))

/-- If a strip is immersed and a segment across it is vertical, then the derivative of the height
along this segment has no zero. -/
theorem derivWithin_ne_zero {a : ℝ × ℝ → Sbar × ℝ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ha : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ a bandRect) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1)
    (hinj : Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) a bandRect (t, s)))
    (hv : ∀ r ∈ Icc (-1 : ℝ) 1, (a (t, r)).1 = (a (t, 0)).1) :
    derivWithin (fun r => (a (t, r)).2) (Icc (-1) 1) s ≠ 0 := by
  intro h0
  have hd := ((contDiffOn_height ht ha).differentiableOn (by simp) s hs).hasDerivWithinAt
  rw [h0] at hd
  have h1 := ((hasMFDerivWithinAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓡 2) (a (t, 0)).1 (Icc (-1) 1) s
    ).prodMk hd.hasFDerivWithinAt.hasMFDerivWithinAt).congr_mono
      (f₁ := fun r => a (t, r)) (fun r hr => Prod.ext (hv r hr) rfl) (Prod.ext (hv s hs) rfl)
      Subset.rfl
  have h2 := ((ha (t, s) ⟨ht, hs⟩).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.comp s
    (((hasFDerivAt_prodMk_right t s).hasFDerivWithinAt (s := Icc (-1 : ℝ) 1)).hasMFDerivWithinAt)
    (fun r hr => ⟨ht, hr⟩)
  have h3 := ((uniqueDiffOn_Icc (by norm_num)) s hs).uniqueMDiffWithinAt.eq h2 h1
  have h4 : mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) a bandRect (t, s) ((0, 1) : ℝ × ℝ) =
      0 := by
    refine (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ => L 1) h3).trans ?_
    exact Prod.ext rfl (smul_zero (1 : ℝ))
  have h5 : ((0, 1) : ℝ × ℝ) = 0 := hinj (h4.trans (map_zero _).symm)
  exact one_ne_zero (congrArg Prod.snd h5)

/-- **Generalized framed links are those of Roger and Yang.**  For a finite set of punctures the
maps `c` and `a` parametrise a link of the library exactly when they satisfy the conditions of the
source. -/
theorem isLinkParam_iff [T2Space Sbar] (hV : V.Finite) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → Sbar × ℝ} {a : Fin m → ℝ × ℝ → Sbar × ℝ} :
    IsLinkParam V c a ↔ IsEmbeddedOver V c a := by
  have hI : ∀ t ∈ ({0, 1} : Set ℝ), t ∈ Icc (0 : ℝ) 1 := by
    rintro t (rfl | rfl) <;> simp
  constructor
  · rintro ⟨hc, hcV, ha, hinj, hemb, hend, hvert, hmono, hdisj⟩
    refine ⟨hc, hcV, ha, hinj, hemb, hdisj, fun j t ht s hs h => ?_, fun j t ht s hs =>
      (hend j (t, s) ⟨hI t ht, hs⟩).2 ht, fun j t ht s hs => ?_⟩
    · rcases (hend j (t, s) ⟨Ioo_subset_Icc_self ht, hs⟩).1 h with e | e
      exacts [ht.1.ne' e, ht.2.ne e]
    · have hm : MonotoneOn (fun r => (a j (t, r)).2) (Icc (-1) 1) := (hmono j t ht).monotoneOn
      exact hm.derivWithin_nonneg.lt_of_ne'
        (derivWithin_ne_zero (hI t ht) (ha j) hs (hinj j _ ⟨hI t ht, hs⟩) (hvert j t ht))
  · rintro ⟨hc, hcV, ha, hinj, hemb, hdisj, hin, hend, hpos⟩
    refine ⟨hc, hcV, ha, hinj, hemb, fun j p hp => ⟨fun h => ?_, fun h => hend j p.1 h p.2 hp.2⟩,
      fun j t ht s hs => ?_, fun j t ht => ?_, hdisj⟩
    · by_contra hne
      push Not at hne
      exact hin j p.1 ⟨hp.1.1.lt_of_ne' hne.1, hp.1.2.lt_of_ne hne.2⟩ p.2 hp.2 h
    · have hc : ContinuousOn (fun r => (a j (t, r)).1) (Icc (-1) 1) :=
        continuous_fst.comp_continuousOn ((ha j).continuousOn.comp (by fun_prop)
          fun r hr => ⟨hI t ht, hr⟩)
      exact isPreconnected_Icc.constant_of_mapsTo hV.isDiscrete hc (hend j t ht) hs (by simp)
    · refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
        (contDiffOn_height (hI t ht) (ha j)).continuousOn fun s hs => ?_
      rw [interior_Icc] at hs
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)]
      exact hpos j t ht s (Ioo_subset_Icc_self hs)

end Checks.GeneralizedFramedLink
