/-
Fillings cut out of a closed manifold by a regular level.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.Double
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.FlowEnd
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.ReversedSlices

/-!
# Fillings cut out by a regular level

The points whose orbits under a gradient-like field go below a regular level are a filling of the
level, and the closed manifold is the double of this filling and of that of the points whose
orbits go above.

## Main results

* `BordismPresentation.Signature.isFlowEnd_sublevel`: the filling below a regular level.
* `BordismPresentation.Signature.delta_filling_eq_mk`: the class of the manifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Canon

noncomputable section

namespace BordismPresentation.Signature

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] [T2Space X] [CompactSpace X] {o : Manifold.Orientation (𝓡 4) X}
  {f : X → ℝ} {V : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X}
  {Y : BordismB.ClosedOrientedManifold 3} {κ : Y.carrier → X} {c : ℝ}

/-- The points whose orbit goes below a regular level, their compact part up to the level. -/
theorem isFlowEnd_sublevel (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (h : IsGradientLike f V)
    (hφ : IsFlowOf φ V) (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    (hκ : IsFlowSlice o.toOther V Y.orientation.toOther κ) (hi : Injective κ)
    (hr : range κ = f ⁻¹' {c}) :
    IsFlowEnd φ V o (sublevelOrbits f φ c) {x | f x ≤ c} κ := by
  have hκc : ∀ y, f (κ y) = c := fun y => hr.subset (mem_range_self y)
  have hmono : ∀ y, StrictMono fun t => f (φ t (κ y)) := fun y =>
    h.strictMono_height hφ hf fun e => hc _ e (hκc y)
  have hinv : ∀ x, (∃ s, f (φ s x) < c) → ∀ t, ∃ s, f (φ s (φ t x)) < c := by
    rintro x ⟨s, hs⟩ t
    exact ⟨s - t, by rwa [← hφ.map_add, sub_add_cancel]⟩
  have hmem : ∀ t y, φ t (κ y) ∈ sublevelOrbits f φ c := fun t y => hinv (κ y)
    ⟨-1, by simpa [hφ.map_zero, hκc] using hmono y (show (-1 : ℝ) < 0 by norm_num)⟩ t
  refine ⟨hφ, ?_, hinv, hκ, ?_, (isClosed_le hf.continuous continuous_const).isCompact, ?_, ?_, ?_⟩
  · rw [sublevelOrbits, ofPred_exists]
    exact isOpen_iUnion fun t =>
      isOpen_lt (hf.continuous.comp (hφ.contMDiff_time t).continuous) continuous_const
  · rintro ⟨s, y⟩ ⟨t, z⟩ (e : φ s (κ y) = φ t (κ z))
    have e' : φ (-t + s) (κ y) = κ z := by rw [hφ.map_add, e, hφ.neg_apply]
    have h0 : -t + s = 0 := (hmono y).injective (by simp [e', hφ.map_zero, hκc])
    rw [h0, hφ.map_zero] at e'
    rw [hi e', show s = t by linarith]
  · rintro x (hx : f x ≤ c)
    rcases hx.lt_or_eq with hlt | heq
    · exact ⟨0, by rwa [hφ.map_zero]⟩
    · obtain ⟨y, rfl⟩ := hr.superset heq
      simpa [hφ.map_zero] using hmem 0 y
  · ext x
    constructor
    · rintro ⟨⟨s, hs⟩, hn⟩
      have hgt : c < f x := not_le.1 hn
      have hcont : Continuous fun t => f (φ t x) :=
        hf.continuous.comp (hφ.continuous.comp (Continuous.prodMk_left x))
      obtain ⟨t, -, ht⟩ := intermediate_value_uIcc hcont.continuousOn (a := s) (b := (0 : ℝ))
        (mem_uIcc.2 (.inl ⟨hs.le, by simpa [hφ.map_zero] using hgt.le⟩))
      obtain ⟨y, hy⟩ := hr.superset ht
      refine ⟨(-t, y), show (0 : ℝ) < -t from lt_of_not_ge fun hle => ?_, by
        simp [hy, hφ.neg_apply]⟩
      have := h.monotone_height hφ hf x (show (0 : ℝ) ≤ t by linarith)
      simp only [hφ.map_zero, ht] at this
      linarith
    · rintro ⟨⟨t, y⟩, ht : 0 < t, rfl⟩
      exact ⟨hmem t y, fun hle : f (φ t (κ y)) ≤ c =>
        (hle.trans (by simp [hφ.map_zero, hκc])).not_gt (hmono y ht)⟩
  · convert isOpen_lt hf.continuous continuous_const (g := fun _ => c) using 1
    ext x
    rw [hr]
    exact ⟨fun hx => lt_of_le_of_ne (show f x ≤ c from hx.1) hx.2,
      fun (hx : f x < c) => ⟨show f x ≤ c from hx.le, hx.ne⟩⟩

/-- The filling above a regular level is that below it of the reversed function and field. -/
theorem isFlowEnd_superlevel (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (h : IsGradientLike f V)
    (hφ : IsFlowOf φ V) (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    (hκ : IsFlowSlice o.toOther V Y.orientation.toOther κ) (hi : Injective κ)
    (hr : range κ = f ⁻¹' {c}) :
    IsFlowEnd (fun t => φ (-t)) (fun x => -V x) (-o) (sublevelOrbits (fun x => -f x)
      (fun t => φ (-t)) (-c)) {x | -f x ≤ -c} κ :=
  isFlowEnd_sublevel hf.neg h.neg hφ.reverse
    (fun p hp e => hc p (isCriticalPoint_neg_iff.1 hp) (neg_injective e))
    (by rw [Manifold.Orientation.toOther_neg]; exact isFlowSlice_neg_iff.2 hκ) hi
    (by rw [hr]; ext x; simp)

/-- A closed manifold is the double of the fillings below and above a regular level. -/
theorem delta_filling_eq_mk {M : BordismB.ClosedOrientedManifold 4} [Nonempty Y.carrier]
    {f : M.carrier → ℝ} {V : M.carrier → EuclideanSpace ℝ (Fin 4)}
    {φ : ℝ → M.carrier → M.carrier} {A B K L : Set M.carrier} {κ : Y.carrier → M.carrier}
    (hf : Continuous f) (hφ : IsFlowOf φ V) (hr : range κ = f ⁻¹' {c})
    (hA : IsFlowEnd φ V M.orientation A K κ) (hAe : A = sublevelOrbits f φ c)
    (hB : IsFlowEnd (fun t => φ (-t)) (fun x => -V x) (-M.orientation) B L κ)
    (hBe : B = sublevelOrbits (fun x => -f x) (fun t => φ (-t)) (-c)) :
    hA.filling.delta hB.filling = BordismB.BordismGroup.mk M := by
  refine Filling.delta_eq_mk_of_cover _ _ M (f := Subtype.val) (g := Subtype.val)
    (Manifold.isLocalDiffeomorph_subtype_val _) (Manifold.isLocalDiffeomorph_subtype_val _)
    (M.orientation.restrictOpens_preserves _) ?_ Subtype.val_injective Subtype.val_injective
    (fun t y => show φ t (κ y) = φ (- -t) (κ y) by rw [neg_neg]) ?_ ?_
  · intro x
    have e : -hB.filling.orientation = M.orientation.restrictOpens ⟨B, hB.isOpen⟩ := by
      ext1
      exact neg_neg (M.orientation.toFun _)
    rw [e]
    exact M.orientation.restrictOpens_preserves _ x
  · rintro ⟨x, hxA⟩ ⟨z, hz⟩ (rfl : x = z)
    obtain ⟨t, ht⟩ : x ∈ sublevelOrbits f φ c := hAe ▸ hxA
    obtain ⟨s, hs⟩ : x ∈ sublevelOrbits (fun x => -f x) (fun t => φ (-t)) (-c) := hBe ▸ hz
    have hcont : Continuous fun u => f (φ u x) :=
      hf.comp (hφ.continuous.comp (Continuous.prodMk_left x))
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hcont.continuousOn (a := t) (b := -s)
      (mem_uIcc.2 (.inl ⟨ht.le, (neg_lt_neg_iff.1 hs).le⟩))
    obtain ⟨y, hy⟩ := hr.superset hu
    exact ⟨(-u, y), Subtype.ext (show φ (-u) (κ y) = x by rw [hy, hφ.neg_apply])⟩
  · rw [eq_univ_iff_forall]
    intro x
    rcases lt_trichotomy (f x) c with hlt | heq | hgt
    · exact .inl ⟨⟨x, hAe.symm ▸ ⟨0, by rwa [hφ.map_zero]⟩⟩, rfl⟩
    · obtain ⟨y, rfl⟩ := hr.superset heq
      exact .inl ⟨⟨κ y, hA.mem y⟩, rfl⟩
    · exact .inr ⟨⟨x, hBe.symm ▸ ⟨0, by simpa [hφ.map_zero] using hgt⟩⟩, rfl⟩

end BordismPresentation.Signature

end
