/-
Pushing along a two-sided collar.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.SeamTriple
import Mathlib.Topology.UnitInterval

/-!
# Pushing along a two-sided collar

An open embedding `b : ℝ × S → X` with compact `S` gives homotopies of the identity of `X` which
move the points of height less than `ε` along the lines of the collar.  For a seam of two
manifolds they move either side off the seam, keeping it on its side: this is what the locality
of the signature asks of the boundary of the first half.

## Main results

* `BordismPresentation.SignatureLayer.exists_push`.
* `BordismPresentation.SignatureLayer.exists_push_off_seam`.
-/

open scoped Manifold ContDiff Topology
open Set Function BordismB

noncomputable section

namespace BordismPresentation.SignatureLayer

/-- **Pushing along a two-sided collar**, with the speed `w` at the level zero. -/
theorem exists_push {X S : Type} [TopologicalSpace X] [T2Space X] [TopologicalSpace S]
    [CompactSpace S] {b : ℝ × S → X} (hb : Topology.IsOpenEmbedding b) (w : C(S, ℝ)) {ε : ℝ} :
    ∃ Φ : C(unitInterval × X, X), (∀ x, Φ (0, x) = x) ∧
      (∀ τ σ s, Φ (τ, b (σ, s)) = b (σ + (τ : ℝ) * w s * max (ε - |σ|) 0, s)) ∧
      ∀ τ x, x ∉ range b → Φ (τ, x) = x := by
  classical
  let f : unitInterval × X → X := fun z =>
    if h : z.2 ∈ range b then
      b (h.choose.1 + (z.1 : ℝ) * w h.choose.2 * max (ε - |h.choose.1|) 0, h.choose.2)
    else z.2
  have hfb : ∀ τ σ s, f (τ, b (σ, s)) = b (σ + (τ : ℝ) * w s * max (ε - |σ|) 0, s) := by
    intro τ σ s
    have h : b (σ, s) ∈ range b := mem_range_self _
    simp only [f, dif_pos h, hb.injective h.choose_spec]
  have hout : ∀ τ σ s, ε ≤ |σ| → f (τ, b (σ, s)) = b (σ, s) := fun τ σ s h => by
    rw [hfb, max_eq_right (sub_nonpos.2 h), mul_zero, add_zero]
  have hband : IsClosed (b '' (Icc (-ε) ε ×ˢ univ)) :=
    ((isCompact_Icc.prod isCompact_univ).image hb.continuous).isClosed
  have hf : Continuous f := by
    refine continuous_iff_continuousAt.2 fun ⟨τ, x⟩ => ?_
    by_cases hx : x ∈ range b
    · obtain ⟨⟨σ, s⟩, rfl⟩ := hx
      refine ((Topology.IsOpenEmbedding.id.prodMap hb).continuousAt_iff (g := f)
        (x := (τ, (σ, s)))).1 ?_
      refine (show Continuous fun z : unitInterval × ℝ × S =>
        b (z.2.1 + (z.1 : ℝ) * w z.2.2 * max (ε - |z.2.1|) 0, z.2.2) from
          hb.continuous.comp (by fun_prop)).continuousAt.congr (.of_forall fun z => ?_)
      exact (hfb z.1 z.2.1 z.2.2).symm
    · have hx' : x ∈ (b '' (Icc (-ε) ε ×ˢ univ))ᶜ := fun h => hx (image_subset_range _ _ h)
      refine (continuous_snd.continuousAt (x := (τ, x))).congr ?_
      filter_upwards [(hband.isOpen_compl.preimage continuous_snd).mem_nhds hx'] with z hz
      by_cases hz' : z.2 ∈ range b
      · obtain ⟨⟨σ', s'⟩, e⟩ := hz'
        show z.2 = f (z.1, z.2)
        rw [← e, hout]
        by_contra hσ
        exact hz ⟨(σ', s'), ⟨abs_le.1 (not_le.1 hσ).le, mem_univ _⟩, e⟩
      · simp only [f, dif_neg hz']
  refine ⟨⟨f, hf⟩, fun x => ?_, hfb, fun τ x hx => dif_neg hx⟩
  show f (0, x) = x
  by_cases hx : x ∈ range b
  · obtain ⟨⟨σ, s⟩, rfl⟩ := hx
    simp [hfb]
  · exact dif_neg hx

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {Y : Type} [TopologicalSpace Y] [ChartedSpace H' Y] [IsManifold J ∞ Y] [CompactSpace Y]
  {U : Type} [TopologicalSpace U] [ChartedSpace H U] [IsManifold I ∞ U] [T2Space U]
  {V : Type} [TopologicalSpace V] [ChartedSpace H V] [IsManifold I ∞ V] [T2Space V]
  {X : Type} [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  {cU : EuclideanHalfSpace 1 × Y → U} {cV : EuclideanHalfSpace 1 × Y → V}
  {oU : Manifold.Orientation I U} {oV : Manifold.Orientation I V}
  {oX : Manifold.Orientation I X} {u : U → X} {v : V → X}

/-- The closure of the outside of the second side of a seam is pushed off it, keeping it on its
side. -/
theorem exists_push_off_seam [CompactSpace U] (h : IsSeamGluing I J cU cV oU oV oX u v)
    (hU : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cU) (hUi : Injective cU)
    (hV : IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ cV) (hVi : Injective cV) :
    ∃ Φ : C(unitInterval × X, X), (∀ x, Φ (0, x) = x) ∧
      (∀ τ, ∀ x ∈ closure (range v)ᶜ, Φ (τ, x) ∈ closure (range v)ᶜ) ∧
      ∀ x ∈ closure (range v)ᶜ, Φ (1, x) ∉ range v := by
  obtain ⟨⟨hu, hv⟩, -, ⟨hcov, hagree⟩, -⟩ := id h
  have hb := Signature.isOpenEmbedding_seamBicollar_of_isSeamGluing h hU hUi hV hVi
  set b := seamBicollar cU cV u v
  obtain ⟨Φ, hΦ0, hΦb, hΦout⟩ := exists_push hb (ContinuousMap.const Y (-1)) (ε := 1)
  have hright := Signature.seamBicollar_mem_range_right_iff h hUi
  -- the closure of the outside is the first side
  have hseam : ∀ y, b (0, y) ∈ closure (range v)ᶜ := fun y => by
    refine mem_closure_of_tendsto (((hb.continuous.comp (Continuous.prodMk_left y)).tendsto
      0).mono_left nhdsWithin_le_nhds) ((eventually_mem_nhdsWithin (s := Iio (0 : ℝ))).mono
        fun σ hσ hm => ?_)
    exact (not_le.2 hσ) ((hright σ y).1 hm)
  have hside : closure (range v)ᶜ = range u := by
    refine subset_antisymm (closure_minimal (fun x hx =>
      (hcov.ge (mem_univ x)).resolve_right hx) (isCompact_range hu).isClosed) ?_
    rintro _ ⟨a, rfl⟩
    by_cases ha : u a ∈ range v
    · obtain ⟨c, hc⟩ := ha
      obtain ⟨y, rfl, -⟩ := (hagree a c).1 hc.symm
      simpa [b, seamBicollar] using hseam y
    · exact subset_closure ha
  have hkey : ∀ τ x, x ∈ range u → (Φ (τ, x) ∈ range u ∧
      (τ = 1 → Φ (τ, x) ∉ range v)) := by
    intro τ x hx
    by_cases hxb : x ∈ range b
    · obtain ⟨⟨σ, y⟩, rfl⟩ := hxb
      have hσ : σ ≤ 0 := by
        by_contra hσ
        obtain ⟨a, ha⟩ := hx
        obtain ⟨c, hc⟩ := (hright σ y).2 (not_le.1 hσ).le
        obtain ⟨y', rfl, -⟩ := (hagree a c).1 (ha.trans hc.symm)
        have hy' : b (0, y') = b (σ, y) := (by simp [b, seamBicollar] : b (0, y') = _).trans ha
        exact hσ (congrArg Prod.fst (hb.injective hy')).ge
      have hle : σ + (τ : ℝ) * -1 * max (1 - |σ|) 0 ≤ 0 := by
        nlinarith [τ.2.1, le_max_right (1 - |σ|) (0 : ℝ)]
      rw [hΦb, ContinuousMap.const_apply]
      refine ⟨⟨_, (Signature.seamBicollar_of_nonpos_left cU cV u v hle y).symm⟩, fun hτ hm => ?_⟩
      have hge := (hright _ y).1 hm
      subst hτ
      rw [Set.Icc.coe_one, abs_of_nonpos hσ] at hge
      rcases le_total (1 + σ) 0 with h1 | h1
      · rw [max_eq_right (by linarith)] at hge
        linarith
      · rw [max_eq_left (by linarith)] at hge
        linarith
    · rw [hΦout τ x hxb]
      refine ⟨hx, fun _ hm => hxb ?_⟩
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, hc⟩ := hm
      obtain ⟨y, rfl, -⟩ := (hagree a c).1 hc.symm
      exact ⟨(0, y), by simp [b, seamBicollar]⟩
  refine ⟨Φ, hΦ0, fun τ x hx => ?_, fun x hx => ?_⟩
  · rw [hside] at hx ⊢
    exact (hkey τ x hx).1
  · rw [hside] at hx
    exact (hkey 1 x hx).2 rfl

end BordismPresentation.SignatureLayer
