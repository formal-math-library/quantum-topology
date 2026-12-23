/-
The components left by a handleslide keep their basepoints.
-/
import Canon.Geometry.Manifold.RiemannSurface
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Manifold3.Handlebody
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The components left by a handleslide

A connected piece that is glued to one component of an open set changes no component, so if every
component holds exactly one of given points before, it does so afterwards.  The pair of pants of
a handleslide is such a piece on either side: with the old circle removed the pants join the
component beyond the new circle, with the new one removed that beyond the old.

## Main results

* `FloerAnalysis.BP.existsUnique_component_glue`: gluing a piece to one component.
* `FloerAnalysis.BP.existsUnique_component_slide`: the property after a handleslide.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.BP

variable {X : Type*} [TopologicalSpace X]

/-- **Gluing a piece to one component.**  In an open set `U` let the preconnected piece `R`, with
open rest, border only the component of `e₀` of the rest.  Then each component of `U` holds one
of the points off `R` exactly when each component of the rest does. -/
theorem existsUnique_component_glue [LocallyConnectedSpace X] {U R : Set X}
    (hR : R ⊆ U) (hE : IsOpen (U \ R)) (hRc : IsPreconnected R) {e₀ : X} (he₀ : e₀ ∈ U \ R)
    (hadj : ∀ x ∈ R, ∀ᶠ y in 𝓝 x, y ∈ U \ R → y ∈ connectedComponentIn (U \ R) e₀)
    (hcl : (R ∩ closure (connectedComponentIn (U \ R) e₀)).Nonempty)
    {k : ℕ} {w : Fin k → X} (hw : ∀ m, w m ∉ R) :
    (∀ q ∈ U, ∃! m, w m ∈ connectedComponentIn U q) ↔
      ∀ q ∈ U \ R, ∃! m, w m ∈ connectedComponentIn (U \ R) q := by
  set E := U \ R with hEdef
  set C := connectedComponentIn E e₀ with hCdef
  have hCE : C ⊆ E := connectedComponentIn_subset _ _
  have hA : IsPreconnected (R ∪ C) := by
    obtain ⟨x, hxR, hxC⟩ := hcl
    have h1 : IsPreconnected (C ∪ {x}) :=
      (isPreconnected_connectedComponentIn (F := E) (x := e₀)).subset_closure subset_union_left
        (union_subset subset_closure (singleton_subset_iff.2 hxC))
    have h2 := h1.union x (Or.inr rfl) hxR hRc
    rwa [show C ∪ {x} ∪ R = R ∪ C by ext y; simp only [mem_union, mem_singleton_iff]; grind] at h2
  have hAU : R ∪ C ⊆ U := union_subset hR (hCE.trans sdiff_subset)
  -- the other components are components of `U`
  have hother : ∀ q ∈ E, q ∉ C → connectedComponentIn U q ⊆ connectedComponentIn E q := by
    intro q hq hqC
    set C' := connectedComponentIn E q
    have hclU : closure C' ∩ U ⊆ C' := by
      rintro y ⟨hy, hyU⟩
      by_cases hyR : y ∈ R
      · obtain ⟨v, hv, hvC'⟩ := mem_closure_iff_nhds.1 hy _ (hadj y hyR)
        refine absurd ?_ hqC
        rw [hCdef, connectedComponentIn_eq (hv (connectedComponentIn_subset _ _ hvC')),
          ← connectedComponentIn_eq hvC']
        exact mem_connectedComponentIn hq
      · have hyE : y ∈ E := ⟨hyU, hyR⟩
        obtain ⟨v, hv, hvC'⟩ := mem_closure_iff_nhds.1 hy _
          ((hE.connectedComponentIn).mem_nhds (mem_connectedComponentIn hyE))
        show y ∈ connectedComponentIn E q
        rw [connectedComponentIn_eq hvC', ← connectedComponentIn_eq hv]
        exact mem_connectedComponentIn hyE
    refine (isPreconnected_connectedComponentIn (F := U) (x := q)).subset_left_of_subset_union
      hE.connectedComponentIn isClosed_closure.isOpen_compl
      (disjoint_compl_right.mono_left subset_closure) ?_
      ⟨q, mem_connectedComponentIn hq.1, mem_connectedComponentIn hq⟩
    intro y hy
    by_cases h : y ∈ closure C'
    · exact Or.inl (hclU ⟨h, connectedComponentIn_subset _ _ hy⟩)
    · exact Or.inr h
  -- so the trace of a component of `U` on `E` is one component of `E`
  have htrace : ∀ q ∈ E, ∀ y, y ∈ E →
      (y ∈ connectedComponentIn U q ↔ y ∈ connectedComponentIn E q) := fun q hq y hy => by
    refine ⟨fun h => ?_, fun h => connectedComponentIn_mono q sdiff_subset h⟩
    by_cases hqC : q ∈ C
    · by_cases hyC : y ∈ C
      · rw [← connectedComponentIn_eq hqC]; exact hyC
      · have hq' : q ∈ connectedComponentIn E y := hother y hy hyC
          (connectedComponentIn_eq h ▸ mem_connectedComponentIn hq.1)
        rw [← connectedComponentIn_eq hq']
        exact mem_connectedComponentIn hy
    · exact hother q hq hqC h
  have hiff : ∀ q ∈ E, ((∃! m, w m ∈ connectedComponentIn U q) ↔
      ∃! m, w m ∈ connectedComponentIn E q) := fun q hq => by
    refine existsUnique_congr fun m => ?_
    constructor
    · exact fun h => (htrace q hq _ ⟨connectedComponentIn_subset _ _ h, hw m⟩).1 h
    · exact fun h => connectedComponentIn_mono q sdiff_subset h
  refine ⟨fun h q hq => (hiff q hq).1 (h q hq.1), fun h q hq => ?_⟩
  by_cases hqR : q ∈ R
  · rw [connectedComponentIn_eq (hA.subset_connectedComponentIn (Or.inl hqR) hAU
      (Or.inr (mem_connectedComponentIn he₀)))]
    exact (hiff e₀ he₀).2 (h e₀ he₀)
  · exact (hiff q ⟨hq, hqR⟩).2 (h q ⟨hq, hqR⟩)

/-- The part of the plane inside radius `3` or at a radius in `s`, beyond the two thresholds, is
preconnected when `s` is an interval in `[29/10, 3]` from `29/10` on. -/
theorem isPreconnected_pantsPart {P₀ P₁ : ℝ → Prop} (h₀ : ∀ a b, a ≤ b → P₀ a → P₀ b)
    (h₁ : ∀ a b, a ≤ b → P₁ a → P₁ b) (hP₀ : P₀ (19 / 10)) (hP₁ : P₁ (19 / 10)) {s : Set ℝ}
    (hs : IsPreconnected s) (hs29 : (29 / 10 : ℝ) ∈ s) (hsle : s ⊆ Icc (29 / 10) 3) :
    IsPreconnected {z : ℂ | P₀ ‖z‖ ∧ P₁ ‖z - 1‖ ∧ (‖z‖ < 29 / 10 ∨ ‖z‖ ∈ s)} := by
  set R := {z : ℂ | P₀ ‖z‖ ∧ P₁ ‖z - 1‖ ∧ (‖z‖ < 29 / 10 ∨ ‖z‖ ∈ s)}
  have hann : ∀ z : ℂ, ‖z‖ ∈ s → z ∈ R := fun z hz => by
    have h29 := (hsle hz).1
    have := norm_sub_norm_le z 1
    rw [norm_one] at this
    exact ⟨h₀ _ _ (by linarith) hP₀, h₁ _ _ (by linarith) hP₁, Or.inr hz⟩
  set A : Set ℂ := (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) '' (s ×ˢ sphere (0 : ℂ) 1)
  have hA : IsPreconnected A :=
    (hs.prod (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _)).image _
      (by fun_prop)
  have hmemA : ∀ z : ℂ, ‖z‖ ∈ s → z ∈ A := fun z hz => by
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) (hsle hz).1
    refine ⟨(‖z‖, z / (‖z‖ : ℂ)), ⟨hz, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self hpos.ne']
    · show (‖z‖ : ℂ) * (z / (‖z‖ : ℂ)) = z
      rw [mul_div_cancel₀ _ (by exact_mod_cast hpos.ne')]
  have hAR : A ⊆ R := by
    rintro _ ⟨⟨r, u⟩, ⟨hr, hu⟩, rfl⟩
    refine hann _ ?_
    rw [norm_mul, Complex.norm_real, mem_sphere_zero_iff_norm.1 hu, mul_one,
      Real.norm_of_nonneg (le_trans (by norm_num) (hsle hr).1)]
    exact hr
  refine isPreconnected_of_forall ((29 / 10 : ℝ) : ℂ) fun z hz => ?_
  have hb : ((29 / 10 : ℝ) : ℂ) ∈ A := hmemA _ (by rw [Complex.norm_real]; norm_num; exact hs29)
  rcases hz.2.2 with hlt | hs'
  swap
  · exact ⟨A, hAR, hb, hmemA z hs', hA⟩
  -- away from the axis to the ring
  set σ : ℝ := if 0 ≤ z.im then 1 else -1 with hσ
  set g : ℝ → ℂ := fun t => z + (σ * t : ℝ) * Complex.I with hg
  have hgc : Continuous g := by fun_prop
  have hdist : ∀ (c : ℝ), ∀ a b, 0 ≤ a → a ≤ b → ‖g a - c‖ ≤ ‖g b - c‖ := fun c a b ha hab => by
    have hn : ∀ t, ‖g t - c‖ ^ 2 = (z.re - c) ^ 2 + (z.im + σ * t) ^ 2 := fun t => by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [hg]
      ring
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [hn, hn, hσ]
    split_ifs with h <;> nlinarith
  have h6 : 29 / 10 ≤ ‖g 6‖ := by
    have h1 : ‖(σ * 6 : ℝ) * Complex.I‖ = 6 := by
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, hσ]
      split_ifs <;> norm_num
    have h2 := norm_sub_le (g 6) z
    rw [show g 6 - z = (σ * 6 : ℝ) * Complex.I by simp [hg], h1] at h2
    linarith
  obtain ⟨b, hbI, hb29⟩ : ∃ b ∈ Icc (0 : ℝ) 6, ‖g b‖ = 29 / 10 := by
    refine intermediate_value_Icc (by norm_num) hgc.norm.continuousOn ⟨?_, h6⟩
    simpa [hg] using hlt.le
  refine ⟨g '' Icc 0 b ∪ A, union_subset ?_ hAR, Or.inr hb,
    Or.inl ⟨0, ⟨le_rfl, hbI.1⟩, by simp [hg]⟩,
    (isPreconnected_Icc.image g hgc.continuousOn).union (g b)
      ⟨b, right_mem_Icc.2 hbI.1, rfl⟩ (hmemA _ (hb29 ▸ hs29)) hA⟩
  rintro _ ⟨t, ht, rfl⟩
  have e0 : g 0 = z := by simp [hg]
  have d0 := hdist 0 0 t le_rfl ht.1
  have d1 := hdist 1 0 t le_rfl ht.1
  have db := hdist 0 t b ht.1 ht.2
  simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, e0] at d0 d1 db
  refine ⟨h₀ _ _ d0 hz.1, h₁ _ _ d1 hz.2.1, ?_⟩
  rcases (db.trans hb29.le).lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr (h ▸ hs29)

variable [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]

/-- A map with injective differential carries neighbourhoods to neighbourhoods. -/
theorem image_mem_nhds_of_injective_mfderiv {P : ℂ → X} {z : ℂ}
    (hP : ∀ᶠ y in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P y)
    (hd : Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z)) {N : Set ℂ} (hN : N ∈ 𝓝 z) :
    P '' N ∈ 𝓝 (P z) := by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℂ, L = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P z := ⟨_, rfl⟩
  have hs : Surjective L :=
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (by rw [hL]; exact hd)
  obtain ⟨e, he0, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint hP ⟨hd, by rw [hL] at hs; exact hs⟩
  rw [he he0]
  refine mem_of_superset (e.toOpenPartialHomeomorph.image_mem_nhds he0
    (inter_mem hN (e.open_source.mem_nhds he0))) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨y, hy.1, he hy.2⟩

variable [T2Space X]

omit [T2Space X] in
/-- Next to a boundary circle of smooth pants lies a ring beyond it in one component of the open
set `E` that misses the pants. -/
theorem exists_ringComponent {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {E : Set X} {w : ℂ} {r sgn : ℝ}
    (hr : 0 < r) (hsgn : sgn = 1 ∨ sgn = -1) (hcU : sphere w r ⊆ U)
    (hE : ∀ᶠ z in 𝓝ˢ (sphere w r), P z ∈ E ↔ 0 < sgn * (‖z - w‖ - r)) :
    ∃ e₀ ∈ E, (∀ ζ ∈ sphere w r, ∀ᶠ y in 𝓝 (P ζ), y ∈ E → y ∈ connectedComponentIn E e₀) ∧
      ∀ ζ ∈ sphere w r, P ζ ∈ closure (connectedComponentIn E e₀) := by
  obtain ⟨O, hOo, hcO, hO⟩ := eventually_nhdsSet_iff_exists.1
    (hE.and (hU.mem_nhdsSet.2 hcU))
  obtain ⟨δ, hδ, hδO⟩ := (isCompact_sphere w r).exists_thickening_subset_open hOo hcO
  obtain ⟨ε, hε, hεr, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < r ∧ ε < δ :=
    ⟨min r δ / 2, by positivity, by linarith [min_le_left r δ],
      by linarith [min_le_right r δ]⟩
  set f : ℝ × ℂ → ℂ := fun p => w + ((r + sgn * p.1 : ℝ) : ℂ) * p.2 with hf
  have hfc : Continuous f := by fun_prop
  have hnorm : ∀ t u, |t| < r → ‖u‖ = 1 → ‖f (t, u) - w‖ = r + sgn * t := fun t u ht hu => by
    rw [hf]
    simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, hu, mul_one]
    refine Real.norm_of_nonneg ?_
    obtain ⟨h1, h2⟩ := abs_lt.1 ht
    rcases hsgn with rfl | rfl <;> linarith
  have hfO : ∀ t u, |t| < ε → ‖u‖ = 1 → f (t, u) ∈ O := fun t u ht hu => by
    refine hδO (mem_thickening_iff.2 ⟨f (0, u), ?_, ?_⟩)
    · rw [mem_sphere_iff_norm, hnorm 0 u (by simpa using hr) hu, mul_zero, add_zero]
    · rw [dist_eq_norm, show f (t, u) - f (0, u) = ((sgn * t : ℝ) : ℂ) * u by simp [hf]; ring,
        norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rcases hsgn with rfl | rfl <;> simp only [abs_neg, abs_one, one_mul] <;> linarith
  set T : Set (ℝ × ℂ) := Ioo 0 ε ×ˢ sphere (0 : ℂ) 1
  have habs : ∀ p ∈ T, |p.1| < ε ∧ ‖p.2‖ = 1 := fun p hp =>
    ⟨by rw [abs_of_pos hp.1.1]; exact hp.1.2, mem_sphere_zero_iff_norm.1 hp.2⟩
  have hring : ∀ p ∈ T, P (f p) ∈ E := fun p hp => by
    obtain ⟨h1, h2⟩ := habs p hp
    rw [(hO _ (hfO p.1 p.2 h1 h2)).1, hnorm _ _ (h1.trans hεr) h2]
    rcases hsgn with rfl | rfl <;> linarith [hp.1.1]
  have hcon : IsPreconnected ((P ∘ f) '' T) := by
    refine (isPreconnected_Ioo.prod (isPreconnected_sphere
      (by simp [Complex.rank_real_complex]) _ _)).image _ ?_
    exact hsm.continuousOn.comp hfc.continuousOn fun p hp =>
      (hO _ (hfO p.1 p.2 (habs p hp).1 (habs p hp).2)).2
  set p₀ : ℝ × ℂ := (ε / 2, 1)
  have hp₀ : p₀ ∈ T :=
    ⟨⟨show 0 < ε / 2 by linarith, show ε / 2 < ε by linarith⟩, by simp [p₀]⟩
  have hsub : (P ∘ f) '' T ⊆ connectedComponentIn E (P (f p₀)) :=
    hcon.subset_connectedComponentIn ⟨p₀, hp₀, rfl⟩ (by rintro _ ⟨p, hp, rfl⟩; exact hring p hp)
  refine ⟨P (f p₀), hring p₀ hp₀, fun ζ hζ => ?_, fun ζ hζ => ?_⟩
  · set N : Set ℂ := O ∩ {z | |‖z - w‖ - r| < ε}
    have hN : IsOpen N := hOo.inter (isOpen_lt (by fun_prop) continuous_const)
    have hζN : ζ ∈ N := ⟨hcO hζ, by
      rw [mem_ofPred_eq, mem_sphere_iff_norm.1 hζ, sub_self, abs_zero]; exact hε⟩
    filter_upwards [image_mem_nhds_of_injective_mfderiv
      (by filter_upwards [hU.mem_nhds (hcU hζ)] with y hy using hsm.contMDiffAt (hU.mem_nhds hy))
      (hd ζ (hcU hζ)) (hN.mem_nhds hζN)] with y hy hyE
    obtain ⟨z, hz, rfl⟩ := hy
    have hpos := (hO z hz.1).1.1 hyE
    have hzw : z - w ≠ 0 := fun h => by
      rw [h, norm_zero] at hpos
      rcases hsgn with rfl | rfl
      · linarith
      · have := hz.2
        rw [mem_ofPred_eq, h, norm_zero, zero_sub, abs_neg, abs_of_pos hr] at this
        linarith
    refine hsub ⟨(sgn * (‖z - w‖ - r), (z - w) / (‖z - w‖ : ℂ)), ⟨⟨hpos, ?_⟩, ?_⟩, ?_⟩
    · refine lt_of_le_of_lt (le_abs_self _) ?_
      rw [abs_mul]
      rcases hsgn with rfl | rfl <;> simp only [abs_neg, abs_one, one_mul] <;> exact hz.2
    · rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm,
        div_self (norm_ne_zero_iff.2 hzw)]
    · show P (w + _) = P z
      congr 1
      have : r + sgn * (sgn * (‖z - w‖ - r)) = ‖z - w‖ := by
        rcases hsgn with rfl | rfl <;> ring
      rw [this, mul_div_cancel₀ _ (by exact_mod_cast (norm_ne_zero_iff.2 hzw)), add_sub_cancel]
  · set u : ℂ := (ζ - w) / (r : ℂ)
    have hu : ‖u‖ = 1 := by
      rw [norm_div, mem_sphere_iff_norm.1 hζ, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_self hr.ne']
    have h0 : f (0, u) = ζ := by
      show w + ((r + sgn * 0 : ℝ) : ℂ) * u = ζ
      rw [mul_zero, add_zero, mul_div_cancel₀ _ (by exact_mod_cast hr.ne'), add_sub_cancel]
    have htend : Tendsto (fun t : ℝ => P (f (t, u))) (𝓝[>] 0) (𝓝 (P ζ)) := by
      have hfu : Continuous fun t : ℝ => f (t, u) :=
        hfc.comp (continuous_id.prodMk continuous_const)
      exact ((hsm.continuousOn.continuousAt (hU.mem_nhds (hcU hζ))).tendsto.comp
        (h0 ▸ hfu.tendsto 0)).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    exact hsub ⟨(t, u), ⟨ht, mem_sphere_zero_iff_norm.2 hu⟩, rfl⟩

/-- **After a handleslide.**  Smooth pants whose outer circle gives the new circle, whose circle
round `1` the old one, and whose circle round `0` lies in the closed set `G` of the kept circles,
move the one-point-per-component property from `G` with the old circle to `G` with the new. -/
theorem existsUnique_component_slide {U : Set ℂ} {P : ℂ → X} (hU : IsOpen U)
    (hKU : Manifold3.discWithHoles 2 ⊆ U) (hinj : InjOn P U)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ P U)
    (hd : ∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) P ζ)) {G : Set X} (hG : IsClosed G)
    (h0 : P '' sphere 0 (1 / 4) ⊆ G)
    (hGK : ∀ z ∈ Manifold3.discWithHoles 2, P z ∈ G → ‖z‖ = 1 / 4)
    {k : ℕ} {w : Fin k → X} (hw : ∀ m, w m ∉ P '' Manifold3.discWithHoles 2)
    (hold : ∀ q ∉ G ∪ P '' sphere 1 (1 / 4),
      ∃! m, w m ∈ connectedComponentIn (G ∪ P '' sphere 1 (1 / 4))ᶜ q) :
    ∀ q ∉ G ∪ P '' sphere 0 3, ∃! m, w m ∈ connectedComponentIn (G ∪ P '' sphere 0 3)ᶜ q := by
  set K := Manifold3.discWithHoles 2 with hKdef
  have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
  have hmem : ∀ {z : ℂ}, z ∈ K ↔ ‖z‖ ≤ 3 ∧ 1 / 4 ≤ ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ := fun {z} => by
    constructor
    · rintro ⟨h3, h⟩
      exact ⟨by norm_num at h3 ⊢; linarith, by simpa using h 0 (by norm_num),
        by simpa using h 1 (by norm_num)⟩
    · rintro ⟨a, b, c⟩
      refine ⟨by norm_num; linarith, fun m hm => ?_⟩
      rcases m with _ | _ | m
      · simpa using b
      · simpa using c
      · omega
  have hd₁ : ∀ z : ℂ, ‖z‖ - ‖z - 1‖ ≤ 1 := fun z => by
    simpa using norm_sub_norm_le z (z - 1)
  have hd₂ : ∀ z : ℂ, ‖z - 1‖ - ‖z‖ ≤ 1 := fun z => by
    simpa [norm_sub_rev] using norm_sub_norm_le (z - 1) z
  have hd₃ : ∀ z : ℂ, 1 ≤ ‖z‖ + ‖z - 1‖ := fun z => by
    simpa using norm_sub_le z (z - 1)
  have hKc : IsCompact K := by
    refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset ?_ fun z hz =>
      mem_closedBall_zero_iff.2 (hmem.1 hz).1
    have : K = {z : ℂ | ‖z‖ ≤ 3} ∩ ({z : ℂ | 1 / 4 ≤ ‖z‖} ∩ {z : ℂ | 1 / 4 ≤ ‖z - 1‖}) :=
      Set.ext fun z => hmem
    rw [this]
    exact (isClosed_le continuous_norm continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_const (by fun_prop)))
  have hS1 : ∀ z : ℂ, ‖z - 1‖ = 1 / 4 → z ∈ K := fun z h => hmem.2
    ⟨by linarith [hd₁ z, hd₂ z, hd₃ z], by linarith [hd₁ z, hd₂ z, hd₃ z], h.ge⟩
  have hS3 : ∀ z : ℂ, ‖z‖ = 3 → z ∈ K := fun z h => hmem.2
    ⟨h.le, by linarith, by linarith [hd₁ z, hd₂ z, hd₃ z]⟩
  have hPK : IsCompact (P '' K) := hKc.image_of_continuousOn (hsm.continuousOn.mono hKU)
  have hcl : ∀ (v : ℂ) (r : ℝ), sphere v r ⊆ K → IsClosed (P '' sphere v r) := fun v r hsub =>
    ((isCompact_sphere v r).image_of_continuousOn
      (hsm.continuousOn.mono (hsub.trans hKU))).isClosed
  set E := (G ∪ P '' K)ᶜ with hE
  have hEo : IsOpen E := (hG.union hPK.isClosed).isOpen_compl
  -- one side: the piece is the pants without the removed circle and the kept one
  have side : ∀ (v : ℂ) (r : ℝ) (R : Set ℂ), sphere v r ⊆ K → IsPreconnected R → R ⊆ K →
      (∀ z ∈ K, z ∈ R ↔ ‖z‖ ≠ 1 / 4 ∧ z ∉ sphere v r) →
      ∀ (v' : ℂ) (r' sgn : ℝ), 0 < r' → (sgn = 1 ∨ sgn = -1) → sphere v' r' ⊆ R →
      (∀ z ∈ R, z ∉ sphere v' r' → K ∈ 𝓝 z) →
      (∀ᶠ z in 𝓝ˢ (sphere v' r'), z ∈ K ↔ sgn * (‖z - v'‖ - r') ≤ 0) →
      ((∀ q ∉ G ∪ P '' sphere v r, ∃! m, w m ∈ connectedComponentIn (G ∪ P '' sphere v r)ᶜ q) ↔
        ∀ q ∈ E, ∃! m, w m ∈ connectedComponentIn E q) := by
    intro v r R hvK hRc hRK hR v' r' sgn hr' hsgn hv'R hint hloc
    set F := (G ∪ P '' sphere v r)ᶜ
    have hPR : P '' R ⊆ F := by
      rintro _ ⟨z, hz, rfl⟩ (h | ⟨z', hz', e⟩)
      · exact ((hR z (hRK hz)).1 hz).1 (hGK z (hRK hz) h)
      · exact ((hR z (hRK hz)).1 hz).2 (hinj (hKU (hvK hz')) (hKU (hRK hz)) e ▸ hz')
    have hdiff : F \ P '' R = E := by
      ext y
      constructor
      · rintro ⟨hyF, hyR⟩ (hy | ⟨z, hz, rfl⟩)
        · exact hyF (Or.inl hy)
        · refine hyR ⟨z, (hR z hz).2 ⟨fun h => hyF (Or.inl (h0 ⟨z, ?_, rfl⟩)),
            fun h => hyF (Or.inr ⟨z, h, rfl⟩)⟩, rfl⟩
          rwa [mem_sphere_zero_iff_norm]
      · intro hy
        exact ⟨fun h => hy (h.imp_right fun h => image_mono hvK h),
          fun h => hy (Or.inr (image_mono hRK h))⟩
    have hv'K : sphere v' r' ⊆ K := hv'R.trans hRK
    have hev : ∀ᶠ z in 𝓝ˢ (sphere v' r'), P z ∈ E ↔ 0 < sgn * (‖z - v'‖ - r') := by
      have hU' : ∀ᶠ z in 𝓝ˢ (sphere v' r'), z ∈ U := hU.mem_nhdsSet.2 (hv'K.trans hKU)
      have hG' : ∀ᶠ z in 𝓝ˢ (sphere v' r'), P z ∉ G := by
        refine eventually_nhdsSet_iff_forall.2 fun ζ hζ => ?_
        have hz := hv'R hζ
        exact ((hsm.continuousOn.continuousAt (hU.mem_nhds (hKU (hRK hz)))).preimage_mem_nhds
          (hG.isOpen_compl.mem_nhds fun h => ((hR ζ (hRK hz)).1 hz).1 (hGK ζ (hRK hz) h)))
      filter_upwards [hloc, hU', hG'] with z hz hzU hzG
      rw [hE, mem_compl_iff, mem_union, not_or, iff_true_intro hzG, true_and,
        (show P z ∈ P '' K ↔ z ∈ K from ⟨fun ⟨y, hy, e⟩ => hinj (hKU hy) hzU e ▸ hy,
          fun h => ⟨z, h, rfl⟩⟩), hz, not_le]
    obtain ⟨e₀, he₀, hadj, hclo⟩ :=
      exists_ringComponent hU hsm hd hr' hsgn (hv'K.trans hKU) hev
    have hadj' : ∀ x ∈ P '' R, ∀ᶠ y in 𝓝 x, y ∈ E → y ∈ connectedComponentIn E e₀ := by
      rintro _ ⟨z, hz, rfl⟩
      by_cases hzv : z ∈ sphere v' r'
      · exact hadj z hzv
      · filter_upwards [image_mem_nhds_of_injective_mfderiv
          (by filter_upwards [hU.mem_nhds (hKU (hRK hz))] with y hy using
            hsm.contMDiffAt (hU.mem_nhds hy))
          (hd z (hKU (hRK hz))) (hint z hz hzv)] with y hy hyE using absurd (Or.inr hy) hyE
    rw [← hdiff] at he₀ hadj' hclo hEo ⊢
    obtain ⟨ζ, hζ⟩ : (sphere v' r').Nonempty := (NormedSpace.sphere_nonempty).2 hr'.le
    exact existsUnique_component_glue hPR hEo
      (hRc.image P (hsm.continuousOn.mono (hRK.trans hKU))) he₀ hadj'
      ⟨P ζ, ⟨ζ, hv'R hζ, rfl⟩, hclo ζ hζ⟩ fun m h => hw m (image_mono hRK h)
  -- the two pieces
  set R₀ : Set ℂ := {z | 1 / 4 < ‖z‖ ∧ 1 / 4 < ‖z - 1‖ ∧ (‖z‖ < 29 / 10 ∨ ‖z‖ ∈ Icc (29 / 10) 3)}
  set R₁ : Set ℂ := {z | 1 / 4 < ‖z‖ ∧ 1 / 4 ≤ ‖z - 1‖ ∧ (‖z‖ < 29 / 10 ∨ ‖z‖ ∈ Ico (29 / 10) 3)}
  have h01 := side 1 (1 / 4) R₀ (fun z hz => hS1 z (mem_sphere_iff_norm.1 hz))
    (isPreconnected_pantsPart (P₀ := fun x => 1 / 4 < x) (P₁ := fun x => 1 / 4 < x)
      (fun a b h h' => h'.trans_le h) (fun a b h h' => h'.trans_le h) (by norm_num) (by norm_num)
      isPreconnected_Icc (left_mem_Icc.2 (by norm_num)) subset_rfl)
    (fun z hz => hmem.2 ⟨hz.2.2.elim (fun h => by linarith) fun h => h.2, hz.1.le, hz.2.1.le⟩)
    (fun z hz => by
      obtain ⟨a, b, c⟩ := hmem.1 hz
      rw [mem_sphere_iff_norm]
      refine ⟨fun h => ⟨h.1.ne', h.2.1.ne'⟩, fun h => ⟨lt_of_le_of_ne b (Ne.symm h.1),
        lt_of_le_of_ne c (Ne.symm h.2), (lt_or_ge _ _).imp id fun h' => ⟨h', a⟩⟩⟩)
    0 3 1 (by norm_num) (Or.inl rfl)
    (fun z hz => by
      rw [mem_sphere_zero_iff_norm] at hz
      exact ⟨by linarith, by linarith [hd₁ z, hd₂ z, hd₃ z], Or.inr ⟨by linarith, hz.le⟩⟩)
    (fun z hz hzs => by
      rw [mem_sphere_zero_iff_norm] at hzs
      have h3 : ‖z‖ < 3 := hz.2.2.elim (fun h => by linarith) fun h => lt_of_le_of_ne h.2 hzs
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h3,
        continuous_norm.continuousAt.eventually_const_lt hz.1,
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt hz.2.1]
        with y a b c using hmem.2 ⟨a.le, b.le, c.le⟩)
    (by
      have ho : IsOpen {z : ℂ | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [ho.mem_nhdsSet.2 fun z hz => by
        rw [mem_sphere_zero_iff_norm] at hz; show (2 : ℝ) < ‖z‖; linarith] with z hz
      rw [hmem, sub_zero]
      exact ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith [show 2 < ‖z‖ from hz],
        by linarith [hd₁ z, hd₂ z, show 2 < ‖z‖ from hz]⟩⟩)
  have h03 := side 0 3 R₁ (fun z hz => hS3 z (mem_sphere_zero_iff_norm.1 hz))
    (isPreconnected_pantsPart (P₀ := fun x => 1 / 4 < x) (P₁ := fun x => 1 / 4 ≤ x)
      (fun a b h h' => h'.trans_le h) (fun a b h h' => h'.trans h) (by norm_num) (by norm_num)
      isPreconnected_Ico (left_mem_Ico.2 (by norm_num)) Ico_subset_Icc_self)
    (fun z hz => hmem.2 ⟨hz.2.2.elim (fun h => by linarith) fun h => h.2.le, hz.1.le, hz.2.1⟩)
    (fun z hz => by
      obtain ⟨a, b, c⟩ := hmem.1 hz
      rw [mem_sphere_zero_iff_norm]
      refine ⟨fun h => ⟨h.1.ne', fun e => h.2.2.elim (fun h' => by linarith) fun h' => h'.2.ne e⟩,
        fun h => ⟨lt_of_le_of_ne b (Ne.symm h.1), c,
          (lt_or_ge _ _).imp id fun h' => ⟨h', lt_of_le_of_ne a h.2⟩⟩⟩)
    1 (1 / 4) (-1) (by norm_num) (Or.inr rfl)
    (fun z hz => by
      rw [mem_sphere_iff_norm] at hz
      exact ⟨by linarith [hd₁ z, hd₂ z, hd₃ z], hz.ge, Or.inl (by linarith [hd₁ z, hd₂ z, hd₃ z])⟩)
    (fun z hz hzs => by
      rw [mem_sphere_iff_norm] at hzs
      have h3 : ‖z‖ < 3 := hz.2.2.elim (fun h => by linarith) fun h => h.2
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const h3,
        continuous_norm.continuousAt.eventually_const_lt hz.1,
        (continuous_id.sub continuous_const).norm.continuousAt.eventually_const_lt
          (lt_of_le_of_ne hz.2.1 (Ne.symm hzs))]
        with y a b c using hmem.2 ⟨a.le, b.le, c.le⟩)
    (by
      have ho : IsOpen {z : ℂ | ‖z - 1‖ < 1 / 2} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [ho.mem_nhdsSet.2 fun z hz => by
        rw [mem_sphere_iff_norm] at hz; show ‖z - 1‖ < 1 / 2; linarith] with z hz
      have hz' : ‖z - 1‖ < 1 / 2 := hz
      rw [hmem]
      exact ⟨fun h => by linarith [h.2.2], fun h => ⟨by linarith [hd₁ z, hd₂ z, hd₃ z],
        by linarith [hd₁ z, hd₂ z, hd₃ z], by linarith⟩⟩)
  exact h03.2 (h01.1 hold)

end FloerAnalysis.BP

end
