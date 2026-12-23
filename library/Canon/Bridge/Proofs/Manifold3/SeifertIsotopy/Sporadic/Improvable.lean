/-
Spanning levels between a low and a high arc improve the knot in the five sporadic configurations.
-/
import Canon.Bridge.Proofs.Manifold3.SeifertIsotopy.Sporadic.LoopSlab
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CollarPush
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.CornerChoice
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.EdgeSigns
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.ExactCorner
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LevelGroup
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.LowerEnd
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.RunGauge
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlabGraphs
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlidCap
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.UpperSlabEnd

/-!
# The sporadic configurations

Let low arcs lie below `v`, high arcs above `w` and spanning arcs alone between, for a band in one
of the five sporadic configurations of multiplicities. Then the knot becomes thinner or goes into
a level: the two ends of the slab give classes of a low and a high cap, and the arithmetic of the
configuration makes them meet at a corner with a simple foot.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsEventSlab.eventually_isImprovable`
* `Manifold3.SeifertIsotopy.isImprovable_of_sporadic`
-/

open Set Function Filter Topology AlgebraicTopology Port Surface
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {h : M → ℝ} {γ : ℝ → M} {α : ℕ}
  {a : ℝ × ℝ → M} {U : Set ℝ} {V V' : Set M} {Φ Φ' : C(SolidTorus, M)}
  {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' : ℕ} {κ κ' e₀ : ℤ} {t₀ v w t₁ : ℝ}

/-- The partner of the side with discs in the five configurations. -/
theorem sporadic_partner {q q' m : ℕ}
    (hcfg : (α = 4 ∧ q = 2 ∧ m = 1) ∨ (α = 3 ∧ q = 2 ∧ m = 2) ∨ (α = 3 ∧ q = 3 ∧ m = 1))
    (h : (α, ({q, q'} : Set ℕ)) ∈
      ({(4, {2, 3}), (4, {2, 4}), (3, {2, 3}), (3, {2, 5}), (3, {3})} : Set (ℕ × Set ℕ))) :
    (α = 4 ∧ q = 2 ∧ m = 1 ∧ (q' = 3 ∨ q' = 4)) ∨ (α = 3 ∧ q = 2 ∧ m = 2 ∧ (q' = 3 ∨ q' = 5)) ∨
      (α = 3 ∧ q = 3 ∧ m = 1 ∧ (q' = 2 ∨ q' = 3)) := by
  simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at h
  have key : ∀ {x y : ℕ}, ({q, q'} : Set ℕ) = {x, y} → q = x ∧ q' = y ∨ q = y ∧ q' = x :=
    fun h' => Set.pair_eq_pair_iff.1 h'
  rcases h with ⟨hα, h⟩ | ⟨hα, h⟩ | ⟨hα, h⟩ | ⟨hα, h⟩ | ⟨hα, h⟩
  · have := key h; omega
  · have := key h; omega
  · have := key h; omega
  · have := key h; omega
  · have h1 : q = 3 := h.subset (Set.mem_insert q _)
    have h2 : q' = 3 := h.subset (Set.mem_insert_of_mem q (Set.mem_singleton q'))
    omega

/-- **Discs on one side of the slab.** With discs on the side `V` at two spanning levels next to
the saddle values the knot improves. -/
theorem Thin.IsEventSlab.eventually_isImprovable (hs : IsEventSlab h γ α a U t₀ v w t₁)
    (o : Manifold.Orientation (𝓡 3) M) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (B : IsBandMap γ α a)
    (Gp : IsGeneralPosition h γ a)
    (hmid : ∀ t ∈ U, t ∈ Set.range (h ∘ γ) → IsRegularLevel (h ∘ a) t →
      IsSpanningLevel (h ∘ a) t → ConnectedSpace {y : M // h y = t} ∧
        ∃ N, IsHomologyFinite {y : M // h y = t} N ∧
          -2 ≤ AlgebraicTopology.eulerCharacteristic {y : M // h y = t})
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hqκ : IsCoprime (q : ℤ) κ) (hqκ' : IsCoprime (q' : ℤ) κ')
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0)
    (he₀ : (α : ℝ) * (δ - δ') = e₀) (heα : IsCoprime e₀ α)
    (htriple : (α, ({q, q'} : Set ℕ)) ∈
      ({(4, {2, 3}), (4, {2, 4}), (3, {2, 3}), (3, {2, 5}), (3, {3})} : Set (ℕ × Set ℕ))) :
    ∀ᶠ _ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ {ta tb : ℝ}, ta = v + r ^ 2 → tb = w - r ^ 2 →
      ∀ {m : ℕ} {τ e e' : ℤ} {θ θ' φ φ' : ℤ → ℝ} {u u' : ℤ → ℝ → ℝ × ℝ}
        {P : Finset {y : M // h y = ta}} {cc : ZMod (α * (2 * m)) → C(I, {y : M // h y = ta})}
        {P' : Finset {y : M // h y = tb}} {cc' : ZMod (α * (2 * m)) → C(I, {y : M // h y = tb})},
      (∀ i, {-1} ×ˢ uIcc (θ i) (φ i) ⊆ bandDomain (h ∘ a) ta tb ∧
        {1} ×ˢ uIcc (θ' i) (φ' i) ⊆ bandDomain (h ∘ a) ta tb) →
      IsDiscGraph γ α a h ta Φ Φ' ψ ψ' δ δ' q κ τ e e' θ θ' u P cc →
      IsDiscGraph γ α a h tb Φ Φ' ψ ψ' δ δ' q κ τ e e' φ φ' u' P' cc' →
      IsImprovable h γ U := by
  have hq0 : (q : ℤ) ≠ 0 := by omega
  filter_upwards [self_mem_nhdsWithin, hs.eventually_exists_flow_push hh B hS hS' hcompl,
    hs.eventually_exists_lowerEnd hh B Gp hS hS' hVV hcompl hq0,
    hs.eventually_exists_upperEnd hh B Gp hS hS' hVV hcompl (by omega) heuler] with
    ρ (hρ : 0 < ρ) ⟨h₀ρ, hρρ, h₁ρ, hregρ, Θ, hflow, hη⟩ hlowE hhighE
  filter_upwards [self_mem_nhdsWithin, hlowE, hhighE] with r (hr : 0 < r) ⟨hrρ, hlowE'⟩ ⟨_, hhighE'⟩
  intro ta tb hta_eq htb_eq m τ e e' θ θ' φ φ' u u' P cc P' cc' hal D D'
  have : (𝓝[>] (0 : I)).NeBot := nhdsGT_neBot_of_exists_gt ⟨1, zero_lt_one⟩
  obtain ⟨η, hpush, -, hdom⟩ := hη.exists
  have hr2 : 0 < r ^ 2 := pow_pos hr 2
  have hvt : v < ta := by linarith
  have hab : ta < tb := by linarith
  have htw : tb < w := by linarith
  set T := (v + w) / 2
  have hT : T ∈ Icc (v - 2 * ρ) (w + 2 * ρ) :=
    ⟨by simp only [T]; linarith [hs.lt], by simp only [T]; linarith [hs.lt]⟩
  have hsub : Icc (v - 2 * ρ) (w + 2 * ρ) ⊆ Icc t₀ t₁ :=
    Icc_subset_Icc (by linarith) (by linarith)
  have hta : ta ∈ Icc (v - ρ) (w + ρ) := ⟨by linarith, by linarith⟩
  have hta₀ : ta ∈ Icc (v - 2 * ρ) (w + 2 * ρ) := ⟨by linarith, by linarith⟩
  have htaI := hsub hta₀
  have htbI : tb ∈ Icc t₀ t₁ := hsub ⟨by linarith, by linarith⟩
  obtain ⟨hcon, N, hN, -⟩ := hmid ta (hs.subset htaI) (hs.range htaI)
    (hregρ ta (Or.inl ⟨hvt, by linarith⟩)) (hs.spanning ta ⟨hvt, by linarith⟩
      (hregρ ta (Or.inl ⟨hvt, by linarith⟩)))
  obtain ⟨hcon', N', hN', -⟩ := hmid tb (hs.subset htbI) (hs.range htbI)
    (hregρ tb (Or.inr ⟨by linarith, htw⟩)) (hs.spanning tb ⟨by linarith, htw⟩
      (hregρ tb (Or.inr ⟨by linarith, htw⟩)))
  have hhreg : ∀ y, h y = ta → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h y ≠ 0 := fun y hy =>
    hs.regular y (hy ▸ htaI)
  have hfinta : {y : {y : M // h y = ta} | (y : M) ∈ Set.range γ}.Finite :=
    ((hs.finite_crossings hh B htaI).preimage Subtype.val_injective.injOn).subset
      fun y hy => ⟨hy, y.2⟩
  obtain ⟨s₀, hs₀⟩ := hs.range htaI
  have hfree := isFreeGroup_levelOff hflow hh hta₀ hhreg hfinta
    ⟨⟨γ s₀, hs₀⟩, mem_range_self s₀⟩ hT
  have := pathConnectedSpace_levelOff hflow hh hta₀ hhreg hfinta hT
  -- the configuration
  have hα : 3 ≤ α := by rcases D.configuration with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  have : NeZero (α * (2 * m)) := ⟨(Nat.mul_pos (by omega) (by have := D.pos; omega)).ne'⟩
  have hcfg := sporadic_partner D.configuration htriple
  have hee : IsCoprime (e - e') (α : ℤ) := by
    rwa [show e - e' = e₀ by exact_mod_cast (D.shift_diff.symm.trans he₀)]
  set sh := τ + (2 * m : ℕ) * e'
  have hp := (hpush T hT).2
  have hp' : IsPushed h γ Θ (v - 2 * ρ) (w + 2 * ρ) T Φ' (IsStripSide.liftArc ψ' D.band.family.arc)
      sh κ' η := hp.isPushed hS' D.band D.seam' hta
  have hαn : α < α * (2 * m) := by nlinarith [D.pos]
  have hev : Even (α * (2 * m)) := ⟨α * m, by ring⟩
  obtain ⟨k, θ₁, θ₁', L, ZL, f, ⟨hcrossL, -, hperL, -, hedgeL⟩, hZL,
    ⟨capL, hcapL, -, hclassL⟩, ⟨capL', hcapL', -, hclassL'⟩, hLconj, hf, hf₀, hseamL, hpersL⟩ :=
    hlowE' hta_eq hN D.band D.mono D.mono' D.arcGraph hαn hev D.seam D.seam'
      (D.even.add ((by simp : Even ((2 * m : ℕ) : ℤ)).mul_right e))
      (D.even.add ((by simp : Even ((2 * m : ℕ) : ℤ)).mul_right e'))
      D.discs D.annuli hp hp' hta hdom hfree
  obtain ⟨l, φ₁, φ₁', H, ZH, f', ⟨hcrossH, -, hperH, -, hedgeH⟩, hZH,
    ⟨capH, hcapH, -, hclassH⟩, ⟨capH', hcapH', -, hclassH'⟩, hHconj, hfH, hfH₀, hseamH, hpersH⟩ :=
    hhighE' hvt hab.le htb_eq hN hN' D D' hal hp hp' hta hdom hfree
  -- the caps sit at gaps of opposite parity
  have hc : Continuous fun s => (h ∘ a) (-1, s) :=
    hh.continuous.comp (B.smooth.continuous.comp (continuous_const.prodMk continuous_id))
  have hd0 := (D.band.isCrossings_left D.mono).deriv_ne_zero_of_isRegularLevel D.band.regular
  have hkl : Even (l - (k + 1)) :=
    (D.band.isCrossings_left D.mono).even_sub_of_caps hc hd0 hcapL.lt hcapL.below hta.1
      (fun z hz => ((hedgeL k).1 (mk_mem_prod (mem_singleton _) hz)).2)
      (fun z hz => ((hedgeL (k + 1)).1 (mk_mem_prod (mem_singleton _) hz)).2) hcapH.lt
      (fun z hz => neg_lt_neg_iff.1 (hcapH.below z hz)) hta.2
      (fun z hz => ((hedgeH l).1 (mk_mem_prod (mem_singleton _) hz)).2)
      (fun z hz => ((hedgeH (l + 1)).1 (mk_mem_prod (mem_singleton _) hz)).2)
  -- the gauge and the choice of caps
  obtain ⟨V₀, hmul, -, hsymm, hinj, hdeg⟩ := exists_pathGauge (hp'.base 0)
  have hchoice := hp'.exists_cornerChoice
    (hS'.isGraphSide hS D.band B hh.continuous hVV.symm ((union_comm _ _).trans hcompl) D.seam')
    hS' B hS hVV hcompl hcfg D.even hee hqκ' (fun i => D.dvd_iff hqκ i)
    (fun i jc hi hj => D.winding_ne heuler hi hj) (hfree _) V₀ hmul hinj hdeg hkl f
    (fun k' hk' hlst jc hj el => hf k' hk' hlst jc hj k (Or.inl rfl) el) L ZL hZL hLconj H ZH
    hZH hHconj
  set R := arcRun (fun i => V₀ (Path.Homotopic.Quotient.mk (hp'.arc i))) sh
  have hR1 : ∀ i, R i 1 = V₀ (Path.Homotopic.Quotient.mk (hp'.arc i)) := fun i => by
    have h1 := arcRun_succ (A := fun i => V₀ (Path.Homotopic.Quotient.mk (hp'.arc i))) (sh := sh)
      i 0
    rw [arcRun_zero, one_mul] at h1
    exact h1.trans (congrArg (fun z => V₀ (Path.Homotopic.Quotient.mk (hp'.arc z)))
      (by ring : i + 0 * sh = i))
  have hcap : ∀ {x₁ x₂ x₃ x₄ : LevelOff h γ T} (A : Path.Homotopic.Quotient x₁ x₂)
      (C : Path.Homotopic.Quotient x₁ x₃) (A' : Path.Homotopic.Quotient x₃ x₄),
      V₀ ((A.symm.trans C).trans A') = (V₀ A)⁻¹ * V₀ C * V₀ A' := fun A C A' => by
    rw [hmul, hmul, hsymm]
  have hgroup : ∀ g : FundamentalGroup (LevelOff h γ T) (hp'.base 0), (1 : _)⁻¹ * g * 1 = g :=
    fun g => by rw [inv_one, one_mul, mul_one]
  have hlowu : ∀ u : ℤ, (u = 0 ∨ u = 1) → ∀ i j, i = k + u * sh → j = k + 1 + u * sh →
      ∃ e₁ p₁ p₂ cap, IsSideArc (h ∘ a) (v - ρ) e₁ p₁ p₂ cap ∧
        ∃ C, hp.IsArcClass cap (D.band.bandCorner hta i) (D.band.bandCorner hta j) C ∧
          V₀ C = (R k u)⁻¹ * V₀ (Path.Homotopic.Quotient.mk L) * R (k + 1) u := by
    rintro u (rfl | rfl) i j hi hj
    · obtain rfl : i = k := by simpa using hi
      obtain rfl : j = i + 1 := by simpa using hj
      exact ⟨_, _, _, _, hcapL, _, hclassL, (hgroup _).symm⟩
    · obtain rfl : i = k + sh := by simpa using hi
      obtain rfl : j = k + 1 + sh := by simpa using hj
      exact ⟨_, _, _, _, hcapL', _, hclassL', (hcap _ _ _).trans (by rw [hR1, hR1]; rfl)⟩
  have hhighu : ∀ u : ℤ, (u = 0 ∨ u = 1) → ∀ i j, i = l + u * sh → j = l + 1 + u * sh →
      ∃ e₁ p₁ p₂ cap, IsSideArc (fun z => -(h ∘ a) z) (-(w + ρ)) e₁ p₁ p₂ cap ∧
        ∃ C, hp.IsArcClass cap (D.band.bandCorner hta i) (D.band.bandCorner hta j) C ∧
          V₀ C = (R l u)⁻¹ * V₀ (Path.Homotopic.Quotient.mk H) * R (l + 1) u := by
    rintro u (rfl | rfl) i j hi hj
    · obtain rfl : i = l := by simpa using hi
      obtain rfl : j = i + 1 := by simpa using hj
      exact ⟨_, _, _, _, hcapH, _, hclassH, (hgroup _).symm⟩
    · obtain rfl : i = l + sh := by simpa using hi
      obtain rfl : j = l + 1 + sh := by simpa using hj
      exact ⟨_, _, _, _, hcapH', _, hclassH', (hcap _ _ _).trans (by rw [hR1, hR1]; rfl)⟩
  have hTU : T ∈ U := hs.subset (hsub hT)
  have hreg₀ : IsRegularLevel (h ∘ a) (v - ρ) :=
    hs.outside _ (hsub ⟨by linarith, by linarith [hs.lt]⟩) (Or.inl (by linarith))
  have hreg₁ : IsRegularLevel (h ∘ a) (w + ρ) :=
    hs.outside _ (hsub ⟨by linarith [hs.lt], by linarith⟩) (Or.inr (by linarith))
  have hknot₂ : ∀ s, h (γ s) ∈ Icc (v - 2 * ρ) (w + 2 * ρ) → deriv (h ∘ γ) s ≠ 0 := fun s hs' =>
    hs.knot s (Icc_subset_Icc (by linarith) (by linarith) hs')
  have hknot : ∀ s, h (γ s) ∈ Icc (v - ρ) (w + ρ) → deriv (h ∘ γ) s ≠ 0 := fun s hs' =>
    hknot₂ s (Icc_subset_Icc (by linarith) (by linarith) hs')
  have hfin : ∀ x ∈ Icc (v - 2 * ρ) (w + 2 * ρ), (Set.range γ ∩ h ⁻¹' {x}).Finite := fun x hx =>
    hs.finite_crossings hh B (hsub hx)
  have hnhds : ∀ x, h (Φ' (coverMap x)) = ta → pushDomain h Φ' (v - 2 * ρ) (w + 2 * ρ) η ∈ 𝓝 x :=
    fun x hx => pushDomain_mem_nhds hh.continuous hdom ⟨by linarith, by linarith⟩ hx
  rcases hchoice with hloop | ⟨D₀, x, y, hD₀, hlt, hsheven, hdvd₂, hdist, hxy, hord⟩
  · exact hp.isImprovable_of_loops o B hh hS hS' hVV hcompl D hN heuler hta
      ⟨by linarith, by linarith⟩ (fun z hz => mem_of_mem_nhds (hnhds z hz))
      (by linarith [hs.lt]) (by linarith) (by linarith) (by simp only [T]; ring) hreg₀ hreg₁ hfin
      hknot hTU hfree hkl hcapL hcapH hclassL hclassH hLconj hHconj f hf hf₀ f' hfH hfH₀ hloop
  have hD : D₀ ≠ 0 := by omega
  have hexact : (x = 0 ∨ x = 1) → (y = 0 ∨ y = 1) → IsImprovable h γ U := fun hx hy => by
    obtain ⟨e₁, p₁, p₂, cL, hcL, CL, hCL, hVL⟩ := hlowu x hx _ _ rfl rfl
    obtain ⟨e₂, r₁, r₂, cH, hcH, CH, hCH, hVH⟩ := hhighu y hy _ _ rfl rfl
    rcases hord with ⟨hj, hV⟩ | ⟨hj, hV⟩
    · refine hp.isImprovable_of_exact_corner o B hh Gp hS' hS hVV.symm
        ((union_comm _ _).trans hcompl) D.band D.seam' D.arcGraph D.mono (N := 2 * m) rfl hta hta₀
        hnhds (by linarith [hs.lt]) (by linarith) (by linarith) (by simp only [T]; ring) hreg₀ hreg₁
        hfin hknot hTU V₀ hmul hinj hcL hcH hCL hCH hj ?_ hD hdist (by rw [hVL, hVH]; exact hV)
      rw [show l + 1 + y * sh - (k + x * sh + D₀ * (τ + (2 * m : ℕ) * e')) =
        (l + y * sh - (k + 1 + x * sh)) + (2 - D₀ * sh) by simp only [sh]; ring]
      exact hj.add hdvd₂
    · refine hp.isImprovable_of_exact_corner_reversed o B hh Gp hS' hS hVV.symm
        ((union_comm _ _).trans hcompl) D.band D.seam' hhreg D.mono (N := 2 * m) rfl hta hta₀
        hnhds (by linarith [hs.lt]) (by linarith) (by linarith) (by simp only [T]; ring) hreg₀ hreg₁
        hfin hknot hTU V₀ hmul hinj hcL hcH hCH hCL hj ?_ hD hdist (by rw [hVL, hVH]; exact hV)
      rw [show k + 1 + x * sh - (l + y * sh + D₀ * (τ + (2 * m : ℕ) * e')) =
        (k + x * sh - (l + 1 + y * sh)) + (2 - D₀ * sh) by simp only [sh]; ring]
      exact hj.add hdvd₂
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hα3, hm2, hq5, hxy⟩
  · exact hexact (Or.inl hx) (Or.inl hy)
  · exact hexact (Or.inl hx) (Or.inr hy)
  · exact hexact (Or.inr hx) (Or.inl hy)
  -- one cap slid along its column
  have hapart : ¬((2 * m : ℕ) : ℤ) ∣ sh := fun h' => hdist 3 (by omega) (by omega) (by
    obtain ⟨z, hz⟩ := h'
    exact ⟨z, by subst hα3; simp only [sh] at hz; push_cast at hz ⊢; linear_combination 3 * hz⟩)
  have hND : ¬((2 * m : ℕ) : ℤ) ∣ D₀ * sh := fun h' => by
    subst hα3 hm2
    obtain ⟨z, hz⟩ := h'
    obtain ⟨z', hz'⟩ := hdvd₂
    push_cast at hz hz'
    generalize D₀ * sh = y at hz hz'
    omega
  have hRm : ∀ i, arcRun (fun i => V₀ (Path.Homotopic.Quotient.mk (hp'.arc i)))
      (τ + (2 * m : ℕ) * e') i (-1) = (V₀ (Path.Homotopic.Quotient.mk (hp'.arc (i - sh))))⁻¹ :=
    fun i => by
      rw [← hR1]
      simp only [R, arcRun_inv]
      rw [show i - sh + 1 * sh = i by ring]
  rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · -- the low cap
    subst hx hy
    obtain ⟨e₂, r₁, r₂, cH, hcH, CH, hCH, hVH⟩ := hhighu 1 (Or.inr rfl) _ _ rfl rfl
    refine hp.isImprovable_of_slid_cap o B hh Gp hS' hS hVV.symm
      ((union_comm _ _).trans hcompl) D.band D.seam' D.arcGraph D.mono (N := 2 * m) rfl hta hta₀
      hnhds (by linarith [hs.lt]) (by linarith [hs.lt]) (by linarith) (by linarith)
      (by simp only [T]; ring) hreg₀ hreg₁ hfin hknot₂ V₀ hmul hinj hαn hev hsheven hapart hcrossL
      hperL hseamL hpersL hcapL hcH hclassL hCH hD hdist hND ?_
    rcases hord with ⟨hj, hV⟩ | ⟨hj, hV⟩
    · refine Or.inl ⟨?_, ?_, ?_⟩
      · rwa [show l + 1 * sh - (k + 1 - sh) = l + 1 * sh - (k + 1 + -1 * sh) by ring]
      · rw [show l + 1 + 1 * sh - (k - sh + D₀ * sh) =
          (l + 1 * sh - (k + 1 + -1 * sh)) + (2 - D₀ * sh) by ring]
        exact hj.add hdvd₂
      · rw [hVH, show k - sh = k + -1 * sh by ring]
        refine Eq.trans ?_ hV
        rw [hRm, hRm, inv_inv, show k + -1 * sh = k - sh by ring]
        rfl
    · refine Or.inr ⟨?_, ?_, ?_⟩
      · rwa [show k - sh - (l + 1 + 1 * sh) = k + -1 * sh - (l + 1 + 1 * sh) by ring]
      · rw [show k + 1 - sh - (l + 1 * sh + D₀ * sh) =
          (k + -1 * sh - (l + 1 + 1 * sh)) + (2 - D₀ * sh) by ring]
        exact hj.add hdvd₂
      · rw [hVH]
        refine Eq.trans ?_ hV
        rw [hRm, hRm, inv_inv]
        rfl
  · -- the high cap: the low one for the opposite height
    subst hx hy
    obtain ⟨P₂, cc₂, G₂, -, -⟩ := D.band.exists_neg
    obtain ⟨e₁, p₁, p₂, cL, hcL, CL, hCL, hVL⟩ := hlowu 1 (Or.inr rfl) _ _ rfl rfl
    obtain ⟨V₂, hmul₂, hinj₂, hback, harc⟩ := exists_gauge_neg V₀ hmul hinj
    have hta₂ : -ta ∈ Icc (-(w + ρ)) (-(v - ρ)) := ⟨neg_le_neg hta.2, neg_le_neg hta.1⟩
    have hA : ∀ i, V₂ (Path.Homotopic.Quotient.mk
        ((hp.neg.isPushed hS' G₂ D.seam' hta₂).arc i)) =
        V₀ (Path.Homotopic.Quotient.mk (hp'.arc i)) := fun i => harc hp' _ i
    refine IsImprovable.of_neg (hp.neg.isImprovable_of_slid_cap o B hh.neg Gp.neg hS'
      hS hVV.symm ((union_comm _ _).trans hcompl) G₂ D.seam'
      (G₂.isArcGraph B hh.neg fun y hy => mt (mfderiv_neg_eq_zero_iff y).1
        (hhreg y (neg_injective hy))) D.mono (t₀ := -(w + ρ)) (t₁ := -(v - ρ))
      (N := 2 * m) rfl hta₂ ⟨by linarith, by linarith⟩
      (fun x hx => mem_of_superset (hnhds x (neg_injective hx)) fun z hz η' hη' =>
        ⟨neg_le_neg (hz η' hη').2, neg_le_neg (hz η' hη').1⟩) (by linarith [hs.lt])
      (by linarith [hs.lt]) (by linarith)
      (by linarith) (by simp only [T]; ring) (by simpa [Function.comp_def] using hreg₁.neg)
      (by simpa [Function.comp_def] using hreg₀.neg)
      (fun z hz => (hfin (-z) ⟨le_neg.1 hz.2, neg_le.1 hz.1⟩).subset fun y hy =>
        ⟨hy.1, neg_eq_iff_eq_neg.1 hy.2⟩)
      (fun r hr => by
        rw [show (fun x => -h x) ∘ γ = fun r => -(h ∘ γ) r from rfl, deriv.fun_neg, neg_ne_zero]
        exact hknot₂ r ⟨neg_le_neg_iff.1 hr.2, neg_le_neg_iff.1 hr.1⟩)
      (U := -U) V₂ hmul₂ hinj₂ hαn hev hsheven hapart
      (θ₁ := φ₁) (θ₁' := φ₁') ⟨hcrossH.mono, fun x => neg_inj.trans (hcrossH.iff x)⟩ hperH hseamH
      (fun i h1 h2 => ?_) (cap := capH) (wh := cL) hcapH
      (by simpa [Function.comp_def] using hcL) hclassH.neg hCL.neg hD hdist hND ?_)
    · obtain ⟨wA, hwA, h0, h1', hC⟩ := hpersH i h1 h2
      refine ⟨wA, by simpa [Function.comp_def] using hwA.neg, h0, h1', ?_⟩
      have h3 := hC.neg
      convert h3 using 1
      exacts [Subtype.ext rfl, Subtype.ext rfl,
        heq_of_eq (hinj₂ _ _ ((hA i).trans (hback _ _ _).symm))]
    · rw [show (fun i => V₂ (Path.Homotopic.Quotient.mk
          ((hp.neg.isPushed hS' G₂ D.seam' hta₂).arc i))) =
          fun i => V₀ (Path.Homotopic.Quotient.mk (hp'.arc i)) from funext hA]
      dsimp only
      rcases hord with ⟨hj, hV⟩ | ⟨hj, hV⟩
      · refine Or.inr ⟨?_, ?_, ?_⟩
        · rwa [show l - sh - (k + 1 + 1 * sh) = l + -1 * sh - (k + 1 + 1 * sh) by ring]
        · rw [show l + 1 - sh - (k + 1 * sh + D₀ * sh) =
            (l + -1 * sh - (k + 1 + 1 * sh)) + (2 - D₀ * sh) by ring]
          exact hj.add hdvd₂
        · refine ((congrArg₂ (· * ·) (hback CL _ _) (congrArg (· * _) (congrArg (_ * ·)
            (hback (Path.Homotopic.Quotient.mk H) _ _)))).trans ?_).trans hV
          rw [hVL, hRm, hRm, inv_inv]
      · refine Or.inl ⟨?_, ?_, ?_⟩
        · rwa [show k + 1 * sh - (l + 1 - sh) = k + 1 * sh - (l + 1 + -1 * sh) by ring]
        · rw [show k + 1 + 1 * sh - (l - sh + D₀ * sh) =
            (k + 1 * sh - (l + 1 + -1 * sh)) + (2 - D₀ * sh) by ring]
          exact hj.add hdvd₂
        · refine (congrArg₂ (· * ·) (congrArg (· * _) (congrArg (_ * ·)
            (hback (Path.Homotopic.Quotient.mk H) _ _))) (hback CL _ _)).trans
              (Eq.trans ?_ (hV.trans ?_))
          · rw [hVL, hRm, hRm, inv_inv]
          · rw [show l + -1 * (τ + (2 * m : ℕ) * e') = l - sh by simp only [sh]; ring]

/-- **The sporadic configurations improve the knot.** -/
theorem isImprovable_of_sporadic (o : Manifold.Orientation (𝓡 3) M) (B : IsBandMap γ α a)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) (G : IsGeneralPosition h γ a)
    (hcrit : ∀ u : ℝ × ℝ, |u.1| ≤ 1 → h (a u) ∈ Set.range (h ∘ γ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a u) ≠ 0)
    (hU : ∀ t ∈ Set.range (h ∘ γ), t ∉ U → t ∈ h '' {x | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0})
    (hUfin : (Set.range (h ∘ γ) \ U).Finite)
    (hcommon : ∀ t ∈ U, IsRegularLevel (h ∘ a) t → ∀ e e' μ μ' A B A' B' w w',
      (∀ u : ℝ, a (e, (α : ℝ)⁻¹ * u + μ) = γ u) → (∀ u : ℝ, a (e', (α : ℝ)⁻¹ * u + μ') = γ u) →
      IsSideArc (h ∘ a) t e ((α : ℝ)⁻¹ * A + μ) ((α : ℝ)⁻¹ * B + μ) w →
      IsSideArc (fun z => -(h ∘ a) z) (-t) e' ((α : ℝ)⁻¹ * A' + μ') ((α : ℝ)⁻¹ * B' + μ') w' →
      B < A + 1 → B' < A' + 1 → ∀ x ∈ Icc A B, ∀ y ∈ Icc A' B', ∀ k : ℤ, x = y + k →
      IsImprovable h γ U)
    (hUreg : ∀ t ∈ U, ∀ x, h x = t → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hbetween : ∀ t t', t < t' → t ∈ U → t' ∈ U → t ∈ Set.range (h ∘ γ) → t' ∈ Set.range (h ∘ γ) →
      IsRegularLevel (h ∘ a) t → IsRegularLevel (h ∘ a) t' → IsSpanningLevel (h ∘ a) t →
      IsSpanningLevel (h ∘ a) t' → Icc t t' ⊆ U)
    (hmid : ∀ t ∈ U, t ∈ Set.range (h ∘ γ) → IsRegularLevel (h ∘ a) t →
      IsSpanningLevel (h ∘ a) t → ConnectedSpace {y : M // h y = t} ∧
        ∃ N, IsHomologyFinite {y : M // h y = t} N ∧
          -2 ≤ AlgebraicTopology.eulerCharacteristic {y : M // h y = t})
    (hS : IsStripSide a V Φ ψ δ q κ) (hS' : IsStripSide a V' Φ' ψ' δ' q' κ')
    (hVV : Disjoint V V') (hcompl : V ∪ V' = (a '' strip)ᶜ) (hq : 2 ≤ q) (hq' : 2 ≤ q')
    (hqκ : IsCoprime (q : ℤ) κ) (hqκ' : IsCoprime (q' : ℤ) κ')
    (heuler : (δ - δ') * q * q' + ((κ : ℝ) * q' - κ' * q) ≠ 0)
    (he : (α : ℝ) * (δ - δ') = e₀) (heα : IsCoprime e₀ α)
    (htriple : (α, ({q, q'} : Set ℕ)) ∈
      ({(4, {2, 3}), (4, {2, 4}), (3, {2, 3}), (3, {2, 5}), (3, {3})} : Set (ℕ × Set ℕ)))
    (h₀v : t₀ < v) (hvw : v < w) (hw₁ : w < t₁)
    (hL : HasLowArc (h ∘ a) (α : ℝ)⁻¹ t₀)
    (hH : HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t₁))
    (hout : ∀ t ∈ Icc t₀ t₁, t < v ∨ w < t → t ∈ U ∧ IsRegularLevel (h ∘ a) t)
    (hnone : ∀ t ∈ Ioo v w, t ∈ U → IsRegularLevel (h ∘ a) t →
      ¬HasLowArc (h ∘ a) (α : ℝ)⁻¹ t ∧ ¬HasLowArc (fun z => -(h ∘ a) z) (α : ℝ)⁻¹ (-t)) :
    IsImprovable h γ U := by
  obtain hi | hs := isImprovable_or_isEventSlab hh B G hcrit hU hUfin o hcommon hUreg hbetween
    h₀v hvw hw₁ hL hH hout hnone
  · exact hi
  have hα : 3 ≤ α := by
    simp only [mem_insert_iff, mem_singleton_iff, Prod.mk.injEq] at htriple
    rcases htriple with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> omega
  obtain ⟨ε, hε, hεε, hreg⟩ := hs.exists_regular_near
  obtain ⟨ρ, hρ, hρ'⟩ :=
    ((hs.eventually_isImprovable o hh B G hmid hS hS' hVV hcompl hq hq' hqκ hqκ' heuler he heα
      htriple).and (hs.eventually_isImprovable o hh B G hmid hS' hS hVV.symm
      ((union_comm _ _).trans hcompl) hq' hq hqκ' hqκ (fun h0 => heuler (by linarith))
      (e₀ := -e₀) (by push_cast; linarith) heα.neg_left (by rwa [Set.pair_comm q' q]))).exists
  obtain ⟨r, ⟨h1, h2⟩, hr⟩ :=
    ((hρ.and hρ').and (Ioo_mem_nhdsGT (lt_min hε one_pos))).exists
  obtain ⟨hr0, hrε, hr1⟩ : 0 < r ∧ r < ε ∧ r < 1 := ⟨hr.1, lt_min_iff.1 hr.2⟩
  have hr2 : 0 < r ^ 2 ∧ r ^ 2 ≤ ε := ⟨pow_pos hr0 2, by nlinarith⟩
  obtain ⟨m, τ, e₁, e₂, θ, θ', φ, φ', u, u', P, c, P', c', hal, hD⟩ :=
    hs.exists_isDiscGraph_pair hh B hα (fun t ht hg hsp htr => hmid t ht htr hg hsp) hS hS' hVV
      hcompl hq hq' hqκ hqκ' heuler
      (ta := v + r ^ 2) (tb := w - r ^ 2) (by linarith) (by linarith) (by linarith)
      (hreg _ (Or.inl ⟨by linarith, by linarith⟩)) (hreg _ (Or.inr ⟨by linarith, by linarith⟩))
  rcases hD with ⟨D, D'⟩ | ⟨D, D'⟩
  · exact h1 rfl rfl hal D D'
  · exact h2 rfl rfl hal D D'

end Manifold3.SeifertIsotopy

end
