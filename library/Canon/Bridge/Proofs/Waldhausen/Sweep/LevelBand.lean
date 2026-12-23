/-
Bands about the circles of a regular level on a zero set in space.
-/
import Canon.Bridge.Proofs.Waldhausen.BandOfCurve
import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Lemmas.Analysis.SmoothFlow
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.LinearAlgebra.CrossProduct

/-!
# The band about a level circle

On the zero set of a regular function `G` in space let `a` be a regular value of a second function
`f`.  The field normal to both gradients has the components of the level as its orbits, so these
are smooth embedded circles.  A simple closed curve in the level fills its component, so it is the
core of a band.

## Main results

* `WaldhausenSphere.Sweep.exists_flow_period`: a compact one-dimensional orbit is closed.
* `WaldhausenSphere.Sweep.exists_band_of_level`: a simple closed curve in a regular level is the
  core of a band.
-/

open Set Metric Filter Topology Function
open scoped ContDiff Matrix Real Manifold

noncomputable section

namespace WaldhausenSphere.Sweep

/-- The partial derivatives. -/
def partials (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Fin 3 → ℝ := fun i =>
  fderiv ℝ g x (EuclideanSpace.single i (1 : ℝ))

/-- The differential is the product with the partial derivatives. -/
theorem fderiv_eq_dotProduct (g : EuclideanSpace ℝ (Fin 3) → ℝ) (x v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g x v = partials g x ⬝ᵥ v.ofLp := by
  have hv : v = ∑ i : Fin 3, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    fin_cases j <;> simp [Fin.sum_univ_three]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, smul_eq_mul, dotProduct, partials]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The partial derivatives of a smooth function are smooth. -/
theorem contDiff_partials {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (partials g) :=
  contDiff_pi.2 fun _ => (hg.fderiv_right le_rfl).clm_apply contDiff_const

/-- The cross product of smooth fields is smooth. -/
theorem contDiff_cross {a b : (EuclideanSpace ℝ (Fin 3)) → Fin 3 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ fun x => a x ⨯₃ b x := by
  have ha' := contDiff_pi.1 ha
  have hb' := contDiff_pi.1 hb
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [cross_apply, Fin.isValue] <;>
    exact ((ha' _).mul (hb' _)).sub ((ha' _).mul (hb' _))

/-- The field normal to the gradients of two functions. -/
def levelField (g f : EuclideanSpace ℝ (Fin 3) → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (partials g x ⨯₃ partials f x)

variable {g f : EuclideanSpace ℝ (Fin 3) → ℝ}

/-- The field of the level is tangent to the levels of the first function. -/
theorem fderiv_levelField_fst (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ g x (levelField g f x) = 0 := by
  rw [fderiv_eq_dotProduct]
  exact dot_self_cross _ _

/-- The field of the level is tangent to the levels of the second function. -/
theorem fderiv_levelField_snd (x : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ f x (levelField g f x) = 0 := by
  rw [fderiv_eq_dotProduct]
  exact dot_cross_self _ _

/-- Where the joint differential is onto the level field does not vanish. -/
theorem levelField_ne_zero {x : EuclideanSpace ℝ (Fin 3)}
    (hs : Surjective ((fderiv ℝ g x).prod (fderiv ℝ f x))) : levelField g f x ≠ 0 := by
  intro h
  have hli : LinearIndependent ℝ ![partials g x, partials f x] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    obtain ⟨v, hv⟩ := hs (1, 0)
    obtain ⟨w, hw⟩ := hs (0, 1)
    simp only [ContinuousLinearMap.prod_apply, Prod.mk.injEq, fderiv_eq_dotProduct] at hv hw
    have e1 := congrArg (fun q => q ⬝ᵥ v.ofLp) hst
    have e2 := congrArg (fun q => q ⬝ᵥ w.ofLp) hst
    simp only [add_dotProduct, smul_dotProduct, hv, hw, zero_dotProduct, smul_eq_mul, mul_one,
      mul_zero, add_zero, zero_add] at e1 e2
    exact ⟨e1, e2⟩
  exact crossProduct_ne_zero_iff_linearIndependent.2 hli (congrArg WithLp.ofLp h)

/-- The field of the level is smooth. -/
theorem contDiff_levelField (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (levelField g f) :=
  (PiLp.contDiff_toLp (p := 2)).comp (contDiff_cross (contDiff_partials hg) (contDiff_partials hf))

/-- A map of orbits open in a compact set has the components as orbits, and they are closed. -/
theorem exists_flow_period {X : Type*} [TopologicalSpace X] [T2Space X] {Θ : ℝ → X → X}
    (h0 : ∀ x, Θ 0 x = x) (hadd : ∀ s t x, Θ (s + t) x = Θ s (Θ t x))
    (hc : ∀ x, Continuous fun t => Θ t x) {L : Set X} (hL : IsCompact L)
    (hmaps : ∀ x ∈ L, ∀ t, Θ t x ∈ L)
    (hopen : ∀ x ∈ L, ∀ U ∈ 𝓝 (0 : ℝ), (fun t => Θ t x) '' U ∈ 𝓝[L] x)
    (hmove : ∀ x ∈ L, ∀ᶠ t in 𝓝[≠] (0 : ℝ), Θ t x ≠ x) {x₀ : X} (hx₀ : x₀ ∈ L) :
    range (fun t => Θ t x₀) = connectedComponentIn L x₀ ∧
      ∃ T > 0, ∀ s t, Θ s x₀ = Θ t x₀ ↔ ∃ n : ℤ, s = t + n * T := by
  set γ := fun t => Θ t x₀
  have hγL : ∀ t, γ t ∈ L := hmaps x₀ hx₀
  -- a piece of the orbit is open in the compact set
  have hnhds : ∀ t, ∀ U ∈ 𝓝 t, γ '' U ∈ 𝓝[L] (γ t) := by
    intro t U hU
    have h1 : (fun s => s + t) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
      (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds (by simpa using hU)
    refine mem_of_superset (hopen _ (hγL t) _ h1) ?_
    rintro _ ⟨s, hs, rfl⟩
    exact ⟨s + t, hs, hadd s t x₀⟩
  have hcl : IsClosed (range γ) := by
    refine isClosed_of_closure_subset fun y hy => ?_
    have hyL : y ∈ L := hL.isClosed.closure_subset_iff.2 (range_subset_iff.2 hγL) hy
    obtain ⟨V, hV, hyV, hVs⟩ := mem_nhdsWithin.1 (hopen y hyL univ univ_mem)
    obtain ⟨_, hzV, t, rfl⟩ := mem_closure_iff.1 hy V hV hyV
    obtain ⟨s, -, hs⟩ := hVs ⟨hzV, hγL t⟩
    exact ⟨-s + t, by rw [show γ (-s + t) = Θ (-s) (γ t) from hadd _ _ _, ← hs]
                      simp only [← hadd, neg_add_cancel, h0]⟩
  have hrange : range γ = connectedComponentIn L x₀ := by
    refine Subset.antisymm ((isConnected_range (hc x₀)).isPreconnected.subset_connectedComponentIn
      ⟨0, h0 x₀⟩ (range_subset_iff.2 hγL)) ?_
    have hop : IsOpen ((↑) ⁻¹' range γ : Set L) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro z ⟨t, ht⟩
      obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnhds t univ univ_mem)
      refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds (ht ▸ hW))
        fun y hy => ?_
      exact image_subset_range _ _ (hWs ⟨hy, y.2⟩)
    rw [connectedComponentIn_eq_image hx₀]
    rintro _ ⟨y, hy, rfl⟩
    exact (show IsClopen _ from
      ⟨hcl.preimage continuous_subtype_val, hop⟩).connectedComponent_subset
      (show (⟨x₀, hx₀⟩ : L) ∈ _ from ⟨0, h0 x₀⟩) hy
  refine ⟨hrange, ?_⟩
  have hper : ∀ {s t}, γ s = γ t → γ (s - t) = x₀ := fun {s t} h => by
    show Θ (s - t) x₀ = x₀
    calc Θ (s - t) x₀ = Θ (-t) (γ s) := by rw [← hadd]; congr 1; ring
      _ = x₀ := by rw [h, ← hadd, neg_add_cancel, h0]
  have hP : ∀ {p}, γ p = x₀ → ∀ t, γ (t + p) = γ t := fun {p} hp t => by
    rw [show γ (t + p) = Θ t (γ p) from hadd t p x₀, hp]
  -- a non-zero period
  obtain ⟨p, hp0, hp⟩ : ∃ p : ℝ, p ≠ 0 ∧ γ p = x₀ := by
    by_contra! h
    have hinj : Injective γ := fun s t hst =>
      sub_eq_zero.1 (by_contra fun hne => h _ hne (hper hst))
    have hK : IsCompact (range γ) := hL.of_isClosed_subset hcl (range_subset_iff.2 hγL)
    have hind : IsInducing γ := isInducing_iff_nhds.2 fun t => by
      refine le_antisymm (tendsto_iff_comap.1 (hc x₀).continuousAt) fun U hU => ?_
      obtain ⟨W, hW, hWs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hnhds t U hU)
      refine mem_comap.2 ⟨W, hW, fun s hs => ?_⟩
      obtain ⟨r, hr, hrs⟩ := hWs ⟨hs, hγL s⟩
      exact hinj hrs ▸ hr
    exact noncompact_univ ℝ (hind.isCompact_iff.2 (by rwa [image_univ]))
  obtain ⟨ε, hε, hεne⟩ := Metric.mem_nhdsWithin_iff.1 (hmove x₀ hx₀)
  obtain ⟨q, hq0, hq⟩ : ∃ q > 0, γ q = x₀ := by
    rcases lt_or_gt_of_ne hp0 with hlt | hlt
    · exact ⟨-p, neg_pos.2 hlt, by simpa [hp] using (hP hp (-p)).symm.trans (by simp [γ, h0])⟩
    · exact ⟨p, hlt, hp⟩
  set S := {t : ℝ | ε ≤ t ∧ γ t = x₀}
  have hge : ∀ t, 0 < t → γ t = x₀ → ε ≤ t := fun t ht htx => not_lt.1 fun h =>
    hεne (show t ∈ ball (0 : ℝ) ε ∩ {0}ᶜ from
      ⟨by simpa [Real.dist_eq, abs_of_pos ht] using h, ht.ne'⟩) htx
  have hS : IsClosed S := isClosed_Ici.inter (isClosed_eq (hc x₀) continuous_const)
  obtain ⟨hTε, hT⟩ := hS.csInf_mem ⟨q, hge q hq0 hq, hq⟩ ⟨ε, fun t ht => ht.1⟩
  set T := sInf S
  have hTpos : 0 < T := hε.trans_le hTε
  have hmul : ∀ (n : ℤ) t, γ (t + n * T) = γ t := fun n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih =>
      intro t
      rw [← ih t, ← hP hT (t + ((n : ℤ) : ℝ) * T)]
      congr 1
      push_cast
      ring
    | pred n ih =>
      intro t
      rw [← ih t, ← hP hT (t + ((-(n : ℤ) - 1 : ℤ) : ℝ) * T)]
      congr 1
      push_cast
      ring
  refine ⟨T, hTpos, fun s t => ⟨fun h => ?_, fun ⟨n, hn⟩ => hn ▸ hmul n t⟩⟩
  refine ⟨⌊(s - t) / T⌋, ?_⟩
  set r := s - t - ⌊(s - t) / T⌋ * T
  have hrx : γ r = x₀ := by
    rw [← hmul ⌊(s - t) / T⌋ r, sub_add_cancel, hper h]
  have hr0 : 0 ≤ r := sub_nonneg.2 ((le_div_iff₀ hTpos).1 (Int.floor_le _))
  have hrT : r < T := by
    have := (div_lt_iff₀ hTpos).1 (Int.lt_floor_add_one ((s - t) / T))
    simp only [r]
    linarith
  have hr : r = 0 := by
    by_contra hne
    have hr' := lt_of_le_of_ne hr0 (Ne.symm hne)
    exact not_le.2 hrT (csInf_le ⟨ε, fun t ht => ht.1⟩ ⟨hge r hr' hrx, hrx⟩)
  simp only [r] at hr
  linarith

/-- A linear injection between spaces of one finite dimension is an equivalence. -/
theorem exists_equiv_coe_eq {A B : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [FiniteDimensional ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B]
    (L : A →L[ℝ] B) (hL : Injective L) (hd : Module.finrank ℝ A = Module.finrank ℝ B) :
    ∃ e : A ≃L[ℝ] B, (e : A →L[ℝ] B) = L :=
  ⟨(LinearEquiv.ofBijective L.toLinearMap
      ⟨hL, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).1
      hL⟩).toContinuousLinearEquiv,
    by ext; rfl⟩

/-- A curve through a point of the level with the level field as velocity fills the level near
that point. -/
theorem image_mem_nhdsWithin_level (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f) {a : ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hγ : ContDiff ℝ ∞ γ) (hγd : HasDerivAt γ (levelField g f (γ 0)) 0)
    (hne : levelField g f (γ 0) ≠ 0) (hγL : ∀ t, g (γ t) = 0 ∧ f (γ t) = a) {U : Set ℝ}
    (hU : U ∈ 𝓝 0) : γ '' U ∈ 𝓝[{x | g x = 0 ∧ f x = a}] (γ 0) := by
  set x := γ 0
  set c := levelField g f x with hc
  let Q : (EuclideanSpace ℝ (Fin 3)) → (ℝ × ℝ) × ℝ := fun y => ((g y, f y), inner ℝ c y)
  have hQ : ContDiff ℝ ∞ Q := (hg.prodMk hf).prodMk (innerSL ℝ c).contDiff
  set A := ((fderiv ℝ g x).prod (fderiv ℝ f x)).prod (innerSL ℝ c)
  have hA : HasFDerivAt Q A x :=
    ((hg.differentiable (by simp) x).hasFDerivAt.prodMk
      (hf.differentiable (by simp) x).hasFDerivAt).prodMk (innerSL ℝ c).hasFDerivAt
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    simp only [A, ContinuousLinearMap.prod_apply, innerSL_apply_apply, Prod.mk_eq_zero] at hv
    obtain ⟨⟨h1, h2⟩, h3⟩ := hv
    rw [fderiv_eq_dotProduct] at h1 h2
    have hli := crossProduct_ne_zero_iff_linearIndependent.1
      (show partials g x ⨯₃ partials f x ≠ 0 from fun h => hne (by simp [hc, levelField, h]))
    -- a vector normal to both gradients and to their cross product vanishes
    have h4 : v.ofLp ⬝ᵥ (partials g x ⨯₃ partials f x) = 0 := by
      simpa [EuclideanSpace.inner_eq_star_dotProduct, hc, levelField] using h3
    have h5 : v.ofLp ⨯₃ (partials g x ⨯₃ partials f x) = 0 := by
      rw [cross_cross_eq_smul_sub_smul', dotProduct_comm _ (partials f x), h1, h2]
      simp
    by_contra hv0
    have h6 := cross_dot_cross v.ofLp (partials g x ⨯₃ partials f x) v.ofLp
      (partials g x ⨯₃ partials f x)
    rw [h5, h4] at h6
    simp only [zero_dotProduct, zero_mul, sub_zero, dotProduct_comm _ v.ofLp, h4] at h6
    rcases mul_eq_zero.1 h6.symm with h | h
    · exact hv0 (by simpa using dotProduct_self_eq_zero.1 h)
    · exact crossProduct_ne_zero_iff_linearIndependent.2 hli (dotProduct_self_eq_zero.1 h)
  obtain ⟨e, he⟩ := exists_equiv_coe_eq A hinj (by simp)
  set Φ := hQ.contDiffAt.toOpenPartialHomeomorph Q (he ▸ hA) (by simp)
  have hxΦ : x ∈ Φ.source := hQ.contDiffAt.mem_toOpenPartialHomeomorph_source (he ▸ hA) (by simp)
  have hU' : U ∩ γ ⁻¹' Φ.source ∈ 𝓝 (0 : ℝ) := inter_mem hU
    (hγ.continuous.continuousAt.preimage_mem_nhds (Φ.open_source.mem_nhds hxΦ))
  have hstrict : HasStrictDerivAt (fun t => inner ℝ c (γ t)) (inner ℝ c c) 0 := by
    refine (((innerSL ℝ c).contDiff.comp hγ).contDiffAt).hasStrictDerivAt' ?_ (by simp)
    exact (innerSL ℝ c).hasFDerivAt.comp_hasDerivAt 0 hγd
  have hV := image_mem_map (m := fun t => inner ℝ c (γ t)) hU'
  rw [hstrict.map_nhds_eq (inner_self_ne_zero.2 hne)] at hV
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨Φ.source ∩ (fun y => inner ℝ c y) ⁻¹' _,
    inter_mem (Φ.open_source.mem_nhds hxΦ)
      ((innerSL ℝ c).continuous.continuousAt.preimage_mem_nhds hV), ?_⟩
  rintro y ⟨⟨hy, t, ⟨htU, htΦ⟩, ht⟩, hy0, hya⟩
  refine ⟨t, htU, Φ.injOn htΦ hy ?_⟩
  simp only [Φ, ContDiffAt.toOpenPartialHomeomorph_coe, Q, (hγL t).1, (hγL t).2, hy0, hya, ht]

/-- An injective map of the unit circle into a periodic curve, injective up to the period, is onto
the curve. -/
theorem range_subset_image_sphere {X : Type*} [TopologicalSpace X] [T2Space X] {γ : ℝ → X}
    (hγ : Continuous γ) {T : ℝ} (hT : 0 < T)
    (hper : ∀ s t, γ s = γ t ↔ ∃ n : ℤ, s = t + n * T) {u : ℂ → X}
    (hu : ContinuousOn u (sphere 0 1)) (hi : InjOn u (sphere 0 1))
    (hur : ∀ z ∈ sphere (0 : ℂ) 1, u z ∈ range γ) : range γ ⊆ u '' sphere 0 1 := by
  rintro _ ⟨t₀, rfl⟩
  by_contra hmiss
  set J := Icc t₀ (t₀ + T)
  set S := u '' sphere 0 1
  have hSc : IsCompact S := (isCompact_sphere (0 : ℂ) 1).image_of_continuousOn hu
  set K := J ∩ γ ⁻¹' S
  have : CompactSpace K := isCompact_iff_compactSpace.1
    (isCompact_Icc.inter_right (hSc.isClosed.preimage hγ))
  have hend : ∀ t ∈ K, t ∈ Ioo t₀ (t₀ + T) := fun t ⟨⟨h1, h2⟩, h3⟩ =>
    ⟨h1.lt_of_ne fun h => hmiss (h ▸ h3),
      h2.lt_of_ne fun h => hmiss ((hper t₀ t).2 ⟨-1, by simp [h]⟩ ▸ h3)⟩
  have hbij : Bijective fun t : K => (⟨γ t, t.2.2⟩ : S) := by
    refine ⟨fun s t h => Subtype.ext ?_, fun ⟨y, hy⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := (hper s t).1 (congrArg Subtype.val h)
      obtain ⟨hs1, hs2⟩ := hend s s.2
      obtain ⟨ht1, ht2⟩ := hend t t.2
      have h1 : (-1 : ℝ) < n := by
        by_contra! hle
        nlinarith
      have h2 : (n : ℝ) < 1 := by
        by_contra! hle
        nlinarith
      have h3 : -1 < n ∧ n < 1 := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [hn, show n = 0 by omega, Int.cast_zero, zero_mul, add_zero]
    · obtain ⟨t, ht⟩ : y ∈ range γ := by
        obtain ⟨z, hz, rfl⟩ := hy
        exact hur z hz
      have hmul := (hper (toIcoMod hT t₀ t) t).2 ⟨-toIcoDiv hT t₀ t, by
        rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
      refine ⟨⟨toIcoMod hT t₀ t, Ico_subset_Icc_self (toIcoMod_mem_Ico hT t₀ t), ?_⟩,
        Subtype.ext (hmul.trans ht)⟩
      show γ _ ∈ S
      rwa [hmul, ht]
  let e := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    ((hγ.comp continuous_subtype_val).subtype_mk _)
  have hneg : ∀ z : sphere (0 : ℂ) 1, -(z : ℂ) ∈ sphere (0 : ℂ) 1 := fun z => by simp
  let φ : sphere (0 : ℂ) 1 → ℝ := fun z => (e.symm ⟨u z, mem_image_of_mem u z.2⟩ : K)
  have hφ : Continuous φ := continuous_subtype_val.comp (e.symm.continuous.comp
    ((continuousOn_iff_continuous_domRestrict.1 hu).subtype_mk _))
  have hφi : Injective φ := fun z w h =>
    Subtype.ext (hi z.2 w.2 (congrArg Subtype.val (e.symm.injective (Subtype.ext h))))
  have : PreconnectedSpace (sphere (0 : ℂ) 1) := isPreconnected_iff_preconnectedSpace.1
    (isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1)
  set o : sphere (0 : ℂ) 1 := ⟨1, by simp⟩
  let ψ : sphere (0 : ℂ) 1 → ℝ := fun z => φ z - φ ⟨-(z : ℂ), hneg z⟩
  have hψ : Continuous ψ := hφ.sub (hφ.comp (continuous_subtype_val.neg.subtype_mk hneg))
  have hodd : ψ ⟨-(o : ℂ), hneg o⟩ = -ψ o := by simp [ψ]
  obtain ⟨z, hz⟩ : (0 : ℝ) ∈ range ψ :=
    (isPreconnected_range hψ).ordConnected.uIcc_subset ⟨o, rfl⟩ ⟨_, hodd⟩ (by
      rcases le_total 0 (ψ o) with h | h <;>
        simp [h])
  have hzz : (z : ℂ) = -(z : ℂ) := congrArg Subtype.val (hφi (sub_eq_zero.1 hz))
  have hz0 : (z : ℂ) = 0 := by linear_combination hzz / 2
  simpa [hz0] using z.2

/-- A simple closed curve in a regular level on the zero set is the core of a band. -/
theorem exists_band_of_level (G : Canon.RegularFunction) (hY : IsCompact {x | G.toFun x = 0})
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ContDiff ℝ ∞ f) {a : ℝ}
    (hreg : ∀ x, G.toFun x = 0 → f x = a →
      Surjective ((fderiv ℝ G.toFun x).prod (fderiv ℝ f x)))
    {u : ℂ → (EuclideanSpace ℝ (Fin 3))} (hu : ContinuousOn u (sphere 0 1))
    (hi : InjOn u (sphere 0 1))
    (hua : ∀ z ∈ sphere (0 : ℂ) 1, G.toFun (u z) = 0 ∧ f (u z) = a) :
    ∃ b : WaldhausenSphere.Band G.toFun, b.core = u '' sphere 0 1 := by
  set g := G.toFun
  have hg : ContDiff ℝ ∞ g := G.contDiff
  obtain ⟨R, hR⟩ := hY.isBounded.subset_closedBall 0
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hχ : ∀ x, g x = 0 → χ x = 1 := fun x hx => χ.one_of_mem_closedBall
    (closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR hx))
  obtain ⟨Θ, hΘs, hΘ0, hΘd, hΘadd, -⟩ := SmoothFlow.exists_contDiff_flow
    (χ.contDiff.smul (contDiff_levelField hg hf)) χ.hasCompactSupport.smul_right
  -- a function killed by a field is constant on its orbits
  have hconst : ∀ (Ω : ℝ → (EuclideanSpace ℝ (Fin 3)) → (EuclideanSpace ℝ (Fin 3)))
      (V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (k : EuclideanSpace ℝ (Fin 3) → ℝ), ContDiff ℝ ∞ k →
      (∀ x, Ω 0 x = x) → (∀ t x, HasDerivAt (fun s => Ω s x) (V (Ω t x)) t) →
      (∀ x, fderiv ℝ k x (V x) = 0) → ∀ t x, k (Ω t x) = k x := by
    intro Ω V k hk h0 hd hz t x
    have := is_const_of_deriv_eq_zero (f := fun s => k (Ω s x))
      ((hk.differentiable (by simp)).comp fun s => (hd s x).differentiableAt) (fun s =>
        ((hk.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s (hd s x)).deriv.trans (hz _))
        t 0
    rwa [h0] at this
  have hΘg := hconst Θ _ g hg hΘ0 hΘd fun x => by simp [fderiv_levelField_fst]
  have hΘf := hconst Θ _ f hf hΘ0 hΘd fun x => by simp [fderiv_levelField_snd]
  set L := {x | g x = 0 ∧ f x = a}
  have hL : IsCompact L := hY.of_isClosed_subset
    ((isClosed_eq hg.continuous continuous_const).inter
      (isClosed_eq hf.continuous continuous_const)) fun x hx => hx.1
  have hne : ∀ x ∈ L, levelField g f x ≠ 0 := fun x hx => levelField_ne_zero (hreg x hx.1 hx.2)
  have hmaps : ∀ x ∈ L, ∀ t, Θ t x ∈ L := fun x hx t =>
    ⟨(hΘg t x).trans hx.1, (hΘf t x).trans hx.2⟩
  have hγd : ∀ x ∈ L, ∀ t, HasDerivAt (fun s => Θ s x) (levelField g f (Θ t x)) t :=
      fun x hx t => by
    simpa [hχ _ (hmaps x hx t).1] using hΘd t x
  have hΘt : ∀ x, ContDiff ℝ ∞ fun t => Θ t x := fun x =>
    hΘs.comp (contDiff_id.prodMk contDiff_const)
  set x₀ := u 1
  have hx₀ : x₀ ∈ L := hua 1 (by simp)
  obtain ⟨hcomp, T, hT, hper⟩ := exists_flow_period hΘ0 hΘadd (fun x => (hΘt x).continuous) hL
    hmaps (fun x hx U hU => by
      simpa [hΘ0] using image_mem_nhdsWithin_level hg hf (hΘt x) (hγd x hx 0)
        (hne _ (hmaps x hx 0)) (hmaps x hx) hU)
    (fun x hx => by
      simpa [hΘ0] using (hγd x hx 0).eventually_ne (c := x) (by simpa [hΘ0] using hne x hx)) hx₀
  set γ := fun t => Θ t x₀
  have hγL : ∀ t, γ t ∈ L := hmaps x₀ hx₀
  obtain ⟨b, -, hb, -⟩ := exists_band_of_curve (Manifold.Orientation.euclidean 3) (h := g)
    hg.contMDiff (fun x hx => by rw [mfderiv_eq_fderiv]; exact G.fderiv_ne_zero x hx)
    (γ := fun s => γ (T * s)) ((hΘt x₀).comp (contDiff_const.mul contDiff_id)).contMDiff
    (fun s => (hper _ _).2 ⟨1, by push_cast; ring⟩)
    (fun s => by
      have hd : HasDerivAt (fun r => γ (T * r)) ((T * 1) • levelField g f (γ (T * s))) s :=
        (hγd x₀ hx₀ (T * s)).scomp s ((hasDerivAt_id' s).const_mul T)
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun r => γ (T * r)) s (1 : ℝ) ≠ 0
      rw [fderiv_apply_one_eq_deriv, hd.deriv, mul_one]
      exact smul_ne_zero hT.ne' (hne _ (hγL _)))
    (fun s => (hγL _).1)
    (fun s t h => by
      obtain ⟨n, hn⟩ := (hper (T * s) (T * t)).1 h
      exact ⟨n, mul_left_cancel₀ hT.ne' (by rw [hn]; ring)⟩)
    isOpen_univ (subset_univ _)
  refine ⟨b, hb.trans ?_⟩
  have hsub : u '' sphere 0 1 ⊆ range γ := hcomp ▸
    ((isPreconnected_sphere (by simp [Complex.rank_real_complex]) 0 1).image u
      hu).subset_connectedComponentIn ⟨1, by simp, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hua z hz)
  rw [Subset.antisymm hsub (range_subset_image_sphere (hΘt x₀).continuous hT hper hu hi
    fun z hz => hsub (mem_image_of_mem u hz))]
  exact (Equiv.mulLeft₀ T hT.ne').surjective.range_comp γ

end WaldhausenSphere.Sweep
