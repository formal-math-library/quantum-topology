/-
The exponential map of a compact connected Lie group is onto.
-/
import Canon.Lemmas.Goldman.Ergodicity.OneParameter
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Every element lies on a one-parameter subgroup

Measure an element `g` of a compact connected Lie group by the squared distance of `ι g` from `1`
in a faithful unitary representation `ι`.  Every element is a product of finitely many factors of
small total measure, and among the products of a fixed number of factors some total is least.
There two neighbouring factors have the same trace pairing with the Lie algebra, so near `1` they
are equal: the element is a power of one element near `1`, which is an exponential.  No maximal
torus is used.

## Main results

* `Goldman.CompactErgodicity.exists_rep_eq_exp`: every element is an exponential.
* `Goldman.CompactErgodicity.exists_oneParameter_through`: the one-parameter subgroup.
-/

open Filter Function NormedSpace Set Asymptotics LieGroup LieGroup.ChartCalculus Matrix
open scoped Manifold ContDiff Topology Matrix.Norms.L2Operator ComplexOrder

noncomputable section

namespace Goldman.CompactErgodicity

variable {N : ℕ}

/-- The real part of the trace. -/
private def reTrace : Matrix (Fin N) (Fin N) ℂ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (Complex.reLm ∘ₗ (Matrix.traceLinearMap (Fin N) ℝ ℂ))

private theorem reTrace_apply (X : Matrix (Fin N) (Fin N) ℂ) : reTrace X = (Matrix.trace X).re :=
  rfl

/-- The squared distance from `1` vanishes only at `1`. -/
private theorem eq_zero_of_reTrace_star_mul_self {Y : Matrix (Fin N) (Fin N) ℂ}
    (h : reTrace (star Y * Y) = 0) : Y = 0 := by
  have hre : (Matrix.trace (Yᴴ * Y)).re = 0 := by
    simpa [reTrace_apply, star_eq_conjTranspose] using h
  exact trace_conjTranspose_mul_self_eq_zero_iff.1 (Complex.ext (by simpa using hre)
    (Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).2.symm)

/-- A generator of unitary matrices whose square has trace with real part zero vanishes. -/
private theorem eq_zero_of_reTrace_mul_self {Y : Matrix (Fin N) (Fin N) ℂ}
    (hY : ∀ t : ℝ, exp (t • Y) ∈ Matrix.unitaryGroup (Fin N) ℂ) (h : reTrace (Y * Y) = 0) :
    Y = 0 := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have hskew : Yᴴ + Y = 0 := by
    have hd : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
      simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
    let σ := LinearMap.toContinuousLinearMap
      (starLinearEquiv ℝ (A := Matrix (Fin N) (Fin N) ℂ)).toLinearMap
    have hs : HasDerivAt (fun t : ℝ => star (exp (t • Y))) (star Y) 0 :=
      σ.hasFDerivAt.comp_hasDerivAt 0 hd
    have hu := (hs.mul hd).unique ((hasDerivAt_const (0 : ℝ)
      (1 : Matrix (Fin N) (Fin N) ℂ)).congr_of_eventuallyEq (Eventually.of_forall fun t =>
        Matrix.mem_unitaryGroup_iff'.1 (hY t)))
    simpa [star_eq_conjTranspose] using hu
  refine eq_zero_of_reTrace_star_mul_self ?_
  rw [star_eq_conjTranspose, eq_neg_of_add_eq_zero_left hskew, neg_mul, map_neg, h, neg_zero]

/-- Near `1` the exponentials of a space on which the trace form is definite are separated by
their trace pairings with the space. -/
private theorem eventually_eq_of_reTrace (𝔤 : Submodule ℝ (Matrix (Fin N) (Fin N) ℂ))
    (h : ∀ Y ∈ 𝔤, reTrace (Y * Y) = 0 → Y = 0) :
    ∀ᶠ p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ in 𝓝 (0, 0), p.1 ∈ 𝔤 → p.2 ∈ 𝔤 →
      (∀ Y ∈ 𝔤, reTrace (Y * (exp p.1 - exp p.2)) = 0) → p.1 = p.2 := by
  obtain ⟨c, hc, hle⟩ : ∃ c > 0, ∀ Y ∈ 𝔤, c * ‖Y‖ ^ 2 ≤ |reTrace (Y * Y)| := by
    have hK : IsCompact (Metric.sphere 0 1 ∩ (𝔤 : Set (Matrix (Fin N) (Fin N) ℂ))) :=
      (isCompact_sphere 0 1).inter_right 𝔤.closed_of_finiteDimensional
    obtain ⟨c, hc, hle⟩ := hK.exists_forall_le' (a := 0)
      (f := fun Y => |reTrace (Y * Y)|) (by fun_prop) fun Y hY => abs_pos.2 fun h0 => by
        simpa [h Y hY.2 h0] using hY.1
    refine ⟨c, hc, fun Y hY => ?_⟩
    rcases eq_or_ne Y 0 with rfl | hne
    · simp
    have hn : 0 < ‖Y‖ := norm_pos_iff.2 hne
    have := hle (‖Y‖⁻¹ • Y) ⟨by simp [norm_smul, hn.ne'], 𝔤.smul_mem _ hY⟩
    rw [smul_mul_smul_comm, map_smul, smul_eq_mul, abs_mul,
      abs_of_pos (by positivity), ← sq, inv_pow, inv_mul_eq_div,
      le_div_iff₀ (by positivity)] at this
    exact this
  set C := ‖(reTrace (N := N))‖ + 1
  have hC : 0 < C := by positivity
  filter_upwards [((hasStrictFDerivAt_exp_zero (𝕂 := ℝ)
    (𝔸 := Matrix (Fin N) (Fin N) ℂ)).isLittleO).def (show 0 < c / C by positivity)]
    with ⟨A, B⟩ hr hA hB horth
  simp only [one_apply_eq_self] at hr
  by_contra hne
  have hY : 0 < ‖A - B‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h0 := horth _ (𝔤.sub_mem hA hB)
  have hsplit : reTrace ((A - B) * (A - B)) =
      -reTrace ((A - B) * (exp A - exp B - (A - B))) := by
    rw [mul_sub _ (exp A - exp B), map_sub, h0, zero_sub, neg_neg]
  have h1 : c * ‖A - B‖ ^ 2 ≤ ‖(reTrace (N := N))‖ * (‖A - B‖ * (c / C * ‖A - B‖)) := by
    refine (hle _ (𝔤.sub_mem hA hB)).trans ?_
    rw [hsplit, abs_neg, ← Real.norm_eq_abs]
    refine (reTrace.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
  have h2 : ‖(reTrace (N := N))‖ * (c / C) < c := by
    rw [← mul_div_assoc, div_lt_iff₀ hC]
    have : ‖(reTrace (N := N))‖ < C := lt_add_one _
    nlinarith
  nlinarith [mul_lt_mul_of_pos_right h2 (pow_pos hY 2)]

/-- A list in which neighbours are equal has all its entries equal. -/
private theorem exists_eq_replicate {α : Type*} [Nonempty α] : ∀ L : List α,
    (∀ A x y B, L = A ++ x :: y :: B → x = y) → ∃ h, L = List.replicate L.length h
  | [], _ => ⟨Classical.arbitrary α, rfl⟩
  | [a], _ => ⟨a, rfl⟩
  | a :: b :: L, hL => by
    obtain ⟨h, hh⟩ := exists_eq_replicate (b :: L) fun A x y B hAB =>
      hL (a :: A) x y B (by rw [List.cons_append, ← hAB])
    obtain rfl : b = h := List.eq_of_mem_replicate (hh ▸ List.mem_cons_self (a := b) (l := L))
    obtain rfl : a = b := hL [] a b L rfl
    exact ⟨a, by rw [List.length_cons, List.replicate_succ, ← hh]⟩

/-- The squared distance from `1` of a unitary matrix, through its trace. -/
private theorem reTrace_star_sub_one_mul_self {U : Matrix (Fin N) (Fin N) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin N) ℂ) :
    reTrace (star (U - 1) * (U - 1)) =
      2 * reTrace (1 : Matrix (Fin N) (Fin N) ℂ) - 2 * reTrace U := by
  have h1 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hU
  have h2 : reTrace (star U) = reTrace U := by
    simp [reTrace_apply, star_eq_conjTranspose, trace_conjTranspose]
  simp only [star_sub, star_one, sub_mul, mul_sub, h1, one_mul, mul_one, map_sub, h2]
  ring

/-- The squared distance from `1` is non-negative. -/
private theorem reTrace_star_mul_self_nonneg (Y : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ reTrace (star Y * Y) :=
  (Complex.nonneg_iff.1 (Matrix.posSemidef_conjTranspose_mul_self Y).trace_nonneg).1

/-- If moving one factor against the next along `exp (s • Y)` does not lower the sum of their
squared distances from `1`, the two factors have the same trace pairing with `Y`. -/
private theorem reTrace_eq_of_forall_le {a b Y : Matrix (Fin N) (Fin N) ℂ}
    (hle : ∀ s : ℝ, reTrace (a * exp (s • Y)) + reTrace (exp ((-s) • Y) * b) ≤
      reTrace a + reTrace b) : reTrace (Y * a) = reTrace (Y * b) := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have hde : HasDerivAt (fun s : ℝ => exp (s • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) Y (0 : ℝ)
  have hde' : HasDerivAt (fun s : ℝ => exp ((-s) • Y)) (-Y) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Y) (0 : ℝ)
  have hD := (reTrace.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hde.const_mul a)).add
    (reTrace.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hde'.mul_const b))
  have hloc : IsLocalMax
      ((⇑reTrace ∘ fun s : ℝ => a * exp (s • Y)) + ⇑reTrace ∘ fun s : ℝ => exp ((-s) • Y) * b) 0 :=
    Eventually.of_forall fun s => by simpa using hle s
  have hz := hloc.hasDerivAt_eq_zero hD
  have hcomm : reTrace (a * Y) = reTrace (Y * a) := by
    rw [reTrace_apply, reTrace_apply, trace_mul_comm]
  simp only [neg_mul, map_neg, hcomm] at hz
  linarith

/-- Among the factorisations of an element into `n` factors some total is least. -/
private theorem exists_forall_sum_le {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [T2Space G] {f : G → ℝ} (hf : Continuous f) {l : G}
    {L : List G} (hL : L.prod = l) :
    ∃ M : List G, M.length = L.length ∧ M.prod = l ∧
      ∀ M' : List G, M'.length = L.length → M'.prod = l → (M.map f).sum ≤ (M'.map f).sum := by
  set n := L.length
  obtain ⟨ψ, hψ, hmin⟩ := (isClosed_eq (f := fun ψ : Fin n → G => (List.ofFn ψ).prod)
      (g := fun _ => l) (by
        simp only [List.ofFn_eq_map]
        exact continuous_list_prod _ fun i _ => continuous_apply i)
      continuous_const).isCompact.exists_isMinOn ⟨L.get, by simpa [List.ofFn_get] using hL⟩
    (f := fun ψ => ∑ i, f (ψ i)) (by fun_prop)
  have hsum : ∀ χ : Fin n → G, ((List.ofFn χ).map f).sum = ∑ i, f (χ i) := fun χ => by
    rw [List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨List.ofFn ψ, List.length_ofFn, hψ, fun L' hlen hprod => ?_⟩
  have hL' : List.ofFn (fun i => L'.get (Fin.cast hlen.symm i)) = L' :=
    (List.ofFn_congr hlen L'.get).symm.trans (List.ofFn_get L')
  rw [← hL', hsum, hsum]
  exact hmin (show (List.ofFn _).prod = l by rw [hL', hprod])

/-- If every element near `1` is an exponential, every element is a product of factors of
arbitrarily small total squared distance from `1`. -/
private theorem exists_list_sum_lt {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [PreconnectedSpace G] {ι : G →* Matrix (Fin N) (Fin N) ℂ}
    (hinj : Injective ι)
    (h1 : ∀ᶠ g in 𝓝 (1 : G), ∃ X, (∀ t : ℝ, ∃ a, ι a = exp (t • X)) ∧ exp X = ι g)
    (l : G) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : List G, L.prod = l ∧
      (L.map fun g => reTrace (star (ι g - 1) * (ι g - 1))).sum < ε := by
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  let f : G → ℝ := fun g => reTrace (star (ι g - 1) * (ι g - 1))
  let H : Submonoid G :=
    { carrier := {g | ∀ ε > 0, ∃ L : List G, L.prod = g ∧ (L.map f).sum < ε}
      one_mem' := fun ε hε => ⟨[], rfl, by simpa using hε⟩
      mul_mem' := fun {a b} ha hb ε hε => by
        obtain ⟨L, rfl, hL⟩ := ha _ (half_pos hε)
        obtain ⟨L', rfl, hL'⟩ := hb _ (half_pos hε)
        exact ⟨L ++ L', List.prod_append, by rw [List.map_append, List.sum_append]; linarith⟩ }
  have hH1 : (H : Set G) ∈ 𝓝 (1 : G) := by
    filter_upwards [h1] with g ⟨X, hgroup, hX⟩ ε hε
    obtain ⟨C, -, hC⟩ := ((hasFDerivAt_exp_zero (𝕂 := ℝ)
      (𝔸 := Matrix (Fin N) (Fin N) ℂ)).isBigO_sub).exists_pos
    have hk0 : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ • X) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const X
    have hsmall : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * (‖(reTrace (N := N))‖ * C ^ 2 * ‖X‖ ^ 2))
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const _
    obtain ⟨k, ⟨hkpos, hkC⟩, hkε⟩ := (((eventually_gt_atTop (0 : ℕ)).and
      (hk0.eventually hC.bound)).and (hsmall.eventually (eventually_lt_nhds hε))).exists
    obtain ⟨a, ha⟩ := hgroup (k : ℝ)⁻¹
    refine ⟨List.replicate k a, hinj ?_, lt_of_le_of_lt ?_ hkε⟩
    · rw [List.prod_replicate, map_pow, ha, ← NormedSpace.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul,
        mul_inv_cancel₀ (by exact_mod_cast hkpos.ne'), one_smul, hX]
    · rw [List.map_replicate, List.sum_replicate, nsmul_eq_mul]
      have hb : ‖ι a - 1‖ ≤ C * ((k : ℝ)⁻¹ * ‖X‖) := by
        simpa [ha, norm_smul] using hkC
      calc (k : ℝ) * f a ≤ k * (‖(reTrace (N := N))‖ * (C * ((k : ℝ)⁻¹ * ‖X‖)) ^ 2) := by
            gcongr
            refine (le_abs_self _).trans (((reTrace.le_opNorm _)).trans ?_)
            gcongr
            rw [CStarRing.norm_star_mul_self, ← sq]
            gcongr
        _ = (k : ℝ)⁻¹ * (‖(reTrace (N := N))‖ * C ^ 2 * ‖X‖ ^ 2) := by field_simp
  have hHtop : ∀ g, g ∈ H := by
    have ho : IsOpen (H : Set G) := isOpen_iff_mem_nhds.2 fun a ha => by
      filter_upwards [(Homeomorph.mulLeft a⁻¹).continuous.continuousAt.preimage_mem_nhds
        (show (H : Set G) ∈ 𝓝 (a⁻¹ * a) by rwa [inv_mul_cancel])] with b hb
      simpa using H.mul_mem ha hb
    have hc : IsClosed (H : Set G) := isClosed_of_closure_subset fun a ha => by
      have hn : {b : G | b⁻¹ * a ∈ H} ∈ 𝓝 a :=
        (continuous_inv.mul continuous_const).continuousAt.preimage_mem_nhds
          (show (H : Set G) ∈ 𝓝 (a⁻¹ * a) by rwa [inv_mul_cancel])
      obtain ⟨b, hba, hb⟩ := mem_closure_iff_nhds.1 ha _ hn
      simpa using H.mul_mem hb hba
    intro g
    exact (IsClopen.eq_univ ⟨hc, ho⟩ ⟨1, H.one_mem⟩).symm.subset (mem_univ g)
  exact hHtop l ε hε

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [CompactSpace G] [T2Space G] [ConnectedSpace G]

/-- **The exponential map is onto**: in a faithful unitary representation every element of a
compact connected Lie group is the exponential of a vector of the Lie algebra. -/
theorem exists_rep_eq_exp {ι : G →* Matrix (Fin N) (Fin N) ℂ} (hι : Continuous ι)
    (hinj : Injective ι) (hunit : ∀ g, ι g ∈ Matrix.unitaryGroup (Fin N) ℂ) (l : G) :
    ∃ v : E, ι l = exp (repDeriv ι v) := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have hcl : IsClosed (MonoidHom.mrange ι : Set (Matrix (Fin N) (Fin N) ℂ)) :=
    (isCompact_range hι).isClosed
  have hmi : ∀ y ∈ MonoidHom.mrange ι, ∃ z ∈ MonoidHom.mrange ι, y * z = 1 := by
    rintro _ ⟨g, rfl⟩
    exact ⟨ι g⁻¹, ⟨g⁻¹, rfl⟩, by rw [← map_mul, mul_inv_cancel, map_one]⟩
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra hcl
  obtain ⟨log, hmem, hlog1, -, hexp, hdiff⟩ := Gauge.exists_log hcl hmi 𝔤 h𝔤
  have hgroup : ∀ Y ∈ 𝔤, ∀ t : ℝ, ∃ g, ι g = exp (t • Y) := fun Y hY t => (h𝔤 Y).1 hY t
  have hdef : ∀ Y ∈ 𝔤, reTrace (Y * Y) = 0 → Y = 0 := fun Y hY =>
    eq_zero_of_reTrace_mul_self fun t => by
      obtain ⟨g, hg⟩ := hgroup Y hY t
      exact hg ▸ hunit g
  -- the measure of an element
  let f : G → ℝ := fun g => reTrace (star (ι g - 1) * (ι g - 1))
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ g, 0 ≤ f g := fun g => reTrace_star_mul_self_nonneg _
  have hf1 : ∀ g, f g = 0 → g = 1 := fun g hg => hinj <| by
    rw [map_one, ← sub_eq_zero]
    exact eq_zero_of_reTrace_star_mul_self hg
  -- a neighbourhood of `1` in which exponentials are separated by their pairings
  have hlogc : Tendsto (fun g => log (ι g)) (𝓝 1) (𝓝 0) :=
    hlog1 ▸ hdiff.self_of_nhds.continuousAt.tendsto.comp (map_one ι ▸ hι.tendsto 1)
  obtain ⟨V, hV, hVsep⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ V, ∀ y ∈ V,
      exp (log (ι x)) = ι x ∧
        ((∀ Y ∈ 𝔤, reTrace (Y * (ι x - ι y)) = 0) → x = y) := by
    have hp := eventually_eq_of_reTrace 𝔤 hdef
    rw [nhds_prod_eq, Filter.eventually_iff, mem_prod_self_iff] at hp
    obtain ⟨u, hu, hu'⟩ := hp
    have hup : ∀ A ∈ u, ∀ B ∈ u, A ∈ 𝔤 → B ∈ 𝔤 →
        (∀ Y ∈ 𝔤, reTrace (Y * (exp A - exp B)) = 0) → A = B :=
      fun A hA B hB => hu' (mk_mem_prod hA hB)
    refine ⟨{g | exp (log (ι g)) = ι g ∧ log (ι g) ∈ u},
      ((map_one ι ▸ hι.tendsto 1).eventually hexp |>.mono fun g hg => hg ⟨g, rfl⟩).and
        (hlogc.eventually hu), fun x hx y hy => ⟨hx.1, fun h => hinj ?_⟩⟩
    rw [← hx.1, ← hy.1, hup _ hx.2 _ hy.2 (hmem _) (hmem _) fun Y hY => by
      rw [hx.1, hy.1]; exact h Y hY]
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ g, f g < δ → g ∈ V := by
    obtain ⟨δ, hδ, hle⟩ := (isOpen_interior (s := V)).isClosed_compl.isCompact.exists_forall_le'
      hfc.continuousOn (a := 0) fun g hg => (hf0 g).lt_of_ne fun h0 =>
        hg ((hf1 g h0.symm) ▸ mem_interior_iff_mem_nhds.2 hV)
    exact ⟨δ, hδ, fun g hg => interior_subset (by_contra fun hgV => hg.not_ge (hle g hgV))⟩
  -- the least total among products of as many factors
  obtain ⟨L, hLl, hLδ⟩ := exists_list_sum_lt hinj (by
    filter_upwards [hV] with g hg using ⟨log (ι g), hgroup _ (hmem _), (hVsep g hg g hg).1⟩) l hδ
  obtain ⟨M, hMn, hM, hmin⟩ := exists_forall_sum_le hfc hLl
  have hinV : ∀ g ∈ M, g ∈ V := fun g hg => hδV g <|
    (List.single_le_sum (by rintro _ hb; obtain ⟨c, -, rfl⟩ := List.mem_map.1 hb; exact hf0 c) _
      (List.mem_map_of_mem hg)).trans_lt ((hmin L rfl hLl).trans_lt hLδ)
  obtain ⟨h, hh⟩ := exists_eq_replicate M fun A x y B hAB => by
    refine (hVsep x (hinV x (by simp [hAB])) y (hinV y (by simp [hAB]))).2 fun Y hY => ?_
    rw [mul_sub, map_sub, sub_eq_zero]
    refine reTrace_eq_of_forall_le fun s => ?_
    obtain ⟨a, ha⟩ := hgroup Y hY s
    obtain ⟨b, hb⟩ := hgroup Y hY (-s)
    have hab : a * b = 1 := hinj (by
      rw [map_mul, map_one, ha, hb,
        ← NormedSpace.exp_add_of_commute (((Commute.refl Y).smul_left _).smul_right _),
        neg_smul, add_neg_cancel, exp_zero])
    have hle := hmin (A ++ (x * a) :: (b * y) :: B) (by rw [← hMn, hAB]; simp) (by
      rw [← hM, hAB]
      simp only [List.prod_append, List.prod_cons]
      rw [← mul_assoc (x * a) (b * y), mul_assoc x a, ← mul_assoc a b y, hab, one_mul,
        mul_assoc])
    simp only [hAB, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      f, reTrace_star_sub_one_mul_self (hunit _), map_mul ι, ha, hb] at hle
    linarith
  have hl : h ^ M.length = l := by rw [← List.prod_replicate, ← hh, hM]
  obtain ⟨A, hA, hAl⟩ : ∃ A ∈ 𝔤, ι l = exp A := by
    rcases Nat.eq_zero_or_pos M.length with hn | hn
    · exact ⟨0, 𝔤.zero_mem, by rw [← hl, hn, pow_zero, map_one, exp_zero]⟩
    · have hhV : h ∈ V := hinV h (by rw [hh]; simp [hn.ne'])
      exact ⟨M.length • log (ι h), 𝔤.smul_of_tower_mem _ (hmem _),
        by rw [NormedSpace.exp_nsmul, (hVsep h hhV h hhV).1, ← map_pow, hl]⟩
  obtain ⟨v, hv⟩ : A ∈ range (repDeriv (E := E) ι) := by
    rw [range_repDeriv hι hinj]
    exact (h𝔤 _).1 hA
  exact ⟨v, by rw [hv, hAl]⟩

/-- Every element is the value at `1` of the one-parameter subgroup of a vector. -/
theorem exists_oneParameter_through (l : G) :
    ∃ (v : E) (γ : ℝ → G), Continuous γ ∧ γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧ γ 1 = l ∧
      (∀ k, chartAd 𝓘(ℝ, E) k v = v ↔ ∀ t, Commute k (γ t)) ∧
      ∀ w t, HasDerivAt (fun s => chartAd 𝓘(ℝ, E) (γ s) w)
        (-structureForm 𝓘(ℝ, E) G v (chartAd 𝓘(ℝ, E) (γ t) w)) t := by
  obtain ⟨N, ι, hι, hinj, hunit⟩ := exists_injective_unitary_representation E G
  obtain ⟨v, hv⟩ := exists_rep_eq_exp (E := E) hι hinj hunit l
  obtain ⟨γ, hγ, hγc, h0, hadd, h⟩ := exists_oneParameter_of_injective hι hinj v
  exact ⟨v, γ, hγc, h0, hadd, hinj (by rw [hγ, one_smul, hv]), h⟩

end Goldman.CompactErgodicity
