/-
Products of Laurent expansions and the residue theorem at marked points.
-/
import Canon.Lemmas.ConformalBlock.Finiteness.GlobalTails
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Residue
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus
import Mathlib.RingTheory.LaurentSeries

/-!
# Expansions of products and the residue theorem

The expansion of a product is the product of the expansions, the expansion of `s F'(s)` is the
Euler derivative of that of `F`, and the residue is the coefficient of `s⁻¹`.  Hence for two
functions holomorphic off the marked points the sum over the points of `Res (h df)`, read in the
expansions, vanishes.

## Main results

* `LaurentSeries.IsExpansionAtZero.mul_series`.
* `CFT.InsertionData.mul_mem_expansions`.
* `CFT.InsertionData.sum_residuePairing_eq_zero`.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace LaurentSeries

/-- A double sum may be taken along the diagonals. -/
theorem hasSum_diagonals {f : ℤ × ℤ → ℂ} {L : ℂ} (h : HasSum f L) {g : ℤ → ℂ}
    (hg : ∀ k, HasSum (fun m => f (m, k - m)) (g k)) : HasSum g L :=
  (((Equiv.mk (fun p : ℤ × ℤ => (⟨p.1 + p.2, p.1⟩ : Σ _ : ℤ, ℤ)) (fun q => (q.2, q.1 - q.2))
    (fun p => by simp) (fun q => by simp)).symm.hasSum_iff).2 h).sigma hg

/-- The product of two sums over the integers as a double sum. -/
theorem hasSum_mul_prod {a b : ℤ → ℂ} {A B : ℂ} (hs : HasSum a A) (hs' : HasSum b B) :
    HasSum (fun p : ℤ × ℤ => a p.1 * b p.2) (A * B) :=
  hs.mul hs' (summable_mul_of_summable_norm (f := a) (g := b) (summable_norm_iff.2 hs.summable)
    (summable_norm_iff.2 hs'.summable))

/-- The expansion of a product is the product of the expansions. -/
theorem IsExpansionAtZero.mul_series {c d : LaurentSeries ℂ} {F G : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) (h' : d.IsExpansionAtZero G) :
    (c * d).IsExpansionAtZero (F * G) := by
  filter_upwards [h, h', self_mem_nhdsWithin] with s hs hs' (hs0 : s ≠ 0)
  rw [Pi.mul_apply]
  have key := hasSum_mul_prod hs hs'
  refine hasSum_diagonals (f := fun p : ℤ × ℤ => c.coeff p.1 * s ^ p.1 * (d.coeff p.2 * s ^ p.2))
    key fun k => ?_
  have hfib : ∀ m : ℤ, c.coeff m * s ^ m * (d.coeff (k - m) * s ^ (k - m)) =
      c.coeff m * d.coeff (k - m) * s ^ k := fun m => by
    rw [mul_mul_mul_comm, ← zpow_add₀ hs0, add_sub_cancel]
  simp only [hfib]
  have hinj : Set.InjOn Prod.fst
      (Finset.antidiagonal c.isPWO_support d.isPWO_support k : Set (ℤ × ℤ)) :=
    fun p hp q hq hpq => Prod.ext hpq (by
      have := (Finset.mem_antidiagonal.1 hp).2.2
      have := (Finset.mem_antidiagonal.1 hq).2.2
      omega)
  have hval : (c * d).coeff k * s ^ k =
      ∑ m ∈ (Finset.antidiagonal c.isPWO_support d.isPWO_support k).image Prod.fst,
        c.coeff m * d.coeff (k - m) * s ^ k := by
    rw [HahnSeries.coeff_mul, Finset.sum_mul, Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← (Finset.mem_antidiagonal.1 hp).2.2, add_sub_cancel_left]
  rw [hval]
  refine hasSum_sum_of_ne_finset_zero fun m hm => ?_
  by_contra h0
  refine hm (Finset.mem_image.2 ⟨(m, k - m), Finset.mem_antidiagonal.2
    ⟨?_, ?_, by simp⟩, rfl⟩) <;> exact fun hz => h0 (by simp [hz])

/-- A monomial is its own expansion. -/
theorem isExpansionAtZero_monomial (n : ℤ) (a : ℂ) :
    IsExpansionAtZero (HahnSeries.single n a) (fun s => a * s ^ n) :=
  Eventually.of_forall fun s => by
    have := hasSum_single (f := fun m : ℤ => (HahnSeries.single n a : LaurentSeries ℂ).coeff m * s ^ m)
      n fun m hm => by rw [HahnSeries.coeff_single_of_ne hm, zero_mul]
    simpa only [HahnSeries.coeff_single_same] using this

/-- A function with an expansion is a power of the variable times an analytic function, whose
Taylor coefficients are those of the expansion. -/
theorem IsExpansionAtZero.exists_eq_zpow_mul {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) {N : ℤ} (hN : ∀ n < N, c.coeff n = 0) :
    ∃ A : ℂ → ℂ, AnalyticAt ℂ A 0 ∧ (∀ᶠ s in 𝓝[≠] (0 : ℂ), F s = s ^ N * A s) ∧
      ∀ m : ℕ, PowerSeries.coeff m (TopologicalRecursion.taylorSeries A) = c.coeff (N + m) := by
  have h2 : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      HasSum (fun m : ℕ => c.coeff (N + m) * s ^ m) (s ^ (-N) * F s) := by
    filter_upwards [h, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
    have hinj : Function.Injective fun m : ℕ => N + (m : ℤ) := fun a b hab => by simpa using hab
    have h2 : HasSum (fun m : ℕ => c.coeff (N + m) * s ^ (N + (m : ℤ))) (F s) := by
      refine (hinj.hasSum_iff (f := fun n : ℤ => c.coeff n * s ^ n) fun n hn => ?_).mpr hs
      rw [hN n ?_, zero_mul]
      by_contra hlt
      exact hn ⟨(n - N).toNat, by simp only; omega⟩
    refine (h2.mul_left (s ^ (-N))).congr_fun fun m => ?_
    rw [mul_left_comm, ← zpow_add₀ hs0, neg_add_cancel_left, zpow_natCast]
  set A : ℂ → ℂ := fun s => ∑' m : ℕ, c.coeff (N + m) * s ^ m
  have h3 : ∀ᶠ s in 𝓝 (0 : ℂ), HasSum (fun m : ℕ => c.coeff (N + m) * s ^ m) (A s) := by
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with s hs
    refine Summable.hasSum ?_
    rcases eq_or_ne s 0 with rfl | hs0
    · exact summable_of_ne_finset_zero (s := {0}) fun m hm => by simp_all
    · exact (hs hs0).summable
  have hA : AnalyticAt ℂ A 0 := by
    refine ⟨FormalMultilinearSeries.ofScalars ℂ fun m : ℕ => c.coeff (N + m),
      hasFPowerSeriesAt_iff.2 ?_⟩
    filter_upwards [h3] with s hs
    simpa [mul_comm] using hs
  refine ⟨A, hA, ?_, fun m => by simp [TopologicalRecursion.taylorSeries_eq_of_hasSum h3]⟩
  filter_upwards [h2, self_mem_nhdsWithin] with s hs (hs0 : s ≠ 0)
  rw [show A s = s ^ (-N) * F s from hs.tsum_eq, ← mul_assoc, ← zpow_add₀ hs0, add_neg_cancel,
    zpow_zero, one_mul]

/-- A function with an expansion is meromorphic. -/
theorem IsExpansionAtZero.meromorphicAt {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) : MeromorphicAt F 0 := by
  obtain ⟨A, hA, hF, -⟩ := h.exists_eq_zpow_mul (N := c.order)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  exact ((((MeromorphicAt.id (0 : ℂ)).zpow c.order).mul hA.meromorphicAt)).congr (hF.mono fun s hs => hs.symm)

/-- The residue is the coefficient of `s⁻¹`. -/
theorem IsExpansionAtZero.residue_eq {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) : TopologicalRecursion.residue F 0 = c.coeff (-1) := by
  set n := (-c.order).toNat
  obtain ⟨A, hA, hF, hco⟩ := h.exists_eq_zpow_mul (N := -(n + 1 : ℤ))
    fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  rw [TopologicalRecursion.residue_congr (g := fun s => A s / s ^ (n + 1)) (hF.mono fun s hs => by
      rw [hs, zpow_neg]; dsimp only; rw [div_eq_inv_mul]; norm_cast),
    ← TopologicalRecursion.coeff_taylorSeries hA, hco]
  congr 1
  omega

/-- The Euler derivative of an expansion is the expansion of `s F'(s)`. -/
theorem IsExpansionAtZero.eulerDerivation {c : LaurentSeries ℂ} {F : ℂ → ℂ}
    (h : c.IsExpansionAtZero F) :
    (LaurentSeries.eulerDerivation ℂ c).IsExpansionAtZero (fun s => s * deriv F s) := by
  obtain ⟨A, hA, hF, hco⟩ := h.exists_eq_zpow_mul (N := c.order)
    fun n hn => HahnSeries.coeff_eq_zero_of_lt_order hn
  set N := c.order
  obtain ⟨a, ha, ha0⟩ := exists_isExpansionAtZero_of_analyticAt hA
  obtain ⟨a', ha', ha'0⟩ := exists_isExpansionAtZero_of_analyticAt hA.deriv
  have hcoef : ∀ {B : ℂ → ℂ} {b : LaurentSeries ℂ}, AnalyticAt ℂ B 0 → b.IsExpansionAtZero B →
      (∀ n < 0, b.coeff n = 0) → ∀ m : ℕ,
      b.coeff m = PowerSeries.coeff m (TopologicalRecursion.taylorSeries B) := by
    intro B b hB hb hb0 m
    obtain ⟨B', hB', hBB', hcoB⟩ := hb.exists_eq_zpow_mul (N := 0) hb0
    have heq : B =ᶠ[𝓝 0] B' := (hB.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      hB'.continuousAt).1 (hBB'.mono fun s hs => by simpa using hs)
    rw [TopologicalRecursion.taylorSeries_congr heq, hcoB, zero_add]
  have he : LaurentSeries.eulerDerivation ℂ c =
      HahnSeries.single N (N : ℂ) * a + HahnSeries.single (N + 1) (1 : ℂ) * a' := by
    ext k
    change (k : ℂ) * c.coeff k = _
    obtain ⟨m, rfl⟩ : ∃ m, k = m + N := ⟨k - N, by ring⟩
    rw [HahnSeries.coeff_add, HahnSeries.coeff_single_mul_add]
    conv_rhs => rw [show m + N = (m - 1) + (N + 1) by ring, HahnSeries.coeff_single_mul_add]
    rcases lt_trichotomy m 0 with hm | rfl | hm
    · rw [HahnSeries.coeff_eq_zero_of_lt_order (by omega), ha0 m hm, ha'0 (m - 1) (by omega)]
      simp
    · rw [ha'0 (0 - 1) (by omega), show ((0 : ℤ)) = ((0 : ℕ) : ℤ) from rfl, hcoef hA ha ha0,
        hco 0]
      simp
    · obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = j + 1 := ⟨(m - 1).toNat, by omega⟩
      rw [add_sub_cancel_right, hcoef hA.deriv ha' ha'0,
        TopologicalRecursion.taylorSeries_deriv, PowerSeries.coeff_derivative,
        show ((j : ℤ) + 1) = ((j + 1 : ℕ) : ℤ) by simp, hcoef hA ha ha0, hco,
        show N + ((j + 1 : ℕ) : ℤ) = ((j + 1 : ℕ) : ℤ) + N by ring]
      push_cast
      ring
  rw [he]
  refine ((((isExpansionAtZero_monomial N (N : ℂ)).mul_series ha).add_series
    ((isExpansionAtZero_monomial (N + 1) 1).mul_series ha'))).of_eventuallyEq ?_
  filter_upwards [hA.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    eventually_eventually_nhdsWithin.2 hF, self_mem_nhdsWithin] with s hs hFs (hs0 : s ≠ 0)
  have hd : HasDerivAt F (N * s ^ (N - 1) * A s + s ^ N * deriv A s) s :=
    ((hasDerivAt_zpow N s (Or.inl hs0)).mul hs.differentiableAt.hasDerivAt).congr_of_eventuallyEq
      (by rwa [isOpen_compl_singleton.nhdsWithin_eq (show s ∈ ({0}ᶜ : Set ℂ) from hs0)] at hFs)
  simp only [Pi.add_apply, Pi.mul_apply, hd.deriv, one_mul]
  rw [zpow_sub_one₀ hs0, zpow_add_one₀ hs0]
  field_simp

end LaurentSeries

namespace CFT.InsertionData

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  (P : InsertionData X ι)

/-- The expansions of global functions are closed under products. -/
theorem mul_mem_expansions {c d : ι → LaurentSeries ℂ} (hc : c ∈ P.expansions)
    (hd : d ∈ P.expansions) : c * d ∈ P.expansions := by
  obtain ⟨f, hf, hfc⟩ := hc
  obtain ⟨u, hu, hud⟩ := hd
  exact ⟨f * u, fun p hp => (hf p hp).mul (hu p hp), fun i => (hfc i).mul_series (hud i)⟩

/-- The residue of `h df` in the chart is read in the expansions in the coordinate. -/
theorem residue_mul_deriv_eq [Finite ι] {f u : X → ℂ} {c d : ι → LaurentSeries ℂ}
    (hf : ∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f p)
    (hfc : ∀ i, (c i).IsExpansionAtZero (f ∘ (P.coord i).symm))
    (hud : ∀ i, (d i).IsExpansionAtZero (u ∘ (P.coord i).symm)) (i : ι) :
    MeromorphicAt (fun w => u ((chartAt ℂ (P.point i)).symm w) *
        deriv (f ∘ (chartAt ℂ (P.point i)).symm) w) (chartAt ℂ (P.point i) (P.point i)) ∧
      TopologicalRecursion.residue (fun w => u ((chartAt ℂ (P.point i)).symm w) *
        deriv (f ∘ (chartAt ℂ (P.point i)).symm) w) (chartAt ℂ (P.point i) (P.point i)) =
        LaurentSeries.residuePairing ℂ (c i) (d i) := by
  set e := chartAt ℂ (P.point i)
  set φ := P.coord i
  obtain ⟨hφ, hsrc, hzero⟩ := P.2 i
  have h0 : (0 : ℂ) ∈ φ.target := hzero ▸ φ.map_source hsrc
  have hsymm0 : φ.symm 0 = P.point i := by rw [← hzero]; exact φ.left_inv hsrc
  set ψ : ℂ → ℂ := e ∘ φ.symm
  set χ : ℂ → ℂ := φ ∘ e.symm
  have hψ : AnalyticAt ℂ ψ 0 := P.analyticAt_chart_coord_symm i
  have hψ0 : ψ 0 = e (P.point i) := by simp [ψ, hsymm0]
  have hχ : AnalyticAt ℂ χ (e (P.point i)) := P.analyticAt_coord_chart_symm i
  have hχe : χ (e (P.point i)) = 0 := by
    simp [χ, e, (chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _), φ, hzero]
  have hsrcE : ∀ᶠ z in 𝓝 (0 : ℂ), z ∈ φ.target ∧ φ.symm z ∈ e.source :=
    (φ.open_target.eventually_mem h0).and ((φ.continuousAt_symm h0).eventually
      (e.open_source.eventually_mem (hsymm0.symm ▸ mem_chart_source ℂ _)))
  have hinv : χ ∘ ψ =ᶠ[𝓝 0] id := by
    filter_upwards [hsrcE] with z hz
    simp [χ, ψ, e.left_inv hz.2, φ.right_inv hz.1]
  have hψ' : deriv ψ 0 ≠ 0 := fun h => by
    have h1 := hinv.deriv_eq
    rw [deriv_comp 0 (hψ0.symm ▸ hχ.differentiableAt) hψ.differentiableAt, h, mul_zero,
      deriv_id'] at h1
    exact zero_ne_one h1
  have hback : ∀ {v : X → ℂ} {a : LaurentSeries ℂ}, a.IsExpansionAtZero (v ∘ φ.symm) →
      MeromorphicAt (v ∘ e.symm) (e (P.point i)) := fun {v a} ha =>
    ((show MeromorphicAt (v ∘ φ.symm) (χ (e (P.point i))) by
      rw [hχe]; exact ha.meromorphicAt).comp_analyticAt hχ).congr (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.continuousAt_symm
        (mem_chart_target ℂ _)).preimage_mem_nhds (φ.open_source.mem_nhds
          (show e.symm (e (P.point i)) ∈ φ.source by
            rw [(chartAt ℂ (P.point i)).left_inv (mem_chart_source ℂ _)]; exact hsrc)))] with w hw
      exact congrArg v (φ.left_inv hw))
  have hm : MeromorphicAt (fun w => u (e.symm w) * deriv (f ∘ e.symm) w) (e (P.point i)) :=
    (hback (hud i)).mul (hback (hfc i)).deriv
  refine ⟨hm, ?_⟩
  rw [← TopologicalRecursion.residue_comp_mul_deriv hψ hψ0 hψ' hm]
  have hexp : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-1 : ℤ) (1 : ℂ) *
      (LaurentSeries.eulerDerivation ℂ (c i) * d i))
      (fun z => u (e.symm (ψ z)) * deriv (f ∘ e.symm) (ψ z) * deriv ψ z) := by
    refine ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series
      ((hfc i).eulerDerivation.mul_series (hud i))).of_eventuallyEq ?_
    have hoff : ∀ᶠ x in 𝓝 (P.point i), x = P.point i ∨ x ∉ range P.point := by
      filter_upwards [((finite_range P.point).sdiff (t := {P.point i})).isClosed.isOpen_compl.mem_nhds
        (by simp)] with x hx
      by_cases h : x = P.point i
      · exact .inl h
      · exact .inr fun hx' => hx ⟨hx', h⟩
    filter_upwards [(eventually_eventually_nhds.2 hsrcE).filter_mono nhdsWithin_le_nhds,
      (((φ.continuousAt_symm h0).tendsto.eventually
        (show ∀ᶠ x in 𝓝 (φ.symm 0), x = P.point i ∨ x ∉ range P.point by
          rwa [hsymm0])).filter_mono nhdsWithin_le_nhds),
      hψ.eventually_analyticAt.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with z hz hzoff hza (hz0 : z ≠ 0)
    have hzz := hz.self_of_nhds
    have hnot : φ.symm z ∉ range P.point := hzoff.resolve_left fun h => hz0 <| by
      rw [← φ.right_inv hzz.1, h]; exact hzero
    have hd : DifferentiableAt ℂ (f ∘ e.symm) (ψ z) :=
      (StableMappingClass.Moduli.analyticAt_comp_symm ⟨e, chart_mem_atlas ℂ _⟩ (e.map_source hzz.2)
        (by
          rw [e.left_inv hzz.2]
          exact eventually_of_mem ((finite_range P.point).isClosed.isOpen_compl.mem_nhds hnot)
            fun y hy => hf y hy)).differentiableAt
    have heq : f ∘ φ.symm =ᶠ[𝓝 z] (f ∘ e.symm) ∘ ψ := by
      filter_upwards [hz] with y hy
      simp [ψ, e.left_inv hy.2]
    have hderiv : deriv (f ∘ (P.coord i).symm) z = deriv (f ∘ e.symm) (ψ z) * deriv ψ z :=
      heq.deriv_eq.trans (deriv_comp z hd hza.differentiableAt)
    simp only [Pi.mul_apply, Function.comp_apply, one_mul, hderiv, zpow_neg_one]
    rw [show e.symm (ψ z) = (P.coord i).symm z from e.left_inv hzz.2]
    field_simp
  rw [hexp.residue_eq]
  have h2 := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (b := (-1 : ℤ)) (a := (0 : ℤ))
    (x := LaurentSeries.eulerDerivation ℂ (c i) * d i)
  rw [zero_add, one_mul] at h2
  exact h2

variable [CompactSpace X] [Fintype ι]

/-- **Residue theorem**: for functions holomorphic off the points the residues of `h df` at the
points sum to zero. -/
theorem sum_residuePairing_eq_zero {c d : ι → LaurentSeries ℂ} (hc : c ∈ P.expansions)
    (hd : d ∈ P.expansions) : ∑ i, LaurentSeries.residuePairing ℂ (c i) (d i) = 0 := by
  classical
  obtain ⟨f, hf, hfc⟩ := hc
  obtain ⟨u, hu, hud⟩ := hd
  set Q : Finset X := Finset.univ.image P.point with hQ
  have hoff : ∀ {v : X → ℂ}, (∀ p ∉ range P.point, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) v p) →
      ∀ (e : atlas ℂ X), ∀ z ∈ e.1.target, e.1.symm z ∉ Q → AnalyticAt ℂ (v ∘ e.1.symm) z :=
    fun {v} hv e z hz hzQ => StableMappingClass.Moduli.analyticAt_comp_symm e hz
      (eventually_of_mem ((finite_range P.point).isClosed.isOpen_compl.mem_nhds
        (by simpa [hQ] using hzQ)) fun y hy => hv y hy)
  have hsum := StableMappingClass.Moduli.sum_circleIntegral_eq_zero Q
    (θ := fun e z => u (e.1.symm z) * deriv (f ∘ e.1.symm) z)
    (fun e z hz hzQ => (hoff hu e z hz hzQ).mul (hoff hf e z hz hzQ).deriv)
    fun e e' z hz hzQ => by
      have hz' : z ∈ e'.1.target ∧ e'.1.symm z ∈ e.1.source := by
        simpa [OpenPartialHomeomorph.trans_source] using hz
      have hev : f ∘ e'.1.symm =ᶠ[𝓝 z] (f ∘ e.1.symm) ∘ (e'.1.symm.trans e.1) := by
        filter_upwards [(e'.1.symm.trans e.1).open_source.mem_nhds hz] with y hy
        simp only [Function.comp_apply, StableMappingClass.Moduli.symm_transition e e' hy]
      have hd : DifferentiableAt ℂ (f ∘ e.1.symm) ((e'.1.symm.trans e.1) z) := by
        refine (hoff hf e _ (e.1.map_source hz'.2) ?_).differentiableAt
        rwa [e.1.left_inv hz'.2]
      rw [hev.deriv_eq, deriv_comp _ hd (StableMappingClass.Moduli.differentiableAt_transition e e' hz),
        StableMappingClass.Moduli.symm_transition e e' hz, mul_assoc]
  have hlim := tendsto_finsetSum Finset.univ fun i (_ : i ∈ Finset.univ) =>
    TopologicalRecursion.hasResidue_residue (P.residue_mul_deriv_eq hf hfc hud i).1
  simp only [(P.residue_mul_deriv_eq hf hfc hud _).2] at hlim
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [hsum] with r hr
  rw [Finset.sum_image fun i _ j _ hij => P.point_injective hij] at hr
  rw [← Finset.mul_sum, hr, mul_zero]

end CFT.InsertionData
