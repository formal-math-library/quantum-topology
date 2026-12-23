/-
Holomorphic curves in a symplectisation are curves with multiplicities.
-/
import Canon.Lemmas.EmbeddedContact.Local.InjectivePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DoublePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LimitPoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.LocalLimits
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Regular
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RegularConvergence
import Canon.Lemmas.EmbeddedContact.WeightedCurve.SimplePoints
import Canon.Lemmas.EmbeddedContact.WeightedCurve.ThickCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.TiledCurrents
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Translation

/-!
# Holomorphic curves and their multiplicities

A holomorphic curve in a symplectisation is near each of its points a union of injective holomorphic
discs, with multiplicity one off isolated points.  This is the limit of the constant sequence.

## Main results

* `EmbeddedContact.IsTiledCurrent.exists_tendstoCurve`: the constant sequence of a current tends to
  a curve with multiplicities.
* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_tendstoCurve`: the same for one curve, which
  has multiplicity one.
* `EmbeddedContact.Parametrisation.IsTamedCurve.exists_isWeightedCurve`: the discs in a curve.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric Manifold3 FarFloer.Taubes

noncomputable section

namespace EmbeddedContact

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M}
  {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

/-- **The constant sequence** of structures converges. -/
theorem IsInvariantStructure.tendstoStructure_const (hX : IsInvariantStructure X) :
    TendstoStructure α X (fun _ => α) fun _ => X := by
  have h {E : Type} [UniformSpace E] (f : Space → E) (s : Set Space) :
      TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop s := fun U hU x _ =>
    ⟨univ, univ_mem, .of_forall fun _ _ _ => refl_mem_uniformity hU⟩
  refine ⟨fun _ => h _ _, fun _ => h _ _, fun _ => h _ _, fun x₀ K hK hKt => ?_⟩
  obtain ⟨C, hC⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (f := chartStructure X x₀)
    hK fun x hx => by
      obtain ⟨C, t, ht, h⟩ := (((hX.contDiffOn x₀).contDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds (hKt hx))).of_le (by simp)).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, h⟩
  exact ⟨C, fun _ => hC⟩

/-- **The constant sequence** of a current in pieces tends to a curve with multiplicities. -/
theorem IsTiledCurrent.exists_tendstoCurve [T2Space M] [CompactSpace M] (hα : IsContactForm o α)
    (hX : IsTamedStructure α X) {p m : Set M →₀ ℕ} {S : Set (ℝ × M)} (hS : IsClosed S)
    {c : (ℂ → ℝ × M) → ℤ} {N : ℕ} {d : Fin N → ℕ} {A : Fin N → Set ℂ} {φ : Fin N → ℂ → ℝ × M}
    (h : IsTiledCurrent d A φ α X p m S c) :
    ∃ w, IsWeightedCurve X univ w ∧ {x | w x ≠ 0} = S ∧
      TendstoCurve α X univ (fun _ => S) (fun _ => c) (fun _ => 0) w := by
  obtain ⟨ψ, -, w, hw, hZ⟩ := exists_tendstoCurve_of_isThickAt hX (Z := fun _ => S)
    (c := fun _ => c) (fun _ => h.isDiscCount) isOpen_univ (a := 0) fun x _ =>
      isThickAt_of_isTiledCurrent hα.1 hX (fun _ => hX)
        hX.toIsInvariantStructure.tendstoStructure_const (fun _ => h) (fun _ => le_rfl) 0 x
  refine ⟨w, hw, ext fun x => ⟨fun hx => ?_, fun hx h => ?_⟩, hZ⟩
  · refine hS.closure_subset (mem_closure_iff_nhds.2 fun W hW => ?_)
    obtain ⟨n, y, hy, h⟩ := (hZ.eventually_exists_mem hX (fun _ => h.isDiscCount) hw hx hW).exists
    exact ⟨y, hy, by simpa [raise] using h⟩
  · obtain ⟨n, h1⟩ := (hZ.eventually_notMem {x} isCompact_singleton (subset_univ _)
      (by simpa using h)).exists
    exact h1 x rfl (by simpa [raise] using hx)

namespace Parametrisation

/-- **The height** of an end tends to infinity. -/
theorem IsEnd.tendsto_abs_height {u : Parametrisation M} {p : u.Domain} {σ : ℤˣ} {C : Set M} {k : ℕ}
    (h : u.IsEnd α p σ C k) : Tendsto (fun z => |(u.map z).1|) (𝓝[≠] p) atTop := by
  refine tendsto_atTop.2 fun R => eventually_nhdsWithin_iff.2 ((h.eventually_height R).mono
    fun z hz hzp => (hz hzp).le.trans ?_)
  rcases Int.units_eq_one_or σ with rfl | rfl
  · simpa using le_abs_self _
  · simpa using neg_le_abs _

namespace IsTamedCurve

variable [T2Space M] [CompactSpace M] {u : Parametrisation M} {c : (ℂ → ℝ × M) → ℤ}
  (hα : IsContactForm o α) (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hX : IsTamedStructure α X) (hu : u.IsTamedCurve α X) (hc : IsIntersectionCount α u c)
  (hc' : IsDiscCount u.image c)

include hu

/-- **A disc that meets a curve in one simple point**, across it, meets it once. -/
theorem count_eq (hα : IsContactForm o α)
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hc : IsIntersectionCount α u c)
    {z : u.Domain} (hz : z ∈ u.interior) (hz' : ∀ z' ∈ u.interior, u.map z' = u.map z → z' = z)
    {D : ℂ → ℝ × M} (hD : ContMDiff 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ D) (hD0 : D 0 = u.map z)
    (hDu : ∀ w ∈ closedBall (0 : ℂ) 1, D w ∈ u.image → w = 0)
    (hs : intersectionSign α D u.map 0 z ≠ 0) : c D = intersectionSign α D u.map 0 z := by
  have := hu.2.1
  have := hu.2.2.2.1
  have hi := hu.isOpen_interior
  have h1 : {r ∈ ball (0 : ℂ) 1 ×ˢ u.interior | D r.1 = u.map r.2} = {(0, z)} := by
    refine eq_singleton_iff_unique_mem.2 ⟨⟨⟨mem_ball_self one_pos, hz⟩, hD0⟩, fun r hr => ?_⟩
    have h1 := hDu r.1 (ball_subset_closedBall hr.1.1) ⟨r.2, hr.1.2, hr.2.symm⟩
    exact Prod.ext h1 (hz' _ hr.1.2 (by rw [← hr.2, h1, hD0]))
  have h2 : ContinuousOn (fun r : ℂ × u.Domain => (D r.1, u.map r.2)) (ball 0 1 ×ˢ u.interior) :=
    (hD.continuous.comp continuous_fst).continuousOn.prodMk
      (hu.2.2.2.2.1.continuousOn.comp continuousOn_snd fun r hr => hr.2)
  have h3 (r : ℂ × u.Domain) (hr : r ∈ ball (0 : ℂ) 1 ×ˢ u.interior) (h : D r.1 = u.map r.2) :
      r = (0, z) := h1.le ⟨hr, h⟩
  have h4 := hasIntersectionNumber_of_transverse (α := α) (isOpen_ball.prod hi) h2
    (by rw [h1]; exact isCompact_singleton)
    (fun r hr h => ⟨.of_forall fun z => hD z, (hi.eventually_mem hr.2).mono fun z hz =>
      hu.2.2.2.2.1.contMDiffAt (hi.mem_nhds hz)⟩)
    fun r hr h => by rw [h3 r hr h]; exact hs
  refine ((hc D hD fun w hw h => ?_).unique hα he (isOpen_ball.prod hi) h2 h4).trans ?_
  · rw [hDu w (by simp [hw]) h, norm_zero] at hw
    exact zero_ne_one hw
  · rw [intersectionCount, show ball (0 : ℂ) 1 ×ˢ u.interior ∩ {r | D r.1 = u.map r.2} = {(0, z)}
      from h1, finsum_mem_singleton]

include hα he hX hc hc'

/-- **The constant sequence** of a holomorphic curve tends to a curve with multiplicities. -/
theorem exists_tendstoCurve : ∃ w, IsWeightedCurve X univ w ∧ {x | w x ≠ 0} = u.image ∧
    (∀ z ∈ u.interior, ∀ᶠ z' in 𝓝[≠] z, w (u.map z') = 1) ∧
      TendstoCurve α X univ (fun _ => u.image) (fun _ => c) (fun _ => 0) w := by
  have := hu.1
  have := hu.2.1
  have hXi := hX.toIsInvariantStructure
  obtain ⟨p, m, hpm⟩ : ∃ p m, u.HasEnds α p m := by
    have h := hu.2.2.2.2.2.2.1
    choose! σ C k h using h
    exact ⟨_, _, σ, C, k, h, rfl, rfl⟩
  obtain ⟨N, d, A, φ, ht⟩ := exists_isTiledCurrent hα he hX (κ := Unit) (n := 1) (by simp)
    (u := fun _ => u) (P := fun _ => p) (Q := fun _ => m) (c := fun _ => c)
    fun _ => ⟨hu, hpm, hc, hc'⟩
  simp only [iUnion_const, Finset.univ_unique, Finset.sum_singleton, Pi.one_apply, one_smul,
    Nat.cast_one, one_mul] at ht
  obtain ⟨w, hw, hwu, hZ⟩ := ht.exists_tendstoCurve hα hX (hu.isClosed_image hα)
  -- the multiplicity at the injective points
  have h2 (x : ℝ × M) : w x ≠ 0 ↔ x ∈ u.image := Set.ext_iff.1 hwu x
  have h3 {z : u.Domain} (hz : z ∈ u.interior)
      (hz' : ∀ z' ∈ u.interior, u.map z' = u.map z → z' = z) (hz0 : curveDeriv u z ≠ 0) :
      w (u.map z) = 1 := by
    obtain ⟨φ, hφ, hφ0, hφu, hφs, hφd⟩ := hu.exists_disc hz
    have h4 (U : Set ℂ) (hU : U ∈ 𝓝 0) : ∀ᶠ q in 𝓝 (φ 0), q ∈ u.image → ∃ x ∈ U, φ x = q := by
      rw [hφ0]
      filter_upwards [eventually_forall_mem hu.2.2.2.2.1.continuousOn
        (fun p hp => (hu.2.2.2.2.2.2.1 p hp).elim fun σ ⟨C, k, h⟩ => h.tendsto_abs_height)
        (O := {y | ∃ x ∈ U, φ x = u.map y}) fun y hy h => hz' y hy h ▸ hφu U hU]
        with q hq ⟨y, hy, hyq⟩
      exact hyq ▸ hq y hy hyq
    obtain ⟨D, hD, hD0, hDφ, hDu⟩ := hφ.exists_disc_across_set hα hX (hφd hz0) h4
    have h5 (U : Set ℂ) (hU : U ∈ 𝓝 0) := (h4 U hU).mono fun q hq h => hq ((h2 q).1 h)
    obtain ⟨n, h6⟩ := (hZ.eventually_eq φ D hφ hD (mapsTo_univ _ _) hD0
      (fun U hU => ((hw.eventually_eq hXi hφ (hφd hz0) h5).and (h5 U hU)).mono
        fun q hq h => ⟨hq.1 h, hq.2 h⟩)
      (fun y hy => ⟨fun h => hDu y hy ((h2 _).1 h), fun h => (h2 _).2 ⟨z, hz, by
        rw [h, hD0, hφ0]⟩⟩) (by simp [hDφ])).exists
    have h7 : intersectionSign α D u.map 0 z = 1 := by
      rw [← hφs, intersectionSign_comm hD0, hDφ]
    have h8 := hu.count_eq hα he hc hz hz' hD (hD0.trans hφ0) hDu (by simp [h7])
    have h9 : (1 : ℤ) = w (u.map z) := by simpa [raise, h8, h7, hDφ, hφ0] using h6
    exact_mod_cast h9.symm
  refine ⟨w, hw, hwu, fun z hz => ?_, hZ⟩
  obtain ⟨n, ψ, k, hψ, hψi, hψk, hψw, -⟩ := hw (u.map z) (mem_univ _)
  -- the multiplicity of each branch
  have h4 (j : Fin n) : k j = 1 := by
    obtain ⟨ζ, hζ, h4⟩ : ∃ ζ ∈ ball (0 : ℂ) 1 \ {0}, ∀ y ∈ u.interior, u.map y = ψ j ζ →
        (∀ z' ∈ u.interior, u.map z' = u.map y → z' = y) ∧ curveDeriv u y ≠ 0 := by
      by_contra! h4
      have : Nonempty u.Domain := ⟨z⟩
      choose! y hy hyζ hyS using h4
      have h5 : (ball (0 : ℂ) 1 \ {0}).Countable := by
        refine MapsTo.countable_of_injOn (f := y) (fun ζ hζ => ?_) (fun ζ hζ ζ' hζ' h => ?_)
          (hu.countable_compl hXi rfl).2
        · exact fun h => h.2.2 (hyS ζ hζ h.2.1)
        · have h6 : ψ j ζ = ψ j ζ' := by rw [← hyζ ζ hζ, h, hyζ ζ' hζ']
          exact congrArg Prod.snd (hψi (x₁ := (j, ζ)) hζ (x₂ := (j, ζ')) hζ' h6)
      have h6 : IsOpen (ball (0 : ℂ) 1 \ {0}) := isOpen_ball.sdiff isClosed_singleton
      obtain ⟨ζ, h7, h8⟩ := (h5.dense_compl ℝ).exists_mem_open h6
        ⟨1 / 2, by norm_num [mem_ball_zero_iff], by simp⟩
      exact h7 h8
    obtain ⟨y, hy, h5⟩ := (h2 (ψ j ζ)).1 ((hψk j ζ hζ).2 ▸ (hψ j).1.ne')
    rw [← (hψk j ζ hζ).2, ← h5, h3 hy (h4 y hy h5).1 (h4 y hy h5).2]
  filter_upwards [hu.eventually_map_ne hXi hz, eventually_nhdsWithin_of_eventually_nhds
    ((hu.isOpen_interior.eventually_mem hz).and ((hu.2.2.2.2.1.continuousOn.continuousAt
      (hu.isOpen_interior.mem_nhds hz)).eventually (hψw (ball 0 1) (ball_mem_nhds _ one_pos))))]
    with y hy h5
  obtain ⟨j, ζ, hζ, h6⟩ := h5.2 ((h2 _).2 ⟨y, h5.1, rfl⟩)
  rw [← h6, (hψk j ζ ⟨hζ, fun h => hy ?_⟩).2, h4]
  rw [← h6, show ζ = 0 from h, (hψ j).2.1]

/-- **The constant sequence** of a holomorphic curve tends to this curve with multiplicity one. -/
theorem tendstoCurve_single : TendstoCurve α X univ (fun _ => u.image) (fun _ => c) (fun _ => 0)
    (currentWeight (.single u.image 1)) := by
  have := hu.2.1
  obtain ⟨w, hw, hwu, hw1, ht⟩ := hu.exists_tendstoCurve hα he hX hc hc'
  have hm (p : ℝ × M) : currentWeight (.single u.image 1) p ≠ 0 ↔ p ∈ u.image := by
    simp [currentWeight_ne_zero_iff]
  have hwu' (p : ℝ × M) : w p ≠ 0 ↔ p ∈ u.image := Set.ext_iff.1 hwu p
  refine ht.congr hX.toIsInvariantStructure hw
    (fun x => not_iff_not.1 ((hm x).trans (hwu' x).symm)) fun x => ?_
  have h1 : ∀ᶠ y in 𝓝 x, ∀ z ∈ {z ∈ u.interior | |(u.map z).1| ≤ |x.1| + 1}, y ≠ x → u.map z = y →
      w y = 1 := by
    refine (hu.isCompact_height _).eventually_forall_of_forall_eventually
      (P := fun y z => y ≠ x → u.map z = y → w y = 1) fun z hz => ?_
    by_cases h0 : u.map z = x
    · filter_upwards [continuousAt_snd.eventually (eventually_nhdsWithin_iff.1 (hw1 z hz.1))]
        with q hq hqx hqz
      rw [← hqz]
      exact hq fun h3 => hqx (by rw [← hqz, show q.2 = z from h3, h0])
    · have h2 : ContinuousAt (fun q : (ℝ × M) × u.Domain => (u.map q.2, q.1)) (x, z) :=
        ((hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hz.1)).comp
          (f := Prod.snd) (x := (x, z)) continuousAt_snd).prodMk continuousAt_fst
      exact (h2.eventually_mem (isClosed_diagonal.isOpen_compl.mem_nhds h0)).mono
        fun q hq _ h3 => absurd h3 hq
  have h2 : ∀ᶠ y : ℝ × M in 𝓝 x, |y.1| < |x.1| + 1 :=
    continuous_fst.abs.continuousAt.eventually_lt continuousAt_const (lt_add_one _)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (h1.and h2), self_mem_nhdsWithin]
    with y h3 hy
  by_cases h4 : y ∈ u.image
  · obtain ⟨z, hz, rfl⟩ := id h4
    rw [currentWeight_single h4, h3.1 z ⟨hz, h3.2.le⟩ hy rfl]
  · rw [not_not.1 ((hm y).not.2 h4), not_not.1 ((hwu' y).not.2 h4)]

omit hc hc'

/-- **A holomorphic curve** is near each point a union of injective holomorphic discs. -/
theorem exists_isWeightedCurve : ∃ w, IsWeightedCurve X univ w ∧ {x | w x ≠ 0} = u.image :=
  have ⟨_, hc, hc'⟩ := exists_isIntersectionCount hα he hu
  have ⟨w, hw, hwu, _⟩ := hu.exists_tendstoCurve hα he hX hc hc'
  ⟨w, hw, hwu⟩

end IsTamedCurve

end Parametrisation

end EmbeddedContact
