/-
An isotopy of a knot transverse to a framed link meets it in finitely many points.
-/
import Canon.Lemmas.Analysis.NormalBand
import Canon.Lemmas.Skein.BandGerm
import Canon.Skein.ThreadUnion
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The number of points in which an isotopy meets a link

For an isotopy `H : S¹ × [1, 2] → M` of a knot of a three-manifold which is transverse to a link
`K`, Lê counts the points of the finite set `H⁻¹(K)` modulo 2.  The library
(`Skein.IsTransverseIntersectionParity`) counts parameters in `[0, 1) × [1, 2]` and asks that they
are finite in number.  The second condition follows from transversality, and the parameters
correspond to the points of `H⁻¹(K)`.  So the number exists, and it is that of Lê.

## Main results

* `Checks.IsotopyParity.finite_isotopyIntersectionSet`: the set is finite.
* `Checks.IsotopyParity.exists_isotopyMap`: an isotopy of framed links gives maps `H` of the
  annulus with embedded stages.
* `Checks.IsotopyParity.isTransverseIntersectionParity_iff`: the parity is the number of points of
  `H⁻¹(K)` modulo 2.
-/

open Set Function Filter Topology Module Skein
open scoped Manifold ContDiff Real

noncomputable section

namespace Checks.IsotopyParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A point in which a surface and a curve of a three-manifold meet transversely is isolated. -/
theorem eventually_eq_of_transverse (hE : finrank ℝ E = 3) {f : ℝ × ℝ → M} {g : ℝ → M}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f) (hg : ContMDiff 𝓘(ℝ, ℝ) I ∞ g) {p : ℝ × ℝ} {y : ℝ}
    (h : f p = g y) {A : ℝ × ℝ →L[ℝ] E} {B : ℝ →L[ℝ] E} (hA : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I f p A)
    (hB : HasMFDerivAt 𝓘(ℝ, ℝ) I g y B) (hAB : ∀ v, ∃ a c, A a + B c = v) :
    ∀ᶠ q : (ℝ × ℝ) × ℝ in 𝓝 (p, y), f q.1 = g q.2 → q = (p, y) := by
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by omega)
  set φ := extChartAt I (f p) with hφ
  have hps : f p ∈ φ.source := mem_extChartAt_source _
  have hgs : g y ∈ φ.source := h ▸ hps
  have hcf : ContDiffAt ℝ ∞ (φ ∘ f) p := (contDiffOn_extChartAt_comp hf (f p)).contDiffAt
    ((isOpen_preimage_extChartAt_source hf.continuous _).mem_nhds hps)
  have hcg : ContDiffAt ℝ ∞ (φ ∘ g) y := (contDiffOn_extChartAt_comp hg (f p)).contDiffAt
    ((isOpen_preimage_extChartAt_source hg.continuous _).mem_nhds hgs)
  -- the derivatives of the two maps in the chart
  let Φ : E →L[ℝ] E := mfderiv I 𝓘(ℝ, E) φ (f p)
  have hΦ : Surjective Φ := (isInvertible_mfderiv_extChartAt (I := I) hps).surjective
  have hφd : HasMFDerivAt I 𝓘(ℝ, E) φ (f p) Φ :=
    (mdifferentiableAt_extChartAt (by rwa [extChartAt_source] at hps)).hasMFDerivAt
  have hDf : HasFDerivAt (φ ∘ f) (Φ.comp A) p := (hφd.comp p hA).hasFDerivAt
  have hDg : HasFDerivAt (φ ∘ g) (Φ.comp B) y := by
    rw [h] at hφd
    exact (hφd.comp y hB).hasFDerivAt
  -- the difference of the two maps is injective near the meeting point
  let D : (ℝ × ℝ) × ℝ →L[ℝ] E := (Φ.comp A).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ) -
    (Φ.comp B).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  have hD : HasStrictFDerivAt (fun q : (ℝ × ℝ) × ℝ => φ (f q.1) - φ (g q.2)) D (p, y) := by
    have h1 := (hcf.hasStrictFDerivAt' hDf (by simp)).comp (f := Prod.fst) (p, y)
      hasStrictFDerivAt_fst
    have h2 := (hcg.hasStrictFDerivAt' hDg (by simp)).comp (f := Prod.snd) (p, y)
      hasStrictFDerivAt_snd
    exact h1.sub h2
  have hsurj : Surjective D := fun v => by
    obtain ⟨u, rfl⟩ := hΦ v
    obtain ⟨a, c, rfl⟩ := hAB u
    refine ⟨(a, -c), ?_⟩
    simp [D]
  have hinj : Injective D := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (D : (ℝ × ℝ) × ℝ →ₗ[ℝ] E)) (by simp [hE])).2 hsurj
  obtain ⟨U, hU, hUinj⟩ := NormalBand.exists_nhds_injOn_of_hasStrictFDerivAt hD hinj
  filter_upwards [hU] with q hq hfg
  exact hUinj hq (mem_of_mem_nhds hU) (by simp only [hfg, h, sub_self])

/-- **Finitely many meeting points.**  An isotopy of a knot of a three-manifold which is transverse
to a framed link meets it in finitely many points. -/
theorem finite_isotopyIntersectionSet [T2Space M] (hE : finrank ℝ E = 3) {m : ℕ}
    {F : ℝ → ℝ × ℝ → M} {b : Fin m → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2) (hb : IsBandFamily I b)
    (h : ∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
      (fun y : ℝ => b i (y, 0)) (univ ×ˢ Icc 1 2)) :
    (isotopyIntersectionSet F b).Finite := by
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => F p.2 (p.1, 0) :=
    hF.comp (contMDiff_iff_contDiff.2 (contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)))
  have hg : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ fun y : ℝ => b i (y, 0) := fun i =>
    (hb.1 i).comp (contMDiff_iff_contDiff.2 (contDiff_id.prodMk contDiff_const))
  let C : Fin m → Set ((ℝ × ℝ) × ℝ) := fun i =>
    ((Icc 0 1 ×ˢ Icc 1 2) ×ˢ Icc 0 1) ∩ {q | F q.1.2 (q.1.1, 0) = b i (q.2, 0)}
  have hC : ∀ i, (C i).Finite := fun i => by
    have hc : IsCompact (C i) := ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).inter_right
      (isClosed_eq (hf.continuous.comp continuous_fst) ((hg i).continuous.comp continuous_snd))
    obtain ⟨T, hTs, hT⟩ := hc.elim_nhds_subcover
      (fun p => {q | F q.1.2 (q.1.1, 0) = b i (q.2, 0) → q = p}) fun p hp => by
        obtain ⟨hd1, hd2, htop⟩ := h i p.1 ⟨mem_univ _, hp.1.1.2⟩ p.2 hp.2
        refine eventually_eq_of_transverse hE hf (hg i) hp.2 hd1.hasMFDerivAt hd2.hasMFDerivAt
          fun v => ?_
        obtain ⟨_, ⟨a, rfl⟩, _, ⟨c, rfl⟩, hac⟩ := Submodule.mem_sup.1 (htop.ge (mem_univ v))
        exact ⟨a, c, hac⟩
    refine T.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hpT, hqp⟩ := mem_iUnion₂.1 (hT hq)
    exact hqp hq.2 ▸ hpT
  refine (finite_iUnion fun i => (hC i).image Prod.fst).subset ?_
  rintro ⟨x, t⟩ ⟨hx, ht, i, y, hy⟩
  have h1 := toIcoMod_mem_Ico one_pos 0 y
  refine mem_iUnion.2 ⟨i, ((x, t), toIcoMod one_pos 0 y), ⟨⟨⟨⟨hx.1, hx.2.le⟩, ht⟩, h1.1,
    by linarith [h1.2]⟩, ?_⟩, rfl⟩
  rw [mem_ofPred_eq, hy, toIcoMod, zsmul_one, sub_eq_add_neg, ← Int.cast_neg]
  exact (apply_add_int_of_periodic (hb.2.1 i) _ y 0).symm

/-- Every point of the circle has one parameter in `[0, 1)`. -/
theorem exists_exp_eq (z : Circle) : ∃ x ∈ Ico (0 : ℝ) 1, Circle.exp (2 * π * x) = z := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  refine ⟨Int.fract (θ / (2 * π)), ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  rw [Circle.exp_eq_exp]
  refine ⟨-⌊θ / (2 * π)⌋, ?_⟩
  rw [Int.fract]
  push_cast
  field_simp
  ring

/-- Two parameters of one point of the circle differ by an integer. -/
theorem exists_eq_add_intCast {x y : ℝ}
    (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) : ∃ k : ℤ, x = y + k := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
  have : 2 * π * x = 2 * π * (y + k) := by linarith
  exact ⟨k, mul_left_cancel₀ (by positivity) this⟩

/-- A number `x` in `[0, 1)` is determined by the point `exp (2π i x)` of the circle. -/
theorem eq_of_exp_eq {x y : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hy : y ∈ Ico (0 : ℝ) 1)
    (h : Circle.exp (2 * π * x) = Circle.exp (2 * π * y)) : x = y := by
  obtain ⟨k, h1⟩ := exists_eq_add_intCast h
  have h2 : (k : ℝ) < 1 := by linarith [hx.2, hy.1]
  have h3 : (-1 : ℝ) < k := by linarith [hx.1, hy.2]
  have h4 : k < 1 := by exact_mod_cast h2
  have h5 : -1 < k := by exact_mod_cast h3
  rw [h1, show k = 0 by omega, Int.cast_zero, add_zero]

/-- The cores of an isotopy of framed links form, for each component, a continuous map
`S¹ × [1, 2] → M` whose stages are embedded circles. -/
theorem exists_isotopyMap [T2Space M] {n : ℕ} {F : ℝ → Fin n → ℝ × ℝ → M}
    (hF : IsFramedLinkIsotopy I F) (j : Fin n) :
    ∃ G : C(Circle × Icc (1 : ℝ) 2, M),
      (∀ (x : ℝ) t, G (Circle.exp (2 * π * x), t) = F t j (x, 0)) ∧
        ∀ t, IsEmbedding fun z => G (z, t) := by
  choose r hr using exists_exp_eq
  have hper : ∀ (t : Icc (1 : ℝ) 2) {x y : ℝ}, Circle.exp (2 * π * x) = Circle.exp (2 * π * y) →
      F t j (x, 0) = F t j (y, 0) := fun t x y h => by
    obtain ⟨k, rfl⟩ := exists_eq_add_intCast h
    exact apply_add_int_of_periodic ((hF.2.1 t t.2).2.1 j) k y 0
  let f : Circle × Icc (1 : ℝ) 2 → M := fun q => F q.2 j (r q.1, 0)
  have hf : ∀ (x : ℝ) t, f (Circle.exp (2 * π * x), t) = F t j (x, 0) := fun x t =>
    hper t (hr _).2
  have hq : IsOpenQuotientMap (Prod.map Circle.exp (id : Icc (1 : ℝ) 2 → Icc (1 : ℝ) 2)) :=
    IsOpenQuotientMap.prodMap
      ⟨Circle.exp_surjective, Circle.exp.continuous, isLocalHomeomorph_circleExp.isOpenMap⟩ .id
  have hc : Continuous f := by
    refine hq.isQuotientMap.continuous_iff.2 (((hF.1 j).continuous.comp (by fun_prop :
      Continuous fun q : ℝ × Icc (1 : ℝ) 2 => ((q.2 : ℝ), q.1 / (2 * π), (0 : ℝ)))).congr
        fun q => ?_)
    have h := hf (q.1 / (2 * π)) q.2
    rw [mul_div_cancel₀ _ (by positivity)] at h
    exact h.symm
  refine ⟨⟨f, hc⟩, hf, fun t => (Continuous.isClosedEmbedding (by fun_prop)
    fun z w hzw => ?_).isEmbedding⟩
  obtain ⟨-, -, k, hk⟩ := (hF.2.1 t t.2).2.2.2.1 j j (r z) 0 (r w) 0 (by simp) (by simp) hzw
  rw [← (hr z).2, ← (hr w).2]
  exact Circle.exp_eq_exp.2 ⟨-k, by rw [hk]; push_cast; ring⟩

/-- **The parity is the number of points of `H⁻¹(K)`.**  Let `F` be an isotopy of a framed knot of a
three-manifold, `K` a framed link with bands `b`, and `G : S¹ × [1, 2] → M` the isotopy of the
core.  If `G` is transverse to `K`, the mod 2 intersection number is the number of points of the
set `G⁻¹(K)` modulo 2. -/
theorem isTransverseIntersectionParity_iff [T2Space M] (hE : finrank ℝ E = 3) {m : ℕ}
    {F : ℝ → ℝ × ℝ → M} {b : Fin m → ℝ × ℝ → M}
    (hF : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => F q.1 q.2) (hb : IsBandFamily I b)
    {G : Circle × Icc (1 : ℝ) 2 → M}
    (hG : ∀ (x : ℝ) t, G (Circle.exp (2 * π * x), t) = F t (x, 0)) (d : ZMod 2) :
    IsTransverseIntersectionParity I F b d ↔
      (∀ i, Manifold.IsTransverseOn 𝓘(ℝ, ℝ × ℝ) I 𝓘(ℝ, ℝ) (fun p : ℝ × ℝ => F p.2 (p.1, 0))
        (fun y : ℝ => b i (y, 0)) (univ ×ˢ Icc 1 2)) ∧
      ((G ⁻¹' ⋃ i, range fun y => b i (y, 0)).ncard : ZMod 2) = d := by
  have hcard : (G ⁻¹' ⋃ i, range fun y => b i (y, 0)).ncard =
      (isotopyIntersectionSet F b).ncard := by
    let f : isotopyIntersectionSet F b → G ⁻¹' ⋃ i, range fun y => b i (y, 0) := fun p =>
      ⟨(Circle.exp (2 * π * p.1.1), ⟨p.1.2, p.2.2.1⟩), by
        obtain ⟨i, y, hy⟩ := p.2.2.2
        exact mem_iUnion.2 ⟨i, y, ((hG _ _).trans hy).symm⟩⟩
    have hf : Bijective f := by
      refine ⟨fun p q h => ?_, fun ⟨⟨z, t⟩, hz⟩ => ?_⟩
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
        exact Subtype.ext (Prod.ext (eq_of_exp_eq p.2.1 q.2.1 h1) (congrArg Subtype.val h2))
      · obtain ⟨x, hx, rfl⟩ := exists_exp_eq z
        obtain ⟨i, y, hy⟩ := mem_iUnion.1 hz
        exact ⟨⟨(x, t), hx, t.2, i, y, (hG x t).symm.trans hy.symm⟩, rfl⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective f hf)]
  rw [hcard]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, finite_isotopyIntersectionSet hE hF hb h.1, h.2⟩⟩

end Checks.IsotopyParity
