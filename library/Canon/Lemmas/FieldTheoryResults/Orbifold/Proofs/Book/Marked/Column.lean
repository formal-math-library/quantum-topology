/-
Clearing the vertical column over a marked rectangle of a link.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Marked.Section
import Canon.Lemmas.Knot.NearPath
import Canon.Lemmas.RibbonGraph.Cutoff
import Canon.Lemmas.Tangle.RigidCollar
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The column over a marked rectangle

Let a link meet a box about a rectangle of the half-plane at the angle `0` only in segments that
cross it at right angles at the height `0`.  The horizontal planes above and below the rectangle
are stretched away from a vertical line that misses the link; this leaves only the segments in a
vertical column about the rectangle and fixes all points at its heights.

## Main results

* `FieldTheoryResults.Orbifold.mem_pageSet`: the points of a copy of a set of radii and heights.
* `FieldTheoryResults.Orbifold.exists_isotopyFixed_of_closedFamily`: isotopy extension at rest on a solid
  set in which the curves stand still.
* `FieldTheoryResults.Orbifold.exists_isotopy_offColumn`: the isotopy.
-/

open Set Function
open Knot IsotopyExtension Braid
open scoped Manifold ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold

/-- The copy of `S` consists of the points of the plane of the angle `0` with radius and height
in `S`. -/
theorem mem_pageSet {S : Set (ℝ × ℝ)} {p : EuclideanSpace ℝ (Fin 3)} : p ∈ pageSet S ↔ p 1 = 0 ∧
    (p 0, p 2) ∈ S := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp [Braid.ClosedBraid.cyl_apply_zero, Braid.ClosedBraid.cyl_apply_one,
      Braid.ClosedBraid.cyl_apply_two, hy]
  · rintro ⟨h1, h⟩
    refine ⟨(p 0, p 2), h, ?_⟩
    ext i
    fin_cases i <;> simp [Braid.ClosedBraid.cyl_apply_zero, Braid.ClosedBraid.cyl_apply_one,
      Braid.ClosedBraid.cyl_apply_two, h1]

/-- Isotopy extension for a family of closed curves that stand still in the open set `U`: the
isotopy fixes every point of a compact set in `U`, those of the curves included. -/
theorem exists_isotopyFixed_of_closedFamily {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Finite ι] {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {g : ι → ℝ → ℝ → E} (hg : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ => g i x.1 x.2)
    (hper : ∀ i u, Periodic (g i u) (2 * Real.pi))
    (hinj : ∀ u i j s t, g i u s = g j u t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hder : ∀ i u t, deriv (g i u) t ≠ 0)
    (hstill : ∀ i u t, g i u t ∈ U → ∀ s, g i s t = g i u t) :
    ∃ ψ : ℝ → E → E, IsAmbientIsotopyRel ∅ ψ ∧ (∀ u, EqOn (ψ u) id K) ∧
      ∀ i t, ψ 1 (g i 0 t) = g i 1 t := by
  have hc : ∀ i u, Continuous (g i u) := fun i u =>
    ((hg i).comp (contDiff_const.prodMk contDiff_id)).continuous
  obtain ⟨χ, hχ, -, hχK, hχU⟩ := _root_.exists_contDiff_one_nhds_of_subset_interior hK.isClosed
    (t := U) (by rwa [hU.interior_eq])
  obtain ⟨ψ, hψ, hψK, hψ1⟩ := exists_isAmbientIsotopyRel_of_family_of_cutoff
    (fun _ : ι => univ) g hg
    (fun u => isCompact_iUnion fun i => by
      rw [image_univ]
      exact (hper i u).compact_of_continuous Real.two_pi_pos.ne' (hc i u))
    (fun u i t₁ _ ε hε => by
      obtain ⟨V, hV, h⟩ := exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun j => hc j u) (fun j => hper j u) (hinj u) i t₁ hε
      refine ⟨V, hV, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun u' => ((hper j u').sub_int_mul_eq k).symm⟩)
    (fun u i t _ => hder i u t) (contDiff_const.sub hχ) fun u i t _ h => hstill i u t (by
      by_contra hn
      exact h (by rw [hχU _ hn, sub_zero]))
  exact ⟨ψ, hψ, fun u x hx => hψK u x (by rw [hχK.self_of_nhdsSet _ hx, sub_self]),
    fun i t => hψ1 i t (mem_univ t)⟩

variable {n g : ℕ}

/-- **The column cleared.**  If the link meets the box `[a - d, b + d] × [-d, d] × [-h-d, h+d]`
only in segments at the height `0` that point along the second axis at the abscissae `x j`, an
isotopy that fixes a closed part `B` of the rectangle off the centres leaves only these segments
in a vertical column about the rectangle, and does not move the link at the heights of the
rectangle.  So does an isotopy that fixes any compact set strictly between these heights. -/
theorem exists_isotopy_offColumn (L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace ℝ (Fin 3)) n) {a b h d : ℝ} (hab : a ≤ b)
    (hh : 0 < h) (hd : 0 < d) (x : Fin g → ℝ)
    (hL : ∀ i t, L i t 0 ∈ Icc (a - d) (b + d) → |L i t 1| ≤ d → |L i t 2| ≤ h + d →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hBc : IsClosed B)
        (hB : B ⊆ pageSet (Icc a b ×ˢ Icc (-h) h))
    (hBx : ∀ j, !₂[x j, 0, 0] ∉ B) :
    ∃ L₁ : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3))) (EuclideanSpace ℝ (Fin 3)) n,
      (∀ i t, L₁ i t 0 ∈ Icc (a - d) (b + d) → |L₁ i t 1| ≤ d →
        L₁ i t 2 = 0 ∧ (∃ j, L₁ i t 0 = x j) ∧ 0 < deriv (L₁ i) t 1) ∧
      (∀ i t, |L i t 2| ≤ h → L₁ i t = L i t) ∧ (∀ i t, L₁ i t ∉ B) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → (∀ p ∈ K, |p 2| < h) →
        ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel ∅ ψ ∧
          (∀ u, EqOn (ψ u) id K) ∧ ∀ i t, ψ 1 (L i t) = L₁ i t) ∧
      ∃ ψ : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsAmbientIsotopyRel B ψ ∧ ∀ i
          t, ψ 1 (L i t) = L₁ i t := by
  have hLc : ∀ i, ContDiff ℝ ∞ (L i) := fun i => L.contDiff i
  -- a vertical line near the rectangle that misses the link
  let f : Fin n → ℝ → ℝ × ℝ := fun i t => (L i t 0, L i t 1)
  have hf : ∀ i, ContDiff ℝ ∞ (f i) := fun i =>
    (((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp
        (hLc i)).prodMk
      (((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp (hLc i))
  have hfper : ∀ i, Periodic (f i) (2 * Real.pi) := fun i t => by
    simp only [f, L.periodic i t]
  have hfcl : ∀ i, IsClosed (range (f i)) := fun i =>
    ((hfper i).compact_of_continuous Real.two_pi_pos.ne' (hf i).continuous).isClosed
  have hdense : Dense (⋂ i, (range (f i))ᶜ) :=
    dense_iInter_of_isOpen (fun i => (hfcl i).isOpen_compl) fun i =>
      ContDiff.dense_compl_range_of_finrank_lt_finrank ((hf i).of_le (by simp))
        (by simp)
  obtain ⟨c, ⟨hc0, hc1⟩, hc⟩ := hdense.inter_open_nonempty
    (Ioo (a - d) (b + d) ×ˢ Ioo (-d) d) (isOpen_Ioo.prod isOpen_Ioo)
    ⟨(a, 0), ⟨by linarith, by linarith⟩, by linarith, hd⟩
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.isOpen_iff.1
    (isOpen_iInter_of_finite fun i => (hfcl i).isOpen_compl) c hc
  -- the factor, `1` at the heights of the rectangle and small outside the box
  obtain ⟨k, hk, hkR, hk1⟩ : ∃ k, 0 < k ∧ k * (b - a + 3 * d) < ε₀ ∧ k ≤ 1 := by
    have hR : 0 < b - a + 3 * d := by linarith
    refine ⟨min (ε₀ / (2 * (b - a + 3 * d))) 1, lt_min (by positivity) one_pos, ?_,
      min_le_right _ _⟩
    calc min (ε₀ / (2 * (b - a + 3 * d))) 1 * (b - a + 3 * d)
        ≤ ε₀ / (2 * (b - a + 3 * d)) * (b - a + 3 * d) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hR.le
      _ = ε₀ / 2 := by field_simp
      _ < ε₀ := half_lt_self hε₀
  let χ : ContDiffBump (0 : ℝ) := ⟨h, h + d, hh, by linarith⟩
  let τ : ℝ → ℝ := Real.smoothTransition
  let u : ℝ → ℝ → ℝ := fun s z => 1 - τ s * (1 - k) * (1 - χ z)
  have hu : ∀ s z, 0 < u s z ∧ u s z ≤ 1 := fun s z => by
    have h1 : 0 ≤ τ s * (1 - k) :=
      mul_nonneg (Real.smoothTransition.nonneg s) (by linarith)
    have h2 : τ s * (1 - k) ≤ 1 - k :=
      mul_le_of_le_one_left (by linarith) (Real.smoothTransition.le_one s)
    constructor
    · have : τ s * (1 - k) * (1 - χ z) ≤ τ s * (1 - k) :=
        mul_le_of_le_one_right h1 (by linarith [χ.nonneg (x := z)])
      simp only [u]
      linarith
    · have : 0 ≤ τ s * (1 - k) * (1 - χ z) :=
        mul_nonneg h1 (by linarith [χ.le_one (x := z)])
      simp only [u]
      linarith
  have hu1 : ∀ s z, |z| ≤ h → u s z = 1 := fun s z hz => by
    simp [u, χ.one_of_mem_closedBall (show z ∈ Metric.closedBall (0 : ℝ) h by simpa using hz)]
  have hu0 : ∀ z, h + d ≤ |z| → u 1 z = k := fun z hz => by
    simp [u, τ, Real.smoothTransition.one,
      χ.zero_of_le_dist (show h + d ≤ dist z 0 by simpa using hz)]
  -- the stretched link
  let V : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p => p - p 2 •
      EuclideanSpace.single 2 1 - !₂[c.1, c.2, 0]
  let F : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p => p +
      ((u s (p 2))⁻¹ - 1) • V p
  let G : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun s p => p + (u s (p 2) - 1)
      • V p
  have hF : ∀ s p, F s p 0 = c.1 + (p 0 - c.1) / u s (p 2) ∧
      F s p 1 = c.2 + (p 1 - c.2) / u s (p 2) ∧ F s p 2 = p 2 := fun s p => by
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [F, V, EuclideanSpace.single] <;> ring
  have hGF : ∀ s p, G s (F s p) = p := fun s p => by
    have h0 := (hu s (p 2)).1.ne'
    ext i
    fin_cases i <;>
      simp [G, V, hF s p, EuclideanSpace.single] <;> field_simp <;> ring
  have hus : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => u q.1 (q.2 2) :=
    contDiff_const.sub (((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_const.sub (χ.contDiff.comp
        (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).comp
            contDiff_snd))))
  have hV : ContDiff ℝ ∞ V :=
    (contDiff_id.sub (((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        ℝ).contDiff).smul
      contDiff_const)).sub contDiff_const
  have hFs : ContDiff ℝ ∞ fun q : ℝ × (EuclideanSpace ℝ (Fin 3)) => F q.1 q.2 :=
    contDiff_snd.add (((hus.inv fun q => (hu q.1 (q.2 2)).1.ne').sub contDiff_const).smul
      (hV.comp contDiff_snd))
  have hGs : ∀ s, Differentiable ℝ (G s) := fun s =>
    (contDiff_id.add (((hus.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const).smul
      hV)).differentiable (by simp)
  let γ : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i s t => F s (L i t)
  have hγ : ∀ i, ContDiff ℝ ∞ fun y : ℝ × ℝ => γ i y.1 y.2 := fun i =>
    hFs.comp (contDiff_fst.prodMk ((hLc i).comp contDiff_snd))
  have hγt : ∀ i s, Differentiable ℝ (γ i s) := fun i s =>
    ((hγ i).comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hper : ∀ i s, Periodic (γ i s) (2 * Real.pi) := fun i s t => by
    simp only [γ, L.periodic i t]
  have hinj : ∀ s i j t t', γ i s t = γ j s t' → i = j ∧ ∃ m : ℤ, t - t' = m * (2 * Real.pi) :=
    fun s i j t t' he => L.injective (by
      rw [← hGF s (L i t), ← hGF s (L j t')]
      exact congrArg _ he)
  have hder : ∀ i s t, deriv (γ i s) t ≠ 0 := fun i s t h0 => by
    have h1 := ((hGs s (γ i s t)).hasFDerivAt.comp_hasDerivAt t (hγt i s t).hasDerivAt)
    rw [h0, map_zero, show (G s ∘ γ i s) = L i from funext fun t' => hGF s (L i t')] at h1
    exact L.deriv_ne_zero i t h1.deriv
  have hfix : ∀ i s t, |L i t 2| ≤ h → γ i s t = L i t := fun i s t ht => by
    simp [γ, F, hu1 s _ ht]
  have hbox : ∀ i t, L i t 0 ∈ Icc a b → L i t 1 = 0 → |L i t 2| ≤ h →
      L i t 2 = 0 ∧ (∃ j, L i t 0 = x j) ∧ 0 < deriv (L i) t 1 := fun i t h0 h1 h2 =>
    hL i t ⟨by linarith [h0.1], by linarith [h0.2]⟩ (by rw [h1, abs_zero]; exact hd.le)
      (by linarith)
  have hoff : ∀ i s t, γ i s t ∉ B := fun i s t ht => by
    obtain ⟨h1, h0, h2⟩ := mem_pageSet.1 (hB ht)
    have hz : |L i t 2| ≤ h := by
      rw [← (hF s (L i t)).2.2, abs_le]
      exact h2
    rw [hfix i s t hz] at ht h0 h1
    obtain ⟨hz0, ⟨j, hj⟩, -⟩ := hbox i t h0 h1 hz
    refine hBx j ?_
    convert ht using 1
    ext l
    fin_cases l <;> simp [hz0, hj, h1]
  obtain ⟨ψ, hψ, hψ1⟩ := exists_isotopyRel_of_closedFamily hBc hγ hper hinj hder hoff
  refine ⟨Knot.Link.ofContDiff (fun i => γ i 1)
    (fun i => (hγ i).comp (contDiff_const.prodMk contDiff_id)) (fun i => hper i 1)
    (fun i t => hder i 1 t) (hinj 1), fun i t h0 h1 => ?_,
    fun i t ht => hfix i 1 t ht, fun i t => hoff i 1 t, fun K hK hKh => ?_, ψ, hψ, fun i t => ?_⟩
  · show γ i 1 t 2 = 0 ∧ (∃ j, γ i 1 t 0 = x j) ∧ 0 < deriv (γ i 1) t 1
    change γ i 1 t 0 ∈ Icc (a - d) (b + d) at h0
    change |γ i 1 t 1| ≤ d at h1
    obtain ⟨e0, e1, -⟩ := hF 1 (L i t)
    obtain ⟨hu0', hu1'⟩ := hu 1 (L i t 2)
    have p0 : L i t 0 - c.1 = u 1 (L i t 2) * (γ i 1 t 0 - c.1) := by
      show _ = _ * (F 1 (L i t) 0 - c.1)
      rw [e0]
      field_simp
      ring
    have p1 : L i t 1 - c.2 = u 1 (L i t 2) * (γ i 1 t 1 - c.2) := by
      show _ = _ * (F 1 (L i t) 1 - c.2)
      rw [e1]
      field_simp
      ring
    rw [abs_le] at h1
    have hz : |L i t 2| < h + d := by
      by_contra hcon
      push Not at hcon
      rw [hu0 _ hcon] at p0 p1
      have q0 : |L i t 0 - c.1| < ε₀ := by
        rw [p0, abs_mul, abs_of_pos hk]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hk.le) hkR
        rw [abs_le]
        constructor <;> linarith [h0.1, h0.2, hc0.1, hc0.2]
      have q1 : |L i t 1 - c.2| < ε₀ := by
        rw [p1, abs_mul, abs_of_pos hk]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hk.le) hkR
        rw [abs_le]
        constructor <;> linarith [h1.1, h1.2, hc1.1, hc1.2]
      exact mem_iInter.1 (hball (show f i t ∈ Metric.ball c ε₀ by
        rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt q0 q1)) i ⟨t, rfl⟩
    obtain ⟨hz0, hj, hd1⟩ := hL i t
      ⟨by nlinarith [h0.1, hc0.1], by nlinarith [h0.2, hc0.2]⟩
      (abs_le.2 ⟨by nlinarith [h1.1, hc1.1], by nlinarith [h1.2, hc1.2]⟩) hz.le
    have hev : γ i 1 =ᶠ[𝓝 t] L i := by
      have hcz : Continuous fun t' => |L i t' 2| :=
        ((EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
            (hLc i).continuous).abs
      filter_upwards [hcz.continuousAt.eventually_lt continuousAt_const
        (show |L i t 2| < h by rw [hz0, abs_zero]; exact hh)] with t' ht'
      exact hfix i 1 t' ht'.le
    rw [hev.eq_of_nhds, hev.deriv_eq]
    exact ⟨hz0, hj, hd1⟩
  · obtain ⟨φ, hφ, hφK, hφ1⟩ := exists_isotopyFixed_of_closedFamily hK
      (isOpen_lt (((EuclideanSpace.proj (2 : Fin 3) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous).abs) continuous_const) hKh hγ hper hinj hder
      (fun i s t ht s' => by
        have hz : |L i t 2| ≤ h := by
          rw [← (hF s (L i t)).2.2]
          exact le_of_lt ht
        rw [hfix i s t hz, hfix i s' t hz])
    refine ⟨φ, hφ, hφK, fun i t => ?_⟩
    have h1 := hφ1 i t
    simpa [γ, F, u, τ, Real.smoothTransition.zero] using h1
  · have h1 := hψ1 i t
    simpa [γ, F, u, τ, Real.smoothTransition.zero] using h1

end FieldTheoryResults.Orbifold

end
