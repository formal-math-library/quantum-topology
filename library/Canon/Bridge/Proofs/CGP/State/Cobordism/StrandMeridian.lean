/-
Meridian discs of ribbons and the meridians of strands over them.
-/
import Canon.Bridge.Proofs.CGP.State.Cobordism.Meridian
import Canon.Bridge.Proofs.Bordism.CollarModel
import Canon.CGP.DecoratedCobordism
import Canon.Lemmas.RibbonGraph.DiscFrames
import Canon.Lemmas.RibbonGraph.MeridianDisc
import Canon.Other.Proofs.Lemmas.Manifold.Graph.StrandChart
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence

/-!
# Meridian discs of ribbons and meridians of strands

Around every inner point of a ribbon of a graph in a bordism there is a flat meridian disc in the
domain of the embedding.  When a strand of a graph of the other part of the library passes a point in the
direction of a vector read in space, the boundary of a flat disc that crosses this vector
positively and meets the graph in its centre only is homologous to a meridian of the strand.

## Main results

* `CGP.CobordismGraph.exists_isMeridianDisc_strand`
* `Canon.EmbeddedRibbonGraph.exists_isMeridianLoop_of_chart`
-/

open scoped Manifold ContDiff Topology
open RibbonGraphB Set Filter

noncomputable section

namespace CGP.CobordismGraph

variable {r : ℕ} [NeZero r] {S S' : DecoratedSurface r} {W : BordismB S.surface S'.surface}
  (T : CobordismGraph (S := S) (S' := S') W)

/-- A frame across a non-zero velocity. -/
private theorem exists_frame {w ν : ℝ × ℝ × ℝ} (h : LinearIndependent ℝ ![w, ν]) :
    ∃ u v : ℝ × ℝ × ℝ, 0 < det3 u v w := by
  refine ⟨ν, TangleB.cross w ν, ?_⟩
  have e : det3 ν (TangleB.cross w ν) w =
      TangleB.dotL (TangleB.cross w ν) (TangleB.cross w ν) := by
    simp only [det3, TangleB.dotL_apply, TangleB.cross]
    ring
  rw [e]
  exact TangleB.dotL_cross_self_pos h

/-- **Across every inner point of a ribbon there is a meridian disc** in the domain of the
embedding. -/
theorem exists_isMeridianDisc_strand (ρ : Fin T.diagram.graph.ribbons) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    T.diagram.strand ρ s ∈ T.nhd ∧
      ∃ u v, T.diagram.IsMeridianDisc ρ (T.diagram.strand ρ s) u v ∧
        ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → T.diagram.strand ρ s + x • u + y • v ∈ T.nhd := by
  have hc : T.diagram.strand ρ s ∈ T.nhd := by
    refine T.support_subset_nhd
      ⟨T.diagram.strand_mem_support ρ (Ioo_subset_Icc_self hs),
      T.diagram.strand_mem_openCube ρ s (Ioo_subset_Icc_self hs) fun e _ h => ?_⟩
    cases e <;> simp [level] at h <;> linarith [hs.1, hs.2]
  refine ⟨hc, ?_⟩
  obtain ⟨u₁, v₁, h₁⟩ := exists_frame
    (T.diagram.framing_independent ρ s (Ioo_subset_Icc_self hs))
  obtain ⟨u₀, v₀, h₀⟩ : ∃ u₀ v₀ : ℝ × ℝ × ℝ,
      0 < det3 u₀ v₀ (outward (T.diagram.graph.dir ρ) • deriv (T.diagram.strand ρ) s) := by
    rcases Bool.eq_false_or_eq_true (T.diagram.graph.dir ρ) with hd | hd <;>
      simp only [hd, outward]
    · exact ⟨u₁, v₁, by simpa using h₁⟩
    · refine ⟨v₁, u₁, ?_⟩
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h₁ ⊢
      norm_num
      linarith
  have hne : det3 u₀ v₀ (deriv (T.diagram.strand ρ) s) ≠ 0 := fun h => by
    rw [det3_smul_right, h, mul_zero] at h₀
    exact lt_irrefl _ h₀
  obtain ⟨ε, hε, hball⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (T.diagram.eventually_circle_notMem ρ T.isOpen_nhd T.support_subset_nhd
      (S := fun _ => s) (U := fun _ => u₀) (V := fun _ => v₀) continuous_const continuous_const
      continuous_const (fun _ => hs) fun _ => hne)
  have hε0 : (0 : ℝ) < ε := hε
  have hin : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → (x = 0 ∧ y = 0) ∨
      T.diagram.strand ρ s + x • (ε / 2) • u₀ + y • (ε / 2) • v₀ ∈ T.nhd ∧
        T.diagram.strand ρ s + x • (ε / 2) • u₀ + y • (ε / 2) • v₀ ∉ T.diagram.support := by
    intro x y hxy
    rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x) (sq_nonneg y)) with h | h
    · left
      exact ⟨by nlinarith, by nlinarith⟩
    right
    set R := √(x ^ 2 + y ^ 2)
    have hR : 0 < R := Real.sqrt_pos.2 h
    have hR1 : R ≤ 1 := Real.sqrt_le_one.2 hxy
    have hR2 : R ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt h.le
    have := hball (show ε / 2 * R ∈ Ioo 0 ε from ⟨by positivity, by nlinarith⟩) 0 (x / R) (y / R)
      (by rw [div_pow, div_pow, ← add_div, hR2, div_self (by positivity)])
    have ex : ε / 2 * R * (x / R) = x * (ε / 2) := by field_simp
    have ey : ε / 2 * R * (y / R) = y * (ε / 2) := by field_simp
    rw [ex, ey, ← smul_smul, ← smul_smul] at this
    exact this
  refine ⟨(ε / 2) • u₀, (ε / 2) • v₀, ⟨s, hs, rfl, fun x y hxy hm =>
    (hin x y hxy).resolve_right fun h => h.2 hm, ?_⟩, fun x y hxy => ?_⟩
  · simp only [det3_smul_right] at h₀ ⊢
    have : det3 ((ε / 2) • u₀) ((ε / 2) • v₀) (deriv (T.diagram.strand ρ) s) =
        (ε / 2) ^ 2 * det3 u₀ v₀ (deriv (T.diagram.strand ρ) s) := by
      simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    rw [this]
    nlinarith [mul_pos (pow_pos (half_pos hε0) 2) h₀]
  · rcases hin x y hxy with ⟨rfl, rfl⟩ | h
    · simpa using hc
    · exact h.1

end CGP.CobordismGraph

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace H M]
  [IsManifold I ∞ M] (T : EmbeddedRibbonGraph κ Coupon I M)

/-- **The boundary of a flat disc across a strand is a meridian.**  The strand `e` passes the
image of `p` in the direction of the image of `w`; the disc at `p` crosses `w` positively and
meets the graph in its centre only. -/
theorem exists_isMeridianLoop_of_chart {o : _root_.Manifold.Orientation I M}
    {ψ : ℝ × ℝ × ℝ → M} {N : Set (ℝ × ℝ × ℝ)} (hN : IsOpen N)
    (hψ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ N) (hinj : InjOn ψ N)
    (hpos : ∀ q ∈ N, (_root_.Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ)
      spaceOrientation).PreservesAt o ψ q)
    {e : T.Strand} {t₀ : ℝ} (ht₀ : t₀ ∈ interior (T.domain e)) {p u v w : ℝ × ℝ × ℝ}
    (hp : p ∈ N) (hcurve : T.curve e t₀ = ψ p) {a : ℝ} (ha : 0 < a)
    (hvel : T.velocity e t₀ = a • mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p w)
    (hdet : 0 < det3 u v w) (hn : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → p + x • u + y • v ∈ N)
    (honly : ∀ x y : ℝ, x ^ 2 + y ^ 2 ≤ 1 → ψ (p + x • u + y • v) ∈ T.image → x = 0 ∧ y = 0)
    {γ : C(Circle, ↥T.imageᶜ)}
    (hγ : ∀ z : Circle, (γ z : M) = ψ (p + (z : ℂ).re • u + (z : ℂ).im • v)) :
    ∃ μ : C(Circle, ↥T.imageᶜ),
      IsMeridianLoop o.toOther T.image (T.curve e) (T.domain e) μ ∧
        loopHomologyClass γ = loopHomologyClass μ := by
  have hψat : ∀ q ∈ N, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ q :=
    fun q hq => hψ.contMDiffAt (hN.mem_nhds hq)
  obtain ⟨A, hA, -⟩ := hpos p hp
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) := by
    rw [show ⇑(mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ p) = ⇑A from
      funext fun z => (hA z).symm]
    exact A.bijective
  have hl : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ ψ p :=
    _root_.Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ × ℝ × ℝ)))
      (eventually_of_mem (hN.mem_nhds hp) hψat) hbij
  set L := hl.localInverse
  set c : ℝ → ℝ × ℝ × ℝ := L ∘ T.curve e
  have hct₀ : c t₀ = p := by
    show L (T.curve e t₀) = p
    rw [hcurve]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  have hcs : ∀ τ ∈ interior (T.domain e), ContMDiffAt 𝓘(ℝ) I ∞ (T.curve e) τ :=
    fun τ hτ => (Bundle.contMDiff_proj (IB := I)
      (TangentSpace I : M → Type _)).contMDiffAt.comp
        τ ((T.contMDiffOn_band e).contMDiffAt (mem_interior_iff_mem_nhds.1 hτ))
  have hsrc : ∀ᶠ τ in 𝓝 t₀, τ ∈ interior (T.domain e) ∧ T.curve e τ ∈ L.source :=
    (isOpen_interior.eventually_mem ht₀).and ((hcs t₀ ht₀).continuousAt.eventually_mem
      (L.open_source.mem_nhds (by rw [hcurve]; exact hl.localInverse_mem_source)))
  have hcat : ∀ τ, τ ∈ interior (T.domain e) ∧ T.curve e τ ∈ L.source → ContDiffAt ℝ ∞ c τ :=
    fun τ hτ => contMDiffAt_iff_contDiffAt.1
      ((L.contMDiffOn_toFun.contMDiffAt (L.open_source.mem_nhds hτ.2)).comp τ (hcs τ hτ.1))
  obtain ⟨η₀, hη₀, hball⟩ := Metric.eventually_nhds_iff.1 (hsrc.and
    ((hcat t₀ hsrc.self_of_nhds).continuousAt.eventually_mem (hN.mem_nhds (hct₀.symm ▸ hp))))
  set η := min η₀ (1 / 2)
  have hmem : ∀ τ ∈ Ioo (t₀ - η) (t₀ + η),
      (τ ∈ interior (T.domain e) ∧ T.curve e τ ∈ L.source) ∧ c τ ∈ N := fun τ hτ => hball (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hτ.1, hτ.2, min_le_left η₀ (1 / 2 : ℝ)])
  have hderiv : deriv c t₀ = a • w := by
    refine hbij.1 ?_
    refine Eq.trans ?_ (hvel.trans (map_smul _ a _).symm)
    have hev : T.curve e =ᶠ[𝓝 t₀] ψ ∘ c := hsrc.mono fun τ hτ =>
      (hl.localInverse_right_inv hτ.2).symm
    have h1 := hcat t₀ hsrc.self_of_nhds
    have hv := mfderiv_comp_of_eq (g := ψ) (f := c) (I := 𝓘(ℝ))
      ((hψat p hp).mdifferentiableAt (by simp))
      (mdifferentiableAt_iff_differentiableAt.2 (h1.differentiableAt (by simp))) hct₀
    rw [← hev.mfderiv_eq] at hv
    show _ = mfderivWithin 𝓘(ℝ) I (T.curve e) (T.domain e) t₀ (1 : ℝ)
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht₀), hv]
    show _ = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) I ψ (c t₀)
      (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) c t₀ (1 : ℝ))
    rw [mfderiv_eq_fderiv, hct₀]
    rfl
  exact RibbonGraphB.exists_isMeridianLoop_of_flatDisc (o := o) (K := T.image) (ψ := ψ)
    (N := N) (a := T.curve e) (D := T.domain e) (c := c) (t₀ := t₀) (η := η)
    (u := u) (v := v) (γ := γ) hN hψ hinj hpos (lt_min hη₀ (by norm_num))
    (fun τ hτ => ⟨interior_subset (hmem τ hτ).1.1, hcat τ (hmem τ hτ).1, (hmem τ hτ).2,
      (hl.localInverse_right_inv (hmem τ hτ).1.2).symm,
      Or.inl (mem_iUnion.2 ⟨e, τ, interior_subset (hmem τ hτ).1.1, rfl⟩)⟩)
    (fun η' hη' => T.isClosed_image_diff (fun τ hτ => (hmem τ
        ⟨by linarith [hτ.1, hη'.2], by linarith [hτ.2, hη'.2]⟩).1.1)
      (by linarith [hη'.2, min_le_right η₀ (1 / 2 : ℝ)]))
    (by rw [hderiv, det3_smul_right]; exact mul_pos ha hdet)
    (by rw [hct₀]; exact hn) (fun x y hxy hm => honly x y hxy (by rwa [hct₀] at hm))
    (fun z => by rw [hct₀]; exact hγ z)

end Canon.EmbeddedRibbonGraph

end
