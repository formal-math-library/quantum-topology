/-
Cylinders with framings between two fields which are joined by segments of framings.
-/
import Canon.Lemmas.Lasagna.Twist.Reduction.Extension
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Models.LasagnaBall.Radial

/-!
# Cylinders between framings joined by segments

Two fields along the curves of a framed link, such that the segments between their vectors stay
off the tangent planes, give the annuli of the radial diagram a framing which at the radius `ρ` is
the mean of the fields of weight `φ ρ`, for any smooth `φ` with values in `[0, 1]`.

## Main results

* `Lasagna.Diagram.exists_weightedCylinder`: the diagram.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Metric Set Module

noncomputable section

namespace Lasagna.Diagram

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **The cylinder of a weight between two fields joined by segments.** -/
theorem exists_weightedCylinder (K K' : SphereLink) {n : ℕ}
    {c N N' : Fin n → ℝ → EuclideanSpace ℝ (Fin 4)}
    (hc : ∀ i, RadialDiagram.IsRegularCurve (c i))
    (hinj : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hN : ∀ i, ContDiff ℝ ∞ (N i)) (hNp : ∀ i, Function.Periodic (N i) (2 * Real.pi))
    (hN' : ∀ i, ContDiff ℝ ∞ (N' i)) (hNp' : ∀ i, Function.Periodic (N' i) (2 * Real.pi))
    (hcar : Subtype.val '' K.carrier = {z | ∃ i t, z = c i t})
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφI : ∀ ρ, φ ρ ∈ Icc (0 : ℝ) 1) {r : ℝ} (h0 : 0 < r)
    (h1 : r < 1)
    (hfra : (fun v => ((v.proj : EuclideanSpace ℝ (Fin 4)), sphereVec v)) '' K.framing =
      {w | ∃ i t, w = (c i t, (1 - φ r) • N i t + φ r • N' i t)})
    (htan' : K'.tangents = K.tangents)
    (hfra' : (fun v => ((v.proj : EuclideanSpace ℝ (Fin 4)), sphereVec v)) '' K'.framing =
      {w | ∃ i t, w = (c i t, (1 - φ 1) • N i t + φ 1 • N' i t)})
    (hseg : ∀ i t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ a b : ℝ,
      (1 - s) • N i t + s • N' i t ≠ a • c i t + b • deriv (c i) t) :
    ∃ E : Diagram (fun _ : Unit => K) K',
      (∀ q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (E.ball ()).toFun q = r • q) ∧
      E.surface.carrier = K.cone r ∧
      ∀ i t, ∀ ρ ∈ Icc r 1, (⟨ρ • c i t, ρ • ((1 - φ ρ) • N i t + φ ρ • N' i t)⟩ :
        TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))) ∈ E.surface.normal := by
  obtain ⟨D, ⟨r', hr', -, hb', hcone, -⟩, hb⟩ := Diagram.exists_isRadial K h0 h1
  obtain rfl : r' = r := by
    have hmem : (EuclideanSpace.single 0 1 : E4) ∈ closedBall (0 : E4) 1 := by simp
    have := (hb' _ hmem).symm.trans (hb _ hmem)
    exact smul_left_injective ℝ (by simp : (EuclideanSpace.single 0 1 : E4) ≠ 0) this
  have hS : D.surface.carrier = K.cone r' := hcone
  have hd : ∀ i t, deriv (c i) t ≠ 0 := fun i => (hc i).deriv_ne
  obtain ⟨G, hG, hGc⟩ := exists_contDiff_extension (fun i => (hc i).contDiff)
    (fun i => (hc i).periodic) hd hinj hN hNp
  obtain ⟨G', hG', hGc'⟩ := exists_contDiff_extension (fun i => (hc i).contDiff)
    (fun i => (hc i).periodic) hd hinj hN' hNp'
  -- the point of the sphere under a point and the weight
  let den : E4 → ℝ := fun x => ‖x‖ ^ 2 + Real.smoothTransition (1 - ‖x‖ ^ 2 / r' ^ 2)
  have hden : ∀ x, 0 < den x := fun x => by
    rcases lt_or_ge (‖x‖ ^ 2) (r' ^ 2) with h | h
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.smoothTransition.pos_of_pos
        (sub_pos.2 ((div_lt_one (by positivity)).2 h)))
    · exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le (by positivity) h)
        (Real.smoothTransition.nonneg _)
  have hnorm : ContDiff ℝ ∞ fun x : E4 => ‖x‖ ^ 2 := contDiff_norm_sq ℝ
  have hdenc : ContDiff ℝ ∞ den := hnorm.add
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (hnorm.div_const _)))
  let u : E4 → E4 := fun x => (Real.sqrt (den x))⁻¹ • x
  let σ : E4 → ℝ := fun x => Real.sqrt (den x)
  let F : E4 → E4 := fun x => σ x • ((1 - φ (σ x)) • G (u x) + φ (σ x) • G' (u x))
  have hσc : ContDiff ℝ ∞ σ := hdenc.sqrt fun x => (hden x).ne'
  have hu : ContDiff ℝ ∞ u :=
    (hσc.inv fun x => (Real.sqrt_pos.2 (hden x)).ne').smul contDiff_id
  have hF : ContDiff ℝ ∞ F := hσc.smul
    (((contDiff_const.sub (hφ.comp hσc)).smul (hG.comp hu)).add ((hφ.comp hσc).smul (hG'.comp hu)))
  have hray : ∀ i t, ∀ ρ ∈ Icc r' 1, σ (ρ • c i t) = ρ ∧ u (ρ • c i t) = c i t := by
    intro i t ρ hρ
    have hρ0 : 0 < ρ := h0.trans_le hρ.1
    have hn : ‖ρ • c i t‖ = ρ := by
      rw [norm_smul, (hc i).norm_eq, mul_one, Real.norm_of_nonneg hρ0.le]
    have hs : σ (ρ • c i t) = ρ := by
      simp only [σ, den, hn]
      rw [Real.smoothTransition.zero_of_nonpos, add_zero, Real.sqrt_sq hρ0.le]
      rw [sub_nonpos, le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ h0.le hρ.1 2
    exact ⟨hs, (congrArg (fun s : ℝ => s⁻¹ • ρ • c i t) hs).trans (inv_smul_smul₀ hρ0.ne' _)⟩
  have hFray : ∀ i t, ∀ ρ ∈ Icc r' 1,
      F (ρ • c i t) = ρ • ((1 - φ ρ) • N i t + φ ρ • N' i t) := by
    intro i t ρ hρ
    simp only [F]
    rw [(hray i t ρ hρ).1, (hray i t ρ hρ).2, hGc, hGc']
  have hpt : ∀ p ∈ K.carrier, ∃ i t, (p : E4) = c i t := fun p hp =>
    (Set.ext_iff.1 hcar p).1 ⟨p, hp, rfl⟩
  have hmem : ∀ i t, ∀ ρ ∈ Icc r' 1, ρ • c i t ∈ D.surface.carrier := fun i t ρ hρ => by
    obtain ⟨p, hp, e⟩ := (Set.ext_iff.1 hcar (c i t)).2 ⟨i, t, rfl⟩
    rw [hS]
    exact ⟨p, hp, ρ, hρ, by rw [e]⟩
  -- the field is off the tangent planes
  have ht : ∀ q ∈ D.surface.frames,
      F q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
    intro q hq
    have hx := (D.surface.proj_mem_carrier_of_mem_frames hq).1
    rw [hS] at hx
    obtain ⟨p, hp, ρ, hρ, hqp⟩ := hx
    obtain ⟨i, t, hpc⟩ := hpt p hp
    rw [hpc] at hqp
    have hA : c i t ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) :=
      D.surface.mem_span_frames_of_hasDerivWithinAt (γ := fun s => s • c i t)
        (uniqueDiffOn_Icc h1 ρ hρ) hρ
        (by simpa using ((hasDerivAt_id ρ).smul_const (c i t)).hasDerivWithinAt)
        (fun s hs => hmem i t s hs) hq hqp
    have hB : ρ • deriv (c i) t ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) :=
      D.surface.mem_span_frames_of_hasDerivWithinAt (γ := fun s => ρ • c i s)
        uniqueDiffWithinAt_univ (mem_univ t)
        (((hc i).contDiff.differentiable (by simp) t).hasDerivAt.const_smul ρ).hasDerivWithinAt
        (fun s _ => hmem i s ρ hρ) hq hqp
    have hρ0 : ρ ≠ 0 := (h0.trans_le hρ.1).ne'
    have hli : LinearIndependent ℝ ![c i t, ρ • deriv (c i) t] :=
      LinearIndependent.pair_iff.2 fun a b hab => by
        rw [smul_smul] at hab
        obtain ⟨ha, hb⟩ := RadialDiagram.independent (hc i) t hab
        exact ⟨ha, (mul_eq_zero.1 hb).resolve_right hρ0⟩
    have hspan : Submodule.span ℝ (range ![c i t, ρ • deriv (c i) t]) =
        Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
      refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_
      · rintro _ ⟨k, rfl⟩
        fin_cases k
        exacts [hA, hB]
      · rw [finrank_span_eq_card hli, Fintype.card_fin]
        have hset : ({fibreVec q.1, fibreVec q.2} : Set E4) =
            range ![fibreVec q.1, fibreVec q.2] := by simp [Set.pair_comm]
        have hle := finrank_range_le_card (R := ℝ) ![fibreVec q.1, fibreVec q.2]
        rw [Set.finrank, ← hset, Fintype.card_fin] at hle
        exact hle
    intro hin
    rw [← hspan, hqp, hFray i t ρ hρ, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty,
      union_empty, singleton_union, Submodule.mem_span_pair] at hin
    obtain ⟨a, b, hab⟩ := hin
    refine hseg i t (φ ρ) (hφI ρ) (ρ⁻¹ * a) b ?_
    rw [← inv_smul_smul₀ hρ0 ((1 - φ ρ) • N i t + φ ρ • N' i t), ← hab]
    match_scalars <;> field_simp
  obtain ⟨S, hSc, hSb, hSf, hSn⟩ := D.surface.exists_field hF ht
  have hnormal : ∀ x ∈ D.surface.carrier, (⟨x, F x⟩ : TangentBundle (𝓡 4) E4) ∈ S.normal :=
    fun x hx => hSn.symm ▸ mem_image_of_mem _ hx
  have hball : ∀ p ∈ closedBall (0 : E4) 1, (D.ball ()).toFun p = r' • p := hb
  have hcarrier : K'.carrier = K.carrier := congrArg (Bundle.TotalSpace.proj '' ·) htan'
  refine ⟨{
    ball := D.ball
    surface := S
    disjoint' := D.disjoint'
    inter_image' := fun i => hSc.symm ▸ D.inter_image' i
    crosses' := fun i => ⟨hSc.symm ▸ (D.crosses' i).1, hSf.symm ▸ (D.crosses' i).2.1, ?_⟩
    image_subset' := D.image_subset'
    carrier_subset' := hSc.symm ▸ D.carrier_subset'
    crosses_standard' := ⟨?_, ?_, ?_⟩
    boundary_eq' := by rw [hSb, D.boundary_eq', hcarrier] }, hball, hSc.trans hS, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, t, hv'⟩ := (Set.ext_iff.1 hfra _).1 ⟨v, hv, rfl⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj hv'
    cases i
    rw [tangentMap_sphereMap_of_eq_smul _ hball v, e1, e2, ← hFray k t r' ⟨le_rfl, h1.le⟩]
    exact hnormal _ (hmem k t r' ⟨le_rfl, h1.le⟩)
  · rw [hSc, hcarrier]
    exact D.crosses_standard'.1
  · rw [hSf, htan']
    exact D.crosses_standard'.2.1
  · rintro _ ⟨v, hv, rfl⟩
    obtain ⟨k, t, hv'⟩ := (Set.ext_iff.1 hfra' _).1 ⟨v, hv, rfl⟩
    obtain ⟨e1, e2⟩ := Prod.mk.inj hv'
    show tangentMap (𝓡 3) (𝓡 4) (fun q : sphere (0 : E4) 1 => (q : E4)) v ∈ S.normal
    have e := hFray k t 1 ⟨h1.le, le_rfl⟩
    rw [one_smul, one_smul] at e
    rw [RadialDiagram.tangentMap_coe, e1, e2, ← e]
    exact hnormal _ (by simpa using hmem k t 1 ⟨h1.le, le_rfl⟩)
  · intro i t ρ hρ
    rw [← hFray i t ρ hρ]
    exact hnormal _ (hmem i t ρ hρ)

end Lasagna.Diagram

end
