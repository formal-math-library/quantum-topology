/-
Surfaces that meet the normal discs of a holomorphic curve once are graphs over it.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.EndDiscs
import Canon.Lemmas.EmbeddedContact.Nearby.LocalGraphs
import Canon.Lemmas.Topology.SectionExtension

/-!
# Curves that meet the normal discs once

Let a surface be nearly tangent to a holomorphic curve at its points on small normal discs.  Then
these points are locally graphs over the curve.  If there is just one point on each disc at bounded
heights, then these points are a section there.  It extends over the ends of the curve, since the
points on the discs form a covering of the punctured discs about the punctures.

## Main definitions

* `EmbeddedContact.discPoints α J E u v f r`: the points of the surface `v` on the discs of radius
  `r` normal to the curve `u`.

## Main results

* `EmbeddedContact.exists_forall_exists_isCarried`: a surface that is nearly tangent to a curve, and
  meets its normal discs once at bounded heights, is a graph over the curve.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u v : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ} {ρ r : ℝ} {z : u.Domain} {w : ℂ}

variable (α J E u v f r) in
/-- The points of the punctured surface `v` on the discs of radius `r` normal to the curve `u`. -/
def discPoints : Set (u.Domain × v.Domain × ℂ) :=
  {q | q.2.1 ∈ v.interior ∧ ‖q.2.2‖ < r ∧ v.map q.2.1 = (constantMove α J E u f q.2.2).map q.1}

section Graph

variable [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space v.Domain]
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
  (hG : ∀ w : ℂ, ‖w‖ < r → IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
    (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w))
  (hN : ∀ w : ℂ, ‖w‖ < r → (normalDeriv α J E u f Y z w).IsInvertible) (hY : Y z ≠ 0)

include hv hG hN hY

/-- Nearly tangent surfaces are locally graphs. -/
theorem exists_discPoints_iff {q : v.Domain × ℂ} (hq : (z, q) ∈ discPoints α J E u v f r)
    (ht : IsNearlyTangent α J E u f Y v ρ z q.2 q.1) :
    ∃ s : u.Domain → v.Domain × ℂ, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ s z ∧
      s z = q ∧ ∀ᶠ q' in 𝓝 (z, q), q' ∈ discPoints α J E u v f r ↔ q'.2 = s q'.1 := by
  obtain ⟨h1, h2, h3⟩ := hq
  obtain ⟨s, hs, hsz, h⟩ := ht.exists_localGraph (hG q.2 h2) (hN q.2 h2) hY (by
    filter_upwards [isOpen_punctured.mem_nhds h1] with ζ hζ
    exact hv.contMDiffAt (isOpen_punctured.mem_nhds hζ)) h3
  refine ⟨s, hs, hsz, ?_⟩
  have h4 : ∀ᶠ q' in 𝓝 (z, q), q'.2.1 ∈ v.interior :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually_mem (isOpen_punctured.mem_nhds h1)
  have h5 : ∀ᶠ q' in 𝓝 (z, q), ‖q'.2.2‖ < r :=
    (continuous_snd.comp continuous_snd).norm.continuousAt.eventually_lt continuousAt_const h2
  filter_upwards [h, h4, h5] with q' h h4 h5
  rw [← h]
  exact ⟨fun h => h.2.2, fun h => ⟨h4, h5, h⟩⟩

end Graph

section Sections

variable [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain] [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space v.Domain]
  (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
  (hG : ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w))
  (hN : ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r → (normalDeriv α J E u f Y z w).IsInvertible)
  (hY : ∀ z ∈ u.interior, Y z ≠ 0) {s : u.Domain → v.Domain × ℂ}

include hv hG hN hY

/-- If the surface meets the normal discs once, the points are a continuous family. -/
theorem continuousOn_of_forall_eq {B : Set u.Domain} (hB : B ⊆ u.interior)
    (hs : ∀ z ∈ B, (z, s z) ∈ discPoints α J E u v f r ∧
      IsNearlyTangent α J E u f Y v ρ z (s z).2 (s z).1 ∧
        ∀ q, (z, q) ∈ discPoints α J E u v f r → q = s z) : ContinuousOn s B := fun z hz => by
  obtain ⟨h1, h2, -⟩ := hs z hz
  obtain ⟨s₀, hs₀, hz₀, h3⟩ := exists_discPoints_iff hv (hG z (hB hz)) (hN z (hB hz)) (hY z (hB hz))
    h1 h2
  have h4 : Tendsto (fun z' => (z', s₀ z')) (𝓝 z) (𝓝 (z, s z)) :=
    hz₀ ▸ continuousAt_id.prodMk hs₀.continuousAt
  refine hs₀.continuousAt.continuousWithinAt.congr_of_eventuallyEq ?_ hz₀.symm
  filter_upwards [nhdsWithin_le_nhds (h4.eventually h3), self_mem_nhdsWithin] with z' h5 hz'
  exact ((hs z' hz').2.2 _ (h5.2 rfl)).symm

/-- A continuous family of points over the boundary of a disc about a puncture extends over the
punctured disc. -/
theorem exists_continuousOn_endDisc [CompactSpace v.Domain] [T2Space M] {p : u.Domain} {R : ℝ}
    (hR : 0 < R) (hRt : closedBall (chartAt ℂ p p) R ⊆ (chartAt ℂ p).target) {N : Set u.Domain}
    (hNo : IsOpen N) (hRN : endDisc u p R ⊆ N) (hNi : N ⊆ u.interior) (hρ : ρ < r)
    (hvh : ∀ q ∈ v.punctures, Tendsto (fun ζ => |(v.map ζ).1|) (𝓝 q ⊓ 𝓟 v.interior) atTop)
    (h : ∀ z ∈ N, ∀ q, (z, q) ∈ discPoints α J E u v f r →
      ‖q.2‖ ≤ ρ ∧ IsNearlyTangent α J E u f Y v ρ z q.2 q.1)
    (hs : ContinuousOn s (endDisc u p R ∩ chartAt ℂ p ⁻¹' sphere (chartAt ℂ p p) R))
    (hsS : ∀ z ∈ endDisc u p R, chartAt ℂ p z ∈ sphere (chartAt ℂ p p) R →
      (z, s z) ∈ discPoints α J E u v f r) :
    ∃ g : u.Domain → v.Domain × ℂ, ContinuousOn g (endDisc u p R) ∧
      (∀ z ∈ endDisc u p R, (z, g z) ∈ discPoints α J E u v f r) ∧
      ∀ z ∈ endDisc u p R, chartAt ℂ p z ∈ sphere (chartAt ℂ p p) R → g z = s z := by
  set c := chartAt ℂ p
  have hD (b : ℂ) (hb : b ∈ closedBall (c p) R \ {c p}) : c.symm b ∈ endDisc u p R :=
    ⟨c.map_target (hRt hb.1), by rwa [mem_preimage, c.right_inv (hRt hb.1)]⟩
  have hsph (b : ℂ) (hb : b ∈ sphere (c p) R) : b ∈ closedBall (c p) R \ {c p} :=
    ⟨sphere_subset_closedBall hb, fun h => hR.ne (by rw [← mem_sphere.1 hb, h, dist_self])⟩
  have hcs (b : ℂ) (hb : b ∈ closedBall (c p) R) : ContinuousAt c.symm b :=
    c.continuousAt_symm (hRt hb)
  let S : Set (ℂ × v.Domain × ℂ) := {q | (c.symm q.1, q.2) ∈ discPoints α J E u v f r}
  have hloc (q) (hq : q ∈ S) (hb : q.1 ∈ closedBall (c p) R \ {c p}) : ∃ s : ℂ → v.Domain × ℂ,
      ContinuousAt s q.1 ∧ s q.1 = q.2 ∧ ∀ᶠ q' in 𝓝 q, q' ∈ S ↔ q'.2 = s q'.1 := by
    have hz := hRN (hD q.1 hb)
    obtain ⟨s₀, hs₀, hz₀, h3⟩ := exists_discPoints_iff hv (hG _ (hNi hz)) (hN _ (hNi hz))
      (hY _ (hNi hz)) hq (h _ hz _ hq).2
    refine ⟨fun b => s₀ (c.symm b), hs₀.continuousAt.comp (hcs q.1 hb.1), hz₀, ?_⟩
    exact (((hcs q.1 hb.1).comp continuousAt_fst).prodMk continuousAt_snd).eventually h3
  have hprop (F : Ultrafilter (ℂ × v.Domain × ℂ)) (b : ℂ) (hb : b ∈ closedBall (c p) R \ {c p})
      (hF : ∀ᶠ q in (F : Filter (ℂ × v.Domain × ℂ)), q ∈ S)
      (hFb : Tendsto Prod.fst (F : Filter (ℂ × v.Domain × ℂ)) (𝓝 b)) :
      ∃ y, (b, y) ∈ S ∧ ↑F ≤ 𝓝 (b, y) := by
    have hz := hRN (hD b hb)
    have hFz := (hcs b hb.1).tendsto.comp hFb
    have hFρ : ∀ᶠ q in (F : Filter (ℂ × v.Domain × ℂ)), q.2 ∈ univ ×ˢ closedBall (0 : ℂ) ρ := by
      filter_upwards [hFz.eventually_mem (hNo.mem_nhds hz), hF] with q h1 h2
      exact ⟨mem_univ _, mem_closedBall_zero_iff.2 (h _ h1 _ h2).1⟩
    obtain ⟨y, ⟨-, hy⟩, hFy⟩ := (isCompact_univ.prod (isCompact_closedBall 0 ρ)).ultrafilter_le_nhds
      (F.map Prod.snd) (le_principal_iff.2 hFρ)
    have hyr : ‖y.2‖ < r := (mem_closedBall_zero_iff.1 hy).trans_lt hρ
    have hFy' : Tendsto Prod.snd (F : Filter (ℂ × v.Domain × ℂ)) (𝓝 y) := hFy
    have h1 := ((hG _ (hNi hz) y.2 hyr).contMDiffAt.continuousAt.tendsto.comp
      (hFz.prodMk_nhds ((continuous_snd.tendsto y).comp hFy'))).congr' (hF.mono fun q hq =>
        hq.2.2.symm)
    have h2 := (continuous_fst.tendsto y).comp hFy'
    have hyi : y.1 ∈ v.interior := fun hyp =>
      not_tendsto_atTop_of_tendsto_nhds ((continuous_fst.tendsto _).comp h1).abs
        ((hvh _ hyp).comp (tendsto_inf.2 ⟨h2, tendsto_principal.2 (hF.mono fun q hq => hq.1)⟩))
    refine ⟨y, ⟨hyi, hyr, tendsto_nhds_unique ?_ h1⟩, hFb.prodMk_nhds hFy'⟩
    exact (hv.contMDiffAt (isOpen_punctured.mem_nhds hyi)).continuousAt.tendsto.comp h2
  obtain ⟨g, hg, hgS, hgs⟩ := exists_continuousOn_puncturedBall hR hloc hprop
    (f := fun b => s (c.symm b))
    (hs.comp (fun b hb => (hcs b (hsph b hb).1).continuousWithinAt) fun b hb =>
      ⟨hD b (hsph b hb), by rwa [mem_preimage, c.right_inv (hRt (hsph b hb).1)]⟩)
    fun b hb => hsS _ (hD b (hsph b hb)) (by rwa [c.right_inv (hRt (hsph b hb).1)])
  refine ⟨fun z => g (c z), hg.comp (c.continuousOn.mono inter_subset_left) fun z hz => hz.2,
    fun z hz => ?_, fun z hz hzs => ?_⟩
  · have h1 := hgS (c z) hz.2
    rwa [mem_ofPred_eq, c.left_inv hz.1] at h1
  · exact (hgs hzs).trans (congrArg s (c.left_inv hz.1))

end Sections

/-- **A continuous family of points** of a nearly tangent surface on the normal discs is a graph. -/
theorem isCarried_of_continuousOn [IsManifold 𝓘(ℝ, ℂ) ∞ u.Domain] [T2Space u.Domain]
    [IsManifold 𝓘(ℝ, ℂ) ∞ v.Domain] [T2Space v.Domain]
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (hG : ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w))
    (hN : ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r → (normalDeriv α J E u f Y z w).IsInvertible)
    (hY : ∀ z ∈ u.interior, Y z ≠ 0) {F : u.Domain → v.Domain × ℂ} (hF : ContinuousOn F u.interior)
    (h : ∀ z ∈ u.interior, (z, F z) ∈ discPoints α J E u v f r ∧ ‖(F z).2‖ ≤ ρ ∧
      IsNearlyTangent α J E u f Y v ρ z (F z).2 (F z).1) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => (F z).2) u.interior ∧
      (∀ z ∈ u.interior, jetSize Y (fun z => (F z).2) z ≤ 3 * ρ) ∧
      IsCarried (moved E u (frameSection α J u f (fun z => (F z).2) ())) v fun z => (F z).1 := by
  have hFs (z) (hz : z ∈ u.interior) :
      ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞ F z := by
    obtain ⟨s, hs, hsz, h1⟩ := exists_discPoints_iff hv (hG z hz) (hN z hz) (hY z hz) (h z hz).1
      (h z hz).2.2
    refine hs.congr_of_eventuallyEq ?_
    have h2 := continuousAt_id.prodMk (hF.continuousAt (isOpen_punctured.mem_nhds hz))
    filter_upwards [h2.eventually h1, isOpen_punctured.mem_nhds hz] with z' h3 hz'
    exact h3.1 (h z' hz').1
  set g := fun z => (F z).2
  set φ := fun z => (F z).1
  set w := moved E u (frameSection α J u f g ())
  have hw (z) (hz : z ∈ u.interior) : v.map (φ z) = w.map z := (h z hz).1.2.2
  have hvd (ζ) (hζ : ζ ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map ζ :=
    (hv.contMDiffAt (isOpen_punctured.mem_nhds hζ)).mdifferentiableAt (by simp)
  refine ⟨fun z hz => (hFs z hz).snd.contMDiffWithinAt, fun z hz => ?_,
    fun z hz => (h z hz).1.1, fun z hz => (hFs z hz.1).fst, hw⟩
  obtain ⟨⟨h1, h2, h3⟩, h4, A, L, hL, hA⟩ := h z hz
  have hg := (hFs z hz).snd.mdifferentiableAt (by simp)
  let dg : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g z
  have h5 (c : ℂ) : dg (Y z * c) = L c := by
    have h6 := (hvd _ h1).hasMFDerivAt.comp z
      ((hFs z hz).fst.mdifferentiableAt (by simp)).hasMFDerivAt
    have h7 : w.map =ᶠ[𝓝 z] v.map ∘ φ := by
      filter_upwards [isOpen_punctured.mem_nhds hz] with y hy using (hw y hy).symm
    have h8 := (mfderiv_map (v := w) (h6.mdifferentiableAt.congr_of_eventuallyEq h7) _).symm.trans
      ((DFunLike.congr_fun (h7.mfderiv_eq.trans h6.mfderiv) (Y z * c)).trans
        (mfderiv_map (hvd _ h1) _))
    have h9 := (hN z hz _ h2).injective ((curveDeriv_moved (Y := Y)
      ((hG z hz _ h2).mdifferentiableAt (by simp)) hg c).symm.trans (h8.trans (hA _)))
    rw [Prod.mk.injEq] at h9
    exact h9.2.trans (congrArg L h9.1.symm)
  have h6 := h5 1
  have h7 := h5 I
  rw [mul_one] at h6
  rw [mul_comm] at h7
  have h8 : jetSize Y g z = ‖g z‖ + ‖L 1‖ + ‖L I‖ := by
    rw [← h6, ← h7]
    rfl
  have h9 := L.le_of_opNorm_le hL 1
  have h10 := L.le_of_opNorm_le hL I
  rw [norm_one, mul_one] at h9
  rw [norm_I, mul_one] at h10
  rw [h8]
  linarith

variable [T2Space M] [CompactSpace M]

/-- **A surface that is nearly tangent** to a holomorphic curve, and meets its normal discs once at
bounded heights, is a graph over the curve. -/
theorem exists_forall_exists_isCarried (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hu : IsFramedCurve α J u τ l f Y T A) : ∃ r₀ > 0, ∀ r₁ ∈ Ioc 0 r₀,
      ∀ᶠ S : ℝ in atTop, ∃ r₂ > 0, ∀ r ∈ Ioc 0 r₂, ∀ ρ ∈ Ioc 0 (r₁ / 2),
        ∀ (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
          (X' : M → ℝ × Space →L[ℝ] ℝ × Space) (v : Parametrisation M), v.IsTamedCurve α' X' →
        (∀ z ∈ u.interior, |(u.map z).1| ≤ S + 1 → ∃ ζ ∈ v.interior, ∃ w, ‖w‖ < min r ρ ∧
          v.map ζ = (constantMove α J E u f w).map z ∧ IsNearlyTangent α J E u f Y v ρ z w ζ ∧
          ∀ ζ' ∈ v.interior, ∀ w', ‖w'‖ < r →
            v.map ζ' = (constantMove α J E u f w').map z → ζ' = ζ) →
        (∀ z ∈ u.interior, S < |(u.map z).1| → ∀ ζ ∈ v.interior, ∀ w, ‖w‖ < r₁ →
          v.map ζ = (constantMove α J E u f w).map z →
            ‖w‖ < ρ ∧ IsNearlyTangent α J E u f Y v ρ z w ζ) →
        ∃ (g : u.Domain → ℂ) (φ : u.Domain → v.Domain),
          ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ g u.interior ∧
          (∀ z ∈ u.interior, jetSize Y g z ≤ 3 * ρ) ∧
          IsCarried (moved E u (frameSection α J u f g ())) v φ := by
  obtain ⟨ra, hra, ha⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨rb, hrb, hb⟩ := exists_forall_isLocalDiffeomorphAt hα hn hJ hE hu
  obtain ⟨rc, hrc, hc⟩ := exists_forall_injOn hα hn hJ hE hu
  have hu' := hu.isCurve.isTamedCurve hα hJ
  have hr₀ : 0 < min ra (min rb rc) := lt_min hra (lt_min hrb hrc)
  refine ⟨_, hr₀, fun r₁ hr₁ => ?_⟩
  filter_upwards [eventually_exists_endDiscs hα hn hJ hu.isCurve] with S ⟨R, hR, hRd, hRB⟩
  refine ⟨_, hr₀, fun r hr ρ hρ α' X' v hv h1 h2 => ?_⟩
  have hG {r'} (hr' : r' ≤ min ra (min rb rc)) (z) (hz : z ∈ u.interior) (w : ℂ) (hw : ‖w‖ < r') :=
    hb z hz w (hw.trans_le (hr'.trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hN {r'} (hr' : r' ≤ min ra (min rb rc)) (z) (hz : z ∈ u.interior) (w : ℂ) (hw : ‖w‖ < r') :=
    (ha z hz w (hw.trans_le (hr'.trans (min_le_left _ _)))).2
  have := hu'.2.1
  have := hu'.2.2.2.1
  obtain ⟨_, _, -, _, hvs, -, -, ζ₀, -⟩ := id hv
  have : Nonempty v.Domain := ⟨ζ₀⟩
  have hY := hu.isSurfaceField.ne_zero
  have hρr : ρ < r₁ := hρ.2.trans_lt (half_lt_self hr₁.1)
  -- the points over bounded heights
  have h3 (z) (hz : z ∈ u.interior) (hzS : |(u.map z).1| ≤ S + 1) : ∃ q : v.Domain × ℂ,
      ((z, q) ∈ discPoints α J E u v f r ∧ IsNearlyTangent α J E u f Y v ρ z q.2 q.1 ∧
        ∀ q', (z, q') ∈ discPoints α J E u v f r → q' = q) ∧ ‖q.2‖ < ρ := by
    obtain ⟨ζ, hζ, w, hw, hm, ht, h⟩ := h1 z hz hzS
    have hwr := hw.trans_le (min_le_left _ _)
    refine ⟨(ζ, w), ⟨⟨hζ, hwr, hm⟩, ht, fun q' hq' => ?_⟩, hw.trans_le (min_le_right _ _)⟩
    obtain rfl : q'.1 = ζ := h _ hq'.1 _ hq'.2.1 hq'.2.2
    have hrc' : r ≤ rc := hr.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact Prod.ext rfl (hc z hz (mem_ball_zero_iff.2 (hq'.2.1.trans_le hrc'))
      (mem_ball_zero_iff.2 (hwr.trans_le hrc')) (hq'.2.2.symm.trans hm))
  choose! s hs hsρ using h3
  set B := {z ∈ u.interior | ∀ p ∈ u.punctures, z ∈ endDisc u p (R p) →
    chartAt ℂ p z ∈ sphere (chartAt ℂ p p) (R p)}
  have hB (z) (hz : z ∈ B) : |(u.map z).1| ≤ S + 1 := hRB z hz.1 hz.2
  have hsB : ContinuousOn s B := continuousOn_of_forall_eq hvs (hG hr.2) (hN hr.2) hY
    (fun z hz => hz.1) fun z hz => hs z hz.1 (hB z hz)
  have hsB' (z) (hz : z ∈ B) : (z, s z) ∈ discPoints α J E u v f r₁ :=
    have h := (hs z hz.1 (hB z hz)).1
    ⟨h.1, (hsρ z hz.1 (hB z hz)).trans hρr, h.2.2⟩
  have hRB' (p) (hp : p ∈ u.punctures) (z) (hz : z ∈ endDisc u p (R p))
      (hzs : chartAt ℂ p z ∈ sphere (chartAt ℂ p p) (R p)) : z ∈ B :=
    ⟨((hR p hp).2.2 z hz).1, fun p' hp' hz' => hRd.elim_set hp hp' z hz hz' ▸ hzs⟩
  -- the points over the discs about the punctures
  have hNo : IsOpen {z ∈ u.interior | S < |(u.map z).1|} :=
    ContinuousOn.isOpen_inter_preimage (fun z hz =>
      (hu'.continuousAt hz).fst.abs.continuousWithinAt) hu'.isOpen_interior isOpen_Ioi
  have h4 (p) (hp : p ∈ u.punctures) := exists_continuousOn_endDisc hvs (hG hr₁.2) (hN hr₁.2) hY
    (hR p hp).1 (hR p hp).2.1 hNo (fun z hz => (hR p hp).2.2 z hz) (fun z hz => hz.1) hρr
    (fun q hq => hv.tendsto_abs_atTop hq)
    (fun z hz q hq => (h2 z hz.1 hz.2 q.1 hq.1 q.2 hq.2.1 hq.2.2).imp_left le_of_lt)
    (hsB.mono fun z hz => hRB' p hp z hz.1 hz.2) fun z hz hzs => hsB' z (hRB' p hp z hz hzs)
  choose! g hg hgS hgs using h4
  have h5 (z : u.Domain) : ∃ q : v.Domain × ℂ, (z ∈ B → q = s z) ∧
      ∀ p ∈ u.punctures, z ∈ endDisc u p (R p) → q = g p z := by
    by_cases h : ∃ p ∈ u.punctures, z ∈ endDisc u p (R p)
    · obtain ⟨p, hp, hz⟩ := h
      refine ⟨g p z, fun hzB => hgs p hp z hz (hzB.2 p hp hz), fun p' hp' hz' => ?_⟩
      rw [hRd.elim_set hp hp' z hz hz']
    · push Not at h
      exact ⟨s z, fun _ => rfl, fun p hp hz => (h p hp hz).elim⟩
  choose F hFB hFg using h5
  have hF : ContinuousOn F u.interior := fun z hz => by
    refine (tendsto_iff_ultrafilter _ _ _).2 fun G hGz => ?_
    have h6 {K : Set u.Domain} {k : u.Domain → v.Domain × ℂ} (hk : ContinuousOn k K) (hK : K ∈ G)
        (hFk : ∀ z ∈ K, F z = k z) (hzK : z ∈ K) : Tendsto F G (𝓝 (F z)) :=
      ((hk.congr hFk) z hzK).mono_left (le_inf (hGz.trans inf_le_left) (le_principal_iff.2 hK))
    by_cases h7 : B ∈ G
    · refine h6 hsB h7 hFB (by_contra fun hzB => ?_)
      simp only [B, mem_sep_iff, not_and, not_forall] at hzB
      obtain ⟨p, hp, hzp, hzs⟩ := hzB hz
      have h8 : ∀ᶠ z' in 𝓝 z, z' ∈ (chartAt ℂ p).source ∧ chartAt ℂ p z' ∈
          ball (chartAt ℂ p p) (R p) \ {chartAt ℂ p p} :=
        ((chartAt ℂ p).open_source.eventually_mem hzp.1).and (((chartAt ℂ p).continuousAt
          hzp.1).eventually_mem ((isOpen_ball.sdiff isClosed_singleton).mem_nhds
            ⟨(mem_closedBall.1 hzp.2.1).lt_of_ne hzs, hzp.2.2⟩))
      obtain ⟨z', h9, h10, h11⟩ := G.nonempty_of_mem (inter_mem h7 (hGz.trans inf_le_left h8))
      exact (mem_ball.1 h11.1).ne (h9.2 p hp ⟨h10, ball_subset_closedBall h11.1, h11.2⟩)
    · have h8 : ⋃ p ∈ (u.punctures : Set u.Domain), endDisc u p (R p) ∈ G := by
        filter_upwards [Ultrafilter.compl_mem_iff_notMem.2 h7, hGz.trans inf_le_right
          (mem_principal_self _)] with z' h9 hz'
        simp only [B, mem_compl_iff, mem_sep_iff, not_and, not_forall] at h9
        obtain ⟨p, hp, hzp, -⟩ := h9 hz'
        exact mem_biUnion hp hzp
      obtain ⟨p, hp, h9⟩ := (Ultrafilter.finite_biUnion_mem_iff u.punctures.finite_toSet).1 h8
      refine h6 (hg p hp) h9 (fun z hz => hFg z p hp hz) ?_
      exact (closure_endDisc_subset (hR p hp).2.1 (mem_closure_iff_ultrafilter.2
        ⟨G, h9, hGz.trans inf_le_left⟩)).resolve_left fun h => hz (h ▸ hp)
  refine ⟨_, _, isCarried_of_continuousOn hvs (hG hr₁.2) (hN hr₁.2) hY hF (ρ := ρ) fun z hz => ?_⟩
  by_cases hzB : z ∈ B
  · rw [hFB z hzB]
    exact ⟨hsB' z hzB, (hsρ z hz (hB z hzB)).le, (hs z hz (hB z hzB)).2.1⟩
  · simp only [B, mem_sep_iff, not_and, not_forall] at hzB
    obtain ⟨p, hp, hzp, -⟩ := hzB hz
    rw [hFg z p hp hzp]
    have h6 := hgS p hp z hzp
    have h7 := h2 z hz ((hR p hp).2.2 z hzp).2 _ h6.1 _ h6.2.1 h6.2.2
    exact ⟨h6, h7.1.le, h7.2⟩

end EmbeddedContact
