/-
Holomorphic curves that are graphs over a holomorphic curve have the same orientation.
-/
import Canon.Lemmas.EmbeddedContact.ManyValued.Transfer
import Canon.Lemmas.EmbeddedContact.Nearby.GraphBounds
import Canon.Lemmas.EmbeddedContact.Nearby.NormalCoordinates
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Convergence
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried

/-!
# The orientation of graphs

A holomorphic curve for a structure near that of a symplectisation may be the graph of a small
function over a holomorphic curve. Then the correspondence of the two punctured surfaces preserves
their orientations as Riemann surfaces.

## Main results

* `EmbeddedContact.eventually_forall_det_pos`: this statement for a sequence of curves.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

/-- A linear map of the plane that takes `x h` to `i` times the image of `x`, for some `h` in the
upper half-plane, preserves the orientation. -/
theorem det_pos_of_apply_eq_mul {L : ℂ →L[ℝ] ℂ} {x h : ℂ} (hx : L x ≠ 0) (hh : 0 < h.im)
    (hL : L (x * h) = I * L x) : 0 < L.det := by
  have hx0 : x ≠ 0 := fun h0 => hx (h0 ▸ map_zero L)
  have h1 := apply_eq_re_im L x
  have h2 := apply_eq_re_im L (x * h)
  rw [hL, h1] at h2
  have h3 : h.im * normSq x * L.det = normSq (L x) := by
    have h4 := congrArg re h2
    have h5 := congrArg im h2
    rw [h1, det_eq_re_im, normSq_apply, normSq_apply]
    simp at h4 h5 ⊢
    linear_combination (x.re * (L 1).im + x.im * (L I).im) * h4 -
      (x.re * (L 1).re + x.im * (L I).re) * h5
  exact (mul_pos_iff_of_pos_left (mul_pos hh (normSq_pos.2 hx0))).1 (h3 ▸ normSq_pos.2 hx)

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}
  {α' : ℕ → (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X' : ℕ → M → ℝ × Space →L[ℝ] ℝ × Space}
  (hα : IsContactForm o α) (hn : IsNondegenerateReeb α) (hJ : IsCompatibleStructure α J)
  (hE : IsLocalAddition E) (hu : IsFramedCurve α J u τ l f Y T A)
  (hs : TendstoStructure α (complexStructure α J) α' X')
include hα hn hJ hE hu hs

/-- The coordinates given by a holomorphic curve and its normal discs are nearly complex, near the
curve and for structures near that of the symplectisation. -/
theorem exists_eventually_norm_normalStructure_sub_le {ε : ℝ} (hε : 0 < ε) : ∃ r > 0,
    ∀ᶠ n in atTop, ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r →
      ‖normalStructure α J (X' n) E u f Y z w - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)‖ ≤ ε := by
  obtain ⟨r, m, x₀, κ, Ω, hr, hbox, hcov⟩ := exists_isNormalBox hα hn hJ hE hu
  choose U hU hUc hUT hmU using fun j => (hbox j).exists_isOpen
  choose K hK0 hK using fun j => (hbox j).exists_norm_normalStructure_sub_smul_le hα hJ hE
    fun ζ hζ => let ⟨_, hκ, _⟩ := (hbox j).exists_isCoordinate
      hu.isCurve.2.2.2.2.2.1 _ (hκ.mem_interior hζ)
  have h1 (j : Fin m) : ∀ᶠ s : ℝ in 𝓝[>] 0, K j * 2 * s ≤ ε :=
    (((continuous_const_mul (K j * 2)).tendsto' 0 0 (mul_zero _)).mono_left
      nhdsWithin_le_nhds).eventually_le_const hε
  obtain ⟨δ, ⟨h1, hδr : δ < r⟩, hδ : 0 < δ⟩ := (((eventually_all.2 h1).and
    ((eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨δ, hδ, ?_⟩
  have h2 (j : Fin m) : ∀ᶠ n in atTop, ∀ y ∈ closure (U j),
      ‖chartStructure (X' n) (x₀ j) y - chartStructure (complexStructure α J) (x₀ j) y‖ ≤ δ := by
    have h3 := (tendstoLocallyUniformlyOn_iff_forall_isCompact
      (isOpen_extChartAt_target (I := 𝓡 3) (x₀ j))).1 (hs.tendsto_structure (x₀ j)) _ (hUT j)
        (hUc j)
    exact (Metric.tendstoUniformlyOn_iff.1 h3 δ hδ).mono fun n hn y hy => by
      rw [← dist_eq_norm, dist_comm]
      exact (hn y hy).le
  filter_upwards [eventually_all.2 h2] with n h2 z hz w hw
  obtain ⟨j, ζ, hζ, rfl⟩ := mem_iUnion.1 (hcov hz)
  have hwr := hw.trans hδr
  refine (hK j (X' n) ζ hζ w hwr).trans ?_
  have h3 := h2 j _ (subset_closure (hmU j (ζ, w) ⟨hζ, mem_ball_zero_iff.2 hwr⟩))
  refine (mul_le_mul_of_nonneg_left (add_le_add h3 hw.le) (hK0 j)).trans ?_
  linarith [h1 j]

/-- **The orientation of graphs**: if the curves `v n` are the graphs of functions that tend to
zero, then the correspondence of the surfaces preserves the orientation, for large `n`. -/
theorem eventually_forall_det_pos {g : ℕ → u.Domain → ℂ} {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ n, ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (g n) u.interior ∧
      ∀ z ∈ u.interior, ‖fieldJet Y (g n) z‖ ≤ r n) {v : ℕ → Parametrisation M}
    (hv : ∀ n, (v n).IsTamedCurve (α' n) (X' n)) {φ : ∀ n, u.Domain → (v n).Domain}
    (hφ : ∀ n, IsCarried (moved E u (frameSection α J u f (g n) ())) (v n) (φ n)) :
    ∀ᶠ n in atTop, ∀ z ∈ u.interior, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (φ n) z ∧
      0 < (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ n) z).det := by
  obtain ⟨r₁, hr₁, h1⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨r₂, hr₂, h2⟩ := exists_eventually_norm_normalStructure_sub_le hα hn hJ hE hu hs
    (one_half_pos (α := ℝ))
  obtain ⟨-, hT2, -⟩ := hu.isCurve
  filter_upwards [h2, hr.eventually_lt_const (lt_min hr₁ (lt_min hr₂ one_pos))] with n h2 hrn z hz
  have := (hv n).2.1
  have hY := hu.isSurfaceField.ne_zero z hz
  have hgz := ((hg n).2 z hz).trans_lt hrn
  have hg0 : ‖g n z‖ < min r₁ (min r₂ 1) := (norm_fst_le _).trans_lt hgz
  let dg : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (g n) z
  have hg1 : ‖dg (Y z)‖ < 1 := ((norm_fst_le _).trans (norm_snd_le (fieldJet Y (g n) z))).trans_lt
    (hgz.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hG, hD⟩ := h1 z hz (g n z) (hg0.trans_le (min_le_left _ _))
  set D := normalDeriv α J E u f Y z (g n z)
  set w := moved E u (frameSection α J u f (g n) ())
  have : T1Space w.Domain := inferInstanceAs (T1Space u.Domain)
  have h3 (c : ℂ) : curveDeriv w z (Y z * c) = D (c, dg (Y z * c)) :=
    curveDeriv_moved (hG.mdifferentiableAt (by simp))
      (((hg n).1.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)) c
  have hw : z ∈ immersedPart w := ⟨hz, fun a b hab => by
    rw [← mul_div_cancel₀ a hY, ← mul_div_cancel₀ b hY, h3, h3] at hab
    exact (div_left_inj' hY).1 (congrArg Prod.fst (hD.injective hab))⟩
  let L : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ n) z
  have h4 (a : ℂ) : curveDeriv w z a = curveDeriv (v n) (φ n z) (L a) :=
    (hφ n).curveDeriv_eq (hv n).2.2.2.2.1 hw a
  obtain ⟨b, hb⟩ : ∃ b, L b = I * L (Y z) := (hφ n).surjective_mfderiv (hv n).2.2.2.2.1 hw _
  obtain ⟨c, rfl⟩ : ∃ c, b = Y z * c := ⟨b / Y z, (mul_div_cancel₀ b hY).symm⟩
  refine ⟨(hφ n).contMDiffAt z hw, det_pos_of_apply_eq_mul (L := L) (x := Y z) (h := c)
    (fun h0 => hY (hw.2 ?_)) ?_ hb⟩
  · rw [h4, h4, h0, map_zero L]
  · set S := normalStructure α J (X' n) E u f Y z (g n z)
    have h5 : S (1, dg (Y z)) = (c, dg (Y z * c)) := hD.injective <| by
      refine (hD.self_apply_inverse _).trans ?_
      rw [← h3, h4, hb]
      refine Eq.trans ?_ ((hv n).2.2.2.2.2.1 _ ((hφ n).mapsTo hz) _).symm
      have h6 := h3 1
      simp only [mul_one] at h6
      rw [(hφ n).map_apply z hz, ← h4, h6]
      rfl
    have h6 : ‖S (1, dg (Y z)) - I • (1, dg (Y z))‖ ≤ 1 / 2 :=
      ((S - I • ContinuousLinearMap.id ℝ (ℂ × ℂ)).le_of_opNorm_le
        (h2 z hz _ (hg0.trans_le ((min_le_right _ _).trans (min_le_left _ _)))) (1, dg (Y z))).trans
          (mul_le_of_le_one_right one_half_pos.le (by simp [Prod.norm_def, hg1.le]))
    rw [h5] at h6
    have h7 := (abs_im_le_norm _).trans ((norm_fst_le _).trans h6)
    simp only [Prod.smul_mk, Prod.mk_sub_mk, smul_eq_mul, mul_one, sub_im, I_im] at h7
    linarith [(abs_le.1 h7).1]

end EmbeddedContact
