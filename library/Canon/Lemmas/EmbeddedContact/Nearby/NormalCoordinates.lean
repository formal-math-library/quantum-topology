/-
The normal discs of a holomorphic curve as coordinates.
-/
import Canon.Lemmas.EmbeddedContact.Local.Image
import Canon.Lemmas.EmbeddedContact.Nearby.NormalDiscBounds
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn

/-!
# Normal discs as coordinates

Near an immersed holomorphic curve the points of the curve and of its normal discs are coordinates
of `ℝ × M`.

## Main results

* `EmbeddedContact.exists_forall_isLocalDiffeomorphAt`: the coordinates.
* `EmbeddedContact.exists_forall_eq_of_map_eq`: for an embedded curve the discs over a compact part
  meet no other disc.
-/

universe u

open Complex FarFloer.Taubes Filter Function Manifold Manifold3 Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {E : TangentBundle (𝓡 3) M → M} {u : Parametrisation M}
  {τ : u.Domain → ℤˣ} {l : u.Domain → ℤ} {f : u.Domain → ℝ × Space} {Y : u.Domain → ℂ}
  {T : u.Domain → ℂ →L[ℝ] ℂ} {A : u.Domain → ℝ → ℂ →L[ℝ] ℂ}

omit [T2Space M] [CompactSpace M] [IsManifold (𝓡 3) ∞ M] in
theorem mfderiv_map {v : Parametrisation M} {z : v.Domain}
    (hv : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z) (a : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) v.map z a = curveDeriv v z a :=
  DFunLike.congr_fun (mfderiv_prodMk hv.fst hv.snd) a

omit [T2Space M] [CompactSpace M] in
/-- The derivative of the coordinates given by the curve and its normal discs. -/
theorem mfderiv_constantMove {z : u.Domain} {w : ℂ}
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w)) (c b : ℂ) :
    mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w) (Y z * c, b) =
        normalDeriv α J E u f Y z w (c, b) := by
  refine (mfderiv_prod_eq_add_apply (v := ((Y z * c, b) : ℂ × ℂ)) hG).trans ?_
  exact congrArg₂ (· + ·)
    (mfderiv_map (v := constantMove α J E u f w) (hG.comp (f := fun z' => (z', w)) z
      (mdifferentiableAt_id.prodMk mdifferentiableAt_const)) (Y z * c))
    (mfderiv_map (v := planeMap ∅ fun w' => (constantMove α J E u f w').map z)
      (hG.comp (f := fun w' => (z, w')) w (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) b)

section Curve

variable (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
  (hu : IsFramedCurve α J u τ l f Y T A)

include hα hn hJ hE hu

/-- **The points of the curve and its normal discs** are coordinates of `ℝ × M`. -/
theorem exists_forall_isLocalDiffeomorphAt : ∃ r > 0, ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r →
    IsLocalDiffeomorphAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1) (z, w) := by
  obtain ⟨r, hr, h⟩ := exists_forall_isInvertible_normalDeriv hα hn hJ hE hu
  obtain ⟨-, hT2, -, hman, -⟩ := hu.isCurve
  refine ⟨r, hr, fun z hz w hw => ?_⟩
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [(isOpen_punctured.prod isOpen_ball).mem_nhds
      (show (z, w) ∈ u.interior ×ˢ ball (0 : ℂ) r from ⟨hz, mem_ball_zero_iff.2 hw⟩)] with q hq
    exact (h q.1 hq.1 q.2 (mem_ball_zero_iff.1 hq.2)).1
  · have hY := hu.isSurfaceField.ne_zero z hz
    have h1 := (h z hz w hw).2
    let m : ℂ × ℂ ≃ ℂ × ℂ := (Equiv.mulLeft₀ (Y z)⁻¹ (inv_ne_zero hY)).prodCongr (Equiv.refl ℂ)
    have h2 : Bijective fun a : ℂ × ℂ => normalDeriv α J E u f Y z w (m a) :=
      Bijective.comp ⟨h1.injective, h1.surjective⟩ m.bijective
    refine (congrArg Bijective (funext fun a : ℂ × ℂ => ?_)).mp h2
    have h3 := mfderiv_constantMove (Y := Y) ((h z hz w hw).1.mdifferentiableAt (by simp))
      ((Y z)⁻¹ * a.1) a.2
    rw [mul_inv_cancel_left₀ hY] at h3
    exact h3.symm

/-- The heights on the normal discs are near those of the curve. -/
theorem exists_forall_abs_height_sub_le : ∃ r K : ℝ, 0 < r ∧ ∀ z ∈ u.interior, ∀ w : ℂ, ‖w‖ < r →
    |((constantMove α J E u f w).map z).1 - (u.map z).1| ≤ K := by
  obtain ⟨r, K, hr, h⟩ := exists_forall_norm_constantMove_sub_le hα hn hJ hE hu
    (contMDiff_const (c := (0 : ℝ)))
  refine ⟨r, |K| * r, hr, fun z hz w hw => ?_⟩
  refine (norm_fst_le (_ : ℝ × ℝ)).trans ((h z hz w hw).trans ?_)
  gcongr
  exact le_abs_self K

/-- Small normal discs are embedded. -/
theorem exists_forall_injOn : ∃ r > 0, ∀ z ∈ u.interior,
    InjOn (fun w => (constantMove α J E u f w).map z) (ball (0 : ℂ) r) := by
  obtain ⟨n, e, he, -, he'⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨r, K, hr, hK⟩ := exists_forall_norm_imageDeriv_le hα hn hJ hE hu he
  obtain ⟨r', K', hr', hK'⟩ := exists_forall_norm_constantMove_sub_sub_le hα hn hJ hE hu he
  refine ⟨min r' (1 / (|K| * |K'| + 1)), lt_min hr' (by positivity), fun z hz w hw w' hw' h => ?_⟩
  rw [mem_ball_zero_iff] at hw hw'
  have h1 := hK' z hz w w' (hw.trans_le (min_le_left _ _)) (hw'.trans_le (min_le_left _ _))
  have h2 := (hK z hz 0 (by simpa using hr)).2.2 he' (0, w - w')
  dsimp only at h h1
  rw [h, sub_self, sub_self, Prod.mk_zero_zero, zero_sub, norm_neg] at h1
  rw [show ‖((0 : ℂ), w - w')‖ = ‖w - w'‖ by simp [Prod.norm_mk]] at h2
  have h3 : max ‖w‖ ‖w'‖ * (|K| * |K'| + 1) < 1 := (lt_div_iff₀ (by positivity)).1
    (max_lt (hw.trans_le (min_le_right _ _)) (hw'.trans_le (min_le_right _ _)))
  have h4 : ‖w - w'‖ ≤ |K| * (|K'| * max ‖w‖ ‖w'‖ * ‖w - w'‖) := by
    refine h2.trans (mul_le_mul (le_abs_self K) (h1.trans ?_) (norm_nonneg _) (abs_nonneg K))
    gcongr
    exact le_abs_self K'
  have h5 : 0 ≤ max ‖w‖ ‖w'‖ := (norm_nonneg w).trans (le_max_left _ _)
  exact sub_eq_zero.1 (norm_le_zero_iff.1 (by nlinarith [norm_nonneg (w - w')]))

/-- Over a compact part of an embedded curve the normal discs are disjoint, from each other and from
all other ones, if they are small. -/
theorem exists_forall_eq_of_map_eq (hi : InjOn u.map u.interior) (S : ℝ) : ∃ r > 0,
    ∀ z ∈ u.interior, ∀ z₀ ∈ u.interior, |(u.map z₀).1| ≤ S → ∀ w w₀ : ℂ, ‖w‖ < r → ‖w₀‖ < r →
      (constantMove α J E u f w).map z = (constantMove α J E u f w₀).map z₀ →
        (z, w) = (z₀, w₀) := by
  obtain ⟨r, hr, h⟩ := exists_forall_isLocalDiffeomorphAt hα hn hJ hE hu
  obtain ⟨r', K, hr', hK⟩ := exists_forall_abs_height_sub_le hα hn hJ hE hu
  have hu' := hu.isCurve.isTamedCurve hα hJ
  have := hu'.1
  by_contra! hne
  choose z hz z₀ hz₀ hS w w₀ hw hw₀ heq hne using fun n : ℕ => hne (1 / (n + 1)) (by positivity)
  set G := fun q : u.Domain × ℂ => (constantMove α J E u f q.2).map q.1
  have hG0 (z : u.Domain) : G (z, 0) = u.map z := congrFun (map_constantMove_zero hE) z
  have hw' : Tendsto w atTop (𝓝 0) := squeeze_zero_norm (fun n => (hw n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hw₀' : Tendsto w₀ atTop (𝓝 0) := squeeze_zero_norm (fun n => (hw₀ n).le)
    tendsto_one_div_add_atTop_nhds_zero_nat
  let F : Ultrafilter ℕ := .of atTop
  have hF : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hGc {x : ℕ → u.Domain} {c : ℕ → ℂ} {y} (hy : y ∈ u.interior) (hx : Tendsto x F (𝓝 y))
      (hc : Tendsto c atTop (𝓝 0)) : Tendsto (fun n => G (x n, c n)) F (𝓝 (u.map y)) :=
    hG0 y ▸ (h y hy 0 (by simpa)).contMDiffAt.continuousAt.tendsto.comp
      (hx.prodMk_nhds (hc.mono_left hF))
  obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (F.map z) (by simp)
  obtain ⟨y₀, ⟨hy₀i, -⟩, hy₀⟩ := (hu'.isCompact_height S).ultrafilter_le_nhds (F.map z₀)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (univ_mem' fun n => ⟨hz₀ n, hS n⟩)))
  have hyi : y ∈ u.interior := fun hyp => by
    have h2 : Tendsto (fun n => |(u.map (z n)).1|) F atTop :=
      (hu'.tendsto_abs_atTop hyp).comp (tendsto_nhdsWithin_iff.2 ⟨hy, .of_forall hz⟩)
    have h3 : ∀ᶠ n in (F : Filter ℕ), ‖w n‖ < r' ∧ ‖w₀ n‖ < r' :=
      ((hw'.mono_left hF).norm.eventually_lt_const (by simpa)).and
        ((hw₀'.mono_left hF).norm.eventually_lt_const (by simpa))
    obtain ⟨n, h4, h5, h6⟩ := ((h2.eventually_gt_atTop (S + K + K)).and h3).exists
    have h7 := hK (z n) (hz n) (w n) h5
    have h8 := hK (z₀ n) (hz₀ n) (w₀ n) h6
    rw [heq n, abs_sub_comm] at h7
    set p := (constantMove α J E u f (w₀ n)).map (z₀ n)
    linarith [hS n, abs_sub_abs_le_abs_sub (u.map (z n)).1 p.1,
      abs_sub_abs_le_abs_sub p.1 (u.map (z₀ n)).1]
  obtain rfl : y = y₀ := hi hyi hy₀i (tendsto_nhds_unique
    ((hGc hyi hy hw').congr heq) (hGc hy₀i hy₀ hw₀'))
  obtain ⟨N, hN, hinj⟩ := (h y hy₀i 0 (by simpa)).exists_injOn
  obtain ⟨n, hn, hn'⟩ := ((Tendsto.prodMk_nhds hy (hw'.mono_left hF)).eventually hN |>.and
    ((Tendsto.prodMk_nhds hy₀ (hw₀'.mono_left hF)).eventually hN)).exists
  exact hne n (hinj hn hn' (heq n))

end Curve

end EmbeddedContact
