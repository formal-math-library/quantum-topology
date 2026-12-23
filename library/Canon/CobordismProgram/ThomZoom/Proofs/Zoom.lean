import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Zooming a family of submanifolds at moving centres

A family `S` of submanifolds of `E` is zoomed at centres `p s` by factors `c s`: a point `x` lies
in the new member at `s` when `p s + c s • (x - p s)` lies in the old one, and, where the factor
vanishes, when `x` lies in the affine plane through `p s` along the tangent space there.  The
planes are the limits of the zoomed members, so the zoomed family is again a closed family of
submanifolds, with the tangent spaces of the old one at the corresponding points.

## Main definitions

* `CobordismProgram.zoomPoint p c`: the map carrying a point to the point that it magnifies.
* `CobordismProgram.zoomSet S p c`: the zoomed family.

## Main results

* `CobordismProgram.isFibrewiseSubmanifold_zoomSet`
* `CobordismProgram.span_tangentConeAt_zoomSet`
* `CobordismProgram.isClosed_zoomSet`
-/

open Set Filter Canon.Bordism
open scoped ContDiff Topology

namespace CobordismProgram

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [TopologicalSpace P]
  {d : ℕ} {S : Set (E × P)} {p : P → E} {c : P → ℝ}

/-- The point of the family that a point of the family zoomed at `p` by `c` magnifies. -/
def zoomPoint (p : P → E) (c : P → ℝ) (q : E × P) : E × P :=
  (p q.2 + c q.2 • (q.1 - p q.2), q.2)

/-- The family `S` zoomed at the centres `p` by the factors `c`; where the factor vanishes the
member is the affine plane through the centre along the tangent space of `S`. -/
def zoomSet (S : Set (E × P)) (p : P → E) (c : P → ℝ) : Set (E × P) :=
  {q | zoomPoint p c q ∈ S ∧
    (c q.2 = 0 → q.1 - p q.2 ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} (p q.2)))}

/-- The map to the magnified points is continuous. -/
theorem continuous_zoomPoint (hp : Continuous p) (hc : Continuous c) :
    Continuous (zoomPoint p c) :=
  ((hp.comp continuous_snd).add ((hc.comp continuous_snd).smul
    (continuous_fst.sub (hp.comp continuous_snd)))).prodMk continuous_snd

/-- A map of the parameter alone is smooth along fibres. -/
theorem isSmoothAlongFibres_of_param {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : P → F} (hf : Continuous f) {U : Set (V × P)} :
    IsSmoothAlongFibres (fun z : V × P ↦ f z.2) U := by
  refine ⟨fun z _ ↦ (contDiffAt_const (c := f z.2)), fun i ↦ ?_⟩
  cases i with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp]
    exact ((continuousMultilinearCurryFin0 ℝ V F).symm.continuous.comp
      (hf.comp continuous_snd)).continuousOn
  | succ i =>
    simp only [iteratedFDeriv_succ_const]
    exact continuousOn_const

omit [TopologicalSpace P] in
/-- Where the factor is one nothing changes. -/
theorem mem_zoomSet_iff_of_eq_one {q : E × P} (h : c q.2 = 1) :
    q ∈ zoomSet S p c ↔ q ∈ S := by
  simp [zoomSet, zoomPoint, h]

/-- The section whose values are the zoomed family near a point where `σ` gives the family. -/
noncomputable def zoomSection {T : Submodule ℝ E} (π : E →L[ℝ] T) (σ : T × P → E) (p : P → E)
    (c : P → ℝ) (y : T × P) : E :=
  if c y.2 = 0 then p y.2 + fibreDeriv σ (π (p y.2), y.2) (y.1 - π (p y.2))
  else p y.2 + (c y.2)⁻¹ • (σ (π (p y.2) + c y.2 • (y.1 - π (p y.2)), y.2) - p y.2)

section Graph

variable {T : Submodule ℝ E} {π : E →L[ℝ] T} {O : Set (T × P)} {W : Set (E × P)} {σ : T × P → E}
  {B : Set P}

/-- The domain of the zoomed section. -/
def zoomDomain (π : E →L[ℝ] T) (O : Set (T × P)) (B : Set P) (p : P → E) (c : P → ℝ) :
    Set (T × P) :=
  {y | y.2 ∈ B ∧ (π (p y.2) + c y.2 • (y.1 - π (p y.2)), y.2) ∈ O}

/-- The domain of the zoomed section is open. -/
theorem isOpen_zoomDomain (hp : Continuous p) (hc : Continuous c) (hO : IsOpen O)
    (hB : IsOpen B) : IsOpen (zoomDomain π O B p c) :=
  (hB.preimage continuous_snd).inter (hO.preimage (by fun_prop))

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- The derivative of the zoomed section along fibres is that of the section at the magnified
point. -/
theorem hasFDerivAt_zoomSection (hσ : IsSmoothAlongFibres σ O) {y : T × P}
    (hy : y ∈ zoomDomain π O B p c) :
    HasFDerivAt (fun z ↦ zoomSection π σ p c (z, y.2))
      (fibreDeriv σ (π (p y.2) + c y.2 • (y.1 - π (p y.2)), y.2)) y.1 := by
  by_cases h : c y.2 = 0
  · simp only [zoomSection, h, if_true, zero_smul, add_zero]
    exact (((fibreDeriv σ (π (p y.2), y.2)).hasFDerivAt.comp y.1
      ((hasFDerivAt_id y.1).sub_const (π (p y.2)))).const_add (p y.2)).congr_fderiv (by ext v; rfl)
  · simp only [zoomSection, h, if_false]
    set a := π (p y.2)
    have hg : HasFDerivAt (fun z : T ↦ a + c y.2 • (z - a))
        (c y.2 • ContinuousLinearMap.id ℝ T) y.1 :=
      (((hasFDerivAt_id y.1).sub_const a).const_smul (c y.2)).const_add a
    have hσ' : HasFDerivAt (fun z ↦ σ (z, y.2))
        (fibreDeriv σ (a + c y.2 • (y.1 - a), y.2)) (a + c y.2 • (y.1 - a)) :=
      hσ.hasFDerivAt hy.2
    refine ((((hσ'.comp y.1 hg).sub_const (p y.2)).const_smul (c y.2)⁻¹).const_add
      (p y.2)).congr_fderiv ?_
    ext v
    simp [smul_smul, inv_mul_cancel₀ h]

omit [FiniteDimensional ℝ E] in
/-- The zoomed section is continuous. -/
theorem continuousOn_zoomSection (hp : Continuous p) (hc : Continuous c) (hO : IsOpen O)
    (hσ : IsSmoothAlongFibres σ O)
    (hcentre : ∀ y ∈ zoomDomain π O B p c, c y.2 = 0 →
      ∀ᶠ s in 𝓝 y.2, σ (π (p s), s) = p s) :
    ContinuousOn (zoomSection π σ p c) (zoomDomain π O B p c) := by
  intro y hy
  refine ContinuousAt.continuousWithinAt ?_
  set g : T × P → T × P := fun z ↦ (π (p z.2) + c z.2 • (z.1 - π (p z.2)), z.2)
  have hg : Continuous g := by fun_prop
  by_cases h : c y.2 = 0
  swap
  · have hev : zoomSection π σ p c =ᶠ[𝓝 y]
        fun z ↦ p z.2 + (c z.2)⁻¹ • (σ (g z) - p z.2) := by
      filter_upwards [(hc.comp continuous_snd).continuousAt.eventually_ne h] with z hz
      exact if_neg hz
    refine ContinuousAt.congr ?_ hev.symm
    refine (hp.comp continuous_snd).continuousAt.add
      (((hc.comp continuous_snd).continuousAt.inv₀ h).smul ?_)
    exact ((hσ.continuousOn.continuousAt (hO.mem_nhds hy.2)).comp (x := y) hg.continuousAt).sub
      (hp.comp continuous_snd).continuousAt
  -- at a vanishing factor the difference quotients tend to the derivative
  set a₀ : T := π (p y.2)
  have ha₀ : (a₀, y.2) ∈ O := by simpa [h] using hy.2
  set D := fibreDeriv σ (a₀, y.2)
  set v₀ : T := y.1 - a₀
  have hyval : zoomSection π σ p c y = p y.2 + D v₀ := if_pos h
  suffices hlim : Tendsto (fun z : T × P ↦ zoomSection π σ p c z - p z.2 -
      D (z.1 - π (p z.2))) (𝓝 y) (𝓝 0) by
    have h1 : Tendsto (fun z : T × P ↦ p z.2 + D (z.1 - π (p z.2))) (𝓝 y) (𝓝 (p y.2 + D v₀)) :=
      (by fun_prop : Continuous fun z : T × P ↦ p z.2 + D (z.1 - π (p z.2))).tendsto y
    have h2 := h1.add hlim
    rw [add_zero, ← hyval] at h2
    exact h2.congr fun z ↦ by abel
  refine Metric.tendsto_nhds.2 fun η hη ↦ ?_
  set R : ℝ := ‖v₀‖ + 1
  have hR : 0 < R := by positivity
  obtain ⟨ε, hε, hεR⟩ : ∃ ε > 0, ε * R < η := ⟨η / (R + 1), by positivity, by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith⟩
  have hD : ∀ᶠ x in 𝓝 (a₀, y.2), x ∈ O ∧ ‖fibreDeriv σ x - D‖ < ε :=
    (hO.eventually_mem ha₀).and <| (((hσ.fibreDeriv hO).continuousOn.continuousAt
      (hO.mem_nhds ha₀)).tendsto.eventually (Metric.ball_mem_nhds _ hε)).mono fun x hx ↦ by
        simpa [dist_eq_norm] using hx
  rw [nhds_prod_eq] at hD
  obtain ⟨q₁, hq₁, q₂, hq₂, hq⟩ := eventually_prod_iff.1 hD
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hq₁
  have hca : Continuous fun z : T × P ↦ π (p z.2) := by fun_prop
  have hv : ∀ᶠ z in 𝓝 y, ‖z.1 - π (p z.2)‖ < R :=
    ((continuous_fst.sub hca).norm.tendsto y).eventually_lt_const
      (by show ‖v₀‖ < R; simp [R])
  have hgv : ∀ᶠ z in 𝓝 y, (g z).1 ∈ Metric.ball a₀ r :=
    ((continuous_fst.comp hg).tendsto' y a₀ (by simp [g, h, a₀])).eventually
      (Metric.ball_mem_nhds _ hr)
  have hav : ∀ᶠ z in 𝓝 y, π (p z.2) ∈ Metric.ball a₀ r :=
    (hca.tendsto' y a₀ rfl).eventually (Metric.ball_mem_nhds _ hr)
  filter_upwards [hv, hgv, hav, (continuous_snd.tendsto y).eventually hq₂,
    (continuous_snd.tendsto y).eventually (hcentre y hy h)] with z hzv hzg hza hz2 hzc
  rw [dist_zero_right]
  set a := π (p z.2)
  set v := z.1 - a
  have hbound : ∀ x ∈ Metric.ball a₀ r, ‖fibreDeriv σ (x, z.2) - D‖ ≤ ε := fun x hx ↦
    (hq (hball x hx) hz2).2.le
  by_cases hcz : c z.2 = 0
  · have hval : zoomSection π σ p c z = p z.2 + fibreDeriv σ (a, z.2) v := if_pos hcz
    rw [hval, add_sub_cancel_left, ← sub_apply]
    calc ‖(fibreDeriv σ (a, z.2) - D) v‖ ≤ ‖fibreDeriv σ (a, z.2) - D‖ * ‖v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε * R := mul_le_mul (hbound a hza) hzv.le (norm_nonneg _) hε.le
      _ < η := hεR
  · have hval : zoomSection π σ p c z = p z.2 + (c z.2)⁻¹ • (σ (g z) - p z.2) := if_neg hcz
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
      (f := fun x ↦ σ (x, z.2)) (φ := D) (C := ε)
      (fun x hx ↦ (hσ.hasFDerivAt (q := (x, z.2)) (hq (hball x hx) hz2).1).differentiableAt)
      (fun x hx ↦ hbound x hx) (convex_ball a₀ r) hza hzg
    rw [show ((g z).1 : T) - a = c z.2 • v from add_sub_cancel_left _ _, map_smul,
      show σ (a, z.2) = p z.2 from hzc] at hmv
    rw [hval, add_sub_cancel_left]
    have hne : 0 < ‖c z.2‖ := norm_pos_iff.2 hcz
    calc ‖(c z.2)⁻¹ • (σ (g z) - p z.2) - D v‖
        = ‖c z.2‖⁻¹ * ‖σ (g z) - p z.2 - c z.2 • D v‖ := by
          rw [← norm_inv, ← norm_smul, smul_sub _ _ (c z.2 • D v), smul_smul,
            inv_mul_cancel₀ hcz, one_smul]
      _ ≤ ‖c z.2‖⁻¹ * (ε * ‖c z.2 • v‖) := mul_le_mul_of_nonneg_left hmv (by positivity)
      _ = ε * ‖v‖ := by rw [norm_smul]; field_simp
      _ ≤ ε * R := mul_le_mul_of_nonneg_left hzv.le hε.le
      _ < η := hεR

omit [FiniteDimensional ℝ E] in
/-- The zoomed section is smooth along fibres. -/
theorem isSmoothAlongFibres_zoomSection (hp : Continuous p) (hc : Continuous c) (hO : IsOpen O)
    (hB : IsOpen B) (hσ : IsSmoothAlongFibres σ O)
    (hcentre : ∀ y ∈ zoomDomain π O B p c, c y.2 = 0 →
      ∀ᶠ s in 𝓝 y.2, σ (π (p s), s) = p s) :
    IsSmoothAlongFibres (zoomSection π σ p c) (zoomDomain π O B p c) := by
  have hdom := isOpen_zoomDomain (π := π) hp hc hO hB
  have hmag : IsSmoothAlongFibres (fun z : T × P ↦ π (p z.2) + c z.2 • (z.1 - π (p z.2)))
      (zoomDomain π O B p c) := by
    let g : (T × ℝ) × T → T := fun w ↦ w.2 + w.1.2 • (w.1.1 - w.2)
    have hg : IsSmoothAlongFibres (fun z : ((T × ℝ) × T) × P ↦ g z.1) univ :=
      IsSmoothAlongFibres.of_contDiff ((contDiff_snd).add
        ((contDiff_snd.comp contDiff_fst).smul ((contDiff_fst.comp contDiff_fst).sub contDiff_snd)))
    have hpar : IsSmoothAlongFibres (fun z : T × P ↦ ((z.1, c z.2), π (p z.2)))
        (zoomDomain π O B p c) :=
      ((IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id).prodMk
        (isSmoothAlongFibres_of_param hc)).prodMk
          (isSmoothAlongFibres_of_param (f := fun s ↦ π (p s)) (π.continuous.comp hp))
    exact hg.comp hpar hdom isOpen_univ (mapsTo_univ _ _)
  have hder : IsSmoothAlongFibres (fun z : T × P ↦
      fibreDeriv σ (π (p z.2) + c z.2 • (z.1 - π (p z.2)), z.2)) (zoomDomain π O B p c) :=
    (hσ.fibreDeriv hO).comp hmag hdom hO fun z hz ↦ hz.2
  have hcont := continuousOn_zoomSection hp hc hO hσ hcentre
  refine isSmoothAlongFibres_iff_forall.2 fun k ↦ ?_
  cases k with
  | zero => exact (IsContDiffAlongFibres.zero_iff hdom).2 hcont
  | succ k =>
    refine (IsContDiffAlongFibres.succ_iff hdom).2
      ⟨hcont, fun z hz ↦ (hasFDerivAt_zoomSection hσ hz).differentiableAt, ?_⟩
    exact (hder.contDiffAlongFibres k).congr hdom fun z hz ↦
      (hasFDerivAt_zoomSection hσ hz).fderiv

/-- Near a point of the zoomed family there is a section giving it: the zoomed section. -/
theorem exists_graph_zoomSet (hS : IsFibrewiseSubmanifold d S) (hp : Continuous p)
    (hc : Continuous c) (hcentre : ∀ s, c s = 0 → (p s, s) ∈ S → ∀ᶠ s' in 𝓝 s,
      (p s', s') ∈ S) {q₀ : E × P}
    (hq₀ : zoomPoint p c q₀ ∈ S) :
    ∃ (T : Submodule ℝ E) (π : E →L[ℝ] T) (O : Set (T × P)) (W : Set (E × P)) (σ : T × P → E),
      Module.finrank ℝ T = d ∧ (∀ x : T, π x = x) ∧ IsOpen O ∧ IsOpen W ∧ q₀ ∈ W ∧
        (π q₀.1, q₀.2) ∈ O ∧ IsSmoothAlongFibres σ O ∧
        (∀ x ∈ O, (σ x, x.2) ∈ zoomSet S p c ∧ π (σ x) = x.1) ∧
        (∀ q ∈ W, q ∈ zoomSet S p c → (π q.1, q.2) ∈ O ∧ σ (π q.1, q.2) = q.1) ∧
        ∀ q ∈ W, q ∈ zoomSet S p c → LinearMap.range (fibreDeriv σ (π q.1, q.2)).toLinearMap =
          Submodule.span ℝ (tangentConeAt ℝ {e | (e, (zoomPoint p c q).2) ∈ S}
            (zoomPoint p c q).1) := by
  set T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, (zoomPoint p c q₀).2) ∈ S} (zoomPoint p c q₀).1) with hT
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  set π : E →L[ℝ] T := LinearMap.toContinuousLinearMap π₀
  have hπ : ∀ x : T, π x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  obtain ⟨O, W, σ, hO, hW, hqW, hσ, hval, huniq⟩ := hS.exists_graph hq₀ hT π hπ
  obtain ⟨B, hB, hqB, hBS⟩ : ∃ B : Set P, IsOpen B ∧ q₀.2 ∈ B ∧
      ∀ s ∈ B, c s ≠ 0 ∨ (∀ᶠ s' in 𝓝 s, σ (π (p s'), s') = p s') ∧ (p s, s) ∈ S ∧
        (p s, s) ∈ W := by
    by_cases h : c q₀.2 = 0
    · have hp0 : zoomPoint p c q₀ = (p q₀.2, q₀.2) := by simp [zoomPoint, h]
      have hev : ∀ᶠ s in 𝓝 q₀.2, (p s, s) ∈ S ∧ (p s, s) ∈ W :=
        (hcentre _ h (hp0 ▸ hq₀)).and (((hp.prodMk continuous_id).tendsto q₀.2).eventually
          (hW.mem_nhds (hp0 ▸ hqW)))
      obtain ⟨B, hBsub, hB, hqB⟩ := eventually_nhds_iff.1 hev
      exact ⟨B, hB, hqB, fun s hs ↦ .inr ⟨eventually_of_mem (hB.mem_nhds hs) fun s' hs' ↦
        (huniq _ (hBsub s' hs').2 (hBsub s' hs').1).2, hBsub s hs⟩⟩
    · exact ⟨{s | c s ≠ 0}, isOpen_ne_fun hc continuous_const, h, fun s hs ↦ .inl hs⟩
  let O' := zoomDomain π O B p c
  let W' : Set (E × P) := {q | q.2 ∈ B ∧ zoomPoint p c q ∈ W}
  have hW' : IsOpen W' :=
    (hB.preimage continuous_snd).inter (hW.preimage (continuous_zoomPoint hp hc))
  have hπmag : ∀ q : E × P, π (p q.2) + c q.2 • (π q.1 - π (p q.2)) = π (zoomPoint p c q).1 :=
    fun q ↦ by simp [zoomPoint]
  have hσ' : IsSmoothAlongFibres (zoomSection π σ p c) O' :=
    isSmoothAlongFibres_zoomSection hp hc hO hB hσ fun y hy h ↦
      ((hBS y.2 hy.1).resolve_left (not_not.2 h)).1
  have hsec : ∀ y ∈ O, π (σ y) = y.1 := fun y hy ↦ (hval y hy).2
  have hright : ∀ y ∈ O, ∀ v, π (fibreDeriv σ y v) = v := fun y hy v ↦ by
    simpa using hσ.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
      (fun x hx ↦ by simpa using hsec x hx) hy v
  have hmem : ∀ q ∈ W', q ∈ zoomSet S p c →
      (π q.1, q.2) ∈ O' ∧ zoomSection π σ p c (π q.1, q.2) = q.1 ∧
        fibreDeriv σ (π (p q.2) + c q.2 • (π q.1 - π (p q.2)), q.2) =
          fibreDeriv σ (π (zoomPoint p c q).1, (zoomPoint p c q).2) := by
    intro q hq hqZ
    obtain ⟨hqO, hqσ⟩ := huniq _ hq.2 hqZ.1
    refine ⟨⟨hq.1, by rw [hπmag]; exact hqO⟩, ?_, by rw [hπmag]; rfl⟩
    by_cases h : c q.2 = 0
    · have hps : zoomPoint p c q = (p q.2, q.2) := by simp [zoomPoint, h]
      obtain ⟨w, hw⟩ : q.1 - p q.2 ∈ LinearMap.range (fibreDeriv σ (π (p q.2),
          q.2)).toLinearMap := by
        rw [← span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq (p := (p q.2, q.2))
          (hps ▸ hq.2) (hps ▸ hqZ.1)]
        exact hqZ.2 h
      have hO' : (π (p q.2), q.2) ∈ O := by
        rw [hps] at hqO
        exact hqO
      have hwv : w = π q.1 - π (p q.2) := by
        rw [← hright _ hO' w, show fibreDeriv σ (π (p q.2), q.2) w = q.1 - p q.2 from hw, map_sub]
      show zoomSection π σ p c (π q.1, q.2) = q.1
      rw [zoomSection, if_pos h, ← hwv, show fibreDeriv σ (π (p q.2), q.2) w = q.1 - p q.2 from hw,
        add_sub_cancel]
    · show zoomSection π σ p c (π q.1, q.2) = q.1
      rw [zoomSection, if_neg h]
      simp only
      rw [hπmag, show σ (π (zoomPoint p c q).1, q.2) = (zoomPoint p c q).1 from hqσ]
      simp [zoomPoint, smul_smul, inv_mul_cancel₀ h]
  refine ⟨T, π, O', W', zoomSection π σ p c, hS.finrank_span_tangentConeAt hq₀, hπ,
    isOpen_zoomDomain hp hc hO hB, hW', ⟨hqB, hqW⟩,
    ⟨hqB, by rw [hπmag]; exact (huniq _ hqW hq₀).1⟩, hσ', fun y hy ↦ ?_,
    fun q hq hqZ ↦ ⟨(hmem q hq hqZ).1, (hmem q hq hqZ).2.1⟩, fun q hq hqZ ↦ ?_⟩
  · by_cases h : c y.2 = 0
    · obtain ⟨hev, hpS, hpW⟩ := (hBS y.2 hy.1).resolve_left (not_not.2 h)
      have hyO : (π (p y.2), y.2) ∈ O := by simpa [h] using hy.2
      have hz : zoomSection π σ p c y =
          p y.2 + fibreDeriv σ (π (p y.2), y.2) (y.1 - π (p y.2)) := if_pos h
      refine ⟨⟨by simpa [zoomPoint, h] using hpS, fun _ ↦ ?_⟩, ?_⟩
      · rw [span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq (p := (p y.2, y.2)) hpW hpS]
        show zoomSection π σ p c y - p y.2 ∈ _
        rw [hz, add_sub_cancel_left]
        exact ⟨_, rfl⟩
      · rw [hz, map_add, hright _ hyO, add_sub_cancel]
    · have hz : zoomSection π σ p c y = p y.2 +
          (c y.2)⁻¹ • (σ (π (p y.2) + c y.2 • (y.1 - π (p y.2)), y.2) - p y.2) := if_neg h
      refine ⟨⟨?_, fun h' ↦ absurd h' h⟩, ?_⟩
      · simp only [zoomPoint, hz, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ h, one_smul,
          add_sub_cancel]
        exact (hval _ hy.2).1
      · rw [hz, map_add, map_smul, map_sub, hsec _ hy.2]
        simp [smul_smul, inv_mul_cancel₀ h]
  · rw [span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hq.2 hqZ.1]
    obtain ⟨hqO', -, hD⟩ := hmem q hq hqZ
    rw [show fibreDeriv (zoomSection π σ p c) (π q.1, q.2) = _ from
      (hasFDerivAt_zoomSection hσ hqO').fderiv, hD]

/-- The zoomed family is a family of submanifolds. -/
theorem isFibrewiseSubmanifold_zoomSet (hS : IsFibrewiseSubmanifold d S) (hp : Continuous p)
    (hc : Continuous c) (hcentre : ∀ s, c s = 0 → (p s, s) ∈ S → ∀ᶠ s' in 𝓝 s, (p s', s') ∈ S) :
    IsFibrewiseSubmanifold d (zoomSet S p c) := by
  intro q₀ hq₀
  obtain ⟨T, π, O, W, σ, hT, hπ, hO, hW, hqW, hqO, hσ, hval, huniq, -⟩ :=
    exists_graph_zoomSet hS hp hc hcentre hq₀.1
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
    (hsec := fun x hx ↦ (hval x hx).2)
  refine ⟨(graphChart T π hπ O hO σ hσ fun x hx ↦ (hval x hx).2).restrOpen W hW, T, ⟨hqO, hqW⟩,
    hT, fun q _ ↦ rfl, hs.mono inter_subset_left, hs'.mono inter_subset_left, fun q hq ↦ ?_⟩
  refine Iff.trans ⟨fun hqS ↦ (huniq q hq.2 hqS).2, fun hq' ↦
    (Prod.ext hq'.symm rfl : q = (σ (π q.1, q.2), q.2)) ▸ (hval _ hq.1).1⟩
    (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ)
      (hsec := fun x hx ↦ (hval x hx).2) hq.1).symm

/-- The tangent spaces of the zoomed family are those at the magnified points. -/
theorem span_tangentConeAt_zoomSet (hS : IsFibrewiseSubmanifold d S) (hp : Continuous p)
    (hc : Continuous c) (hcentre : ∀ s, c s = 0 → (p s, s) ∈ S → ∀ᶠ s' in 𝓝 s,
      (p s', s') ∈ S) {q : E × P}
    (hq : q ∈ zoomSet S p c) :
    Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ zoomSet S p c} q.1) =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, (zoomPoint p c q).2) ∈ S}
        (zoomPoint p c q).1) := by
  obtain ⟨T, π, O, W, σ, -, hπ, hO, hW, hqW, -, hσ, hval, huniq, htan⟩ :=
    exists_graph_zoomSet hS hp hc hcentre hq.1
  rw [span_tangentConeAt_of_graph π hπ hO hW hσ hval huniq hqW hq, htan q hqW hq]

/-- The zoomed family of a closed family is closed. -/
theorem isClosed_zoomSet (hS : IsFibrewiseSubmanifold d S) (hcl : IsClosed S) (hp : Continuous p)
    (hc : Continuous c) (hcentre : ∀ s, c s = 0 → (p s, s) ∈ S → ∀ᶠ s' in 𝓝 s, (p s', s') ∈ S) :
    IsClosed (zoomSet S p c) := by
  refine closure_subset_iff_isClosed.1 fun q₀ hq₀ ↦ ?_
  have hz : zoomPoint p c q₀ ∈ S :=
    (hcl.preimage (continuous_zoomPoint hp hc)).closure_subset
      (closure_mono (fun q hq ↦ hq.1) hq₀)
  obtain ⟨T, π, O, W, σ, -, -, hO, hW, hqW, hqO, hσ, hval, huniq, -⟩ :=
    exists_graph_zoomSet hS hp hc hcentre hz
  have hne : (𝓝[zoomSet S p c] q₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hq₀
  have hσc : Tendsto (fun q : E × P ↦ σ (π q.1, q.2)) (𝓝[zoomSet S p c] q₀)
      (𝓝 (σ (π q₀.1, q₀.2))) :=
    ((hσ.continuousOn.continuousAt (hO.mem_nhds hqO)).tendsto.comp
      (((π.continuous.comp continuous_fst).prodMk continuous_snd).tendsto q₀)).mono_left
        nhdsWithin_le_nhds
  have heq : (fun q : E × P ↦ σ (π q.1, q.2)) =ᶠ[𝓝[zoomSet S p c] q₀] Prod.fst := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hqW)]
      with q hqZ hq using (huniq q hq hqZ).2
  have hlim := tendsto_nhds_unique (hσc.congr' heq)
    ((continuous_fst.tendsto q₀).mono_left nhdsWithin_le_nhds)
  have := (hval _ hqO).1
  rw [hlim] at this
  exact this

end Graph

end CobordismProgram
