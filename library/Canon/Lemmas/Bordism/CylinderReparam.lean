/-
Reparametrisations of the interval and of the half line used for the unit laws of bordisms.
-/
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Analysis.SmoothReparam

/-!
# Reparametrisations for gluing a cylinder to a bordism

Gluing the cylinder `[0, 1] × N` to a collar `[0, ∞) × N` of a bordism gives back the bordism.
The comparison map is written with two real functions:

* a *collar shift* `σ` (`BordismB.IsCollarShift`), which pushes the collar into itself, moving
  its end `t = 0` to `t = 1`;
* a *cylinder reparametrisation* `β` (`BordismB.IsCylinderReparam`), an increasing
  diffeomorphism of the line, restricting to one of `[0, 1]`, which near the two ends undoes the
  profile `t ↦ t / (1 + 2 t)` of the collars of the cylinder, so that the cylinder fills the part
  `t ≤ 1` of the collar compatibly with its own collars.

Both exist, and the maps of products which they induce are local diffeomorphisms away from the
end which is glued.
-/

open scoped ContDiff Topology Manifold
open Set Manifold

noncomputable section

namespace BordismB

/-- The derivative of `collarProfileInv` on `(-∞, 1/2)`. -/
theorem hasDerivAt_collarProfileInv {s : ℝ} (hs : s < 1 / 2) :
    HasDerivAt collarProfileInv (1 / (1 - 2 * s) ^ 2) s := by
  unfold collarProfileInv
  have h1 : (1 - 2 * s) ≠ 0 := by linarith
  have h : HasDerivAt (fun u : ℝ => u / (1 - 2 * u))
      ((1 * (1 - 2 * s) - s * (0 - 2 * 1)) / (1 - 2 * s) ^ 2) s :=
    (hasDerivAt_id' s).div ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_id' s).const_mul 2)) h1
  have e : (1 * (1 - 2 * s) - s * (0 - 2 * 1)) / (1 - 2 * s) ^ 2 = 1 / (1 - 2 * s) ^ 2 := by
    ring
  rw [e] at h
  exact h

/-- `collarProfileInv` has positive derivative on `(-∞, 1/2)`. -/
theorem deriv_collarProfileInv_pos {s : ℝ} (hs : s < 1 / 2) : 0 < deriv collarProfileInv s := by
  rw [(hasDerivAt_collarProfileInv hs).deriv]
  have h1 : (1 - 2 * s) ≠ 0 := by linarith
  positivity

/-- A *collar shift*: a smooth function with positive derivative which is `t ↦ t + 1` on
`(-∞, 1]` and the identity on `[3, ∞)`. -/
structure IsCollarShift (σ : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ σ
  /-- Its derivative is positive everywhere. -/
  deriv_pos : ∀ t, 0 < deriv σ t
  /-- It is the translation by `1` on `(-∞, 1]`. -/
  eq_add_one : ∀ t, t ≤ 1 → σ t = t + 1
  /-- It is the identity on `[3, ∞)`. -/
  eq_self : ∀ t, 3 ≤ t → σ t = t

/-- Collar shifts exist. -/
theorem exists_isCollarShift : ∃ σ : ℝ → ℝ, IsCollarShift σ := by
  obtain ⟨σ, h1, h2, h3, h4⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine (a := 1)
    (b := 3) (α₀ := 1) (β₀ := 1) (α₁ := 1) (β₁ := 0) (by norm_num) one_pos one_pos (by norm_num)
  exact ⟨σ, h1, h2, fun t ht => by rw [h3 t ht]; ring, fun t ht => by rw [h4 t ht]; ring⟩

/-- A *cylinder reparametrisation*: an increasing diffeomorphism of the line (a smooth surjection
with positive derivative) which near the two ends of `[0, 1]` undoes the profile
`t ↦ t / (1 + 2 t)` of the collars of the cylinder: within `1/16` of `0` it is the inverse
`u ↦ u / (1 - 2 u)` of the profile, and within `1/16` of `1` its mirror image. Such functions exist
(`BordismB.exists_isCylinderReparam`), and every one of them glues the cylinder to an outgoing
collar so that the bordism comes back (`BordismB.isGluing_cylinder_right`), so the choice does not
matter. -/
structure IsCylinderReparam (β : ℝ → ℝ) : Prop where
  /-- The function is smooth. -/
  contDiff : ContDiff ℝ ∞ β
  /-- Its derivative is positive everywhere. -/
  deriv_pos : ∀ t, 0 < deriv β t
  /-- Near `0` it is the inverse of the collar profile. -/
  eq_left : ∀ u, |u| ≤ 1 / 16 → β u = collarProfileInv u
  /-- Near `1` it is the mirror image of the inverse of the collar profile. -/
  eq_right : ∀ u, |1 - u| ≤ 1 / 16 → β u = 1 - collarProfileInv (1 - u)
  /-- It maps the line onto the line. -/
  surjective : Function.Surjective β

/-- Cylinder reparametrisations exist. -/
theorem exists_isCylinderReparam : ∃ β : ℝ → ℝ, IsCylinderReparam β := by
  -- first step: from the inverse profile to the affine function `u / 2 + 1 / 4`
  have hmid : ∀ t : ℝ, HasDerivAt (fun u : ℝ => u / 2 + 1 / 4) (1 / 2) t := fun t => by
    have := ((hasDerivAt_id t).div_const 2).add_const (1 / 4 : ℝ)
    simpa using this
  obtain ⟨φ₁, hφ₁, hd₁, hl₁, hr₁⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 1 / 16) (b := 1 / 8) (by norm_num) (f₀ := collarProfileInv)
    (f₁ := fun u => u / 2 + 1 / 4) (U₀ := Iio (1 / 2)) (U₁ := univ) isOpen_Iio isOpen_univ
    (fun t ht => lt_of_le_of_lt (show t ≤ 1 / 8 from ht) (by norm_num)) (fun _ _ => mem_univ _)
    contDiffOn_collarProfileInv (by fun_prop)
    (fun t ht => deriv_collarProfileInv_pos ht)
    (fun t _ => by rw [(hmid t).deriv]; norm_num)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      unfold collarProfileInv
      rw [div_le_iff₀ (by linarith)]
      nlinarith)
  -- second step: from there to the mirror image of the inverse profile
  have hmir : ∀ t : ℝ, 1 / 2 < t →
      HasDerivAt (fun u : ℝ => 1 - collarProfileInv (1 - u)) (1 / (1 - 2 * (1 - t)) ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
      simpa using (hasDerivAt_id' t).const_sub 1
    have h2 : HasDerivAt (fun u : ℝ => collarProfileInv (1 - u))
        (1 / (1 - 2 * (1 - t)) ^ 2 * -1) t :=
      (hasDerivAt_collarProfileInv (s := 1 - t) (by linarith)).comp t h1
    have h3 := h2.const_sub 1
    have e : -(1 / (1 - 2 * (1 - t)) ^ 2 * -1) = 1 / (1 - 2 * (1 - t)) ^ 2 := by ring
    rw [e] at h3
    exact h3
  obtain ⟨β, hβ, hd, hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 7 / 8) (b := 15 / 16) (by norm_num) (f₀ := φ₁)
    (f₁ := fun u => 1 - collarProfileInv (1 - u)) (U₀ := univ) (U₁ := Ioi (1 / 2)) isOpen_univ
    isOpen_Ioi (fun _ _ => mem_univ _)
    (fun t ht => lt_of_lt_of_le (by norm_num) (show 7 / 8 ≤ t from ht))
    hφ₁.contDiffOn
    (by
      have h : ContDiffOn ℝ ∞ (fun u : ℝ => 1 - u) (Ioi (1 / 2)) := by fun_prop
      exact contDiffOn_const.sub (contDiffOn_collarProfileInv.comp h
        (fun u hu => by
          have : (1 : ℝ) / 2 < u := hu
          show 1 - u < 1 / 2
          linarith)))
    (fun t _ => hd₁ t)
    (fun t ht => by
      have ht' : (1 : ℝ) / 2 < t := ht
      rw [(hmir t ht').deriv]
      have h1 : (1 - 2 * (1 - t)) ≠ 0 := by linarith
      positivity)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      rw [hr₁ t (by linarith)]
      unfold collarProfileInv
      have h3 : 0 < 1 - 2 * (1 - t) := by linarith
      rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ h3]
      nlinarith)
  -- third step: from the identity to the inverse profile, left of `0`
  have heq : ∀ u, u ≤ 1 / 16 → β u = collarProfileInv u := fun u hu => by
    rw [hl u (by linarith), hl₁ u hu]
  obtain ⟨γ, hγ, hdγ, hlγ, hrγ⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -(1 / 8)) (b := -(1 / 16)) (by norm_num) (f₀ := id) (f₁ := β) (U₀ := univ) (U₁ := univ)
    isOpen_univ isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) contDiffOn_id
    hβ.contDiffOn (fun t _ => by simp) (fun t _ => hd t)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      rw [heq t (by linarith), id]
      unfold collarProfileInv
      rw [le_div_iff₀ (by linarith)]
      nlinarith)
  -- last step: from the mirror image to the identity, right of `1`
  obtain ⟨δ, hδ, hdδ, hlδ, hrδ⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := 17 / 16) (b := 9 / 8) (by norm_num) (f₀ := γ) (f₁ := id) (U₀ := univ) (U₁ := univ)
    isOpen_univ isOpen_univ (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) hγ.contDiffOn
    contDiffOn_id (fun t _ => hdγ t) (fun t _ => by simp)
    (fun t ht => by
      obtain ⟨h1, h2⟩ := ht
      rw [hrγ t (by linarith), hr t (by linarith), id]
      unfold collarProfileInv
      have h3 : 0 < 1 - 2 * (1 - t) := by linarith
      rw [sub_le_comm, le_div_iff₀ h3]
      nlinarith)
  refine ⟨δ, hδ, hdδ, fun u hu => ?_, fun u hu => ?_, hδ.continuous.surjective
    (SmoothReparam.tendsto_atTop_of_eq_affine (b := 9 / 8) (α := 1) (β := 0) one_pos
      fun t ht => by rw [hrδ t ht, id]; ring)
    (SmoothReparam.tendsto_atBot_of_eq_affine (a := -(1 / 8)) (α := 1) (β := 0) one_pos
      fun t ht => by rw [hlδ t (by linarith), hlγ t ht, id]; ring)⟩
  · obtain ⟨h1, h2⟩ := abs_le.1 hu
    rw [hlδ u (by linarith), hrγ u (by linarith), heq u h2]
  · obtain ⟨h1, h2⟩ := abs_le.1 hu
    rw [hlδ u (by linarith), hrγ u (by linarith), hr u (by linarith)]

namespace IsCollarShift

variable {σ : ℝ → ℝ} (h : IsCollarShift σ)
include h

/-- A collar shift is strictly increasing. -/
theorem strictMono : StrictMono σ := strictMono_of_deriv_pos h.deriv_pos

/-- A collar shift sends `0` to `1`. -/
theorem apply_zero : σ 0 = 1 := by rw [h.eq_add_one 0 zero_le_one, zero_add]

/-- A collar shift sends `[0, ∞)` into `[1, ∞)`. -/
theorem one_le {t : ℝ} (ht : 0 ≤ t) : 1 ≤ σ t := by
  rw [← h.apply_zero]
  exact h.strictMono.monotone ht

/-- A collar shift is nonnegative on `[0, ∞)`. -/
theorem nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ σ t := zero_le_one.trans (h.one_le ht)

/-- A collar shift sends `(0, ∞)` into `(1, ∞)`. -/
theorem one_lt {t : ℝ} (ht : 0 < t) : 1 < σ t := by
  rw [← h.apply_zero]
  exact h.strictMono ht

/-- A collar shift is surjective. -/
theorem surjective : Function.Surjective σ :=
  h.contDiff.continuous.surjective
    (SmoothReparam.tendsto_atTop_of_eq_affine (b := 3) (α := 1) (β := 0) one_pos
      fun t ht => by rw [h.eq_self t ht]; ring)
    (SmoothReparam.tendsto_atBot_of_eq_affine (a := 1) (α := 1) (β := 1) one_pos
      fun t ht => by rw [h.eq_add_one t ht]; ring)

/-- A collar shift maps `[0, ∞)` onto `[1, ∞)`. -/
theorem exists_eq {s : ℝ} (hs : 1 ≤ s) : ∃ t, 0 ≤ t ∧ σ t = s := by
  obtain ⟨t, rfl⟩ := h.surjective s
  refine ⟨t, ?_, rfl⟩
  by_contra ht
  have := h.strictMono (not_le.1 ht)
  rw [h.apply_zero] at this
  linarith

/-- The inverse of a collar shift. -/
theorem invFun_apply (t : ℝ) : Function.invFun σ (σ t) = t :=
  MonotoneInterpolation.invFun_apply h.deriv_pos t

/-- The inverse of a collar shift. -/
theorem apply_invFun (s : ℝ) : σ (Function.invFun σ s) = s :=
  MonotoneInterpolation.apply_invFun (h.surjective s)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `(t, x) ↦ (σ t, x)` of `[0, ∞) × X` induced by a collar shift is a local
diffeomorphism at every point with `0 < t`. -/
theorem isLocalDiffeomorphAt_prodMap {q : EuclideanHalfSpace 1 × X}
    (hq : 0 < halfLineCoord q.1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (Prod.map (halfLineMap σ) (id : X → X)) q := by
  have hinv : ContDiffOn ℝ ∞ (Function.invFun σ) (Ioi 1) :=
    (MonotoneInterpolation.contDiffOn_invFun h.contDiff h.deriv_pos).mono
      fun s _ => h.surjective s
  exact isRealCoord_halfLine.isLocalDiffeomorphAt_prod (I := I) (N := X) isRealCoord_halfLine
    (U := Ioi 0) (V := Ioi 1) isOpen_Ioi isOpen_Ioi (φ := σ) (ψ := Function.invFun σ)
    h.contDiff.contDiffOn hinv
    (fun t ht _ => ⟨h.one_lt ht, h.nonneg (le_of_lt ht)⟩)
    (fun s hs _ => by
      have hs' : (1 : ℝ) < s := hs
      have h1 : σ 0 < σ (Function.invFun σ s) := by rw [h.apply_invFun, h.apply_zero]; exact hs'
      have h2 : 0 < Function.invFun σ s := h.strictMono.lt_iff_lt.1 h1
      exact ⟨h2, le_of_lt h2⟩)
    (fun t _ _ => h.invFun_apply t) (fun s _ _ => h.apply_invFun s) hq

end IsCollarShift

namespace IsCylinderReparam

variable {β : ℝ → ℝ} (h : IsCylinderReparam β)
include h

/-- A cylinder reparametrisation is strictly increasing. -/
theorem strictMono : StrictMono β := strictMono_of_deriv_pos h.deriv_pos

/-- A cylinder reparametrisation fixes `0`. -/
theorem apply_zero : β 0 = 0 := by
  rw [h.eq_left 0 (by norm_num)]
  simp [collarProfileInv]

/-- A cylinder reparametrisation fixes `1`. -/
theorem apply_one : β 1 = 1 := by
  rw [h.eq_right 1 (by norm_num)]
  simp [collarProfileInv]

/-- A cylinder reparametrisation is nonnegative on `[0, ∞)`. -/
theorem nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ β u := by
  rw [← h.apply_zero]
  exact h.strictMono.monotone hu

/-- A cylinder reparametrisation is at most `1` on `(-∞, 1]`. -/
theorem le_one {u : ℝ} (hu : u ≤ 1) : β u ≤ 1 := by
  rw [← h.apply_one]
  exact h.strictMono.monotone hu

/-- A cylinder reparametrisation is positive on `(0, ∞)`. -/
theorem pos {u : ℝ} (hu : 0 < u) : 0 < β u := by
  rw [← h.apply_zero]
  exact h.strictMono hu

/-- A cylinder reparametrisation is less than `1` on `(-∞, 1)`. -/
theorem lt_one {u : ℝ} (hu : u < 1) : β u < 1 := by
  rw [← h.apply_one]
  exact h.strictMono hu

/-- A cylinder reparametrisation undoes the collar profile near `0`. -/
theorem apply_collarProfile {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 14) :
    β (collarProfile t) = t := by
  have h1 : collarProfile t ≤ 1 / 16 := by
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [h.eq_left _ (abs_le.2 ⟨by linarith [collarProfile_nonneg ht], h1⟩),
    collarProfileInv_collarProfile (by linarith)]

/-- A cylinder reparametrisation undoes the mirrored collar profile near `1`. -/
theorem apply_one_sub_collarProfile {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 14) :
    β (1 - collarProfile t) = 1 - t := by
  have h1 : collarProfile t ≤ 1 / 16 := by
    unfold collarProfile
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  rw [h.eq_right _ (by
      rw [sub_sub_cancel]
      exact abs_le.2 ⟨by linarith [collarProfile_nonneg ht], h1⟩),
    sub_sub_cancel, collarProfileInv_collarProfile (by linarith)]

/-- The range of a cylinder reparametrisation is open. -/
theorem isOpen_range : IsOpen (range β) :=
  MonotoneInterpolation.isOpen_range_of_deriv_pos h.contDiff h.deriv_pos

/-- A cylinder reparametrisation maps `[0, 1]` onto `[0, 1]`. -/
theorem exists_eq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : ∃ u ∈ Icc (0 : ℝ) 1, β u = s := by
  have h1 := intermediate_value_Icc (zero_le_one' ℝ) h.contDiff.continuous.continuousOn
  rw [h.apply_zero, h.apply_one] at h1
  exact h1 hs

/-- The inverse of a cylinder reparametrisation. -/
theorem invFun_apply (t : ℝ) : Function.invFun β (β t) = t :=
  MonotoneInterpolation.invFun_apply h.deriv_pos t

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X] [ChartedSpace H X]

/-- The map `(u, x) ↦ (β u, x)` from `[0, 1] × X` to `[0, ∞) × X` induced by a cylinder
reparametrisation is a local diffeomorphism at every point with `u < 1`. -/
theorem isLocalDiffeomorphAt_prod {q : Icc (0 : ℝ) 1 × X} (hq : (q.1 : ℝ) < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (halfLineMk (β p.1), p.2)) q := by
  have hinv : ContDiffOn ℝ ∞ (Function.invFun β) (Iio 1 ∩ range β) :=
    (MonotoneInterpolation.contDiffOn_invFun h.contDiff h.deriv_pos).mono inter_subset_right
  exact (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := X)
    isRealCoord_halfLine (U := Iio 1) (V := Iio 1 ∩ range β) isOpen_Iio
    (isOpen_Iio.inter h.isOpen_range) (φ := β) (ψ := Function.invFun β)
    h.contDiff.contDiffOn hinv
    (fun t ht htJ => ⟨⟨h.lt_one ht, mem_range_self t⟩, h.nonneg htJ.1⟩)
    (fun s hs hsJ => by
      have hs1 : s < 1 := hs.1
      have hs0 : (0 : ℝ) ≤ s := hsJ
      have h1 : β (Function.invFun β s) < β 1 := by
        rw [MonotoneInterpolation.apply_invFun hs.2, h.apply_one]; exact hs1
      have h2 : β 0 ≤ β (Function.invFun β s) := by
        rw [MonotoneInterpolation.apply_invFun hs.2, h.apply_zero]; exact hs0
      have h3 : Function.invFun β s < 1 := h.strictMono.lt_iff_lt.1 h1
      exact ⟨h3, h.strictMono.le_iff_le.1 h2, le_of_lt h3⟩)
    (fun t _ _ => h.invFun_apply t) (fun s hs _ => MonotoneInterpolation.apply_invFun hs.2) hq

/-- The map `(u, x) ↦ (1 - β u, x)` from `[0, 1] × X` to `[0, ∞) × X` induced by a cylinder
reparametrisation is a local diffeomorphism at every point with `0 < u`. -/
theorem isLocalDiffeomorphAt_prod_one_sub {q : Icc (0 : ℝ) 1 × X} (hq : 0 < (q.1 : ℝ)) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod I) ((𝓡∂ 1).prod I) ∞
      (fun p : Icc (0 : ℝ) 1 × X => (halfLineMk (1 - β p.1), p.2)) q := by
  have hcont : Continuous fun s : ℝ => 1 - s := by fun_prop
  have hVopen : IsOpen (Iio (1 : ℝ) ∩ (fun s : ℝ => 1 - s) ⁻¹' range β) :=
    isOpen_Iio.inter (h.isOpen_range.preimage hcont)
  have hinv : ContDiffOn ℝ ∞ (fun s : ℝ => Function.invFun β (1 - s))
      (Iio (1 : ℝ) ∩ (fun s : ℝ => 1 - s) ⁻¹' range β) := by
    have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => 1 - s)
        (Iio (1 : ℝ) ∩ (fun s : ℝ => 1 - s) ⁻¹' range β) := by fun_prop
    exact (MonotoneInterpolation.contDiffOn_invFun h.contDiff h.deriv_pos).comp h1
      fun s hs => hs.2
  have hφ : ContDiffOn ℝ ∞ (fun u : ℝ => 1 - β u) (Ioi 0) :=
    (contDiff_const.sub h.contDiff).contDiffOn
  exact (isRealCoord_Icc (a := 0) (b := 1)).isLocalDiffeomorphAt_prod (I := I) (N := X)
    isRealCoord_halfLine (U := Ioi 0) (V := Iio (1 : ℝ) ∩ (fun s : ℝ => 1 - s) ⁻¹' range β)
    isOpen_Ioi hVopen (φ := fun u => 1 - β u) (ψ := fun s => Function.invFun β (1 - s))
    hφ hinv
    (fun t ht htJ => by
      have ht0 : (0 : ℝ) < t := ht
      have h1 := h.pos ht0
      have h2 := h.le_one htJ.2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · show 1 - β t < 1
        linarith
      · show 1 - (1 - β t) ∈ range β
        rw [sub_sub_cancel]
        exact mem_range_self t
      · show (0 : ℝ) ≤ 1 - β t
        linarith)
    (fun s hs hsJ => by
      have hs1 : s < 1 := hs.1
      have hs0 : (0 : ℝ) ≤ s := hsJ
      have hr : 1 - s ∈ range β := hs.2
      have h1 : β 0 < β (Function.invFun β (1 - s)) := by
        rw [MonotoneInterpolation.apply_invFun hr, h.apply_zero]; linarith
      have h2 : β (Function.invFun β (1 - s)) ≤ β 1 := by
        rw [MonotoneInterpolation.apply_invFun hr, h.apply_one]; linarith
      have h3 : 0 < Function.invFun β (1 - s) := h.strictMono.lt_iff_lt.1 h1
      exact ⟨h3, le_of_lt h3, h.strictMono.le_iff_le.1 h2⟩)
    (fun t _ _ => by
      show Function.invFun β (1 - (1 - β t)) = t
      rw [sub_sub_cancel, h.invFun_apply])
    (fun s hs _ => by
      show 1 - β (Function.invFun β (1 - s)) = s
      rw [MonotoneInterpolation.apply_invFun hs.2, sub_sub_cancel]) hq

end IsCylinderReparam

end BordismB
