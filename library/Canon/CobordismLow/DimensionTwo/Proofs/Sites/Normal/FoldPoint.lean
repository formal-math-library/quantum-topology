import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Normal.Fold
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# The fold form at a critical point

Let `T₀`, `T₁` be the times of a family in coordinates of its members.  At a critical point of
`T₁` with `dT₀ ≠ 0` and Hessian `H (w, w) ≠ 0` for `w` in the kernel of `dT₀`, there are
coordinates `(X, Y)`, smooth along the fibres both ways, with `(T₀, T₁) = (X, m X + σ Y²)`, the
sign `σ` being that of `H (w, w)`.  The critical point has `Y = 0`, there `m' = 0`, and with
`dT₀ z = 1` the second derivative `m''` is
`(H (z, z) H (w, w) - H (z, w)²) / H (w, w)`.

## Main definitions

* `CobordismLow.DimensionTwo.IsFoldCoordinates`: coordinates in which the times are a fold.

## Main results

* `CobordismLow.DimensionTwo.isFoldCoordinates_trans`: fold charts after straightened times.
* `CobordismLow.DimensionTwo.exists_isFoldCoordinates`
-/

open Canon.Bordism Set Filter
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo

variable {P : Type} [TopologicalSpace P]

/-- Coordinates `Ψ = (X, Y)` on an open set of a family in which the times are
`(X, m X + σ Y²)`, smooth along the fibres both ways, with `m` smooth on an open set `L`. -/
structure IsFoldCoordinates (T₀ T₁ : (ℝ × ℝ) × P → ℝ)
    (Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)) (σ : ℝ) (m : ℝ × P → ℝ)
    (L : Set (ℝ × P)) : Prop where
  /-- The parameter is unchanged. -/
  snd_apply : ∀ q ∈ Ψ.source, (Ψ q).2 = q.2
  /-- The first coordinate is the first time. -/
  fst_apply : ∀ q ∈ Ψ.source, (Ψ q).1.1 = T₀ q
  /-- The coordinates are smooth along the fibres. -/
  smooth : IsSmoothAlongFibres (fun q ↦ (Ψ q).1) Ψ.source
  /-- So are their inverses. -/
  smooth_symm : IsSmoothAlongFibres (fun y ↦ (Ψ.symm y).1) Ψ.target
  /-- The domain of `m` is open. -/
  isOpen : IsOpen L
  /-- It contains the first times with their parameters. -/
  mapsTo : ∀ q ∈ Ψ.source, (T₀ q, q.2) ∈ L
  /-- The function `m` is smooth along the fibres on it. -/
  smooth_value : IsSmoothAlongFibres m L
  /-- The second time is the fold. -/
  eq : ∀ q ∈ Ψ.source, T₁ q = m (T₀ q, q.2) + σ * (Ψ q).1.2 ^ 2

/-- The first derivative of a family read in other coordinates. -/
theorem dirDeriv_comp_coordinates {T : (ℝ × ℝ) × P → ℝ} {U V : Set ((ℝ × ℝ) × P)}
    (hT : IsSmoothAlongFibres T U) {ψ : (ℝ × ℝ) × P → ℝ × ℝ} (hψ : IsSmoothAlongFibres ψ V)
    (hmap : MapsTo (fun y ↦ (ψ y, y.2)) V U) {y : (ℝ × ℝ) × P} (hy : y ∈ V) (v : ℝ × ℝ) :
    dirDeriv (fun y ↦ T (ψ y, y.2)) v y =
      fibreDeriv T (ψ y, y.2) (fibreDeriv ψ y v) := by
  have h := HasFDerivAt.comp (g := fun e ↦ T (e, y.2)) y.1 (hT.hasFDerivAt (hmap hy))
    (hψ.hasFDerivAt hy)
  show fderiv ℝ (fun e ↦ T (ψ (e, y.2), y.2)) y.1 v = _
  exact congrArg (fun f : (ℝ × ℝ) →L[ℝ] ℝ ↦ f v) h.fderiv

/-- At a critical point the second derivative of a family read in other coordinates is the
Hessian on the derivatives of the coordinates. -/
theorem dirDeriv_dirDeriv_comp_coordinates {T : (ℝ × ℝ) × P → ℝ} {U V : Set ((ℝ × ℝ) × P)}
    (hU : IsOpen U) (hT : IsSmoothAlongFibres T U) (hV : IsOpen V)
    {ψ : (ℝ × ℝ) × P → ℝ × ℝ} (hψ : IsSmoothAlongFibres ψ V)
    (hmap : MapsTo (fun y ↦ (ψ y, y.2)) V U) {y : (ℝ × ℝ) × P} (hy : y ∈ V)
    (hc : fibreDeriv T (ψ y, y.2) = 0) (v w : ℝ × ℝ) :
    dirDeriv (dirDeriv (fun y ↦ T (ψ y, y.2)) v) w y =
      fibreDeriv (fibreDeriv T) (ψ y, y.2) (fibreDeriv ψ y w) (fibreDeriv ψ y v) := by
  have h₁ : HasFDerivAt (fun e ↦ fibreDeriv T (ψ (e, y.2), y.2))
      ((fibreDeriv (fibreDeriv T) (ψ y, y.2)).comp (fibreDeriv ψ y)) y.1 :=
    HasFDerivAt.comp (g := fun e ↦ fibreDeriv T (e, y.2)) y.1
      ((hT.fibreDeriv hU).hasFDerivAt (hmap hy)) (hψ.hasFDerivAt hy)
  have h₂ := h₁.clm_apply (((hψ.fibreDeriv hV).hasFDerivAt hy).clm_apply
    (hasFDerivAt_const v y.1))
  have he : (fun e ↦ dirDeriv (fun y ↦ T (ψ y, y.2)) v (e, y.2)) =ᶠ[𝓝 y.1]
      fun e ↦ fibreDeriv T (ψ (e, y.2), y.2) (fibreDeriv ψ (e, y.2) v) :=
    eventually_of_mem ((hV.preimage (Continuous.prodMk_left y.2)).mem_nhds hy) fun e he ↦
      dirDeriv_comp_coordinates hT hψ hmap he v
  show fderiv ℝ (fun e ↦ dirDeriv (fun y ↦ T (ψ y, y.2)) v (e, y.2)) y.1 w = _
  rw [he.fderiv_eq, h₂.fderiv]
  simp [hc]

/-- A linear form which is not zero, and a perpendicular to a vector of its kernel, are
coordinates of the plane. -/
theorem injective_prod_of_mem_ker (f : (ℝ × ℝ) →L[ℝ] ℝ) (hf : f ≠ 0) {w : ℝ × ℝ} (hw : w ≠ 0)
    (hfw : f w = 0) : Function.Injective (f.prod
      (w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ)) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hlin : ∀ u : ℝ × ℝ, f u = u.1 * f (1, 0) + u.2 * f (0, 1) := fun u ↦ by
    rw [← smul_eq_mul, ← smul_eq_mul, ← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hv
  replace h₁ : f v = 0 := h₁
  replace h₂ : w.1 * v.1 + w.2 * v.2 = 0 := by simpa using h₂
  rw [hlin] at h₁ hfw
  have hwpos : 0 < w.1 ^ 2 + w.2 ^ 2 := by
    rcases eq_or_ne w.1 0 with e | e
    · have : w.2 ≠ 0 := fun e' ↦ hw (Prod.ext e e')
      positivity
    · positivity
  have hd : (v.1 * w.2 - v.2 * w.1) * f (1, 0) = 0 ∧ (v.1 * w.2 - v.2 * w.1) * f (0, 1) = 0 :=
    ⟨by linear_combination w.2 * h₁ - v.2 * hfw, by linear_combination v.1 * hfw - w.1 * h₁⟩
  have hdet : v.1 * w.2 - v.2 * w.1 = 0 := by
    by_contra hne
    refine hf (ContinuousLinearMap.ext fun u ↦ ?_)
    rw [hlin, (mul_eq_zero.1 hd.1).resolve_left hne, (mul_eq_zero.1 hd.2).resolve_left hne]
    simp
  refine Prod.ext ((mul_eq_zero.1 (?_ : v.1 * (w.1 ^ 2 + w.2 ^ 2) = 0)).resolve_right hwpos.ne')
    ((mul_eq_zero.1 (?_ : v.2 * (w.1 ^ 2 + w.2 ^ 2) = 0)).resolve_right hwpos.ne')
  · linear_combination w.1 * h₂ + w.2 * hdet
  · linear_combination w.2 * h₂ - w.1 * hdet

/-- The first time and a linear form injective with its derivative at a point are coordinates
near it, smooth along the fibres both ways; at the point the derivative of the inverse is
inverted by the pair of derivatives. -/
theorem exists_coordinates_of_injective {T₀ : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)}
    (hU : IsOpen U) (h₀ : IsSmoothAlongFibres T₀ U) {q₀ : (ℝ × ℝ) × P} (hq₀ : q₀ ∈ U)
    (ℓ : (ℝ × ℝ) →L[ℝ] ℝ) (hinj : Function.Injective ((fibreDeriv T₀ q₀).prod ℓ)) :
    ∃ Θ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P), q₀ ∈ Θ.source ∧ Θ.source ⊆ U ∧
      (∀ q ∈ Θ.source, Θ q = ((T₀ q, ℓ q.1), q.2)) ∧
      IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, ℓ q.1)) U ∧
      IsSmoothAlongFibres (fun y ↦ (Θ.symm y).1) Θ.target ∧
      (∀ y ∈ Θ.target, Θ.symm y = ((Θ.symm y).1, y.2)) ∧
      ∀ v, (fibreDeriv T₀ q₀).prod ℓ (fibreDeriv (fun y ↦ (Θ.symm y).1) (Θ q₀) v) = v := by
  have hh : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, ℓ q.1)) U :=
    h₀.prodMk (IsSmoothAlongFibres.of_contDiff (g := ℓ) ℓ.contDiff)
  let A := (LinearMap.linearEquivOfInjective ((fibreDeriv T₀ q₀).prod ℓ).toLinearMap hinj
    rfl).toContinuousLinearEquiv
  have hdh : fibreDeriv (fun q : (ℝ × ℝ) × P ↦ (T₀ q, ℓ q.1)) q₀ = (fibreDeriv T₀ q₀).prod ℓ :=
    ((h₀.hasFDerivAt hq₀).prodMk ℓ.hasFDerivAt).fderiv
  obtain ⟨Θ, hqΘ, hΘU, hΘ, hΘinv⟩ := hh.exists_openPartialHomeomorph hU hq₀ A
    ((show (A : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) = (fibreDeriv T₀ q₀).prod ℓ from rfl).trans hdh.symm)
  have hsnd : ∀ y ∈ Θ.target, Θ.symm y = ((Θ.symm y).1, y.2) := fun y hy ↦ Prod.ext rfl (by
    have e := hΘ _ (Θ.map_target hy)
    rw [Θ.right_inv hy] at e
    exact (congrArg Prod.snd e).symm)
  refine ⟨Θ, hqΘ, hΘU, hΘ, hh, hΘinv, hsnd, fun v ↦ ?_⟩
  have hy₀ : Θ q₀ ∈ Θ.target := Θ.map_source hqΘ
  have hψ₀ : ((Θ.symm (Θ q₀)).1, (Θ q₀).2) = q₀ := (hsnd _ hy₀).symm.trans (Θ.left_inv hqΘ)
  have hcomp : HasFDerivAt
      (fun e ↦ (T₀ ((Θ.symm (e, (Θ q₀).2)).1, (Θ q₀).2), ℓ (Θ.symm (e, (Θ q₀).2)).1))
      (((fibreDeriv T₀ q₀).prod ℓ).comp (fibreDeriv (fun y ↦ (Θ.symm y).1) (Θ q₀)))
      (Θ q₀).1 := by
    refine HasFDerivAt.comp (g := fun e ↦ (T₀ (e, (Θ q₀).2), ℓ e)) (Θ q₀).1 ?_
      (hΘinv.hasFDerivAt hy₀)
    show HasFDerivAt _ _ (Θ.symm (Θ q₀)).1
    rw [show (Θ.symm (Θ q₀)).1 = q₀.1 from (congrArg Prod.fst hψ₀ :),
      show (Θ q₀).2 = q₀.2 from (congrArg Prod.snd hψ₀ :)]
    exact (h₀.hasFDerivAt hq₀).prodMk ℓ.hasFDerivAt
  have hid : HasFDerivAt
      (fun e ↦ (T₀ ((Θ.symm (e, (Θ q₀).2)).1, (Θ q₀).2), ℓ (Θ.symm (e, (Θ q₀).2)).1))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (Θ q₀).1 := by
    refine (hasFDerivAt_id (Θ q₀).1).congr_of_eventuallyEq (eventually_of_mem
      ((Θ.open_target.preimage (Continuous.prodMk_left (Θ q₀).2)).mem_nhds hy₀) fun e he ↦ ?_)
    have e₁ := hΘ _ (Θ.map_target he)
    rw [Θ.right_inv he, hsnd _ he] at e₁
    exact (congrArg Prod.fst e₁).symm
  exact DFunLike.congr_fun (hcomp.unique hid) v

/-- Coordinates in which the first time is a coordinate, followed by a fold chart of the second
time read in them, are fold coordinates. -/
theorem isFoldCoordinates_trans {T₀ T₁ : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)}
    {ℓ : (ℝ × ℝ) →L[ℝ] ℝ} {Θ Φ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)}
    (hΘU : Θ.source ⊆ U) (hΘ : ∀ q ∈ Θ.source, Θ q = ((T₀ q, ℓ q.1), q.2))
    (hh : IsSmoothAlongFibres (fun q : (ℝ × ℝ) × P ↦ (T₀ q, ℓ q.1)) U)
    (hΘinv : IsSmoothAlongFibres (fun y ↦ (Θ.symm y).1) Θ.target)
    (hψsnd : ∀ y ∈ Θ.target, Θ.symm y = ((Θ.symm y).1, y.2)) {G : (ℝ × ℝ) × P → ℝ}
    (hG : ∀ y, G y = T₁ ((Θ.symm y).1, y.2)) {V : Set ((ℝ × ℝ) × P)} {σ : ℝ}
    (hfold : IsFoldFamily G V σ) (hΦs : Φ.source = V)
    (hΦ : ∀ q, Φ q = ((q.1.1, IsFoldFamily.foldCoord G V σ q), q.2))
    (hΦinv : IsSmoothAlongFibres (fun y ↦ (Φ.symm y).1) Φ.target) :
    IsFoldCoordinates T₀ T₁ (Θ.trans Φ) σ (IsFoldFamily.foldValue G V) (IsFoldFamily.lines V) := by
  obtain ⟨hL, -⟩ := hfold.isSmoothAlongFibres_foldPoint
  have hsrc : ∀ q : (ℝ × ℝ) × P, q ∈ (Θ.trans Φ).source ↔ q ∈ Θ.source ∧ Θ q ∈ V := fun q ↦ by
    simp [hΦs]
  have hX : ∀ q ∈ Θ.source, (Θ q).1.1 = T₀ q ∧ (Θ q).2 = q.2 := fun q hq ↦ by
    rw [hΘ q hq]; exact ⟨rfl, rfl⟩
  refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, ?_, ?_, hL, fun q hq ↦ ?_,
    hfold.isSmoothAlongFibres_foldValue, fun q hq ↦ ?_⟩
  · show (Φ (Θ q)).2 = q.2
    rw [hΦ]; exact (hX q ((hsrc q).1 hq).1).2
  · show (Φ (Θ q)).1.1 = T₀ q
    rw [hΦ]; exact (hX q ((hsrc q).1 hq).1).1
  · refine (hfold.isSmoothAlongFibres_foldChart_comp (Θ.trans Φ).open_source
      (hh.mono fun q hq ↦ hΘU ((hsrc q).1 hq).1) fun q hq ↦ ?_).congr (Θ.trans Φ).open_source
        fun q hq ↦ ?_
    · have := ((hsrc q).1 hq).2
      rwa [hΘ q ((hsrc q).1 hq).1] at this
    · show (Φ (Θ q)).1 = _
      rw [hΦ, hΘ q ((hsrc q).1 hq).1]
  · exact isSmoothAlongFibres_symm_comp (Φ := Φ) Θ.open_target hΘinv hΦinv (fun q ↦ by rw [hΦ])
      (Θ.trans Φ).open_target (fun y hy ↦ hy.1) fun y hy ↦ hy.2
  · obtain ⟨hq', hv⟩ := (hsrc q).1 hq
    exact ⟨Θ q, hv, Prod.ext (hX q hq').1 (hX q hq').2⟩
  · obtain ⟨hq', hv⟩ := (hsrc q).1 hq
    have e := hfold.eq_foldValue_add hv
    rw [(hX q hq').1, (hX q hq').2] at e
    show T₁ q = _ + σ * (Φ (Θ q)).1.2 ^ 2
    rw [hΦ, ← e]
    rw [hG, ← hψsnd _ (Θ.map_source hq'), Θ.left_inv hq']

/-- A symmetric form on a basis `u₁, u₂` read from `w = c u₂` and `z = u₁ + t w`: the quotient of
the determinant by `Q (w, w)` depends on neither `c` nor `t`. -/
theorem det_div_eq_of_shear (Q : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ) {u₁ u₂ z w : ℝ × ℝ}
    (hsym : Q u₁ u₂ = Q u₂ u₁) {c t : ℝ} (hc : c ≠ 0) (hQ : Q u₂ u₂ ≠ 0) (hw : w = c • u₂)
    (hz : z = u₁ + t • w) :
    (Q z z * Q w w - Q z w ^ 2) / Q w w = (Q u₁ u₁ * Q u₂ u₂ - Q u₁ u₂ ^ 2) / Q u₂ u₂ := by
  rw [hz, hw]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  rw [hsym]
  field_simp
  ring

/-- Vectors whose images are a multiple of the second unit vector and one with first entry one,
read from the preimages of the unit vectors. -/
theorem eq_shear_of_map_eq (A : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ) {c : ℝ} (hc : c ≠ 0) {z w : ℝ × ℝ}
    (hw : A w = c • ((0 : ℝ), (1 : ℝ))) (hz : (A z).1 = 1) :
    w = c • A.symm (0, 1) ∧ z = A.symm (1, 0) + ((A z).2 / c) • w := by
  refine ⟨by rw [← map_smul, ← hw, A.symm_apply_apply], A.injective ?_⟩
  rw [map_add, A.apply_symm_apply, map_smul, hw]
  ext <;> simp [hz, div_mul_cancel₀ _ hc]

/-- **The fold form at a critical point.** -/
theorem exists_isFoldCoordinates {T₀ T₁ : (ℝ × ℝ) × P → ℝ} {U : Set ((ℝ × ℝ) × P)} (hU : IsOpen U)
    (h₀ : IsSmoothAlongFibres T₀ U) (h₁ : IsSmoothAlongFibres T₁ U) {q₀ : (ℝ × ℝ) × P}
    (hq₀ : q₀ ∈ U) (hc : fibreDeriv T₁ q₀ = 0) {z w : ℝ × ℝ} (hz : fibreDeriv T₀ q₀ z = 1)
    (hw : fibreDeriv T₀ q₀ w = 0) (hww : fibreDeriv (fibreDeriv T₁) q₀ w w ≠ 0) :
    ∃ (Ψ : OpenPartialHomeomorph ((ℝ × ℝ) × P) ((ℝ × ℝ) × P)) (σ : ℝ) (m : ℝ × P → ℝ)
      (L : Set (ℝ × P)), q₀ ∈ Ψ.source ∧ Ψ.source ⊆ U ∧ IsFoldCoordinates T₀ T₁ Ψ σ m L ∧
        (σ = 1 ∨ σ = -1) ∧ 0 < σ * fibreDeriv (fibreDeriv T₁) q₀ w w ∧ (Ψ q₀).1.2 = 0 ∧
        HasDerivAt (fun X ↦ m (X, q₀.2)) 0 (T₀ q₀) ∧
        HasDerivAt (deriv fun X ↦ m (X, q₀.2))
          ((fibreDeriv (fibreDeriv T₁) q₀ z z * fibreDeriv (fibreDeriv T₁) q₀ w w -
            fibreDeriv (fibreDeriv T₁) q₀ z w ^ 2) / fibreDeriv (fibreDeriv T₁) q₀ w w)
          (T₀ q₀) := by
  have hw₀ : w ≠ 0 := fun e ↦ hww (by simp [e])
  have hf : fibreDeriv T₀ q₀ ≠ 0 := fun e ↦ by simp [e] at hz
  -- the first time and a perpendicular coordinate
  let ℓ : (ℝ × ℝ) →L[ℝ] ℝ :=
    w.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + w.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hinj := injective_prod_of_mem_ker _ hf hw₀ hw
  let A := (LinearMap.linearEquivOfInjective ((fibreDeriv T₀ q₀).prod ℓ).toLinearMap hinj
    rfl).toContinuousLinearEquiv
  obtain ⟨Θ, hqΘ, hΘU, hΘ, hh, hΘinv, hψsnd, hA⟩ :=
    exists_coordinates_of_injective hU h₀ hq₀ ℓ hinj
  set y₀ := Θ q₀
  have hy₀ : y₀ = ((T₀ q₀, ℓ q₀.1), q₀.2) := hΘ q₀ hqΘ
  have hy₀t : y₀ ∈ Θ.target := Θ.map_source hqΘ
  set ψ : (ℝ × ℝ) × P → ℝ × ℝ := fun y ↦ (Θ.symm y).1
  have hψmap : MapsTo (fun y ↦ (ψ y, y.2)) Θ.target U := fun y hy ↦ by
    show (ψ y, y.2) ∈ U
    rw [← hψsnd y hy]
    exact hΘU (Θ.map_target hy)
  have hψ₀ : (ψ y₀, y₀.2) = q₀ := (hψsnd y₀ hy₀t).symm.trans (Θ.left_inv hqΘ)
  have hfst : fibreDeriv ψ y₀ = (A.symm : (ℝ × ℝ) →L[ℝ] ℝ × ℝ) :=
    ContinuousLinearMap.ext fun v ↦ A.injective ((hA v).trans (A.apply_symm_apply v).symm)
  -- the family in the new coordinates
  set G : (ℝ × ℝ) × P → ℝ := fun y ↦ T₁ (ψ y, y.2)
  have hG : IsSmoothAlongFibres G Θ.target := h₁.comp hΘinv Θ.open_target hU hψmap
  have hG₁ : ∀ v, dirDeriv G v y₀ = 0 := fun v ↦ by
    rw [dirDeriv_comp_coordinates h₁ hΘinv hψmap hy₀t v, hψ₀, hc]
    rfl
  have hG₂ : ∀ u v, dirDeriv (dirDeriv G u) v y₀ =
      fibreDeriv (fibreDeriv T₁) q₀ (A.symm v) (A.symm u) := fun u v ↦ by
    rw [dirDeriv_dirDeriv_comp_coordinates hU h₁ Θ.open_target hΘinv hψmap hy₀t
      (hψ₀.symm ▸ hc) u v, hψ₀, hfst]
    rfl
  -- the preimages of the unit vectors against the given ones
  set c := w.1 * w.1 + w.2 * w.2
  have hAw : A w = c • ((0 : ℝ), (1 : ℝ)) := by
    show (fibreDeriv T₀ q₀ w, ℓ w) = _
    simp [hw, ℓ, c]
  have hcne : c ≠ 0 := fun e ↦ hw₀ (A.injective (by rw [hAw, e, zero_smul, map_zero]))
  obtain ⟨hw', hz'⟩ := eq_shear_of_map_eq A hcne hAw (z := z) hz
  have hsym : ∀ u v, fibreDeriv (fibreDeriv T₁) q₀ u v = fibreDeriv (fibreDeriv T₁) q₀ v u :=
    fun u v ↦ (ContDiffAt.isSymmSndFDerivAt (h₁.1 q₀ hq₀) (by simp; decide)).eq u v
  set Q := fibreDeriv (fibreDeriv T₁) q₀
  have hQyy : Q w w = c ^ 2 * dirDeriv (dirDeriv G (0, 1)) (0, 1) y₀ := by
    rw [hG₂, hw']
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hyy : dirDeriv (dirDeriv G (0, 1)) (0, 1) y₀ ≠ 0 := fun e ↦ hww (by rw [hQyy, e, mul_zero])
  obtain ⟨V, σ, hyV, hVT, hfold⟩ :=
    exists_isFoldFamily Θ.open_target hG hy₀t (hG₁ _) hyy
  have : Nonempty ((ℝ × ℝ) × P) := ⟨q₀⟩
  obtain ⟨Φ, hΦs, hΦ, hΦinv, -⟩ := hfold.exists_foldChart
  obtain ⟨hL, -⟩ := hfold.isSmoothAlongFibres_foldPoint
  have hsrc : ∀ q : (ℝ × ℝ) × P, q ∈ (Θ.trans Φ).source ↔ q ∈ Θ.source ∧ Θ q ∈ V := fun q ↦ by
    simp [hΦs]
  have heta : IsFoldFamily.foldPoint G V (y₀.1.1, y₀.2) = y₀.1.2 :=
    (hfold.eq_foldPoint (X := y₀.1.1) (y := y₀.1.2) (p := y₀.2) hyV (hG₁ _)).symm
  have hline : (y₀.1.1, y₀.2) ∈ IsFoldFamily.lines V := ⟨y₀, hyV, rfl⟩
  refine ⟨Θ.trans Φ, σ, IsFoldFamily.foldValue G V, IsFoldFamily.lines V,
    (hsrc q₀).2 ⟨hqΘ, hyV⟩, fun q hq ↦ hΘU ((hsrc q).1 hq).1, ?_, hfold.sign, ?_, ?_, ?_, ?_⟩
  · exact isFoldCoordinates_trans hΘU hΘ hh hΘinv hψsnd (fun _ ↦ rfl) hfold hΦs hΦ hΦinv
  · rw [hQyy, mul_left_comm]
    exact mul_pos (by positivity) (hfold.curved y₀ hyV)
  · show (Φ (Θ q₀)).1.2 = 0
    rw [hΦ]
    show (y₀.1.2 - IsFoldFamily.foldPoint G V (y₀.1.1, y₀.2)) * _ = 0
    rw [heta, sub_self, zero_mul]
  · have e := hfold.hasDerivAt_foldValue hline
    rw [IsFoldFamily.foldSlope, heta, hG₁, hy₀] at e
    exact e
  · have hmem : (T₀ q₀, q₀.2) ∈ IsFoldFamily.lines V := by rwa [hy₀] at hline
    have e := hfold.hasDerivAt_deriv_foldValue hmem
    refine e.congr_deriv ?_
    rw [show ((T₀ q₀, IsFoldFamily.foldPoint G V (T₀ q₀, q₀.2)), q₀.2) = y₀ from by
      rw [hy₀] at heta ⊢
      rw [heta], IsFoldFamily.foldCurvature, hG₂, hG₂, hG₂]
    rw [hG₂] at hyy
    exact (det_div_eq_of_shear Q (hsym _ _) hcne hyy hw' hz').symm

end CobordismLow.DimensionTwo
