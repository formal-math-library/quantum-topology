/-
Admissible data with smooth straight tetrahedra.
-/
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.JacobianDegree
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.Existence
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.SignCoherence
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Smooth straight data

The lifted tetrahedra of the admissible data of a system of sites are the rays of the
combinations of the centres. In coordinates they extend to smooth maps of open sets of weights,
and on the open tetrahedron their Jacobian determinants have the signs of the tetrahedra: the
differential of the point of a ray vanishes only along the ray, and the centres of a tetrahedron
are independent.

## Main results

* `Hyperbolic.rayCoords`: the coordinates of the point of a ray of the future cone.
* `Hyperbolic.AdmissibleData.IsSmooth`: the lifts extend smoothly, positively for the signs.
* `Hyperbolic.CompleteStructure.exists_smoothData`: such data exist.
-/

noncomputable section

open Set Topology Filter TopManifold FiniteTypeFoundations.LocalDegree Hyperbolic.SiteCells
  Hyperbolic.SiteCells.Sites
open Hyperbolic.UpperHalfSpace (coords)
open scoped MatrixGroups ContDiff

namespace Hyperbolic

/-- The coordinates of the point on the ray of a vector of the future cone. -/
def rayCoords (x : Space) : ℂ × ℝ := (x.2.1⁻¹ • x.2.2, √(quad x) / x.2.1)

/-- The determinant is smooth. -/
theorem contDiff_quad : ContDiff ℝ ∞ quad := by
  have : quad = fun x : Space => x.1 * x.2.1 - ((x.2.2).re * (x.2.2).re + (x.2.2).im * (x.2.2).im) :=
    funext fun x => by simp [quad, Complex.normSq_apply]
  rw [this]
  have hre : ContDiff ℝ ∞ fun x : Space => (x.2.2).re :=
    Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  have him : ContDiff ℝ ∞ fun x : Space => (x.2.2).im :=
    Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)
  exact (contDiff_fst.mul (contDiff_fst.comp contDiff_snd)).sub ((hre.mul hre).add (him.mul him))

/-- The coordinates of the point of a ray are smooth on the future cone. -/
theorem contDiffAt_rayCoords {x : Space} (hx : x ∈ future) : ContDiffAt ℝ ∞ rayCoords x := by
  have hb : ContDiffAt ℝ ∞ (fun y : Space => y.2.1) x :=
    (contDiff_fst.comp contDiff_snd).contDiffAt
  have hb0 := (snd_pos_of_mem_future hx).ne'
  exact ((hb.inv hb0).smul (contDiff_snd.comp contDiff_snd).contDiffAt).prodMk
    ((contDiff_quad.contDiffAt.sqrt hx.2.ne').div hb hb0)

/-- The coordinates of the point of a ray. -/
theorem rayCoords_eq_coords {x : Space} (hx : x ∈ future) :
    rayCoords x = coords (rayPoint x hx) := by
  have hs := Real.sqrt_pos.2 hx.2
  have ht := (rayPoint x hx).t_pos
  have h := smul_ofPoint_rayPoint hx
  conv_lhs => rw [← h]
  simp only [rayCoords, SiteCells.ofPoint, quad_smul, Prod.smul_snd, Prod.smul_fst, smul_eq_mul]
  refine Prod.ext ?_ ?_
  · show _ = (rayPoint x hx).z
    have : ((√(quad x) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
    have : ((rayPoint x hx).t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    simp only [Complex.real_smul]
    push_cast
    field_simp
  · show _ = (rayPoint x hx).t
    have hq := quad_ofPoint (rayPoint x hx)
    rw [SiteCells.ofPoint] at hq
    rw [hq, mul_one, Real.sqrt_sq hs.le]
    field_simp

/-- The coordinates of the point of a ray depend on the ray only. -/
theorem rayCoords_smul {s : ℝ} (hs : 0 < s) (x : Space) : rayCoords (s • x) = rayCoords x := by
  simp only [rayCoords, quad_smul, Prod.smul_snd, Prod.smul_fst, smul_eq_mul, smul_smul,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  rw [mul_div_mul_left _ _ hs.ne', mul_inv_rev, mul_assoc, inv_mul_cancel₀ hs.ne', mul_one]

/-- **The differential of the point of a ray vanishes only along the ray.** -/
theorem exists_eq_smul_of_fderiv_rayCoords_eq_zero {x w : Space} (hx : x ∈ future)
    (h : fderiv ℝ rayCoords x w = 0) : ∃ c : ℝ, w = c • x := by
  set y := rayCoords x
  -- a left inverse of the determinant together with the coordinates
  let Ψ : ℝ × ℂ × ℝ → Space := fun v => √v.1 •
    (((v.2.1.re * v.2.1.re + v.2.1.im * v.2.1.im + v.2.2 ^ 2) / v.2.2, 1 / v.2.2,
      v.2.2⁻¹ • v.2.1) : Space)
  set Φ : Space → ℝ × ℂ × ℝ := fun v => (quad v, rayCoords v)
  have hleft : ∀ v ∈ future, Ψ (Φ v) = v := fun v hv => by
    conv_rhs => rw [← smul_ofPoint_rayPoint hv]
    simp only [Ψ, Φ, rayCoords_eq_coords hv, UpperHalfSpace.coords, SiteCells.ofPoint,
      Complex.normSq_apply, Complex.real_smul, Complex.ofReal_inv, div_eq_inv_mul]
  have hy : 0 < y.2 := by
    show 0 < (rayCoords x).2
    rw [rayCoords_eq_coords hx]
    exact (rayPoint x hx).t_pos
  have hΨ : DifferentiableAt ℝ Ψ (Φ x) := by
    have hq : quad x ≠ 0 := hx.2.ne'
    have hy' : (Φ x).2.2 ≠ 0 := hy.ne'
    fun_prop (disch := assumption)
  have hΦ : HasFDerivAt Φ ((fderiv ℝ quad x).prod (fderiv ℝ rayCoords x)) x :=
    ((contDiff_quad.differentiable (by norm_num)).differentiableAt.hasFDerivAt).prodMk
      ((contDiffAt_rayCoords hx).differentiableAt (by norm_num)).hasFDerivAt
  have hid : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_future.mem_nhds hx) hleft)
  have hw := DFunLike.congr_fun ((hΨ.hasFDerivAt.comp x hΦ).unique hid) w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, h,
    ContinuousLinearMap.id_apply] at hw
  -- along the determinant the left inverse stays on the ray
  let o : Space := Ψ (1, y)
  have hline : HasFDerivAt (fun s : ℝ => Ψ (s, y))
      ((fderiv ℝ Ψ (Φ x)).comp (ContinuousLinearMap.inl ℝ ℝ (ℂ × ℝ))) (quad x) := by
    refine HasFDerivAt.comp (g := Ψ) (f := fun s : ℝ => (s, y)) (quad x) hΨ.hasFDerivAt ?_
    exact ((hasFDerivAt_id (quad x)).prodMk (hasFDerivAt_const y _)).congr_fderiv
      (by ext <;> simp)
  have hline' : HasFDerivAt (fun s : ℝ => Ψ (s, y))
      (((1 / (2 * √(quad x)) : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight o) (quad x) :=
    (((hasFDerivAt_id (quad x)).sqrt hx.2.ne').smul_const o).congr_of_eventuallyEq
      (Eventually.of_forall fun s => by simp [o, Ψ])
  have hd := DFunLike.congr_fun (hline.unique hline') (fderiv ℝ quad x w)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.smulRight_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul] at hd
  have ho : x = √(quad x) • o := by
    conv_lhs => rw [← hleft x hx]
    simp [o, Ψ, Φ, y]
  refine ⟨1 / (2 * √(quad x)) * fderiv ℝ quad x w / √(quad x), ?_⟩
  refine hw.symm.trans (hd.trans ?_)
  rw [(eq_inv_smul_iff₀ (Real.sqrt_pos.2 hx.2).ne').2 ho.symm, smul_smul,
    ← div_eq_mul_inv]

/-- The barycentric coordinates as an affine map: their linear part. -/
def baryLinear : E3 →L[ℝ] Fin 4 → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Fin.cons (-∑ k, v k) fun k => v k
      map_add' := fun v w => by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [Finset.sum_add_distrib, add_comm]
      map_smul' := fun c v => by
        ext j
        refine Fin.cases ?_ (fun k => ?_) j <;> simp [← Finset.mul_sum] }

/-- The linear part, applied. -/
theorem baryLinear_apply (v : E3) : baryLinear v = Fin.cons (-∑ k, v k) fun k => v k := rfl

/-- The barycentric coordinates have the linear part as derivative. -/
theorem hasFDerivAt_bary (u : E3) : HasFDerivAt bary baryLinear u := by
  have h : bary = fun v => baryLinear v + (Pi.single 0 1 : Fin 4 → ℝ) := by
    funext v j
    refine Fin.cases ?_ (fun k => ?_) j <;> simp [bary, baryLinear_apply]
    ring
  rw [h]
  exact baryLinear.hasFDerivAt.add_const _

/-- The coordinates `(z, t)` as coordinates of `ℝ³`. -/
def spaceCoords : (ℂ × ℝ) ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y : ℂ × ℝ => (WithLp.toLp 2 ![y.1.re, y.1.im, y.2] : E3)
      invFun := fun v : E3 => ((⟨v 0, v 1⟩ : ℂ), v 2)
      map_add' := fun y z => by ext i; fin_cases i <;> simp
      map_smul' := fun (c : ℝ) y => by ext i; fin_cases i <;> simp
      left_inv := fun y => by simp
      right_inv := fun v => by ext i; fin_cases i <;> simp }

/-- The two coordinate systems of hyperbolic space. -/
theorem spaceCoords_coords (p : UpperHalfSpace) : spaceCoords (coords p) = p.coordinates := rfl

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {k : ℕ} {m l : Fin k → S.Γ}
  {g : Fin k → SL(2, ℂ)} {a b : Fin k → ℂ}

/-- The maps `Λ`, defined on open sets `Ω` of weights, extend the lifts of admissible data
smoothly in coordinates, and on the open tetrahedron their Jacobian has the sign of the
tetrahedron. -/
structure AdmissibleData.IsSmooth (hΓ : S.IsOriented) (h : S.IsCuspCoordinates m l g a b)
    (D : AdmissibleData S.Γ) (Ω : Fin D.gluing.numTet → Set (Fin 4 → ℝ))
    (Λ : Fin D.gluing.numTet → (Fin 4 → ℝ) → ℂ × ℝ) : Prop where
  /-- The sets of weights are open. -/
  isOpen : ∀ t, IsOpen (Ω t)
  /-- The maps are smooth. -/
  contDiffOn : ∀ t, ContDiffOn ℝ ∞ (Λ t) (Ω t)
  /-- Their values lie in hyperbolic space. -/
  pos : ∀ t, ∀ y ∈ Ω t, 0 < (Λ t y).2
  /-- They extend the lifts of the closed tetrahedra. -/
  eq_lift : ∀ t (x : stdSimplex ℝ (Fin 4)) p,
    h.closedLift hΓ D.homeo.continuous D.idealization t x = CuspidalHalfSpace.ofPoint p →
      x.1 ∈ Ω t ∧ Λ t x.1 = coords p
  /-- The lifts are immersions of the open tetrahedra, positive for the signs. -/
  exists_fderiv : ∀ t, ∀ u ∈ openSimplex, ∃ L : E3 →L[ℝ] E3,
    HasFDerivAt (D.coordLift t) L u ∧ 0 < (D.sign t : ℝ) * L.det

/-- The coordinates of a point of the realisation of a tetrahedron of sites. -/
theorem rayCoords_comb_eq {ι : Type*} [MulAction S.Γ ι] {T : Sites ι} {ρ : T.Action S.Γ}
    (hM : ρ.IsModelOf) {C : T.Centres} {U : T.Tetrahedron} {x : stdSimplex ℝ (Fin 4)}
    {p : UpperHalfSpace} (hp : hM.toCuspidal (ρ.realise C U x) = CuspidalHalfSpace.ofPoint p) :
    x.1 ∈ U.comb C ⁻¹' future ∧ rayCoords (U.comb C x.1) = coords p := by
  have hp' : hM.toCuspidalFun (ρ.realiseFun C U x) = CuspidalHalfSpace.ofPoint p := hp
  by_cases hf : U.comb C x ∈ future
  · refine ⟨hf, ?_⟩
    rw [Action.realiseFun_of_mem hf] at hp'
    rw [← show rayPoint _ (ρ.normalise _ hf).vec_mem_future = p from Sum.inl_injective hp',
      ← rayCoords_eq_coords, Action.vec_normalise,
      rayCoords_smul (inv_pos.2 (Real.sqrt_pos.2 hf.2))]
    rfl
  · rw [Action.realiseFun, dif_neg hf] at hp'
    exact (Sum.inr_ne_inl hp').elim

/-- **A lift that is the realisation of a tetrahedron of sites is smooth**, an immersion whose
Jacobian has the sign of the tetrahedron. -/
theorem exists_fderiv_of_lift_eq_realise (D : AdmissibleData S.Γ)
    (t : Fin D.gluing.numTet) {ι : Type*} [MulAction S.Γ ι] {T : Sites ι}
    {ρ : T.Action S.Γ} (hM : ρ.IsModelOf) (C : T.Centres) (U : T.Tetrahedron)
    (hU : ∀ x, (∀ i, x ≠ stdSimplex.vertex i) →
      CuspidalHalfSpace.ofPoint (D.idealization.lift t x) = hM.toCuspidal (ρ.realise C U x))
    {u : E3} (hu : u ∈ openSimplex) : ∃ L : E3 →L[ℝ] E3,
      HasFDerivAt (D.coordLift t) L u ∧ 0 < (D.sign t : ℝ) * L.det := by
  let A : (Fin 4 → ℝ) →L[ℝ] Space :=
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).smulRight
      (C.centre (U.vertex i))
  have hA : U.comb C = A := funext fun y => by
    simp [A, Flag.comb]
  have hb : ∀ v ∈ openSimplex, (simplexRetract v : stdSimplex ℝ (Fin 4)).1 = bary v := fun v hv =>
    funext fun k => simplexRetract_apply (fun k => ((mem_openSimplex_iff.1 hv) k).le) k
  have heq : ∀ v ∈ openSimplex, D.coordLift t v = spaceCoords (rayCoords (A (bary v))) ∧
      A (bary v) ∈ future := fun v hv => by
    obtain ⟨h1, h2⟩ := rayCoords_comb_eq hM (hU _ (simplexRetract_ne_vertex hv)).symm
    rw [hb v hv, mem_preimage, hA] at h1
    rw [hb v hv, hA] at h2
    exact ⟨by rw [h2, spaceCoords_coords]; rfl, h1⟩
  have hx := (heq u hu).2
  set L : E3 →L[ℝ] E3 := (spaceCoords : (ℂ × ℝ) →L[ℝ] E3).comp
    ((fderiv ℝ rayCoords (A (bary u))).comp (A.comp baryLinear)) with hLdef
  have hL : HasFDerivAt (D.coordLift t) L u := by
    refine HasFDerivAt.congr_of_eventuallyEq ?_
      (eventually_of_mem (isOpen_openSimplex.mem_nhds hu) fun v hv => (heq v hv).1)
    have hAb : HasFDerivAt (fun v => A (bary v)) (A.comp baryLinear) u :=
      A.hasFDerivAt.comp u (hasFDerivAt_bary u)
    have hray : HasFDerivAt rayCoords (fderiv ℝ rayCoords (A (bary u))) (A (bary u)) :=
      ((contDiffAt_rayCoords hx).differentiableAt (by norm_num)).hasFDerivAt
    exact HasFDerivAt.comp (f := fun v => rayCoords (A (bary v))) u spaceCoords.hasFDerivAt
      (HasFDerivAt.comp (f := fun v => A (bary v)) u hray hAb)
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨c, hc⟩ := exists_eq_smul_of_fderiv_rayCoords_eq_zero hx
      (spaceCoords.injective (hv.trans (map_zero spaceCoords).symm))
    have h0 : A (baryLinear v - c • bary u) = 0 := by
      rw [map_sub, map_smul, sub_eq_zero]
      exact hc
    rw [← hA, Flag.comb] at h0
    have hz := fun i => Fintype.linearIndependent_iff.1 (U.linearIndependent C) _ h0 i
    have hsum : ∑ i, (baryLinear v - c • bary u) i = 0 := Finset.sum_eq_zero fun i _ => hz i
    have hc0 : c = 0 := by
      simpa [baryLinear_apply, bary, Fin.sum_univ_succ, ← Finset.mul_sum, mul_sub] using hsum
    ext k
    simpa [baryLinear_apply, hc0] using hz k.succ
  refine ⟨L, hL, ?_⟩
  have hdet : L.det ≠ 0 := fun h0 =>
    (LinearMap.bot_lt_ker_of_det_eq_zero h0).ne' (LinearMap.ker_eq_bot.2 hinj)
  obtain ⟨hs, hdeg⟩ := D.simplexSign_lift t
  obtain ⟨W, hW, p, hp, hc, hi, -⟩ := id (hdeg u hu)
  have h := carries_of_hasFDerivAt hW hc hi (hp ▸ p.2) hL hdet
  rcases hdet.lt_or_gt with hd | hd
  · rw [sign_neg hd] at h
    rw [degree_unique hs (.inr rfl) (hdeg u hu) (by simpa using h)]
    simpa using hd
  · rw [sign_pos hd] at h
    rw [degree_unique hs (.inl rfl) (hdeg u hu) (by simpa using h)]
    simpa using hd

/-- **Smooth admissible data exist.** -/
theorem CompleteStructure.exists_smoothData (hΓ : S.IsOriented)
    (h : S.IsCuspCoordinates m l g a b) :
    ∃ (D : AdmissibleData S.Γ) (Ω : Fin D.gluing.numTet → Set (Fin 4 → ℝ))
      (Λ : Fin D.gluing.numTet → (Fin 4 → ℝ) → ℂ × ℝ), D.IsSmooth hΓ h Ω Λ := by
  have := h.t2Space_cuspCompactification hΓ
  obtain ⟨ι, _, T, ρ, hM⟩ := CompleteStructure.exists_isModelOf hΓ h
  obtain ⟨C, D, hD⟩ := CompleteStructure.exists_admissibleData_lift_eq_realise hΓ hM
  choose U hU using hD
  refine ⟨D, fun t => (U t).comb C ⁻¹' future, fun t y => rayCoords ((U t).comb C y), ?_⟩
  have hsm : ∀ t, ContDiff ℝ ∞ ((U t).comb C) := fun t => by
    unfold Flag.comb
    exact ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).smul contDiff_const
  exact
    { isOpen := fun t => isOpen_future.preimage ((U t).continuous_comb C)
      contDiffOn := fun t y hy => ((contDiffAt_rayCoords hy).comp y
        (hsm t).contDiffAt).contDiffWithinAt
      pos := fun t y hy => by rw [rayCoords_eq_coords hy]; exact (rayPoint _ hy).t_pos
      eq_lift := fun t x p hp => rayCoords_comb_eq hM <|
        (DFunLike.congr_fun (h.eq_closedLift hΓ D.homeo.continuous D.idealization t
          (L := hM.toCuspidal.comp (ρ.realise C (U t))) fun x hx => (hU t x hx).symm) x).trans hp
      exists_fderiv := fun t _ => exists_fderiv_of_lift_eq_realise D t hM C (U t) (hU t) }

end Hyperbolic

end
