/-
Two diagrams of one code with a common outer dart are isotopic in the plane.
-/
import Canon.Diagram.MoveBound.Proofs.Drawing.DiscPosition
import Canon.Diagram.MoveBound.Proofs.Drawing.DiscMotion
import Canon.Diagram.MoveBound.Proofs.Drawing.PoleFix
import Canon.Lemmas.Diagram.MarkedFaceRegion
import Canon.Lemmas.LowDimensionalTopology.Drawing.PlaneDiffeo

/-!
# A code and an outer dart determine a diagram up to isotopy of the plane

A code of a diagram in one piece determines it up to isotopy of the sphere.  If in addition one
dart of the code has the unbounded region to its right in both drawings, the isotopy can be made to
fix the pole, and is then an isotopy of the plane.

## Main definitions and results

* `LowDimensionalTopology.IsOuterDart`: the right side of the arc at a dart is outer.
* `LowDimensionalTopology.isOuterDart_of_mem`: one point of the arc decides.
* `LowDimensionalTopology.planeIsotopic_of_isOuterDart`: the isotopy of the plane.
-/

open Set Filter Metric Diagram Diagram.PlaneDiagram Diagram.PD
open scoped Manifold ContDiff Topology

noncomputable section

namespace LowDimensionalTopology

variable {k : ℕ} {P : PD} {o : P.Orientation} {D D' : PlaneDiagram k}
  {comp comp' : P.Dart → Fin k} {par par' : P.Dart → ℝ}

/-- The right side of the arc leaving along the dart `d`, near its start, is outer. -/
def IsOuterDart (o : P.Orientation) (D : PlaneDiagram k) (comp : P.Dart → Fin k)
    (par : P.Dart → ℝ) (d : P.Dart) : Prop :=
  ∀ᶠ θ : ℝ in 𝓝[>] 0, IsOuterSide D (comp d) (par d + o.sgn d * θ) (o.sgn d)

/-- The sign of a dart is not zero. -/
theorem sgn_ne_zero (o : P.Orientation) (d : P.Dart) : o.sgn d ≠ 0 := by
  cases hd : o.out d
  · rw [o.sgn_of_not_out (by simp [hd])]; norm_num
  · rw [o.sgn_of_out hd]; norm_num

/-- The image of a diagram is compact. -/
theorem isCompact_traceSet (D : PlaneDiagram k) : IsCompact (traceSet D) := by
  have h : traceSet D = ⋃ i, D i '' Icc 0 (2 * Real.pi) := by
    ext x
    simp only [traceSet, mem_ofPred_eq, mem_iUnion]
    refine ⟨fun ⟨i, t, ht⟩ => ⟨i, ?_⟩, fun ⟨i, t, _, ht⟩ => ⟨i, t, ht⟩⟩
    rw [← zero_add (2 * Real.pi), (D.periodic i).image_Icc Real.two_pi_pos 0]
    exact ⟨t, ht⟩
  rw [h]
  exact isCompact_iUnion fun i => isCompact_Icc.image (D.contDiff i).continuous

/-- One point of an arc decides the sides of the arcs of the same face. -/
private theorem isOuterDart_of_mem_of_sameCycle (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hde : (P.rotPerm * P.edgePerm).SameCycle d e) {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hfree : ∀ θ ∈ Ioo 0 θ₀, D (comp d) (par d + o.sgn d * θ) ∉ D.crossings)
    (hout : IsOuterSide D (comp d) (par d + o.sgn d * θ₀) (o.sgn d)) :
    IsOuterDart o D comp par e := by
  obtain ⟨len, hlen, hedge, hsame, harc, hside⟩ := h.exists_arc_lengths
  obtain ⟨S, hS, hSD, henter⟩ := hside d e hde
  have hdisj : Disjoint S (traceSet D) :=
    disjoint_left.2 fun y hy ⟨l, v, hlv⟩ => hSD l v (hlv ▸ hy)
  -- the stretch ends before the next crossing
  have hθlen : θ₀ < len d := by
    by_contra! hle
    have hend : D (comp d) (par d + o.sgn d * len d) ∈ D.crossings := by
      have hmem : D (comp (P.edge d)) (par (P.edge d)) ∈ D.crossings := h.mem_crossings _
      obtain ⟨hcomp, m, hm⟩ := hsame d (len d)
      rw [sub_self, mul_zero, add_zero] at hm
      rw [show par d + o.sgn d * len d = par (P.edge d) + m * (2 * Real.pi) by linarith, hcomp,
        (D.periodic _).int_mul m]
      exact hmem
    rcases hle.eq_or_lt with heq | hlt
    · exact hout.1 (heq ▸ hend)
    · exact hfree _ ⟨hlen d, hlt⟩ hend
  obtain ⟨u, hu, hev⟩ := hout.2
  obtain ⟨ε₀, hεu, hεS⟩ := (hev.and (henter d (Or.inl rfl) θ₀ ⟨hθ₀, hθlen⟩ u hu)).exists
  filter_upwards [Ioo_mem_nhdsGT (hlen e)] with θ hθ
  set v := o.sgn e • deriv (D (comp e)) (par e + o.sgn e * θ) with hv
  have hv0 : v ≠ 0 := smul_ne_zero (sgn_ne_zero o e) (D.deriv_ne_zero _ _)
  have hneg : planeDet v !₂[v 1, -v 0] < 0 := by
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra! hcon
      exact hv0 (by ext j; fin_cases j <;> [exact hcon.1; exact hcon.2])
    simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    rcases hne with h0 | h0 <;>
      nlinarith [mul_self_pos.2 h0, mul_self_nonneg (v 0), mul_self_nonneg (v 1)]
  exact ⟨harc e θ hθ, _, hneg, (henter e (Or.inr rfl) θ hθ _ hneg).mono fun ε hε =>
    unboundedOff_congr hS hdisj hεS hε hεu⟩

/-- **One point of an arc decides its side.**  If the right side is outer at one point of the
free stretch at a dart, the dart is outer. -/
theorem isOuterDart_of_mem (h : P.IsMarking o D comp par) {d : P.Dart} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hfree : ∀ θ ∈ Ioo 0 θ₀, D (comp d) (par d + o.sgn d * θ) ∉ D.crossings)
    (hout : IsOuterSide D (comp d) (par d + o.sgn d * θ₀) (o.sgn d)) :
    IsOuterDart o D comp par d :=
  isOuterDart_of_mem_of_sameCycle h (Equiv.Perm.SameCycle.refl _ _) hθ₀ hfree hout

/-- The darts of the face of an outer dart are outer. -/
theorem IsOuterDart.of_sameCycle (h : P.IsMarking o D comp par) {d e : P.Dart}
    (hd : IsOuterDart o D comp par d) (hde : (P.rotPerm * P.edgePerm).SameCycle d e) :
    IsOuterDart o D comp par e := by
  obtain ⟨len, hlen, -, -, harc, -⟩ := h.exists_arc_lengths
  obtain ⟨θ, hθ, hout⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT (hlen d)) hd).exists
  exact isOuterDart_of_mem_of_sameCycle h hde hθ.1
    (fun t ht => harc d t ⟨ht.1, ht.2.trans hθ.2⟩) hout

/-- An outer side does not depend on the representative of the parameter. -/
private theorem IsOuterSide.add_int_mul {i : Fin k} {s σ : ℝ} (h : IsOuterSide D i s σ) (m : ℤ) :
    IsOuterSide D i (s + m * (2 * Real.pi)) σ := by
  have hp := (D.periodic i).int_mul m
  have hd : deriv (D i) (s + m * (2 * Real.pi)) = deriv (D i) s := by
    rw [← deriv_comp_add_const (D i) (m * (2 * Real.pi)) s]
    exact congrArg (fun f : ℝ → EuclideanSpace ℝ (Fin 2) => deriv f s) (funext hp)
  unfold IsOuterSide
  rw [hd, hp s]
  exact h

/-- The plane determinant of a linear map is positive with its determinant. -/
private theorem planeDet_pos_of_det_pos
    {A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} (h : 0 < A.det) :
    0 < planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1)) := by
  refine lt_of_lt_of_eq h ?_
  rw [ContinuousLinearMap.det,
    ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply, ContinuousLinearMap.coe_coe, planeDet]
  ring

/-- The end of an isotopy carries an outer side of a diagram to one of the moved diagram. -/
private theorem IsOuterSide.of_isotopy {D₁ : PlaneDiagram k} {σ : Equiv.Perm (Fin k)}
    {φ : Fin k → ℝ → ℝ} (hφ : ∀ i, IsCircleReparam (φ i))
    {C : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hψ : CompactFamily.IsIsotopy C ψ) (hD₁ : ∀ i t, D₁ i t = ψ 1 (D (σ i) (φ i t)))
    {i : Fin k} {s τ : ℝ} (hτ : τ ≠ 0) (h : IsOuterSide D (σ i) (φ i s) τ) :
    IsOuterSide D₁ i s τ := by
  let g : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) :=
    { toFun := ψ 1
      invFun := Function.invFun (ψ 1)
      left_inv := Function.leftInverse_invFun (hψ.bijective 1).1
      right_inv := Function.rightInverse_invFun (hψ.bijective 1).2
      continuous_toFun := (hψ.contDiff_apply 1).continuous
      continuous_invFun := (hψ.inverse.contDiff_apply 1).continuous }
  have htrace : traceSet D₁ = g '' traceSet D := by
    ext y
    constructor
    · rintro ⟨j, t, rfl⟩
      exact ⟨_, ⟨_, _, rfl⟩, (hD₁ j t).symm⟩
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      obtain ⟨t', ht'⟩ := (hφ (σ.symm j)).surjective t
      refine ⟨σ.symm j, t', ?_⟩
      rw [hD₁, ht', σ.apply_symm_apply]
      rfl
  have hcross : D₁ i s ∉ D₁.crossings := by
    rintro ⟨a, b, u, w, hu, hw, hne⟩
    rw [hD₁, hD₁ i s] at hu hw
    refine h.1 ⟨σ a, σ b, φ a u, φ b w, (hψ.bijective 1).1 hu, (hψ.bijective 1).1 hw,
      fun hs => hne ((sameParam_reparam_iff hφ).1 ⟨σ.injective hs.1, hs.2⟩)⟩
  have hA := ((hψ.contDiff_apply 1).differentiable (by simp) (D (σ i) (φ i s))).hasFDerivAt
  refine h.image hτ g htrace (hD₁ i s) hcross hA (planeDet_pos_of_det_pos (hψ.det_pos 1 _))
    ((hφ i).2.2 s) ?_
  have hd : HasDerivAt (fun t => ψ 1 (D (σ i) (φ i t)))
      (fderiv ℝ (ψ 1) (D (σ i) (φ i s)) (deriv (φ i) s • deriv (D (σ i)) (φ i s))) s :=
    hA.comp_hasDerivAt s ((((D.contDiff _).differentiable (by simp) _).hasDerivAt).scomp s
      (((hφ i).1.differentiable (by simp)) s).hasDerivAt)
  rw [funext (hD₁ i), hd.deriv, map_smul, map_smul, smul_comm]

/-- **A code and an outer dart determine a diagram up to isotopy of the plane.**  Two diagrams
marked by one code, the first in one piece, for which one dart is outer in both markings, are
plane isotopic. -/
theorem planeIsotopic_of_isOuterDart (hm : P.IsMarking o D comp par)
    (hm' : P.IsMarking o D' comp' par') (hc : D.MeetsConnected) (hk : 0 < k) {d : P.Dart}
    (hd : IsOuterDart o D comp par d) (hd' : IsOuterDart o D' comp' par' d) :
    D.PlaneIsotopic D' := by
  obtain ⟨σ, φ, C, C', ψ, ψ', D₁, D₂, c, ρ, hφ, hplace, hψ, hψ', hD₁, hD₂, hiso₁, hiso₂, hρ,
    hcr₁, hcr₂, hmeet, hmem, hagree, htr⟩ := exists_agree_in_disc_of_isMarking hm hm' hc hk
  obtain ⟨Ψ, χ, hΨ, hΨ0, hfix, hχ, hmove, hover⟩ := exists_sphereFamily_of_agreeInDisc hρ
    (fun _ hp => hcr₁ hp) (fun _ hp => hcr₂ hp) hmeet hmem hagree htr
  set i := comp d with hi
  set sg := o.sgn d
  have hsg : sg ≠ 0 := sgn_ne_zero o d
  obtain ⟨hcomp, m, hmφ⟩ := hplace d
  rw [← hi] at hcomp hmφ
  -- the same point seen in the second diagram
  set θ' : ℝ → ℝ := fun θ => sg * (φ i (par d + sg * θ) - φ i (par d))
  have hsgsq : sg * sg = 1 := by
    simp only [sg]
    cases hb : o.out d
    · rw [o.sgn_of_not_out (by simp [hb])]; norm_num
    · rw [o.sgn_of_out hb]; norm_num
  have hθ' : Tendsto θ' (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous θ' := continuous_const.mul
        (((hφ i).1.continuous.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
          continuous_const)
      have h0 : Tendsto θ' (𝓝 0) (𝓝 (θ' 0)) := hcont.tendsto 0
      rw [show θ' 0 = 0 by simp [θ']] at h0
      exact h0.mono_left nhdsWithin_le_nhds
    · refine eventually_nhdsWithin_of_forall fun θ (hθ : 0 < θ) => ?_
      show 0 < θ' θ
      rcases mul_self_eq_one_iff.1 hsgsq with h1 | h1 <;> simp only [θ', h1]
      · linarith [(hφ i).strictMono (show par d < par d + 1 * θ by linarith)]
      · linarith [(hφ i).strictMono (show par d + -1 * θ < par d by linarith)]
  have hball : ∀ᶠ θ : ℝ in 𝓝[>] 0, D₁ i (par d + sg * θ) ∈ ball c ρ := by
    have h0 : D₁ i (par d + sg * 0) ∈ ball c ρ := by
      refine hcr₁ ?_
      rw [mul_zero, add_zero, crossings_eq_image (φ := fun _ => id) (fun _ => isCircleReparam_id)
        (hψ.bijective 1).1 hD₁, hD₁]
      exact mem_image_of_mem _ (hm.mem_crossings d)
    exact (((D₁.contDiff i).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousAt.eventually
        (isOpen_ball.mem_nhds h0)).filter_mono nhdsWithin_le_nhds
  obtain ⟨θ, hb, hs₁, hs₂⟩ := (hball.and (hd.and (hθ'.eventually hd'))).exists
  set s := par d + sg * θ
  -- the side is outer for both diagrams
  have ho₁ : IsOuterSide D₁ i s sg :=
    IsOuterSide.of_isotopy (σ := 1) (φ := fun _ => id) (fun _ => isCircleReparam_id) hψ hD₁ hsg hs₁
  have ho₂ : IsOuterSide D₂ i s sg := by
    refine IsOuterSide.of_isotopy (σ := σ) hφ hψ' hD₂ hsg ?_
    have he : φ i s = par' d + sg * θ' θ + m * (2 * Real.pi) := by
      show φ i s = par' d + sg * (sg * (φ i s - φ i (par d))) + m * (2 * Real.pi)
      rw [← mul_assoc, hsgsq]
      linarith
    rw [hcomp, he]
    exact hs₂.add_int_mul m
  -- a point of the unbounded region of both, in the disc
  obtain ⟨hev, -⟩ := hagree i s (ball_subset_closedBall hb)
  obtain ⟨u, hu, hu₁⟩ := ho₁.2
  have hline : HasDerivAt (fun ε : ℝ => D₂ i s + ε • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (D₂ i s)
  have hu₂ := ho₂.eventually hsg hline (by simp) (hev.deriv_eq ▸ hu)
  have hnear : ∀ᶠ ε : ℝ in 𝓝[>] 0, D₁ i s + ε • u ∈ ball c ρ :=
    ((continuous_const.add (continuous_id.smul continuous_const)).continuousAt.eventually
      (isOpen_ball.mem_nhds (show D₁ i s + (0 : ℝ) • u ∈ ball c ρ by simpa using hb))).filter_mono
        nhdsWithin_le_nhds
  obtain ⟨ε, hx, hx₁, hx₂⟩ := (hnear.and (hu₁.and hu₂)).exists
  rw [← hev.eq_of_nhds] at hx₂
  -- the isotopy of the plane
  have himg : Ψ 1 '' (toTwoSphere '' traceSet D₁) = toTwoSphere '' traceSet D₂ := by
    ext p
    constructor
    · rintro ⟨_, ⟨_, ⟨j, t, rfl⟩, rfl⟩, rfl⟩
      exact ⟨_, ⟨j, χ j t, rfl⟩, (hmove j t).symm⟩
    · rintro ⟨_, ⟨j, t, rfl⟩, rfl⟩
      obtain ⟨t', rfl⟩ := (hχ j).surjective t
      exact ⟨_, ⟨_, ⟨j, t', rfl⟩, rfl⟩, hmove j t'⟩
  obtain ⟨g, h, hg, hh, hgh, hhg, hpos, hgΨ⟩ := exists_planeDiffeo_of_sphereFamily Ψ hΨ hΨ0
    (isCompact_traceSet D₂) himg (hfix _ (ball_subset_closedBall hx)) hx₁ hx₂
  have hgD : ∀ j t, g (D₁ j t) = D₂ j (χ j t) := fun j t =>
    toTwoSphere_injective' ((hgΨ _ ⟨j, t, rfl⟩).trans (hmove j t))
  refine hiso₁.trans (PlaneIsotopic.trans ⟨1, fun j => Function.invFun (χ j),
    fun j => (hχ j).invFun, ?_, fun j t => ?_⟩ hiso₂.symm)
  · have hiso := smoothAmbientIsotopic_comp_of_planeDet_pos
      (fun x : Fin k × ℝ => D₁ x.1 (Function.invFun (χ x.1) x.2)) hg hh hgh hhg hpos
    simp only [hgD, fun x : Fin k × ℝ => (hχ x.1).apply_invFun x.2] at hiso
    exact hiso
  · conv_lhs => rw [← (hχ j).apply_invFun t]
    exact hover j _

end LowDimensionalTopology
