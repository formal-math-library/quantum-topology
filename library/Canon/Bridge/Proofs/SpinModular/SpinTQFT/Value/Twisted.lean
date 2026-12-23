/-
Classes with odd parities about a link are twisted on it.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Classes

/-!
# Classes with odd parities are twisted

A class with the parity one about every component of the link read off a surgery link has the
value one on small circles round every point of the link, with the coordinate frame of space,
which bound among the frames over any neighbourhood of the point.

## Main results

* `Canon.SpinModular.isTwistedClass_of_hasParitiesBeside`
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff Real

namespace Canon.SpinModular

open _root_.SpinModular (HasTurnValue exists_meridianSign)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The circles of the discs of a tube at every point and radius link the components as the
circle of the first disc does. -/
theorem gaussLinkingIntegral_tubeCircle {J : Link} {T : Fin J.numComponents → ℝ × ℂ → E3}
    (hT : J.IsOpenTubeFamily T) (i l : Fin J.numComponents) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    gaussLinkingIntegral (fun u => T i (t₀, (r : ℂ) * unitPoint u)) (J.curve l) =
      (Canon.linkingNumber (hT.areDisjointLoops_tubeMeridian i l) : ℝ) := by
  have hsm : ContDiff ℝ ∞ (uncurry fun (x : ℝ × ℝ) u => T i (x.1, (x.2 : ℂ) * unitPoint u)) :=
    (hT.smooth i).comp ((contDiff_fst.comp contDiff_fst).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)).mul
        (contDiff_unitPoint.comp contDiff_snd)))
  let S : Set (ℝ × ℝ) := univ ×ˢ Ioi 0
  have : PreconnectedSpace ↥S :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ.prod isPreconnected_Ioi)
  have hdis : ∀ x : ↥S, AreDisjointLoops (fun u => T i (x.1.1, (x.1.2 : ℂ) * unitPoint u))
      (J.curve l) := fun x =>
    { contDiff_left := (hsm.comp (contDiff_const.prodMk contDiff_id)).of_le (by simp)
      contDiff_right := (J.smooth l).of_le (by simp)
      periodic_left := fun u => by simp [unitPoint_periodic u]
      periodic_right := J.periodic l
      apply_ne := fun u v h => hT.apply_notMem_image _
        (mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt x.2.2)) (Circle.coe_ne_zero _))
        (mem_iUnion.2 ⟨l, v, h.symm⟩) }
  have hd : Continuous fun p : (ℝ × ℝ) × ℝ =>
      deriv (fun u => T i (p.1.1, (p.1.2 : ℂ) * unitPoint u)) p.2 := by
    refine ((hsm.fderiv_right (m := ∞) le_rfl).continuous.clm_apply
      (continuous_const (y := ((0 : ℝ × ℝ), (1 : ℝ))))).congr fun p => ?_
    exact (((hsm.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      (f := fun u => (p.1, u))
      ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)))).deriv.symm
  have key := gaussLinkingIntegral_eq_of_homotopy
    (Γ := fun (x : ↥S) u => T i (x.1.1, (x.1.2 : ℂ) * unitPoint u)) (Δ := fun _ => J.curve l)
    (hsm.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    (hd.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    ((J.smooth l).continuous.comp continuous_snd)
    (((J.smooth l).continuous_deriv (by simp)).comp continuous_snd) hdis
    ⟨(t₀, r), trivial, hr⟩ ⟨(0, 1), trivial, zero_lt_one (α := ℝ)⟩
  rw [key, linkingNumber_cast]
  simp

variable {M : Type} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M} {F R : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {ψ : SphereThree → M}
  {σ : Fin F.numComponents → ℝ × ℂ → M} {L : FramedLink (𝓡 3) M}
  {ι : Fin L.numComponents ≃ Fin R.numComponents}

/-- A class with the parity one about every component of the link is twisted on it. -/
theorem isTwistedClass_of_hasParitiesBeside (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (hRF : R.IsApart F)
    (hR : ∀ j t, L.band j t =
      tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (R.toFramedLink.band (ι j) t))
    {s : OffClass o L.image} (hs : HasTurnValue (1 : ZMod 2) s)
    {v : Fin F.numComponents → ZMod 2} (hv : HasParitiesBeside F R ψ s v fun _ => 1) :
    IsTwistedClass s := by
  intro x hx U hU hxU
  obtain ⟨eJ, he⟩ := exists_offField g hRF hR
  have hlink := (hasParitiesBeside_iff g hRF hR he hs v _).1 hv
  obtain ⟨j, t₀, ht₀⟩ := FramedLink.mem_image.1 hx
  rw [hR] at ht₀
  set y := R.curve (ι j) t₀ with hy
  have hyx : ψ (toSphereThree y) = x := ht₀
  have hyF : y ∉ F.toLink.image := fun hm => by
    obtain ⟨l, u, hu⟩ := mem_iUnion.1 hm
    exact hRF (ι j) l t₀ u hu.symm
  -- a ball of space that goes into the neighbourhood
  have hB₀ : IsOpen (Subtype.val '' (g.spatial ⁻¹' U) : Set E3) :=
    F.toLink.isCompact_image.isClosed.isOpen_compl.isOpenMap_subtype_val _
      (hU.preimage g.spatial.continuous)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hB₀ y
    ⟨(⟨y, hyF⟩ : ↥F.toLink.complement), show ψ (toSphereThree y) ∈ U from hyx ▸ hxU, rfl⟩
  obtain ⟨T, hT⟩ := (R.join F hRF).toLink.exists_isOpenTubeFamily
  set i := readIndex hRF (ι j)
  have hcore : T i (t₀, 0) = y := (hT.core i t₀).trans
    (congrFun (SpatialFramedLink.join_curve_left hRF (ι j)) t₀)
  have hcont : Continuous fun z : ℂ => T i (t₀, z) :=
    (hT.smooth i).continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨δ, hδ, hδball⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hcont) 0
    (show T i (t₀, 0) ∈ ball y ρ by rw [hcore]; exact mem_ball_self hρ)
  set r : ℝ := δ / 2
  have hr : 0 < r := half_pos hδ
  have hne : ∀ z : Circle, (r : ℂ) * z ≠ 0 := fun z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero z)
  let d : C(Circle, ↥(R.join F hRF).toLink.complement) :=
    ⟨fun z => ⟨T i (t₀, (r : ℂ) * z), hT.apply_notMem_image t₀ (hne z)⟩,
      (hcont.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _⟩
  have hdB : ∀ z, (d z).1 ∈ ball y ρ := fun z => hδball (show (r : ℂ) * z ∈ ball (0 : ℂ) δ by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]
    exact half_lt_self hδ)
  -- the coordinate frame over the ball
  have hBF : ∀ p : ↥(ball y ρ), p.1 ∈ F.toLink.complement ∧ ψ (toSphereThree p.1) ∈ U :=
    fun p => by
    obtain ⟨q, hq, hqp⟩ := hball p.2
    rw [← hqp]
    exact ⟨q.2, hq⟩
  let inB : C(↥(ball y ρ), ↥F.toLink.complement) :=
    ⟨fun p => ⟨p.1, (hBF p).1⟩, continuous_subtype_val.subtype_mk _⟩
  have hE : ∀ p, g.exteriorFrame (inB p) ∈ framesOver o U := fun p => (hBF p).2
  let e : C(↥(ball y ρ), ↥(framesOver o U)) :=
    ⟨fun p => ⟨_, hE p⟩, (g.exteriorFrame.continuous.comp inB.continuous).subtype_mk hE⟩
  let d' : C(Circle, ↥(ball y ρ)) := ⟨fun z => ⟨(d z).1, hdB z⟩, by fun_prop⟩
  refine ⟨eJ.comp d, fun z => ?_, ?_, ?_⟩
  · show (eJ (d z)).1 ∈ framesOver o U
    rw [he]
    exact hE (d' z)
  · have : ContractibleSpace ↥(ball y ρ) :=
      (convex_ball y ρ).contractibleSpace ⟨y, mem_ball_self hρ⟩
    refine (congrArg closedCurveClass (ContinuousMap.ext fun z => Subtype.ext ?_ :
      _ = e.comp d')).trans ?_
    · exact he (d z)
    · rw [← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero]
  · have hsm : ContDiff ℝ 1 fun u => T i (t₀, (r : ℂ) * unitPoint u) :=
      ((hT.smooth i).comp (contDiff_const.prodMk
        (contDiff_const.mul contDiff_unitPoint))).of_le (by simp)
    have hdis : ∀ l, AreDisjointLoops (fun u => T i (t₀, (r : ℂ) * unitPoint u))
        ((R.join F hRF).toLink.curve l) := fun l =>
      { contDiff_left := hsm
        contDiff_right := ((R.join F hRF).toLink.smooth l).of_le (by simp)
        periodic_left := fun u => by simp [unitPoint_periodic u]
        periodic_right := (R.join F hRF).toLink.periodic l
        apply_ne := fun a b h => (d (Circle.exp (2 * π * a))).2 (mem_iUnion.2 ⟨l, b, h.symm⟩) }
    obtain ⟨ε, hε, hlk⟩ := exists_meridianSign hT i
    have hl : ∀ l, Canon.linkingNumber (hdis l) = if l = i then ε else 0 := fun l =>
      (linkingNumber_eq_of_eq_intCast _
        (gaussLinkingIntegral_tubeCircle hT i l t₀ hr)).trans (hlk l)
    have h := hlink d _ hdis fun u => rfl
    rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at h
    rw [h, Finset.sum_eq_single i (fun l _ hne => by rw [hl, if_neg hne, zero_smul])
      fun hm => absurd (Finset.mem_univ i) hm, hl, if_pos rfl]
    show ε • (Fin.append (fun _ => (1 : ZMod 2)) v (Fin.castAdd F.numComponents (ι j))) = 1
    rw [Fin.append_left, zsmul_eq_mul, mul_one]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hε with rfl | rfl <;> decide

end Canon.SpinModular

end
