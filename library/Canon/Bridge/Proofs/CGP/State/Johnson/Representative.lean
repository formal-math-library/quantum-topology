/-
Diffeomorphisms of one mapping class which preserve a decoration, up to turns round the points.
-/
import Canon.Bridge.Proofs.CGP.State.Johnson.RepresentativeTurns
import Canon.Lemmas.CGP.CylinderIsotopyShift
import Canon.Surface.MappingClassGroup

/-!
# Representatives of a mapping class

Two diffeomorphisms `f` and `h` of the surface of a decorated surface which are isotopic through
diffeomorphisms preserving the marked points as a set, and carry the rays of the tangent vectors
at the points alike, differ by full turns in discs round the points and an isotopy which fixes
the points with the rays of their vectors.  So a degree shift of a mapping cylinder of `f` is a
mapping cylinder of `g ∘ h`, with `g` a composite of full turns in the discs.

## Main results

* `CGP.exists_turns_degreeShift_isMappingCylinder`: the comparison.
-/

open scoped Manifold ContDiff Real
open Set Function Surface

noncomputable section

namespace CGP

private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

section Local

variable {S : Type} [TopologicalSpace S] [ChartedSpace E2 S] [IsManifold (𝓡 2) ∞ S]
  {c : ℂ → S}

/-- The image of a tangent vector at the centre of a disc under a smooth family of
diffeomorphisms which fix the centre is read in the disc as a nowhere zero smooth curve. -/
private theorem exists_vectorCurve (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c)
    (hbij : Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0)) (Q : ℝ → S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S)
    (hQ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun q : ℝ × S => Q q.1 q.2)
    (hfix : ∀ t, Q t (c 0) = c 0) {v : ℂ} (hv : v ≠ 0) :
    ∃ z : ℝ → ℂ, ContDiff ℝ ∞ z ∧ (∀ t, z t ≠ 0) ∧ ∀ t,
      (mfderiv (𝓡 2) (𝓡 2) (Q t) (c 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 v) : E2) =
        mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 (z t) := by
  have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ c 0 :=
    AnnulusExtension.isLocalDiffeomorphAt_of_isInteriorPoint hsm
      BoundarylessManifold.isInteriorPoint hbij
  let F : ℝ × ℂ → S := fun q => Q q.1 (c q.2)
  have hF : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 2) ∞ F :=
    hQ.comp (contDiff_fst.contMDiff.prodMk (hsm.comp contDiff_snd.contMDiff))
  let W : Set (ℝ × ℂ) := F ⁻¹' hloc.localInverse.source
  have hW : IsOpen W := hloc.localInverse.open_source.preimage hF.continuous
  have hmem : ∀ t, ((t, 0) : ℝ × ℂ) ∈ W := fun t => by
    change Q t (c 0) ∈ hloc.localInverse.source
    rw [hfix]
    exact hloc.localInverse_mem_source
  let G : ℝ × ℂ → ℂ := fun q => hloc.localInverse (F q)
  have hG : ContDiffOn ℝ ∞ G W :=
    contMDiffOn_iff_contDiffOn.1 (hloc.localInverse_contMDiffOn.comp hF.contMDiffOn fun q hq => hq)
  have hG0 : ∀ t, G (t, 0) = 0 := fun t => by
    change hloc.localInverse (Q t (c 0)) = 0
    rw [hfix]
    exact hloc.localInverse_left_inv hloc.localInverse_mem_target
  have hz : ContDiff ℝ ∞ fun t : ℝ => fderiv ℝ G (t, 0) (0, v) :=
    (contDiffOn_univ.1 (((hG.fderiv_of_isOpen hW (m := ∞) (by simp)).comp
      (contDiff_id.prodMk contDiff_const).contDiffOn fun t _ => hmem t))).clm_apply contDiff_const
  have hkey : ∀ t, (mfderiv (𝓡 2) (𝓡 2) (Q t) (c 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 v) : E2) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 (fderiv ℝ G (t, 0) (0, v)) := by
    intro t
    have h1 : HasFDerivAt (fun w : ℂ => G (t, w))
        ((fderiv ℝ G (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) 0 :=
      (((hG.contDiffAt (hW.mem_nhds (hmem t))).differentiableAt (by simp)).hasFDerivAt).comp 0
        (hasFDerivAt_prodMk_right t (0 : ℂ))
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => G (t, w)) 0
        ((fderiv ℝ G (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ ℂ)) :=
      hasMFDerivAt_iff_hasFDerivAt.2 h1
    have hev : (Q t ∘ c) =ᶠ[nhds 0] c ∘ fun w : ℂ => G (t, w) := by
      filter_upwards [(hW.preimage (continuous_const.prodMk continuous_id)).mem_nhds (hmem t)]
        with w hw
      exact (hloc.localInverse_right_inv hw).symm
    have hc : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) c ((fun w : ℂ => G (t, w)) 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0) := by
      change HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) c (G (t, 0)) _
      rw [hG0]
      exact (hsm.mdifferentiable (by simp) 0).hasMFDerivAt
    have h3 := ((hc.comp 0 h2).congr_of_eventuallyEq hev).mfderiv
    rw [mfderiv_comp 0 ((Q t).mdifferentiable (by simp) _) (hsm.mdifferentiable (by simp) 0)] at h3
    exact congrArg (fun L : ℂ →L[ℝ] E2 => L v) h3
  refine ⟨_, hz, fun t h0 => hv (hbij.1 ?_), hkey⟩
  have h1 := ((hkey t).trans (congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 w : E2)) h0)).trans
    (map_zero _)
  exact (((Q t).mfderivToContinuousLinearEquiv (by simp) (c 0)).injective
    (h1.trans (map_zero _).symm)).trans (map_zero _).symm

omit [IsManifold (𝓡 2) ∞ S] in
/-- The derivative of a turn of a disc at the centre is the rotation. -/
private theorem mfderiv_turn (hsm : ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ c)
    (R : S ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S) {a b : ℝ} (ha : 0 < a) (hab : a < b) {s : ℝ}
    (hR : ∀ z, R (c z) = c (PlanarHalfTwist.rotation 0 a b (s, z))) (w : ℂ) :
    (mfderiv (𝓡 2) (𝓡 2) R (c 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 w) : E2) =
      mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0 (Complex.exp ((π * s : ℝ) * Complex.I) * w) := by
  let u : ℂ := Complex.exp ((π * s : ℝ) * Complex.I)
  let L : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ u
  have hev : (R ∘ c) =ᶠ[nhds 0] c ∘ L := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (Real.sqrt_pos.2 ha)] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    change R (c z) = c (L z)
    rw [hR, PlanarHalfTwist.rotation_of_le hab s ?_, zero_add, sub_zero]
    · rfl
    · rw [sub_zero, ← Real.sq_sqrt ha.le]
      gcongr
  have hc : HasMFDerivAt 𝓘(ℝ, ℂ) (𝓡 2) c (L 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) c 0) := by
    rw [map_zero]
    exact (hsm.mdifferentiable (by simp) 0).hasMFDerivAt
  have h3 := ((hc.comp 0 L.hasMFDerivAt).congr_of_eventuallyEq hev).mfderiv
  rw [mfderiv_comp 0 (R.mdifferentiable (by simp) _) (hsm.mdifferentiable (by simp) 0)] at h3
  exact congrArg (fun L : ℂ →L[ℝ] E2 => L w) h3

end Local

variable {r : ℕ} [NeZero r]

/-- **Diffeomorphisms of one mapping class up to turns.**  Let `f` and `h` be diffeomorphisms of
the surface of `S` which are smoothly isotopic through the group of the marked points and carry
the tangent vector of every marked point to a positive multiple of the vector at its image, and
let `h` carry base points to base points.  Let discs round the marked points be given, disjoint
and off the base points, and a profile `0 < a < b` of their turns.  Then there are integers `k`
such that, for the diffeomorphism `g` which turns the disc of a point `p` by `k p` full turns, a
degree shift of a mapping cylinder of `f` is a mapping cylinder of `g ∘ h`. -/
theorem exists_turns_degreeShift_isMappingCylinder {S : DecoratedSurface r}
    {f h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    (hfh : SmoothIsotopicThrough (𝓡 2)
      (diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks))
      f.toHomeomorph h.toHomeomorph)
    (hf : ∀ p ∈ S.marks, ∀ q ∈ S.marks, f p.pt = q.pt → ∃ α : ℝ, 0 < α ∧
      (mfderiv (𝓡 2) (𝓡 2) f p.pt p.vec : E2) = α • (q.vec : E2))
    (hh : ∀ p ∈ S.marks, ∀ q ∈ S.marks, h p.pt = q.pt → ∃ α : ℝ, 0 < α ∧
      (mfderiv (𝓡 2) (𝓡 2) h p.pt p.vec : E2) = α • (q.vec : E2))
    (hhb : ∀ i, h (S.base i) ∈ range S.base) (c : S.marks → ℂ → S.surface.carrier)
    (hinj : ∀ p, Injective (c p)) (hsm : ∀ p, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (c p))
    (hbij : ∀ p z, Bijective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) z)) (hc0 : ∀ p, c p 0 = p.1.pt)
    (hdisj : ∀ p q, p ≠ q → Disjoint (range (c p)) (range (c q)))
    (hbase : ∀ p i, S.base i ∉ range (c p)) {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {M : DecoratedCobordism S S} (hM : M.IsMappingCylinder f) :
    ∃ (k : S.marks → ℤ) (g : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier),
      g.toHomeomorph ∈ diffeoGroup S.surface.orientation (MarkedPoint.pt '' S.marks) ∧
      (∀ p z, g (c p z) = c p (PlanarHalfTwist.rotation 0 a b (2 * k p, z))) ∧
      (∀ x, (∀ p, x ∉ range (c p)) → g x = x) ∧
      ∃ φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ),
        (M.degreeShift φ).IsMappingCylinder (h.trans g) := by
  set P := MarkedPoint.pt '' S.marks
  obtain ⟨F, hF, hFs, hF0, hF1⟩ := hfh
  let D : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := fun t =>
    { toEquiv := (F t).toEquiv
      contMDiff_toFun := (hF t).1.1.1
      contMDiff_invFun := (hF t).1.1.2.1 }
  let Q : ℝ → S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier := fun t => f.symm.trans (D t)
  have hD0 : ∀ x, D 0 x = f x := fun x => congrArg (fun e => (e : _ ≃ₜ _) x) hF0
  have hD1 : ∀ x, D 1 x = h x := fun x => congrArg (fun e => (e : _ ≃ₜ _) x) hF1
  have hQs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
      fun q : ℝ × S.surface.carrier => Q q.1 q.2 :=
    hFs.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp contMDiff_snd))
  have hQ0 : ∀ x, Q 0 x = x := fun x => (hD0 _).trans (f.apply_symm_apply x)
  have hQP : ∀ t, ∀ x ∈ P, Q t x = x := by
    intro t x hx
    have hfP : ∀ t, ∀ y ∈ P, Q t y ∈ P := fun t y hy => by
      have h1 : f.symm y ∈ P := by
        have h2 : f '' P = P := hM.image_pt_marks
        obtain ⟨y', hy', rfl⟩ := h2.symm ▸ hy
        rwa [f.symm_apply_apply]
      have h3 : F t '' P = P := (hF t).2
      exact h3 ▸ mem_image_of_mem (F t) h1
    have hfin : P.Finite := S.finite_marks.image _
    exact (IsPreconnected.constant_of_mapsTo (f := fun t => Q t x) (T := P)
      isPreconnected_univ hfin.isDiscrete 
        (hQs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
      (fun t _ => hfP t x hx) (mem_univ t) (mem_univ 0)).trans (hQ0 x)
  have hpt : ∀ p : S.marks, p.1.pt ∈ P := fun p => mem_image_of_mem _ p.2
  -- the vectors at the points along the family, read in the discs
  obtain ⟨v, hv⟩ : ∃ v : S.marks → ℂ, ∀ p : S.marks,
      (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) 0 (v p) : E2) = (p.1.vec : E2) :=
    Classical.axiom_of_choice fun p : S.marks => (hbij p 0).2 p.1.vec
  have hv0 : ∀ p, v p ≠ 0 := fun p h0 => p.1.vec_ne_zero ((hv p).symm.trans
    ((congrArg (fun w : ℂ => (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) 0 w : E2)) h0).trans (map_zero _)))
  choose z hzs hzne hzQ using fun p : S.marks =>
    exists_vectorCurve (hsm p) (hbij p 0) Q hQs
      (fun t => by rw [hc0]; exact hQP t _ (hpt p)) (hv0 p)
  choose θ hθs hθ0 hθ using fun p => exists_smooth_angle (hzs p) (hzne p)
  have hz0 : ∀ p, z p 0 = v p := fun p => (hbij p 0).1 (by
    refine (hzQ p 0).symm.trans ?_
    rw [mfderiv_congr (I := 𝓡 2) (I' := 𝓡 2) (show ⇑(Q 0) = id from funext hQ0), mfderiv_id]
    rfl)
  -- at the end the vectors are positive multiples of the old ones
  have hend : ∀ p, ∃ m : ℤ, θ p 1 = 2 * π * m := by
    intro p
    obtain ⟨q, hq, hqp⟩ : f.symm p.1.pt ∈ P := by
      have h2 : f '' P = P := hM.image_pt_marks
      obtain ⟨y, hy, hy'⟩ := h2.symm ▸ hpt p
      rwa [← hy', f.symm_apply_apply]
    have hfq : f q.pt = p.1.pt := by rw [hqp, f.apply_symm_apply]
    have hhq : h q.pt = p.1.pt := by
      rw [← hD1, hqp]
      exact hQP 1 _ (hpt p)
    obtain ⟨α, hα, hαv⟩ := hf q hq p p.2 hfq
    obtain ⟨β, hβ, hβv⟩ := hh q hq p p.2 hhq
    have hQf : ⇑h = Q 1 ∘ f := funext fun x => by
      change h x = D 1 (f.symm (f x))
      rw [f.symm_apply_apply, hD1]
    have h1 : (mfderiv (𝓡 2) (𝓡 2) (Q 1) p.1.pt (α • (p.1.vec : E2) : E2) : E2) =
        β • (p.1.vec : E2) := by
      rw [← hαv, ← hβv, mfderiv_congr (I := 𝓡 2) (I' := 𝓡 2) hQf,
        mfderiv_comp q.pt ((Q 1).mdifferentiable (by simp) _) (f.mdifferentiable (by simp) _)]
      exact congrArg (fun x => (mfderiv (𝓡 2) (𝓡 2) (Q 1) x
        (mfderiv (𝓡 2) (𝓡 2) f q.pt q.vec : E2) : E2)) hfq.symm
    have h2 : z p 1 = ((β / α : ℝ) : ℂ) * v p := by
      refine (hbij p 0).1 ((hzQ p 1).symm.trans ?_)
      rw [map_smul] at h1
      have h3 : (mfderiv (𝓡 2) (𝓡 2) (Q 1) p.1.pt p.1.vec : E2) = (β / α) • (p.1.vec : E2) := by
        rw [div_eq_inv_mul, mul_smul]
        exact (inv_smul_smul₀ hα.ne' _).symm.trans (congrArg (α⁻¹ • ·) h1)
      rw [← Complex.real_smul]
      refine Eq.trans ?_ (map_smul _ _ _).symm
      refine (congrArg (fun u : E2 => (mfderiv (𝓡 2) (𝓡 2) (Q 1) (c p 0) u : E2)) (hv p)).trans ?_
      refine Eq.trans ?_ (congrArg ((β / α) • ·) (hv p)).symm
      exact (congrArg (fun x => (mfderiv (𝓡 2) (𝓡 2) (Q 1) x (p.1.vec : E2) : E2))
        (hc0 p)).trans h3
    have h4 := hθ p 1
    rw [hz0, h2, mul_div_assoc, div_self (hv0 p), mul_one, Complex.norm_real,
      Real.norm_of_nonneg (div_pos hβ hα).le] at h4
    have h5 : Complex.exp (θ p 1 * Complex.I) = 1 :=
      (mul_eq_left₀ (Complex.ofReal_ne_zero.2 (div_pos hβ hα).ne')).1 h4.symm
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h5
    refine ⟨m, ?_⟩
    have h6 := congrArg Complex.im hm
    simp at h6
    linarith
  choose m hm using hend
  have hfin : Finite S.marks := S.finite_marks.to_subtype
  obtain ⟨R, hRm, hRs, hRc, hRo⟩ := exists_turn_family S.surface.orientation (P := P) c hinj hsm
    hbij (fun p x hx hxr => by
      obtain ⟨q, hq, rfl⟩ := hx
      by_cases hqp : (⟨q, hq⟩ : S.marks) = p
      · rw [← hqp, hc0]
      · exact absurd hxr fun hr => disjoint_left.1 (hdisj _ _ hqp) ⟨0, hc0 ⟨q, hq⟩⟩ hr)
    hdisj hab (ha.trans hab) (s := fun p t => -θ p t / π) fun p => (hθs p).neg.div_const _
  have hR0 : ∀ x, R 0 x = x := fun x => by
    by_cases hx : ∀ p, x ∉ range (c p)
    · exact hRo 0 x hx
    · push Not at hx
      obtain ⟨p, w, rfl⟩ := hx
      rw [hRc, hθ0, neg_zero, zero_div, PlanarHalfTwist.rotation_zero]
  have hRP : ∀ t, ∀ p : S.marks, R t p.1.pt = p.1.pt := fun t p => by
    rw [← hc0, hRc]
    exact congrArg (c p) (by simp [PlanarHalfTwist.rotation])
  refine ⟨fun p => -m p, R 1, hRm 1, fun p w => ?_, fun x hx => hRo 1 x hx, ?_⟩
  · rw [hRc, hm]
    congr 3
    push_cast
    field_simp
  have hray : ∀ t, ∀ q ∈ S.marks, ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 2) (𝓡 2) ((Q t).trans (R t)) q.pt q.vec = c • q.vec := by
    intro t q hq
    let p : S.marks := ⟨q, hq⟩
    refine ⟨‖z p t / z p 0‖, norm_pos_iff.2 (div_ne_zero (hzne p t) (hzne p 0)), ?_⟩
    have key : (mfderiv (𝓡 2) (𝓡 2) ((Q t).trans (R t)) (c p 0)
        (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) 0 (v p)) : E2) =
          ‖z p t / z p 0‖ • (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) 0 (v p) : E2) := by
      rw [show ⇑((Q t).trans (R t)) = R t ∘ Q t from rfl,
        mfderiv_comp (c p 0) ((R t).mdifferentiable (by simp) _)
          ((Q t).mdifferentiable (by simp) _), ContinuousLinearMap.comp_apply]
      refine (congrArg (fun x => (mfderiv (𝓡 2) (𝓡 2) (R t) x
        (mfderiv (𝓡 2) (𝓡 2) (Q t) (c p 0) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) (c p) 0 (v p)) : E2) : E2))
        (show Q t (c p 0) = c p 0 by rw [hc0]; exact hQP t _ (hpt p))).trans ?_
      rw [hzQ p t, mfderiv_turn (hsm p) (R t) ha hab (hRc t p)]
      refine Eq.trans ?_ (map_smul _ _ _)
      congr 1
      change (_ : ℂ) = (‖z p t / z p 0‖ : ℝ) • (v p : ℂ)
      rw [Complex.real_smul]
      have h1 : z p t = v p * (z p t / z p 0) := by
        rw [← hz0, mul_div_cancel₀ _ (hzne p 0)]
      have h2 : ((π * (-θ p t / π) : ℝ) : ℂ) * Complex.I = -(θ p t * Complex.I) := by
        rw [mul_div_cancel₀ _ Real.pi_ne_zero]
        push_cast
        ring
      conv_lhs => rw [h2, h1, hθ p t, Complex.exp_neg]
      have := Complex.exp_ne_zero (θ p t * Complex.I)
      field_simp
    rw [hv p] at key
    exact (congrArg (fun x => (mfderiv (𝓡 2) (𝓡 2) ((Q t).trans (R t)) x (q.vec : E2) : E2))
      (hc0 p).symm).trans key
  have hend' : ∀ i, ((Q 1).trans (R 1)) (f (S.base i)) ∈ range S.base := by
    intro i
    obtain ⟨j, hj⟩ := hhb i
    refine ⟨j, ?_⟩
    change S.base j = R 1 (D 1 (f.symm (f (S.base i))))
    rw [f.symm_apply_apply, hD1, ← hj, hRo 1 _ fun p => hbase p j]
  obtain ⟨φ, hφ⟩ := hM.exists_degreeShift_trans_isotopy (fun t => (Q t).trans (R t))
    (hRs.comp (contMDiff_fst.prodMk hQs)) (fun x => (congrArg (R 0) (hQ0 x)).trans (hR0 x))
    (fun t q hq => (congrArg (R t) (hQP t _ ⟨q, hq, rfl⟩)).trans (hRP t ⟨q, hq⟩))
    hray hend'
  refine ⟨φ, ?_⟩
  have e : f.trans ((Q 1).trans (R 1)) = h.trans (R 1) := Diffeomorph.ext fun x => by
    change R 1 (D 1 (f.symm (f x))) = R 1 (h x)
    rw [f.symm_apply_apply, hD1]
  exact e ▸ hφ

end CGP
