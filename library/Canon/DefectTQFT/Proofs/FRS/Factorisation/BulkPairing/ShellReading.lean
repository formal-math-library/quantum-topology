/-
The shell as the connecting manifold of the double of the round two-point sphere.
-/
import Canon.Bridge.Proofs.Manifold.MappingTorus
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.DomainFilling
import Canon.DefectTQFT.Proofs.FRS.Factorisation.BulkPairing.ShellOrientation
import Canon.Lemmas.DefectTQFT.FRS.RoundSheets

/-!
# The shell as connecting manifold

The shell is read in the sphere times an interval along the radii, the outer sphere at the height
`1` and the inner one at the height `-1`.

## Main definitions

* `DefectTQFT.FRS.SphereSketch.cylinderSpace`: the sphere times the line onto space less the
  centre of the shell.
* `DefectTQFT.FRS.SphereSketch.shellFilling`, `DefectTQFT.FRS.SphereSketch.shellEmbedding`.

## Main results

* `DefectTQFT.FRS.SphereSketch.isConnectingManifold_shell`.
* `DefectTQFT.FRS.SphereSketch.cylinderSpace_shellEmbedding`.
-/

open Set Function Metric Real CategoryTheory MonoidalCategory
open DefectTQFT.RoundSphere DefectTQFT.RoundSheets
open scoped Manifold ContDiff Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.SphereSketch

open BordismB (halfLine)
open Canon.Manifold (halfLineCoord halfLineMk collarProfile collarProfile_zero RadialCollar.collarMap)

/-- The radius over a height. -/
def heightRadius (η : ℝ) : ℝ :=
  exp ((η + 1) / 8)

/-- **The sphere times the line onto space less the centre of the shell**, along the radii. -/
def cylinderSpace (p : S2 × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  shellCentre + heightRadius p.2 • p.1.1

theorem norm_cylinderSpace (p : S2 × ℝ) : ‖cylinderSpace p - shellCentre‖ = heightRadius p.2 := by
  rw [cylinderSpace, add_sub_cancel_left, norm_smul,
    show ‖p.1.1‖ = 1 from mem_sphere_zero_iff_norm.1 p.1.2, mul_one,
    Real.norm_eq_abs, heightRadius, abs_of_pos (exp_pos _)]

/-- Space less the centre back on the sphere times the line. -/
def spaceCylinder (v : EuclideanSpace ℝ (Fin 3)) : S2 × ℝ :=
  (ofSpace (Knot.coords3 (v - shellCentre)), 8 * log ‖v - shellCentre‖ - 1)

theorem spaceCylinder_cylinderSpace (p : S2 × ℝ) : spaceCylinder (cylinderSpace p) = p := by
  have hr : 0 < heightRadius p.2 := exp_pos _
  refine Prod.ext ?_ ?_
  · show ofSpace (Knot.coords3 (cylinderSpace p - shellCentre)) = p.1
    rw [cylinderSpace, add_sub_cancel_left, map_smul]
    conv_rhs => rw [← ofSpace_spherePos p.1]
    exact ofSpace_eq_ofSpace (show 0 < sqLength (spherePos p.1) by
      rw [sqLength_spherePos]; exact one_pos) hr rfl
  · show 8 * log ‖cylinderSpace p - shellCentre‖ - 1 = p.2
    rw [norm_cylinderSpace, heightRadius, log_exp]
    ring

theorem contMDiff_cylinderSpace :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cylinderSpace := by
  have h1 : ContDiff ℝ ∞ heightRadius :=
    ((contDiff_id.add contDiff_const).div_const 8).exp
  exact contMDiff_const.add ((h1.contMDiff.comp contMDiff_snd).smul
    ((contMDiff_coe_sphere (m := ∞)).comp contMDiff_fst))

theorem sqLength_coords3_pos {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ 0) :
    0 < sqLength (Knot.coords3 v) := by
  refine lt_of_lt_of_eq (pow_pos (norm_pos_iff.2 hv) 2) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sqLength, Knot.coords3]

theorem contMDiffAt_spaceCylinder {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ shellCentre) :
    ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ spaceCylinder v := by
  have hs : ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin 3) => Knot.coords3 (u - shellCentre) :=
    Knot.coords3.contDiff.comp (contDiff_id.sub contDiff_const)
  have hn : ContDiffAt ℝ ∞ (fun u => 8 * log ‖u - shellCentre‖ - 1) v :=
    (contDiffAt_const.mul (((contDiffAt_id.sub contDiffAt_const).norm ℝ (sub_ne_zero.2 hv)).log
      (norm_ne_zero_iff.2 (sub_ne_zero.2 hv)))).sub contDiffAt_const
  exact ((contMDiffAt_ofSpace (sqLength_coords3_pos (sub_ne_zero.2 hv))).comp v
    hs.contMDiff.contMDiffAt).prodMk hn.contMDiffAt

theorem cylinderSpace_spaceCylinder {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ shellCentre) :
    cylinderSpace (spaceCylinder v) = v := by
  have hn : 0 < ‖v - shellCentre‖ := norm_pos_iff.2 (sub_ne_zero.2 hv)
  have hl : sqLength (Knot.coords3 (v - shellCentre)) = ‖v - shellCentre‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [sqLength, Knot.coords3]
  rw [cylinderSpace, spaceCylinder, heightRadius, val_ofSpace (hl ▸ pow_pos hn 2), hl,
    Real.sqrt_sq hn.le, show (8 * log ‖v - shellCentre‖ - 1 + 1) / 8 = log ‖v - shellCentre‖ by
      ring, exp_log hn, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  rw [show toE3 (Knot.coords3 (v - shellCentre)) = v - shellCentre by
    ext i; fin_cases i <;> simp [toE3_apply, Knot.coords3]]
  abel

/-- The sphere times the line and space less the centre, along the radii. -/
def cylinderChart : PartialDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) (S2 × ℝ)
    (EuclideanSpace ℝ (Fin 3)) ∞ where
  toFun := cylinderSpace
  invFun := spaceCylinder
  source := univ
  target := {shellCentre}ᶜ
  map_source' q _ h := by
    have h' := norm_cylinderSpace q
    rw [show cylinderSpace q = shellCentre from h, sub_self, norm_zero] at h'
    exact (exp_pos ((q.2 + 1) / 8)).ne h'
  map_target' _ _ := mem_univ _
  left_inv' q _ := spaceCylinder_cylinderSpace q
  right_inv' _ hv := cylinderSpace_spaceCylinder hv
  open_source := isOpen_univ
  open_target := isOpen_compl_singleton
  contMDiffOn_toFun := contMDiff_cylinderSpace.contMDiffOn
  contMDiffOn_invFun _ hv := (contMDiffAt_spaceCylinder hv).contMDiffWithinAt

theorem isLocalDiffeomorph_cylinderSpace :
    IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ cylinderSpace := fun p =>
  ⟨cylinderChart, mem_univ p, eqOn_refl _ _⟩

theorem isLocalDiffeomorphAt_spaceCylinder {v : EuclideanSpace ℝ (Fin 3)} (hv : v ≠ shellCentre) :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ spaceCylinder v :=
  ⟨cylinderChart.symm, hv, eqOn_refl _ _⟩

/-- Along the radii the sphere times the line is carried to space with its orientation. -/
theorem preserves_cylinderSpace :
    ((Manifold.sphereOrientation 2).prod realLine).Preserves
      (Manifold.Orientation.euclidean 3) cylinderSpace := by
  have : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    Manifold.connectedSpace_sphere 2
  set g : EuclideanHalfSpace 1 → ℝ := fun u => 2 * collarProfile (halfLineCoord u) - 1
  have hgd : ∀ t, 0 < deriv (fun t : ℝ => 2 * collarProfile t - 1) t := fun t => by
    have h := Canon.Manifold.deriv_collarProfile_pos t
    rw [deriv_sub_const, deriv_const_mul _
      (Canon.Manifold.contDiff_collarProfile.differentiable (by simp) _)]
    positivity
  have hline : (fun t : ℝ => 2 * collarProfile t - 1) ∘ halfLineCoord = g := rfl
  have hcd : MDifferentiable (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord :=
    (Canon.Manifold.contMDiff_halfLineCoord (n := 1)).mdifferentiable one_ne_zero
  have hfd : MDifferentiable 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) fun t : ℝ => 2 * collarProfile t - 1 :=
    ((contDiff_const.mul Canon.Manifold.contDiff_collarProfile).sub
      contDiff_const).contMDiff.mdifferentiable (n := ∞) (by simp)
  have hg : halfLine.Preserves realLine g := fun u => by
    refine (?_ : halfLine.PreservesAt realLine
      ((fun t : ℝ => 2 * collarProfile t - 1) ∘ halfLineCoord) u)
    refine Manifold.Orientation.PreservesAt.comp (o' := realLine) ?_ ?_ (hfd _) (hcd u)
    · rw [Manifold.Orientation.preservesAt_iff_other]
      have h := Canon.preservesOrientationAt_line_of_deriv_pos (hgd (halfLineCoord u))
      rw [← Manifold.Orientation.toOther_realLine] at h
      exact h
    · refine (Manifold.Orientation.preserves_toOther_iff halfLine realLine halfLineCoord).1 ?_ u
      rw [BordismB.toOther_halfLine,
        show realLine.toOther = Canon.ManifoldOrientation.real from
          Manifold.Orientation.toOther_realLine]
      exact Canon.isOrientationPreserving_halfLineCoord
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0
  have hgm : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) g t₀ := (hfd _).comp t₀ (hcd t₀)
  refine Manifold.Orientation.preserves_of_connected (x₀ := Prod.map id g (polePt true, t₀))
    isLocalDiffeomorph_cylinderSpace ?_
  refine Manifold.Orientation.PreservesAt.of_comp_right
    ((Manifold.Orientation.preservesAt_id (Manifold.sphereOrientation 2) (polePt true)).prodMap
      (hg t₀) mdifferentiableAt_id hgm) ?_
    ((contMDiff_cylinderSpace _).mdifferentiableAt (by simp))
    (mdifferentiableAt_id.prodMap hgm)
  have e : cylinderSpace ∘ Prod.map id g =
      Canon.Manifold.RadialCollar.halfCollar shellCentre 1 1 := funext fun p => by
    show shellCentre + heightRadius (2 * collarProfile (halfLineCoord p.2) - 1) •
      p.1.1 = shellCentre + _ • _
    congr 2
    show exp ((2 * collarProfile (halfLineCoord p.2) - 1 + 1) / 8) =
      1 * exp (1 * collarProfile (halfLineCoord p.2) / 4)
    rw [one_mul, one_mul]
    congr 1
    ring
  refine Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ (.of_eq e.symm)
  rw [Manifold.Orientation.preservesAt_iff_other]
  have h := Canon.Manifold.RadialCollar.preservesOrientationAt_halfCollar (c := shellCentre)
    (σ := 1) (a := 1) one_pos one_ne_zero (polePt true, t₀)
  have e' : ((Manifold.sphereOrientation 2).prod halfLine).toOther =
      (Canon.ManifoldOrientation.sphere 2).prod (Canon.ManifoldOrientation.halfSpace 1) := by
    rw [Manifold.Orientation.toOther_prod, Manifold.toOther_sphereOrientation,
      BordismB.toOther_halfLine]
  rw [← e', ← Manifold.Orientation.toOther_euclidean, if_pos one_pos] at h
  exact h

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [MonObj A] {l r : Bool → C}
  (φ : ∀ b, (l b ⊗ A) ⊗ r b ⟶ A) (hφ : ∀ b, φ b ∈ bulkFields k A (l b) (r b))

/-- The shell as a filling of two spheres. -/
@[reducible] def shellFilling :
    BordismB (BordismB.ClosedOrientedManifold.empty 2)
      ((BordismB.ClosedOrientedManifold.sphere 2).sum
        (BordismB.ClosedOrientedManifold.sphere 2)) :=
  SpaceDomain.filling (S := (BordismB.ClosedOrientedManifold.sphere 2).sum
    (BordismB.ClosedOrientedManifold.sphere 2)) shell isOrientationReversing_shellCollar

/-- The reading of the shell in space. -/
def shellSpace (w : shellFilling.carrier) : EuclideanSpace ℝ (Fin 3) :=
  Skein.ofCoords3 (SpaceDomain.toSpace (S := (BordismB.ClosedOrientedManifold.sphere 2).sum
    (BordismB.ClosedOrientedManifold.sphere 2)) shell isOrientationReversing_shellCollar w)

theorem shellSpace_mem (w : shellFilling.carrier) : shellSpace w ∈ shellSet := by
  exact (SpaceDomain.range_toSpace (S := (BordismB.ClosedOrientedManifold.sphere 2).sum
    (BordismB.ClosedOrientedManifold.sphere 2)) shell
    isOrientationReversing_shellCollar).le (mem_range_self w)

theorem shellSpace_ne (w : shellFilling.carrier) : shellSpace w ≠ shellCentre := fun h => by
  have h' := (shellSpace_mem w).1
  rw [h, sub_self, norm_zero] at h'
  linarith

/-- The shell in the sheet times the line. -/
def shellEmbedding (w : shellFilling.carrier) : Sheet × ℝ :=
  Prod.map toSheet id (spaceCylinder (shellSpace w))

theorem shellEmbedding_outCollar (u : EuclideanHalfSpace 1) (x : S2 ⊕ S2) :
    shellEmbedding (shellFilling.outCollar (u, x)) =
      Prod.map toSheet id (spaceCylinder (shellCollar (x, u.1 0))) := by
  show Prod.map toSheet id
    (spaceCylinder (Skein.ofCoords3 (Knot.coords3 (shellCollar (x, u.1 0))))) = _
  rw [Skein.ofCoords3_coords3]

/-- Read in the cylinder and back, a point of the shell is itself. -/
theorem cylinderSpace_shellEmbedding (w : shellFilling.carrier) :
    cylinderSpace (toSheet.symm (shellEmbedding w).1, (shellEmbedding w).2) = shellSpace w := by
  simp only [shellEmbedding, Prod.map_fst, Prod.map_snd, id_eq, Diffeomorph.symm_apply_apply,
    Prod.mk.eta]
  exact cylinderSpace_spaceCylinder (shellSpace_ne w)

omit [RightRigidCategory C] in
/-- **The shell is the connecting manifold of the double of the round two-point sphere.** -/
theorem isConnectingManifold_shell :
    (sphereDouble φ hφ).IsConnectingManifold shellFilling shellEmbedding := by
  have hs : ContMDiff (𝓡∂ (2 + 1)) (𝓡 3) ∞ shellSpace :=
    Skein.ofCoords3.contMDiff.comp (SpaceDomain.contMDiff_toSpace _ _)
  have hc : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (spaceCylinder ∘ shellSpace) :=
    fun w => (contMDiffAt_spaceCylinder (shellSpace_ne w)).comp w (hs w)
  have ht : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map toSheet id : S2 × ℝ → Sheet × ℝ) :=
    toSheet.contMDiff.prodMap contMDiff_id
  refine ⟨ht.comp hc, ?_, ?_, ?_, ?_⟩
  · intro a b h
    have h2 := congrArg (fun q : Sheet × ℝ => cylinderSpace (toSheet.symm q.1, q.2)) h
    simp only [cylinderSpace_shellEmbedding] at h2
    exact SpaceDomain.injective_toSpace _ _
      (((ContinuousLinearEquiv.equivOfInverse Skein.ofCoords3 Knot.coords3
        Skein.coords3_ofCoords3 Skein.ofCoords3_coords3)).injective h2)
  · intro w
    have hspace : shellFilling.orientation.PreservesAt (Manifold.Orientation.euclidean 3)
        (cylinderSpace ∘ spaceCylinder ∘ shellSpace) w := by
      have hf : cylinderSpace ∘ spaceCylinder ∘ shellSpace = shellSpace :=
        funext fun z => cylinderSpace_spaceCylinder (shellSpace_ne z)
      rw [hf]
      refine Manifold.Orientation.PreservesAt.of_comp_left (CGP.UnitBall.preserves_coords3 _) ?_
        (Knot.coords3.contMDiff.mdifferentiableAt (n := ∞) (by simp))
        ((hs w).mdifferentiableAt (by simp))
      refine (SpaceDomain.preserves_toSpace _ _ w).congr_of_eventuallyEq (.of_forall fun z => ?_)
      exact (Skein.coords3_ofCoords3 _).symm
    have hcyl := Manifold.Orientation.PreservesAt.of_comp_left (preserves_cylinderSpace _) hspace
      ((contMDiff_cylinderSpace _).mdifferentiableAt (by simp)) ((hc w).mdifferentiableAt (by simp))
    exact ((preserves_toSheet _).prodMap (Manifold.Orientation.preservesAt_id realLine _)
      ((toSheet.contMDiff _).mdifferentiableAt (by simp)) mdifferentiableAt_id).comp hcyl
      ((ht _).mdifferentiableAt (by simp)) ((hc w).mdifferentiableAt (by simp))
  · ext ⟨x, η⟩
    show _ ↔ η ^ 2 ≤ 1
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨h1, h2⟩ := shellSpace_mem w
      have hη : η = 8 * log ‖shellSpace w - shellCentre‖ - 1 := (congrArg Prod.snd hw).symm
      have l1 := Real.log_nonneg h1
      have l2 := Real.log_le_log (by linarith) h2
      rw [log_exp] at l2
      nlinarith
    · intro h
      have hb : -1 ≤ η ∧ η ≤ 1 := by constructor <;> nlinarith
      set v := cylinderSpace (toSheet.symm x, η) with hv
      have hmem : v ∈ shellSet := by
        show ‖v - shellCentre‖ ∈ Icc 1 (exp (1 / 4))
        rw [hv, norm_cylinderSpace, heightRadius]
        exact ⟨one_le_exp (by linarith), exp_le_exp.2 (by linarith)⟩
      obtain ⟨w, hw⟩ := (SpaceDomain.range_toSpace (S :=
        (BordismB.ClosedOrientedManifold.sphere 2).sum
          (BordismB.ClosedOrientedManifold.sphere 2))
        shell isOrientationReversing_shellCollar).ge
          (show Knot.coords3 v ∈ _ by
            rw [mem_preimage, Skein.ofCoords3_coords3]
            exact hmem)
      refine ⟨w, ?_⟩
      rw [shellEmbedding, shellSpace, hw, Skein.ofCoords3_coords3, hv,
        spaceCylinder_cylinderSpace]
      exact Prod.ext (toSheet.apply_symm_apply x) rfl
  · intro s
    refine (shellEmbedding_outCollar (Manifold.halfLineMk 0) s).trans ?_
    rw [show (Manifold.halfLineMk 0).1 0 = (0 : ℝ) from Manifold.halfLineCoord_mk_of_nonneg le_rfl]
    have e : ∀ (above : Bool) (y : S2), sideCollar above (y, 0) =
        cylinderSpace (sideFlip above y, if above then 1 else -1) := fun above y => by
      rw [sideCollar, slide_apply]
      simp only [slid_zero, zero_smul, translateFun_zero, Canon.Manifold.RadialCollar.collarMap,
        cylinderSpace, Canon.Manifold.RadialCollar.radius, collarProfile_zero, heightRadius]
      cases above <;> norm_num [sheetRadius]
    rcases s with y | y
    · show Prod.map toSheet id (spaceCylinder (sideCollar true (y, 0))) = _
      exact (congrArg (fun v => Prod.map toSheet id (spaceCylinder v)) (e true y)).trans
        (congrArg (Prod.map toSheet id) (spaceCylinder_cylinderSpace _))
    · show Prod.map toSheet id (spaceCylinder (sideCollar false (y, 0))) = _
      exact (congrArg (fun v => Prod.map toSheet id (spaceCylinder v)) (e false y)).trans
        (congrArg (Prod.map toSheet id) (spaceCylinder_cylinderSpace _))

end DefectTQFT.FRS.SphereSketch

end
