/-
Frames of the boundary of a filling in the two parts of the library.
-/
import Canon.Bridge.Proofs.Spin.Frames
import Canon.Bridge.Proofs.Spin.LoopClassMap
import Canon.Lemmas.Manifold.ChartPath
import Canon.Lemmas.Manifold.FrameRotationMap
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.PlaneToHalfCylinder
import Canon.Lemmas.SingularHomology.HurewiczCovering
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Double
import Canon.Other.Proofs.Lemmas.Manifold.SpinPullback
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology
import Canon.Other.Proofs.Manifold.Rokhlin.SpinExtension

/-!
# Frames of the boundary of a filling in the two parts of the library

The other part of the library completes a frame of the boundary of a filling by the inward normal of the
collar, put last, and `Manifold.SpinStructureB.IsBoundaryOf` by an outward vector, put first.
Three quarter turns in planes carry one frame to the other, so the two maps of frame bundles are
homotopic and pull back spin structures in the same way.

## Main definitions

* `Canon.Bordism.frameMap`: the map of the other part of the library, read in the frame bundles of this one.
* `Canon.Bordism.outwardFrame`: the same followed by the three quarter turns.

## Main results

* `Canon.signHom_comp_of_homotopic`, `Canon.parityHom_comp_of_homotopic`: homotopic maps pull back
  classes modulo two alike.
* `Canon.Bordism.outwardFrame_homotopic`: the two maps of frame bundles are homotopic.
* `Canon.Bordism.homotopic_frameMap`: so is every map that puts an outward vector first.
* `Canon.Bordism.isBoundaryOf_outwardFrame`: the spin boundary.
-/

noncomputable section

open Module Set
open scoped Manifold ContDiff Topology

namespace Canon

/-- A class modulo two pulled back along a commuting square is, on fundamental groups, the
pull back along any homotopic map. -/
theorem signHom_comp_of_homotopic {X Y P Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] {f g : C(X, Y)} (h : f.Homotopic g) (x : X)
    {eX : C(X, P)} {eY : C(Y, Q)} {b : C(P, Q)} (hcomm : b.comp eX = eY.comp g)
    (φ : singularHomology 1 Q →+ ZMod 2) :
    signHom x ((φ.comp (singularHomologyMap 1 b)).comp (singularHomologyMap 1 eX)) =
      (signHom (f x) (φ.comp (singularHomologyMap 1 eY))).comp (FundamentalGroup.map f x) := by
  refine MonoidHom.ext fun p => ?_
  rw [MonoidHom.comp_apply, signHom_apply, signHom_apply, loopClassHom_map_of_homotopic h]
  simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp, hcomm]

/-- A class modulo two on first homology pulled back along homotopic maps and a commuting
square. -/
theorem parityHom_comp_of_homotopic {X Y P Q : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace P] [TopologicalSpace Q] [PathConnectedSpace X] [PathConnectedSpace Y]
    {f g : C(X, Y)} (h : f.Homotopic g) (x : X) {eX : C(P, X)} {eY : C(Q, Y)} {b : C(P, Q)}
    (hcomm : eY.comp b = g.comp eX) (ξ : FundamentalGroup Y (f x) →* ℤˣ) :
    ((parityHom (f x) ξ).comp (singularHomologyMap 1 eY)).comp (singularHomologyMap 1 b) =
      (parityHom x (ξ.comp (FundamentalGroup.map f x))).comp (singularHomologyMap 1 eX) := by
  have key : (parityHom (f x) ξ).comp (singularHomologyMap 1 g) =
      parityHom x (ξ.comp (FundamentalGroup.map f x)) := by
    refine (signHomEquiv x).symm.injective (MonoidHom.ext fun p => ?_)
    show signHom x _ p = signHom x _ p
    rw [signHom_apply, signHom_apply, AddMonoidHom.comp_apply, parityHom_loopClassHom,
      ← loopClassHom_map_of_homotopic h, parityHom_loopClassHom]
    rfl
  rw [← key]
  refine AddMonoidHom.ext fun a => ?_
  simp only [AddMonoidHom.comp_apply, ← singularHomologyMap_comp, hcomm]

namespace Bordism

variable {M : ClosedOrientedManifold 3} (B : Bordism M (ClosedOrientedManifold.empty 3))
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  (D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ B.carrier)

/-- The dimension of the source of the frames. -/
theorem finrank_three : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin

/-- The dimension of the target of the frames. -/
theorem finrank_four : finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin

/-- The collar of a filling read in the copy `W`. -/
def collarIn : M.carrier × EuclideanHalfSpace 1 → W := fun p => D.symm (B.inCollar p)

/-- The zero section of the collar read in the copy `W`: the inclusion of the boundary. -/
def boundaryMap : M.carrier → W := fun x => B.collarIn D (x, 0)

theorem contMDiff_collarIn : ContMDiff (collarModel 3) (𝓡∂ 4) ∞ (B.collarIn D) :=
  D.symm.contMDiff.comp B.isLocalDiffeomorph_inCollar.contMDiff

theorem contMDiff_boundaryMap : ContMDiff (𝓡 3) (𝓡∂ 4) ∞ (B.boundaryMap D) :=
  (B.contMDiff_collarIn D).comp (contMDiff_id.prodMk contMDiff_const)

theorem range_boundaryMap : range (B.boundaryMap D) = (𝓡∂ 4).boundary W := by
  rw [← D.symm.image_boundary (by simp), B.boundary_eq_inBoundary_of_empty, inBoundary,
    ← range_comp]
  rfl

theorem isBoundaryPoint_boundaryMap (x : M.carrier) :
    (𝓡∂ 4).IsBoundaryPoint (B.boundaryMap D x) :=
  (B.range_boundaryMap D).le (mem_range_self x)

theorem isEmbedding_boundaryMap : Topology.IsEmbedding (B.boundaryMap D) :=
  D.symm.toHomeomorph.isEmbedding.comp
    (B.isOpenEmbedding_inCollar.isEmbedding.comp (isEmbedding_prodMkLeft _))

/-- The differential of the collar at the zero section. -/
def collarDeriv (x : M.carrier) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  mfderiv (collarModel 3) (𝓡∂ 4) (B.collarIn D) (x, 0)

theorem bijective_collarDeriv (x : M.carrier) : Function.Bijective (B.collarDeriv D x) := by
  have h : IsLocalDiffeomorphAt (collarModel 3) (𝓡∂ 4) ∞ (B.collarIn D) (x, 0) :=
    (B.isLocalDiffeomorph_inCollar (x, 0)).comp _ _ (D.symm.isLocalDiffeomorph _)
  unfold collarDeriv
  rw [← h.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact ContinuousLinearEquiv.bijective _

theorem mfderiv_boundaryMap (x : M.carrier) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) x v = B.collarDeriv D x (v, 0) := by
  have hι : ContMDiff (𝓡 3) (collarModel 3) ∞
      (fun x : M.carrier => (x, (0 : EuclideanHalfSpace 1))) :=
    contMDiff_id.prodMk contMDiff_const
  have hd : mfderiv (𝓡 3) (𝓡∂ 4) (fun x => B.collarIn D (x, 0)) x =
      (mfderiv (collarModel 3) (𝓡∂ 4) (B.collarIn D) (x, 0)).comp
        (mfderiv (𝓡 3) (collarModel 3)
          (fun x : M.carrier => (x, (0 : EuclideanHalfSpace 1))) x) :=
    mfderiv_comp x ((B.contMDiff_collarIn D).mdifferentiableAt (by simp))
      (hι.mdifferentiableAt (by simp))
  change mfderiv (𝓡 3) (𝓡∂ 4) (fun x => B.collarIn D (x, 0)) x v = _
  rw [hd, mfderiv_prod_left]
  rfl

/-- The differential of the collar sends vectors of the boundary to vectors with first
coordinate zero. -/
theorem collarDeriv_left_apply_zero (x : M.carrier) (v : EuclideanSpace ℝ (Fin 3)) :
    (B.collarDeriv D x (v, 0)) 0 = 0 := by
  rw [← B.mfderiv_boundaryMap D]
  exact _root_.Manifold.mfderiv_apply_zero_eq_zero
    ((B.contMDiff_boundaryMap D).mdifferentiableAt (by simp))
    (BoundarylessManifold.isInteriorPoint' x) (B.isBoundaryPoint_boundaryMap D x) v

/-- The direction of the collar points inward. -/
theorem collarDeriv_unit_apply_zero_pos (x : M.carrier) :
    0 < (B.collarDeriv D x (0, halfLineUnit)) 0 := by
  have hz : (0 : EuclideanHalfSpace 1) = _root_.Manifold.halfLineMk 0 :=
    _root_.Manifold.halfLine_ext ((_root_.Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm ▸ rfl)
  refine lt_of_le_of_ne ?_ fun h0 => ?_
  · let γ : ℝ → M.carrier × EuclideanHalfSpace 1 := fun t => (x, _root_.Manifold.halfLineMk t)
    have hγ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (collarModel 3) γ (Ici 0) 0
        ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
          ((ContinuousLinearMap.id ℝ ℝ).smulRight halfLineUnit)) :=
      (hasMFDerivWithinAt_const ..).prodMk (_root_.Manifold.hasMFDerivWithinAt_halfLineMk le_rfl)
    have hc : HasMFDerivAt (collarModel 3) (𝓡∂ 4) (B.collarIn D) (γ 0)
        (B.collarDeriv D x) := by
      have h := ((B.contMDiff_collarIn D).mdifferentiableAt (x := (x, 0)) (by simp)).hasMFDerivAt
      have hγ0 : γ 0 = (x, 0) := congrArg (Prod.mk x) hz.symm
      rw [hγ0]
      exact h
    have hp := (hc.comp_hasMFDerivWithinAt (0 : ℝ) hγ).mono
      (Ico_subset_Ici_self : Ico (0 : ℝ) 1 ⊆ Ici 0)
    have hb : (𝓡∂ 4).IsBoundaryPoint ((B.collarIn D ∘ γ) 0) := by
      simp only [γ, Function.comp_apply, ← hz]
      exact B.isBoundaryPoint_boundaryMap D x
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Ico (0 : ℝ) 1) 0 :=
      uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
        (uniqueDiffOn_Ico (0 : ℝ) 1 0 ⟨le_rfl, one_pos⟩)
    have h1 := _root_.Manifold.zero_le_mfderivWithin_apply_zero (ε := 1) one_pos
      hp.mdifferentiableWithinAt hb
    rw [hp.mfderivWithin hu] at h1
    have h2 : (B.collarDeriv D x).comp ((0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)).prod
        ((ContinuousLinearMap.id ℝ ℝ).smulRight halfLineUnit)) 1 =
        B.collarDeriv D x (0, halfLineUnit) := by
      rw [ContinuousLinearMap.comp_apply]
      congr 1
      simp
    rw [← h2]
    exact h1
  · obtain ⟨u, hu⟩ := (B.bijective_collarDeriv D x).2 (EuclideanSpace.single 0 1)
    have hdec : u = (u.1, 0) + (u.2 0) • ((0 : EuclideanSpace ℝ (Fin 3)), halfLineUnit) := by
      refine Prod.ext (by simp) ?_
      ext i
      rw [Subsingleton.elim i 0]
      simp [halfLineUnit]
    have h2 : (B.collarDeriv D x u) 0 = 0 := by
      rw [hdec, map_add, map_smul]
      simp [← h0, B.collarDeriv_left_apply_zero D]
    rw [hu] at h2
    simp at h2

/-- A vector of the collar, pushed into the copy `W`. -/
theorem tangentMap_collarTangent (v : TangentBundle (𝓡 3) M.carrier) (t : ℝ) :
    tangentMap (collarModel 3) (𝓡∂ 4) D.symm (B.collarTangent v t) =
      ⟨B.boundaryMap D v.proj, B.collarDeriv D v.proj (v.2, t • halfLineUnit)⟩ := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  have hd : mfderiv (collarModel 3) (𝓡∂ 4) (D.symm ∘ B.inCollar) (v.proj, 0) =
      (mfderiv (collarModel 3) (𝓡∂ 4) D.symm (B.inCollar (v.proj, 0))).comp
        (mfderiv (collarModel 3) (collarModel 3) B.inCollar (v.proj, 0)) :=
    mfderiv_comp _ (D.symm.mdifferentiable (by simp) _)
      (B.isLocalDiffeomorph_inCollar.contMDiff.mdifferentiableAt (by simp))
  exact (congrArg (fun L => L (v.2, t • halfLineUnit)) hd).symm

variable [IsManifold (𝓡∂ 4) ∞ W] {oW : Manifold.Orientation (𝓡∂ 4) W} {D}
  (hD : IsOrientationPreserving oW.toOther B.orientation D)

/-- The frame map of the other part of the library, read in the frame bundles of this one. -/
def frameMap : C(Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation),
    Manifold.OrientedFrameBundle oW) :=
  ((Manifold.OrientedFrameBundle.otherHomeomorph (o := oW) finrank_four).symm : C(_, _)).comp
    ((PositiveFrames.push hD.symm_diffeomorph (D.symm.contMDiff.of_le (by simp))).comp
      (B.boundaryFrame.comp ((Manifold.OrientedFrameBundle.otherHomeomorph
        (o := Manifold.Orientation.ofOther M.orientation) finrank_three :
        C(Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation),
          PositiveFrames (Manifold.Orientation.ofOther M.orientation).toOther 3)))))

/-- The `i`-th index of a frame of `W`. -/
abbrev index4 (i : Fin 4) : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))) :=
  Fin.cast finrank_four.symm i

theorem index4_ne {i j : Fin 4} (h : i ≠ j) : index4 i ≠ index4 j :=
  fun e => h (Fin.cast_injective _ e)

variable (p : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation))

theorem frameMap_base : (B.frameMap hD p).1.1 = B.boundaryMap D p.1.1 := by
  obtain ⟨b, -, hv⟩ := p.2
  show B.boundaryMap D (p.1.2 _).proj = _
  rw [hv]

theorem frameMap_castSucc (i : Fin 3) :
    (B.frameMap hD p).1.2 (index4 i.castSucc) =
      ⟨B.boundaryMap D p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) p.1.1
        (Manifold.OrientedFrameBundle.vec p (Fin.cast finrank_three.symm i))⟩ := by
  obtain ⟨b, -, hv⟩ := p.2
  show tangentMap (collarModel 3) (𝓡∂ 4) D.symm (B.boundaryTuple _ i.castSucc) = _
  rw [boundaryTuple, Fin.snoc_castSucc, B.tangentMap_collarTangent D]
  show (⟨B.boundaryMap D (p.1.2 (Fin.cast finrank_three.symm i)).proj,
    B.collarDeriv D (p.1.2 (Fin.cast finrank_three.symm i)).proj _⟩ : TangentBundle (𝓡∂ 4) W) =
      ⟨_, mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) p.1.1 (p.1.2 (Fin.cast finrank_three.symm i)).2⟩
  rw [zero_smul]
  refine Eq.trans ?_ (congrArg _ (B.mfderiv_boundaryMap D p.1.1 _).symm)
  show (⟨B.boundaryMap D (p.1.2 (Fin.cast finrank_three.symm i)).proj,
    B.collarDeriv D (p.1.2 (Fin.cast finrank_three.symm i)).proj
      ((p.1.2 (Fin.cast finrank_three.symm i)).2, 0)⟩ : TangentBundle (𝓡∂ 4) W) = _
  rw [hv]

theorem frameMap_last :
    (B.frameMap hD p).1.2 (index4 3) =
      ⟨B.boundaryMap D p.1.1, B.collarDeriv D p.1.1 (0, halfLineUnit)⟩ := by
  obtain ⟨b, -, hv⟩ := p.2
  show tangentMap (collarModel 3) (𝓡∂ 4) D.symm (B.boundaryTuple _ (Fin.last 3)) = _
  rw [boundaryTuple, Fin.snoc_last, B.tangentMap_collarTangent D]
  show (⟨B.boundaryMap D (p.1.2 _).proj, B.collarDeriv D (p.1.2 _).proj (0, _)⟩ :
    TangentBundle (𝓡∂ 4) W) = _
  rw [hv, one_smul]

end Bordism

end Canon

namespace Manifold.OrientedFrameBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Orientation I M}

/-- The quarter turn `v_i ↦ v_j`, `v_j ↦ -v_i` of every frame. -/
def quarterTurn (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    C(OrientedFrameBundle o, OrientedFrameBundle o) :=
  (rotationMap i j h).comp ⟨fun p => (Circle.exp (Real.pi / 2), p), by fun_prop⟩

/-- A quarter turn is homotopic to the identity. -/
theorem quarterTurn_homotopic (i j : Fin (finrank ℝ E)) (h : i ≠ j) :
    (quarterTurn (o := o) i j h).Homotopic (ContinuousMap.id _) := by
  refine ⟨⟨⟨fun x => rotationMap i j h (Circle.exp ((1 - (x.1 : ℝ)) * (Real.pi / 2)), x.2),
    by fun_prop⟩, fun p => ?_, fun p => ?_⟩⟩
  · simp [quarterTurn]
  · simp [rotationMap_one]

theorem proj_quarterTurn (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o) :
    (quarterTurn i j h p).1.1 = p.1.1 := rfl

theorem coe_exp_pi_div_two : ((Circle.exp (Real.pi / 2) : Circle) : ℂ) = Complex.I := by
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- A quarter turn sends the first vector of its plane to the second. -/
theorem vec_quarterTurn_left (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o) :
    (vec (quarterTurn i j h p) i : E) = vec p j := by
  show (rotatedVec p i j (Circle.exp (Real.pi / 2)) i : E) = _
  simp only [rotatedVec, if_pos, coe_exp_pi_div_two, Complex.I_re, Complex.I_im, zero_smul,
    zero_add, one_smul]

/-- A quarter turn sends the second vector of its plane to the opposite of the first. -/
theorem vec_quarterTurn_right (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o) :
    (vec (quarterTurn i j h p) j : E) = -(vec p i : E) := by
  show (rotatedVec p i j (Circle.exp (Real.pi / 2)) j : E) = _
  simp only [rotatedVec, if_neg h.symm, if_pos, coe_exp_pi_div_two, Complex.I_re, Complex.I_im,
    zero_smul, add_zero, neg_one_smul]

/-- A quarter turn keeps the vectors outside its plane. -/
theorem vec_quarterTurn_of_ne (i j : Fin (finrank ℝ E)) (h : i ≠ j) (p : OrientedFrameBundle o)
    {k : Fin (finrank ℝ E)} (hi : k ≠ i) (hj : k ≠ j) :
    (vec (quarterTurn i j h p) k : E) = vec p k := by
  show (rotatedVec p i j (Circle.exp (Real.pi / 2)) k : E) = _
  simp only [rotatedVec, if_neg hi, if_neg hj]

/-- Three quarter turns carry `(v_a, v_b, v_c, v_d)` to `(-v_d, v_a, v_b, v_c)`. -/
theorem vec_three_quarterTurns {a b c d : Fin (finrank ℝ E)} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (hda : d ≠ a) (hbd : b ≠ d) (hdc : d ≠ c) (p : OrientedFrameBundle o) :
    let q := quarterTurn d c hdc (quarterTurn b d hbd (quarterTurn d a hda p))
    (vec q a : E) = -(vec p d : E) ∧ (vec q b : E) = vec p a ∧ (vec q c : E) = vec p b ∧
      (vec q d : E) = vec p c := by
  intro q
  set p₁ := quarterTurn d a hda p with hp₁
  set p₂ := quarterTurn b d hbd p₁ with hp₂
  have a₁ : (vec p₁ a : E) = -(vec p d : E) := vec_quarterTurn_right d a hda p
  have b₁ : (vec p₁ b : E) = vec p b := vec_quarterTurn_of_ne d a hda p hbd hab.symm
  have c₁ : (vec p₁ c : E) = vec p c := vec_quarterTurn_of_ne d a hda p hdc.symm hac.symm
  have d₁ : (vec p₁ d : E) = vec p a := vec_quarterTurn_left d a hda p
  have a₂ : (vec p₂ a : E) = vec p₁ a := vec_quarterTurn_of_ne b d hbd p₁ hab hda.symm
  have b₂ : (vec p₂ b : E) = vec p₁ d := vec_quarterTurn_left b d hbd p₁
  have c₂ : (vec p₂ c : E) = vec p₁ c := vec_quarterTurn_of_ne b d hbd p₁ hbc.symm hdc.symm
  have d₂ : (vec p₂ d : E) = -(vec p₁ b : E) := vec_quarterTurn_right b d hbd p₁
  have a₃ : (vec q a : E) = vec p₂ a := vec_quarterTurn_of_ne d c hdc p₂ hda.symm hac
  have b₃ : (vec q b : E) = vec p₂ b := vec_quarterTurn_of_ne d c hdc p₂ hbd hbc
  have c₃ : (vec q c : E) = -(vec p₂ d : E) := vec_quarterTurn_right d c hdc p₂
  have d₃ : (vec q d : E) = vec p₂ c := vec_quarterTurn_left d c hdc p₂
  exact ⟨a₃.trans (a₂.trans a₁), b₃.trans (b₂.trans d₁),
    c₃.trans ((congrArg Neg.neg d₂).trans ((neg_neg _).trans b₁)), d₃.trans (c₂.trans c₁)⟩

end Manifold.OrientedFrameBundle

namespace Canon.Bordism

open Manifold.OrientedFrameBundle

variable {M : ClosedOrientedManifold 3} (B : Bordism M (ClosedOrientedManifold.empty 3))
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {D : W ≃ₘ^∞⟮𝓡∂ 4, collarModel 3⟯ B.carrier}
  {oW : Manifold.Orientation (𝓡∂ 4) W}
  (hD : IsOrientationPreserving oW.toOther B.orientation D)

/-- The frame map followed by three quarter turns: `(v₀, v₁, v₂, v₃) ↦ (-v₃, v₀, v₁, v₂)`. -/
def outwardFrame : C(Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation),
    Manifold.OrientedFrameBundle oW) :=
  (quarterTurn (index4 3) (index4 2) (index4_ne (by decide))).comp
    ((quarterTurn (index4 1) (index4 3) (index4_ne (by decide))).comp
      ((quarterTurn (index4 3) (index4 0) (index4_ne (by decide))).comp (B.frameMap hD)))

/-- The two frame maps are homotopic. -/
theorem outwardFrame_homotopic : (B.outwardFrame hD).Homotopic (B.frameMap hD) :=
  ((quarterTurn_homotopic _ _ _).comp (((quarterTurn_homotopic _ _ _).comp
    ((quarterTurn_homotopic _ _ _).comp (ContinuousMap.Homotopic.refl _)))))

variable (p : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation))

theorem outwardFrame_base : (B.outwardFrame hD p).1.1 = B.boundaryMap D p.1.1 :=
  B.frameMap_base hD p

theorem vec_outwardFrame_zero : (vec (B.outwardFrame hD p) (index4 0) : EuclideanSpace ℝ (Fin 4)) =
    -B.collarDeriv D p.1.1 (0, halfLineUnit) := by
  refine (vec_three_quarterTurns (index4_ne (by decide : (0 : Fin 4) ≠ 1))
    (index4_ne (by decide : (0 : Fin 4) ≠ 2)) (index4_ne (by decide : (1 : Fin 4) ≠ 2))
    (index4_ne (by decide : (3 : Fin 4) ≠ 0)) (index4_ne (by decide : (1 : Fin 4) ≠ 3))
    (index4_ne (by decide : (3 : Fin 4) ≠ 2)) (B.frameMap hD p)).1.trans (congrArg Neg.neg ?_)
  exact congrArg (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4)))
    (B.frameMap_last hD p)

theorem vec_outwardFrame_succ (i : Fin 3) :
    (vec (B.outwardFrame hD p) (index4 i.succ) : EuclideanSpace ℝ (Fin 4)) =
      mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) p.1.1
        (vec p (Fin.cast finrank_three.symm i)) := by
  refine Eq.trans ?_ (congrArg
    (fun v : TangentBundle (𝓡∂ 4) W => (v.2 : EuclideanSpace ℝ (Fin 4)))
    (B.frameMap_castSucc hD p i))
  obtain ⟨-, h1, h2, h3⟩ := vec_three_quarterTurns (index4_ne (by decide : (0 : Fin 4) ≠ 1))
    (index4_ne (by decide : (0 : Fin 4) ≠ 2)) (index4_ne (by decide : (1 : Fin 4) ≠ 2))
    (index4_ne (by decide : (3 : Fin 4) ≠ 0)) (index4_ne (by decide : (1 : Fin 4) ≠ 3))
    (index4_ne (by decide : (3 : Fin 4) ≠ 2)) (B.frameMap hD p)
  fin_cases i
  · exact h1
  · exact h2
  · exact h3

/-- The first vector of the turned frame points outward. -/
theorem isOutwardPointing_outwardFrame :
    _root_.Manifold.IsOutwardPointing (𝓡∂ 4) (B.outwardFrame hD p).1.1
      (vec (B.outwardFrame hD p) (index4 0)) := by
  refine (_root_.Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2
    ⟨(B.outwardFrame_base hD p).symm ▸ B.isBoundaryPoint_boundaryMap D _, ?_⟩
  have h := B.collarDeriv_unit_apply_zero_pos D p.1.1
  refine lt_of_eq_of_lt (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 0)
    (B.vec_outwardFrame_zero hD p)) ?_
  simpa using h

theorem outwardFrame_succ (i : Fin 3) : (B.outwardFrame hD p).1.2 (index4 i.succ) =
    ⟨B.boundaryMap D p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) p.1.1
      (vec p (Fin.cast finrank_three.symm i))⟩ := by
  rw [← totalSpaceMk_vec (B.outwardFrame hD p) (index4 i.succ)]
  exact Bundle.TotalSpace.ext (B.outwardFrame_base hD p)
    (heq_of_eq (B.vec_outwardFrame_succ hD p i))

/-- Every map of frame bundles that puts a vector in front of the frames of the boundary is
homotopic to the frame map of the other part of the library. -/
theorem homotopic_frameMap
    (F : C(Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation),
      Manifold.OrientedFrameBundle oW))
    (hbase : ∀ p, (F p).1.1 = B.boundaryMap D p.1.1)
    (hsucc : ∀ p (i : Fin 3), (F p).1.2 (index4 i.succ) =
      ⟨B.boundaryMap D p.1.1, mfderiv (𝓡 3) (𝓡∂ 4) (B.boundaryMap D) p.1.1
        (vec p (Fin.cast finrank_three.symm i))⟩) :
    F.Homotopic (B.frameMap hD) := by
  refine ContinuousMap.Homotopic.trans
    (homotopic_of_eq_off F (B.outwardFrame hD) (index4 0)
      (fun p => (hbase p).trans (B.outwardFrame_base hD p).symm) fun p k hk => ?_)
    (B.outwardFrame_homotopic hD)
  obtain ⟨l, rfl⟩ : ∃ l, k = index4 l := ⟨Fin.cast finrank_four k, by simp [index4]⟩
  obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.2 fun h : l = 0 => hk (congrArg index4 h)
  rw [hsucc, B.outwardFrame_succ hD]

/-- The boundary of a filling is the spin boundary by the turned frame map. -/
theorem isBoundaryOf_outwardFrame [ConnectedSpace M.carrier] [ConnectedSpace W]
    {p₀ : Manifold.OrientedFrameBundle (Manifold.Orientation.ofOther M.orientation)}
    (σ : Manifold.SpinStructureB (Manifold.Orientation.ofOther M.orientation) p₀)
    (τ : Manifold.SpinStructureB oW (B.outwardFrame hD p₀))
    (hσ : ∀ g, σ.1 g = τ.1 (FundamentalGroup.map (B.outwardFrame hD) p₀ g)) :
    σ.IsBoundaryOf (B.boundaryMap D) (B.outwardFrame hD) τ := by
  have h : finrank ℝ (EuclideanSpace ℝ (Fin 3)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 4)) := by
    simp
  refine ⟨(B.contMDiff_boundaryMap D).of_le (by simp), B.isEmbedding_boundaryMap D,
    B.range_boundaryMap D, ⟨h, fun p => ⟨B.outwardFrame_base hD p, ?_, fun i => ?_⟩,
    fun x _ _ _ => exists_proj_eq _ (by simp) x⟩, hσ⟩
  · have e : Fin.cast h 0 = index4 0 := Fin.ext rfl
    rw [e]
    exact B.isOutwardPointing_outwardFrame hD p
  · have e : Fin.cast h i.succ = index4 (Fin.cast finrank_three i).succ := Fin.ext rfl
    rw [e, B.outwardFrame_succ hD]
    rfl

end Canon.Bordism
