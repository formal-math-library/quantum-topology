import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Manifold.P1Structure
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# The `p₁`-structure of a cylinder over a surface

A `p₁`-structure of `ℝ ⊕ TY` gives one of the cylinder `[0, 1] × Y` through the differentials
of the height and of the projection; along the two collars the height has derivative `±1`.
-/

open Manifold Module Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace BordismB.P1Cylinder

variable (M : ClosedOrientedManifold 2)

/-- The height on the cylinder. -/
def height (x : (cylinder M).carrier) : ℝ :=
  ((cylinderDiffeomorph M x).1 : ℝ)

/-- The projection of the cylinder to the surface. -/
def proj (x : (cylinder M).carrier) : M.carrier :=
  (cylinderDiffeomorph M x).2

theorem contMDiff_height : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (height M) :=
  contMDiff_subtypeVal_Icc.comp (cylinderDiffeomorph M).contMDiff.fst

theorem contMDiff_proj : ContMDiff (𝓡∂ 3) (𝓡 2) ∞ (proj M) :=
  (cylinderDiffeomorph M).contMDiff.snd

/-- `T(I × Y) → ℝ ⊕ TY`: the differentials of the height and of the projection. -/
def splitMap (x : (cylinder M).carrier) :
    (Fin 0 → ℝ) × TangentSpace (𝓡∂ 3) x →ₗ[ℝ] (Fin 1 → ℝ) × TangentSpace (𝓡 2) (proj M x) :=
  LinearMap.prod
    (LinearMap.pi fun _ => (mvfderiv (𝓡∂ 3) (height M) x).toLinearMap ∘ₗ LinearMap.snd ℝ _ _)
    ((mfderiv (𝓡∂ 3) (𝓡 2) (proj M) x).toLinearMap ∘ₗ LinearMap.snd ℝ _ _)

/-- Moving an orientation back along a linear isomorphism. -/
theorem reindex_map_symm_eq_iff {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] {n m : ℕ} (A : V ≃ₗ[ℝ] W) (h : n = m) (o : _root_.Orientation ℝ V (Fin n))
    (q : _root_.Orientation ℝ W (Fin m)) :
    _root_.Orientation.reindex ℝ V (finCongr h.symm)
        (_root_.Orientation.map (Fin m) A.symm q) = o ↔
      q = _root_.Orientation.reindex ℝ W (finCongr h) (_root_.Orientation.map (Fin n) A o) := by
  subst h
  rw [_root_.Orientation.reindex_finCongr_rfl, _root_.Orientation.reindex_finCongr_rfl,
    ← _root_.Orientation.map_symm, Equiv.symm_apply_eq]

/-- The standard basis of the line. -/
def lineFrame : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)

/-- The unit vector of the interval at `z` in the direction of increasing parameter. -/
def upBasis (z : Icc (0 : ℝ) 1) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
  if (z : ℝ) < 1 then lineFrame else lineFrame.map (LinearEquiv.neg ℝ)

theorem orientation_upBasis (z : Icc (0 : ℝ) 1) :
    (upBasis z).orientation = (Manifold.Orientation.icc 0 1).toFun z := by
  by_cases hz : (z : ℝ) < 1
  · rw [upBasis, if_pos hz, Manifold.Orientation.icc_toFun_of_lt hz]
    rfl
  · rw [upBasis, if_neg hz, Manifold.Orientation.icc_toFun_of_le (not_lt.1 hz),
      Basis.orientation_map]
    exact Manifold.Orientation.map_neg_line

theorem mvfderiv_val_upBasis (z : Icc (0 : ℝ) 1)
    (i : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z (upBasis z i) = (1 : ℝ) := by
  by_cases hz : (z : ℝ) < 1
  · rw [upBasis, if_pos hz, (hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz).mfderiv]
    obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
    simp [lineFrame]
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
    simp
  · rw [upBasis, if_neg hz, (hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 hz)).mfderiv]
    obtain rfl : i = ⟨0, by simp⟩ := Fin.ext (by simpa using i.2)
    simp [lineFrame]
    change -((-EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0) = 1
    simp

/-- A frame of the product: upwards, then a frame of the plane. -/
def prodFrame (z : Icc (0 : ℝ) 1)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2))) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
      (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) :=
  ((upBasis z).prod c).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)

/-- The first vector of a frame of the product is upwards, the others are those of the plane. -/
theorem prodFrame_apply (z : Icc (0 : ℝ) 1)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (h : 1 + finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 3)
    (h' : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))) (j : Fin 3) :
    ((fun _ : Fin 1 =>
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z
          (prodFrame z c (finCongr h' j)).1),
      (prodFrame z c (finCongr h' j)).2) =
    Fin.append (fun i => (Pi.single i (1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
      (fun i => ((0 : Fin 1 → ℝ), c i)) (Fin.cast h.symm j) := by
  obtain ⟨k, rfl⟩ := (finCongr h).surjective j
  refine Fin.addCases (fun i => ?_) (fun a => ?_) k
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [show finCongr h' (finCongr h (Fin.castAdd _ (0 : Fin 1))) =
      _root_.Orientation.finSumFinrankEquiv ℝ _ _ (Sum.inl ⟨0, by simp⟩) from Fin.ext rfl,
      show Fin.cast h.symm (finCongr h (Fin.castAdd _ (0 : Fin 1))) = Fin.castAdd _ 0 from
        Fin.ext rfl, Fin.append_left]
    simp only [prodFrame, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply,
      Sum.elim_inl, Function.comp_apply, LinearMap.coe_inl]
    refine Prod.ext (funext fun k => ?_) rfl
    obtain rfl : k = 0 := Subsingleton.elim _ _
    refine (mvfderiv_val_upBasis z _).trans ?_
    show (1 : ℝ) = Pi.single (M := fun _ : Fin 1 => ℝ) 0 1 0
    simp
  · rw [show finCongr h' (finCongr h (Fin.natAdd 1 a)) =
      _root_.Orientation.finSumFinrankEquiv ℝ _ _ (Sum.inr a) from
        Fin.ext (by simp [_root_.Orientation.finSumFinrankEquiv]),
      show Fin.cast h.symm (finCongr h (Fin.natAdd 1 a)) = Fin.natAdd 1 a from Fin.ext rfl,
      Fin.append_right]
    simp only [prodFrame, Basis.reindex_apply, Equiv.symm_apply_apply, Basis.prod_apply,
      Sum.elim_inr, Function.comp_apply, LinearMap.coe_inr]
    refine Prod.ext (funext fun k => ?_) rfl
    exact map_zero _

theorem orientation_prodFrame_iff (z : Icc (0 : ℝ) 1)
    (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)))
    (y : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2))))) :
    (prodFrame z c).orientation = _root_.Orientation.prod (upBasis z).orientation y ↔
      c.orientation = y := by
  rw [show (prodFrame z c).orientation = _root_.Orientation.prod (upBasis z).orientation
    c.orientation from (_root_.Orientation.prod_basis_orientation _ c).symm]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  rcases Basis.orientation_eq_or_eq_neg c y with h' | h'
  · exact h'.symm
  · rw [h', _root_.Orientation.prod_neg_right] at h
    exact absurd h (Module.Ray.ne_neg_self _)

/-- The cylinder with the structure pulled back along `I × Y → Y`. -/
def cylinderStructure (θ : P1Lift M.orientation 1) : P1Lift (cylinder M).orientation 0 where
  toFun x := θ.toFun (proj M x) ∘ₗ splitMap M x
  continuous_toFun := by
    have h₁ : Continuous fun q : (Fin 0 → ℝ) × TangentBundle (𝓡∂ 3) (cylinder M).carrier =>
        ((fun _ : Fin 1 => mvfderiv (𝓡∂ 3) (height M) q.2.proj q.2.2),
          tangentMap (𝓡∂ 3) (𝓡 2) (proj M) q.2) :=
      (continuous_pi fun _ => (continuous_mvfderiv_bundle
          ((contMDiff_height M).of_le (by simp))).comp continuous_snd).prodMk
        (((contMDiff_proj M).continuous_tangentMap (by simp)).comp continuous_snd)
    exact θ.continuous_toFun.comp h₁
  add_finrank := by simp
  det_sign x b := by
    let D := cylinderDiffeomorph M
    obtain ⟨A, hA, hAo⟩ := preserves_cylinderDiffeomorph M x
    let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Module.finBasis ℝ _
    let z := (D x).1
    let b₁ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)))) ℝ
        (TangentSpace ((𝓡∂ 1).prod (𝓡 2)) (cylinderDiffeomorph M x)) := prodFrame z c
    have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) =
        finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) := by simp
    let b₀ : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))))) ℝ
        (TangentSpace (𝓡∂ (2 + 1)) x) := (b₁.map A.symm).reindex (finCongr hn)
    have hA' : ∀ w, mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) D x (A.symm w) = w := fun w =>
      (hA _).symm.trans (A.apply_symm_apply w)
    have hD : MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) D x :=
      D.mdifferentiable (by simp) x
    have hτ : ∀ w, mvfderiv (𝓡∂ 3) (height M) x (A.symm w) =
        mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) (D x).1 w.1 := fun w => by
      have h := mfderiv_comp (I' := (𝓡∂ 1).prod (𝓡 2)) (I'' := 𝓘(ℝ, ℝ)) x
        ((contMDiff_subtypeVal_Icc (n := 1).comp contMDiff_fst).mdifferentiableAt one_ne_zero) hD
      refine (DFunLike.congr_fun h (A.symm w)).trans ?_
      rw [ContinuousLinearMap.comp_apply, hA',
        mfderiv_comp (I' := 𝓡∂ 1) (D x) ((contMDiff_subtypeVal_Icc (n := 1)).mdifferentiableAt
          one_ne_zero) mdifferentiableAt_fst, mfderiv_fst]
      rfl
    have hπ : ∀ w, mfderiv (𝓡∂ 3) (𝓡 2) (proj M) x (A.symm w) = w.2 := fun w => by
      have h := mfderiv_comp (I' := (𝓡∂ 1).prod (𝓡 2)) (I'' := 𝓡 2) x mdifferentiableAt_snd hD
      refine (DFunLike.congr_fun h (A.symm w)).trans ?_
      rw [ContinuousLinearMap.comp_apply, hA', mfderiv_snd]
      rfl
    obtain ⟨r, hr, hiff, hdet⟩ := θ.det_sign (proj M x) c
    refine P1Lift.det_sign_of_basis (by simp) _ b₀ hr (hiff.trans ?_) ?_ b
    · have ho : b₀.orientation = (cylinder M).orientation.toFun x ↔
          b₁.orientation =
            ((Manifold.Orientation.icc 0 1).prod M.orientation).toFun (D x) := by
        rw [← hAo]
        simp only [b₀, Basis.orientation_reindex, Basis.orientation_map]
        exact reindex_map_symm_eq_iff A hn.symm _ _
      refine Iff.trans ?_ ho.symm
      exact ((orientation_prodFrame_iff z c (M.orientation.toFun (D x).2)).symm.trans
        (Eq.congr_right (by rw [orientation_upBasis]; rfl)))
    · rw [← hdet]
      congr 1
      ext i j
      refine congrArg (fun u => θ.toFun (proj M x) u i) ?_
      have h' : 3 = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2)) := by simp
      refine Eq.trans ?_ (prodFrame_apply z c θ.add_finrank h' j)
      have hj : stabilizedFrame (k := 0) (x := x) (by simp) (⇑b₀) j =
          ((0 : Fin 0 → ℝ), A.symm (b₁ (finCongr h' j))) :=
        Prod.ext (funext fun i => i.elim0) (by
          simp [stabilizedFrame, Fin.append, Fin.addCases, b₀])
      rw [hj]
      exact Prod.ext (funext fun _ => hτ _) (hπ _)

/-- The coordinate of the half line has the coordinate of the line as its differential. -/
theorem hasMFDerivAt_halfLineCoord (p : EuclideanHalfSpace 1) :
    HasMFDerivAt (𝓡∂ 1) 𝓘(ℝ, ℝ) halfLineCoord p
      (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) := by
  refine ⟨continuous_halfLineCoord.continuousAt, ?_⟩
  have key : ∀ u ∈ range (𝓡∂ 1),
      writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) p halfLineCoord u = u 0 := by
    rintro _ ⟨q, rfl⟩
    simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend, chartAt_self_eq,
      PartialEquiv.coe_trans_symm, OpenPartialHomeomorph.coe_toPartialEquiv_symm,
      ModelWithCorners.toPartialEquiv_coe_symm, Function.comp_apply, ModelWithCorners.left_inv]
    rfl
  exact (EuclideanSpace.proj (0 : Fin 1) :
    EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem self_mem_nhdsWithin key)
      (key _ ⟨chartAt (EuclideanHalfSpace 1) p p, rfl⟩)

/-- The collars of the cylinder leave the ends with unit speed. -/
theorem hasDerivAt_collarProfile_zero : HasDerivAt collarProfile 1 0 := by
  have h : HasDerivAt collarProfile ((1 * (1 + 2 * 0) - 0 * (2 * 1)) / (1 + 2 * 0) ^ 2) 0 :=
    HasDerivAt.div (hasDerivAt_id (0 : ℝ))
      (((hasDerivAt_id (0 : ℝ)).const_mul 2).const_add 1) (by norm_num)
  simpa using h

/-- Along a collar of speed `d` the height has differential `d` times the line coordinate. -/
theorem mvfderiv_height_collar
    (c : EuclideanHalfSpace 1 × M.carrier → (cylinder M).carrier)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) {φ : ℝ → ℝ} {d : ℝ}
    (hφ : HasDerivAt φ d 0) (h : ∀ p, height M (c p) = φ (halfLineCoord p.1))
    (y : M.carrier) (w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) (halfLineMk 0, y)) :
    mvfderiv (𝓡∂ 3) (height M) (c (halfLineMk 0, y))
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y) w) = d * w.1 0 := by
  have h₀ : halfLineCoord (halfLineMk 0) = 0 := by simp
  have hd : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) φ (halfLineCoord (halfLineMk 0))
      (ContinuousLinearMap.toSpanSingleton ℝ d) := by
    rw [h₀]
    exact hφ.hasFDerivAt.hasMFDerivAt
  have hcomp := HasMFDerivAt.comp (g := φ ∘ halfLineCoord)
    ((halfLineMk 0, y) : EuclideanHalfSpace 1 × M.carrier)
    (hd.comp _ (hasMFDerivAt_halfLineCoord (halfLineMk 0)))
    (hasMFDerivAt_fst (I := 𝓡∂ 1) (I' := 𝓡 2) (halfLineMk 0, y))
  have hfun : height M ∘ c = (φ ∘ halfLineCoord) ∘ Prod.fst := funext h
  rw [← hfun] at hcomp
  have hchain := mfderiv_comp (I' := 𝓡∂ 3) (I'' := 𝓘(ℝ, ℝ)) (halfLineMk 0, y)
    ((contMDiff_height M).mdifferentiableAt (by simp)) (hc.mdifferentiable (by simp) _)
  rw [hcomp.mfderiv] at hchain
  refine (DFunLike.congr_fun hchain w).symm.trans ?_
  change (w.1 0) • d = d * w.1 0
  rw [smul_eq_mul, mul_comm]

theorem mfderiv_proj_collar
    (c : EuclideanHalfSpace 1 × M.carrier → (cylinder M).carrier)
    (hc : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ c) (h : proj M ∘ c = Prod.snd)
    (y : M.carrier) (w : TangentSpace ((𝓡∂ 1).prod (𝓡 2)) (halfLineMk 0, y)) :
    mfderiv (𝓡∂ 3) (𝓡 2) (proj M) (c (halfLineMk 0, y))
      (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) c (halfLineMk 0, y) w) = w.2 := by
  have hchain := mfderiv_comp (I' := 𝓡∂ 3) (I'' := 𝓡 2) (halfLineMk 0, y)
    ((contMDiff_proj M).mdifferentiableAt (by simp)) (hc.mdifferentiable (by simp) _)
  rw [h, mfderiv_snd] at hchain
  exact (DFunLike.congr_fun hchain w).symm

end BordismB.P1Cylinder
