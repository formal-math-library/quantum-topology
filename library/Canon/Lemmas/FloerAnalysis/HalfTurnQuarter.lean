/-
A quarter turn of the half-turn manifold that is not homotopic to the identity relative to a point.
-/
import Canon.Lemmas.Manifold.HalfTurn
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Tactic

/-!
# The quarter turn of the half-turn manifold

The rotation `(x, y, z) ↦ (x, -z, y)` of space commutes with the deck transformations of the
half-turn manifold, so it descends to an orientation-preserving diffeomorphism fixing the image of
the origin.  It carries the loop along the second axis to the loop along the third, so no homotopy
fixing that point joins it to the identity.

## Main definitions

* `FloerAnalysis.HalfTurnModel.quarterTurn`: the diffeomorphism.

## Main results

* `FloerAnalysis.HalfTurnModel.preserves_quarterTurn`: it preserves the standard orientation.
* `FloerAnalysis.HalfTurnModel.not_homotopic_rel_origin`: it is not homotopic to the identity
  through maps fixing the image of the origin.
-/

open scoped Manifold ContDiff Topology unitInterval
open Manifold

noncomputable section

namespace FloerAnalysis.HalfTurnModel

/-- The rotation of space by a quarter turn about the first axis, `(x, y, z) ↦ (x, -z, y)`. -/
def quarter : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (1 : Fin 3) 2)).trans
    (LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin 3 =>
      if i = 1 then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- The coordinates of a rotated point. -/
theorem quarter_apply (z : EuclideanSpace ℝ (Fin 3)) :
    quarter z 0 = z 0 ∧ quarter z 1 = -z 2 ∧ quarter z 2 = z 1 :=
  ⟨rfl, rfl, rfl⟩

/-- Four quarter turns make the identity. -/
theorem quarter_four (z : EuclideanSpace ℝ (Fin 3)) :
    quarter (quarter (quarter (quarter z))) = z := by
  ext i
  fin_cases i <;> simp [quarter_apply]

/-- The quarter turn has determinant one. -/
theorem det_quarter :
    LinearMap.det (quarter.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] _) = 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, quarter_apply]

/-- The quarter turn preserves every orientation of space. -/
theorem map_quarter
    (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))) :
    _root_.Orientation.map (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))))
      quarter.toLinearEquiv o = o :=
  (_root_.Orientation.map_eq_iff_det_pos o _ (by simp)).mpr (by rw [det_quarter]; exact one_pos)

/-- The quarter turn carries a fibre of the covering projection into a fibre. -/
theorem proj_quarter {x y : EuclideanSpace ℝ (Fin 3)} (h : HalfTurn.proj x = HalfTurn.proj y) :
    HalfTurn.proj (quarter x) = HalfTurn.proj (quarter y) := by
  obtain ⟨x0, x1, x2⟩ := quarter_apply x
  obtain ⟨y0, y1, y2⟩ := quarter_apply y
  rw [HalfTurn.proj_eq_proj_iff_exists] at h ⊢
  rcases h with h | ⟨⟨a, ha⟩, ⟨b, hb⟩, c, hc⟩
  · refine Or.inl fun i => ?_
    obtain ⟨a, ha⟩ := h 0
    obtain ⟨b, hb⟩ := h 1
    obtain ⟨c, hc⟩ := h 2
    fin_cases i
    · exact ⟨a, by simpa [x0, y0] using ha⟩
    · exact ⟨-c, by simp only [Fin.mk_one, x1, y1, Int.cast_neg]; linarith⟩
    · exact ⟨b, by simpa [x2, y2] using hb⟩
  · exact Or.inr ⟨⟨a, by rw [x0, y0]; exact ha⟩,
      ⟨-c, by rw [x1, y1]; push_cast; linarith⟩, b, by rw [x2, y2]; exact hb⟩

/-- The map of the half-turn manifold that the quarter turn covers. -/
def turn (Q : HalfTurn) : HalfTurn :=
  HalfTurn.proj (quarter (HalfTurn.lift Q))

/-- It is covered by the quarter turn. -/
theorem turn_proj (z : EuclideanSpace ℝ (Fin 3)) :
    turn (HalfTurn.proj z) = HalfTurn.proj (quarter z) :=
  proj_quarter (HalfTurn.proj_lift _)

/-- It is smooth. -/
theorem contMDiff_turn : ContMDiff (𝓡 3) (𝓡 3) ∞ turn := by
  intro Q
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  have h := HalfTurn.isLocalDiffeomorph_proj ∞ z
  have hev : turn =ᶠ[𝓝 (HalfTurn.proj z)] HalfTurn.proj ∘ quarter ∘ h.localInverse := by
    filter_upwards [h.localInverse_eventuallyEq_right] with y hy
    calc turn y = turn (HalfTurn.proj (h.localInverse y)) := by rw [show HalfTurn.proj _ = y from hy]
      _ = HalfTurn.proj (quarter (h.localInverse y)) := turn_proj _
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  exact (HalfTurn.contMDiff_proj ∞ _).comp _
    ((quarter.toContinuousLinearEquiv.contDiff.contMDiff _).comp _ h.localInverse_contMDiffAt)

/-- Four turns make the identity. -/
theorem turn_four (Q : HalfTurn) : turn (turn (turn (turn Q))) = Q := by
  obtain ⟨z, rfl⟩ := HalfTurn.proj_surjective Q
  rw [turn_proj, turn_proj, turn_proj, turn_proj, quarter_four]

/-- The quarter turn of the half-turn manifold, as a diffeomorphism. -/
def quarterTurn : HalfTurn ≃ₘ⟮𝓡 3, 𝓡 3⟯ HalfTurn where
  toFun := turn
  invFun := turn ∘ turn ∘ turn
  left_inv := turn_four
  right_inv := turn_four
  contMDiff_toFun := contMDiff_turn
  contMDiff_invFun := contMDiff_turn.comp (contMDiff_turn.comp contMDiff_turn)

/-- The half-turn manifold is connected. -/
theorem connectedSpace : ConnectedSpace HalfTurn :=
  HalfTurn.proj_surjective.connectedSpace HalfTurn.continuous_proj

/-- The image of the origin. -/
def origin : HalfTurn :=
  HalfTurn.proj 0

/-- The quarter turn fixes the image of the origin. -/
theorem quarterTurn_origin : quarterTurn origin = origin := by
  show turn (HalfTurn.proj 0) = HalfTurn.proj 0
  rw [turn_proj, map_zero]

/-- The quarter turn preserves the standard orientation. -/
theorem preserves_quarterTurn :
    HalfTurn.orientation.Preserves HalfTurn.orientation quarterTurn := by
  have hloc : ∀ Q ∈ (Set.univ : Set HalfTurn),
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ quarterTurn Q :=
    fun Q _ => quarterTurn.isLocalDiffeomorph Q
  have hconn : IsPreconnected (Set.univ : Set HalfTurn) :=
    connectedSpace.toPreconnectedSpace.isPreconnected_univ
  suffices h0 : HalfTurn.orientation.PreservesAt HalfTurn.orientation quarterTurn origin from
    fun Q => Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞)
      (by simp) hconn hloc (Set.mem_univ _) h0 (Set.mem_univ Q)
  have hd : ∀ v : EuclideanSpace ℝ (Fin 3),
      (mfderiv (𝓡 3) (𝓡 3) turn (HalfTurn.proj 0) v : EuclideanSpace ℝ (Fin 3)) = quarter v := by
    have hp : MDifferentiable (𝓡 3) (𝓡 3) HalfTurn.proj :=
      (HalfTurn.contMDiff_proj ∞).mdifferentiable (by simp)
    have hq : MDifferentiable (𝓡 3) (𝓡 3) quarter :=
      quarter.toContinuousLinearEquiv.differentiable.mdifferentiable
    have h := mfderiv_comp (0 : EuclideanSpace ℝ (Fin 3))
      ((contMDiff_turn.mdifferentiable (by simp)) _) (hp 0)
    rw [show turn ∘ HalfTurn.proj = HalfTurn.proj ∘ quarter from funext turn_proj,
      mfderiv_comp _ (hp _) (hq _), map_zero, mfderiv_eq_fderiv,
      show fderiv ℝ quarter 0 = (quarter.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
        EuclideanSpace ℝ (Fin 3)) from quarter.toContinuousLinearEquiv.fderiv] at h
    intro v
    rcases HalfTurn.isDeckLinear_mfderiv_proj 0 with hL | hL
    · have := DFunLike.congr_fun h v
      erw [hL] at this
      exact this.symm
    · have := DFunLike.congr_fun h (HalfTurn.rot v)
      erw [hL] at this
      refine (Eq.trans ?_ this.symm).trans ?_
      · exact congrArg _ (HalfTurn.rot_rot v).symm
      · show HalfTurn.rot (quarter (HalfTurn.rot v)) = quarter v
        ext i
        fin_cases i <;> simp [HalfTurn.rot_apply, quarter_apply]
  refine ⟨quarter.toLinearEquiv, fun v => (hd v).symm, ?_⟩
  exact (congrArg _ (map_quarter _)).trans (DFunLike.congr_fun (_root_.Orientation.reindex_refl
    (R := ℝ) (M := EuclideanSpace ℝ (Fin 3))) _)

attribute [local instance] FlatTorus.halfTurnAction FlatTorus.continuousConstVAdd_halfTurnAction
  FlatTorus.isCancelVAdd_halfTurnAction

/-- The projection of the torus is a covering map. -/
theorem isCoveringMap_mk : IsCoveringMap HalfTurn.mk :=
  (isAddQuotientCoveringMap_quotientMk_of_properlyDiscontinuousVAdd (G := ZMod 2)
    (E := FlatTorus 3)).isCoveringMap

/-- The segment of the second axis over the unit interval. -/
def segment : C(I, EuclideanSpace ℝ (Fin 3)) :=
  ⟨fun t => (t : ℝ) • EuclideanSpace.single 1 1, by fun_prop⟩

/-- The coordinates of a point of the segment. -/
theorem segment_apply (t : I) (i : Fin 3) : segment t i = if i = 1 then (t : ℝ) else 0 := by
  by_cases h : i = 1 <;> simp [segment, h]

/-- Paths of space with the same start whose images in the half-turn manifold are homotopic with
ends fixed have the same end. -/
theorem eq_of_homotopicRel_proj (c₀ c₁ : C(I, EuclideanSpace ℝ (Fin 3))) (h0 : c₀ 0 = c₁ 0)
    (h : ((⟨HalfTurn.proj, HalfTurn.continuous_proj⟩ : C(_, HalfTurn)).comp c₀).HomotopicRel
      ((⟨HalfTurn.proj, HalfTurn.continuous_proj⟩ : C(_, HalfTurn)).comp c₁) {0, 1}) :
    c₀ 1 = c₁ 1 := by
  let T : C(EuclideanSpace ℝ (Fin 3), FlatTorus 3) :=
    ⟨FlatTorus.proj, FlatTorus.isLocalHomeomorph_proj.continuous⟩
  have hs₀ : ((⟨HalfTurn.proj, HalfTurn.continuous_proj⟩ : C(_, HalfTurn)).comp c₀) 0 =
      HalfTurn.mk (T (c₀ 0)) := rfl
  have hs₁ : ((⟨HalfTurn.proj, HalfTurn.continuous_proj⟩ : C(_, HalfTurn)).comp c₁) 0 =
      HalfTurn.mk (T (c₀ 0)) := by rw [h0]; rfl
  have hl := isCoveringMap_mk.homotopicRel_liftPath h (T (c₀ 0)) hs₀ hs₁
  rw [← (isCoveringMap_mk.eq_liftPath_iff' (Γ := T.comp c₀) hs₀).2 ⟨rfl, rfl⟩,
    ← (isCoveringMap_mk.eq_liftPath_iff' (Γ := T.comp c₁) hs₁).2
      ⟨rfl, congrArg T h0.symm⟩] at hl
  have cov : IsCoveringMap ((↑) : ℝ → AddCircle (1 : ℝ)) := AddCircle.isCoveringMap_coe 1
  ext i
  let P : C(FlatTorus 3, AddCircle (1 : ℝ)) := ⟨fun q => q i, (continuous_apply i :
    Continuous fun q : UnitAddTorus (Fin 3) => q i)⟩
  let C₀ : C(I, ℝ) := ⟨fun t => c₀ t i, by fun_prop⟩
  let C₁ : C(I, ℝ) := ⟨fun t => c₁ t i, by fun_prop⟩
  have hcoord : (P.comp (T.comp c₀)).HomotopicRel (P.comp (T.comp c₁)) {0, 1} :=
    hl.map fun H => H.compContinuousMap P
  have z0 : P.comp (T.comp c₀) 0 = ((c₀ 0 i : ℝ) : AddCircle (1 : ℝ)) := rfl
  have z1 : P.comp (T.comp c₁) 0 = ((c₀ 0 i : ℝ) : AddCircle (1 : ℝ)) := by rw [h0]; rfl
  have e := cov.liftPath_apply_one_eq_of_homotopicRel hcoord _ z0 z1
  rwa [← (cov.eq_liftPath_iff' (Γ := C₀) z0).2 ⟨rfl, rfl⟩,
    ← (cov.eq_liftPath_iff' (Γ := C₁) z1).2
      ⟨rfl, congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x i) h0.symm⟩] at e

/-- The loop along the second axis and its quarter turn, the loop along the third axis, are not
homotopic with their ends fixed. -/
theorem not_homotopicRel_segment {γ₀ γ₁ : C(I, HalfTurn)}
    (h₀ : ∀ t, γ₀ t = HalfTurn.proj (segment t))
    (h₁ : ∀ t, γ₁ t = HalfTurn.proj (quarter (segment t))) :
    ¬ γ₀.HomotopicRel γ₁ {0, 1} := by
  intro hrel
  let q : C(EuclideanSpace ℝ (Fin 3), EuclideanSpace ℝ (Fin 3)) := ⟨quarter, quarter.continuous⟩
  have hzero : segment 0 = 0 := by ext i; simp [segment_apply]
  have e := eq_of_homotopicRel_proj segment (q.comp segment)
    (by show segment 0 = quarter (segment 0); rw [hzero, map_zero])
    (hrel.map fun H => H.cast (ContinuousMap.ext h₀) (ContinuousMap.ext h₁))
  have e' : (segment 1) 1 = (quarter (segment 1)) 1 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
  simp [segment_apply, quarter_apply] at e'

/-- No continuous family of maps fixing the image of the origin joins the identity to the quarter
turn. -/
theorem not_homotopic_rel_origin :
    ¬ ∃ F : C(I × HalfTurn, HalfTurn), (∀ Q, F (0, Q) = Q) ∧ (∀ Q, F (1, Q) = quarterTurn Q) ∧
      ∀ t, F (t, origin) = origin := by
  rintro ⟨F, hF0, hF1, hFfix⟩
  let γ₀ : C(I, HalfTurn) :=
    ⟨fun t => HalfTurn.proj (segment t), HalfTurn.continuous_proj.comp segment.continuous⟩
  let γ₁ : C(I, HalfTurn) := ⟨fun t => HalfTurn.proj (quarter (segment t)),
    HalfTurn.continuous_proj.comp (quarter.continuous.comp segment.continuous)⟩
  have hzero : segment 0 = 0 := by ext i; simp [segment_apply]
  have hone : FlatTorus.proj (segment 1) = FlatTorus.proj 0 := by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = 1 then -1 else 0, ?_⟩
    by_cases h : i = 1 <;> simp [segment_apply, h]
  have hone' : FlatTorus.proj (quarter (segment 1)) = FlatTorus.proj 0 := by
    refine FlatTorus.proj_eq_proj_iff.2 fun i => ⟨if i = 2 then -1 else 0, ?_⟩
    fin_cases i <;> simp [segment_apply, quarter_apply]
  have hend : ∀ t : I, t = 0 ∨ t = 1 → γ₀ t = origin := by
    rintro t (rfl | rfl)
    · exact congrArg HalfTurn.proj hzero
    · exact congrArg HalfTurn.mk hone
  have hrel : γ₀.HomotopicRel γ₁ {0, 1} := ⟨{
    toFun := fun p => F (p.1, γ₀ p.2)
    continuous_toFun := F.continuous.comp (continuous_fst.prodMk (γ₀.continuous.comp continuous_snd))
    map_zero_left := fun t => hF0 _
    map_one_left := fun t => (hF1 _).trans (turn_proj _)
    prop' := fun s t ht => by
      show F (s, γ₀ t) = γ₀ t
      rw [hend t ht, hFfix] }⟩
  exact not_homotopicRel_segment (fun _ => rfl) (fun _ => rfl) hrel

end FloerAnalysis.HalfTurnModel
