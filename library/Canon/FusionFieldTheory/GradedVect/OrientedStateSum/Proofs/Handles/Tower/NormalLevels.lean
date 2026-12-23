/-
The levels of the standard tower with the frames of their normal vectors.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.NormalSimplices
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.Tower.StandardLevels

/-!
# The levels of a tower with the frames of their normal vectors

With frames of normal vectors the planar surface of a level is the graph of the level with the
frames of its gradient, and the edge from the product of the level to its stabilisation is the
graph of the product with the coordinate `z` turned back and the paths of frames run. All of them
are formulas in the point and the gradient, so they agree wherever two levels do.

## Main definitions

* `FusionFieldTheory.Handles.Tower.shiftTime`, `FusionFieldTheory.Handles.Tower.shiftAngle`: the
  time and the angle of the turn along the edge of a shift.
* `FusionFieldTheory.Handles.Tower.IsNormalShift`: a shift by such an edge.

## Main results

* `FusionFieldTheory.Handles.Tower.NormalFrames.exists_normalBand`: **the edge is a band.**
* `FusionFieldTheory.Handles.Tower.exists_normalPlanarShifts`: **the levels as planar surfaces
  with the frames of their normal vectors, shifted to both chains.**
-/

open Bundle BordismB Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace Surface.StandardModel
open scoped Manifold ContDiff Gradient

noncomputable section

namespace FusionFieldTheory.Handles.Tower

/-- The angle of the turn that reflects `z` for either chain. -/
def chainAngle (i : Fin 2) : ℝ := ![0, Real.pi] i

/-- The time of the edge of a shift. -/
def shiftTime (s : ExtSimplex 1) : ℝ := Real.smoothTransition (s.1 1)

/-- The angle of the turn along the edge of a shift, back to none. -/
def shiftAngle (i : Fin 2) (s : ExtSimplex 1) : ℝ := chainAngle i * (1 - shiftTime s)

/-- At the angle of a chain the lift is the turned point in the coordinates of a level. -/
theorem extendZeroProd_turnedLift_chainAngle (i : Fin 2) (v : EuclideanSpace ℝ (Fin 3)) :
    extendZeroProd 2 2 (turnedLift (chainAngle i) v) =
      extendZeroProd 1 2 (planeCoords (chainTurn i v)) := by
  fin_cases i
  · exact extendZeroProd_turnedLift_zero v
  · exact extendZeroProd_turnedLift_pi v

/-- The turns of the chains are isometric involutions fixing the coordinates of the plane. -/
theorem chainTurn_properties (i : Fin 2) :
    (∀ a b, inner ℝ (chainTurn i a) (chainTurn i b) = inner ℝ a b) ∧
      (∀ a, chainTurn i (chainTurn i a) = a) ∧
      ∀ a, chainTurn i a 0 = a 0 ∧ chainTurn i a 1 = a 1 := by
  refine ⟨fun a b => ?_, fun a => ?_, fun a => ?_⟩
  · fin_cases i
    · rfl
    · exact reflectZ.inner_map_map a b
  · ext k
    fin_cases i <;> fin_cases k <;> simp [chainTurn, Surface.coordFlip_apply]
  · fin_cases i <;> simp [chainTurn, Surface.coordFlip_apply]

/-- The signed height that a turn preserves has the turned gradient times the sign. -/
theorem gradient_chainTurn (i : Fin 2) {h : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hh : ContDiff ℝ ∞ h) (hR : ∀ q, h (chainTurn i q) = h q) (q : EuclideanSpace ℝ (Fin 3)) :
    ∇ (fun q => chainSign i * h q) (chainTurn i q) = chainSign i • chainTurn i (∇ h q) := by
  obtain ⟨hiso, hinv, -⟩ := chainTurn_properties i
  have h1 : fderiv ℝ h q = (fderiv ℝ h (chainTurn i q)).comp (chainTurn i) := by
    have h2 := ((hh.differentiable (by simp) (chainTurn i q)).hasFDerivAt.comp q
      (chainTurn i).hasFDerivAt).fderiv
    rwa [show h ∘ chainTurn i = h from funext hR] at h2
  refine ext_inner_right ℝ fun v => ?_
  rw [gradient, InnerProductSpace.toDual_symm_apply, inner_smul_left, RCLike.conj_to_real,
    ← hinv v, hiso, gradient, InnerProductSpace.toDual_symm_apply,
    ((hh.differentiable (by simp) _).hasFDerivAt.const_mul (chainSign i)).fderiv, h1]
  simp [hinv]

/-- The lift depends smoothly on the point and on the angle. -/
theorem contDiff_turnedLift :
    ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) => turnedLift z.1 z.2 := by
  refine (contDiff_pi.2 fun k => ?_).prodMk (contDiff_pi.2 fun k => ?_) <;>
    fin_cases k <;> · simp; fun_prop

/-- The lift with a height, in coordinates. -/
theorem withHeight_turnedLift (θ : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    withHeight 2 (turnedLift θ a, c) = ((turnedLift θ a).1, ![a 1, a 0, c]) := by
  refine Prod.ext rfl ((withHeight_snd _ _).trans (funext fun k => ?_))
  fin_cases k <;> simp [turnedLift]

/-- Lifting a vector with a height and projecting returns it. -/
theorem turnedBase_withHeight (θ : ℝ) (a : EuclideanSpace ℝ (Fin 3)) (c : ℝ) :
    turnedBase θ (withHeight 2 (turnedLift θ a, c)) = a :=
  (congrArg (turnedBase θ) (withHeight_turnedLift θ a c)).trans (turnedBase_turnedLift θ a c).1

/-- At the ends of an edge a mixture of intervals is either tuple. -/
theorem mixIntervals_spatial_const {k : ℕ} (I I' : IntSimplex k 0) (j : Fin 2)
    (f : Fin (0 + 1) → Fin (1 + 1)) (hf : f 0 = j) :
    (mixIntervals I I').spatial f = ![I, I'] j := by
  refine IntSimplex.ext (funext fun i => funext fun s => ?_)
    (funext fun i => funext fun s => ?_) <;>
  · obtain rfl := ExtSimplex.eq_vertex_zero s
    show _ + _ = _
    rw [ExtSimplex.map_vertex, hf]
    fin_cases j <;> simp [ExtSimplex.vertex, Real.smoothTransition.zero, Real.smoothTransition.one]

/-- The time of the edge of a shift at its ends. -/
theorem shiftTime_map (j : Fin 2) (f : Fin (0 + 1) → Fin (1 + 1)) (hf : f 0 = j)
    (s : ExtSimplex 0) : shiftTime (ExtSimplex.map f s) = (j : ℕ) := by
  obtain rfl := ExtSimplex.eq_vertex_zero s
  rw [ExtSimplex.map_vertex, hf]
  fin_cases j <;>
    simp [shiftTime, ExtSimplex.vertex, Real.smoothTransition.zero, Real.smoothTransition.one]

variable {X X' Q Q' : Type} [TopologicalSpace X] [TopologicalSpace X']
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 2)) E)]
  {E' : X' → Type} [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 3)) E')]
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E']
  {φ : Q → OrthonormalFrameB 2 E} {φ' : Q' → OrthonormalFrameB 3 E'}
  {Φ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E × ℝ → TotalSpace (EuclideanSpace ℝ (Fin 3)) E'}
  {f : EuclideanSpace ℝ (Fin 3) → OrthonormalFrameB 3 E'} {h : EuclideanSpace ℝ (Fin 3) → ℝ}
  {c : ℝ}

/-- **A shift by frames of normal vectors.** The shift retimes the height of the chain `i` with
the frames `f` and goes on by the graph of the product of the level `c` of `h`, its `z` turned
back and its frames run. -/
def IsNormalShift (N : NormalFrames φ φ' Φ f) (i : Fin 2) (T : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c' : ℝ) (h : EuclideanSpace ℝ (Fin 3) → ℝ) (c : ℝ)
    (I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 0)
    {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    {hq : closedCells.HasUnitFaces 2 (oriented E') (zeroIndex 1) q}
    {x : (closedCells 2 (n := 1) (oriented E')).Obj}
    (s : hoCat.mk (surfaceObj q hq) ≅ hoCat.mk x) : Prop :=
  IsRetimedShift E' T c' f I (fun σ => σ.1.2 0 =
    N.liftGraph i (fun _ q => h q - c) (shiftAngle i) shiftTime σ.1.1) s

variable {S : Type} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {o : Manifold.Orientation (𝓡 2) S} {Ψ : S → EuclideanSpace ℝ (Fin 3)}

omit [CompactSpace S] in
/-- Where positive bases followed by the gradient are positive a level is regular. -/
theorem gradient_ne_zero_of_positive
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ h (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) (x : S) :
    ∇ h (Ψ x) ≠ 0 := fun h0 => by
  have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
    ⟨Fin.cast (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0⟩
  have : FiniteDimensional ℝ (TangentSpace (𝓡 2) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 2)))
  refine (hor x (Orientation.someBasis (o.toFun x) (Fintype.card_fin _))
    (Orientation.someBasis_orientation _ _)).ne' (Matrix.det_eq_zero_of_row_eq_zero 2 fun j => ?_)
  simp [h0]

namespace NormalFrames

variable [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] (N : NormalFrames φ φ' Φ f)

/-- **The band of a level.** Along the edge of a shift the product of a level, its `z` turned back
and its frames run, is a band. -/
theorem exists_normalBand (i : Fin 2) (hh : ContDiff ℝ ∞ h)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | h q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ h (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 1)
    (hbtw : ∀ t x, ((I 0).b 0 (timePoint t) < Ψ x 1 ∧
        Ψ x 1 < (I 0).a (Fin.last _) (timePoint t)) ∧
      (I 1).b 0 (timePoint t) < Ψ x 0 ∧ Ψ x 0 < (I 1).a (Fin.last _) (timePoint t)) :
    ∃ (σ : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋1⦌)
      (H : (Fin 1 → ℝ) → S → (Fin 2 → ℝ) × (Fin 2 → ℝ)) (g : (Fin 1 → ℝ) × (S × ℝ) → X')
      (A : ∀ q, EuclideanSpace ℝ (Fin 2) × ℝ →ₗ[ℝ] E' (g q)),
      (∀ t x, H t x = turnedLift (shiftAngle i (timePoint t)) (Ψ x)) ∧
      IsBetween σ ∧ σ.1.1 = I ∧
      IsBand φ' o σ.1.1 (fun t y => withHeight 2 (H t y.1,
        (1 - y.2) * (σ.1.1 2).a 0 (timePoint t) +
          y.2 * (σ.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
      σ.1.2 0 = bandGraph (fun t y => withHeight 2 (H t y.1,
        (1 - y.2) * (σ.1.1 2).a 0 (timePoint t) +
          y.2 * (σ.1.1 2).b (Fin.last _) (timePoint t))) g A ∧
      σ.1.2 0 = N.liftGraph i (fun _ q => h q - c) (shiftAngle i) shiftTime I := by
  have hmem : ∀ x, h (Ψ x) = c := fun x => hΨr.le (mem_range_self x)
  have hgr : ∀ q, ∇ (fun q => h q - c) q = ∇ h q := fun q => by
    rw [gradient, gradient, fderiv_sub_const]
  have hne : ∀ x, ∇ (fun q => h q - c) (Ψ x) ≠ 0 := fun x h0 => by
    rw [hgr] at h0
    exact gradient_ne_zero_of_positive hor x h0
  let w : S → NormalVector := fun x => ⟨_, hne x⟩
  have hw : Continuous w := Continuous.subtype_mk
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hh.continuous_fderiv (by simp))).comp hΨ.continuous).congr fun x => (hgr (Ψ x)).symm) _
  let τ : (Fin 1 → ℝ) → ℝ := fun t => Real.smoothTransition (t 0)
  let θ : (Fin 1 → ℝ) → ℝ := fun t => chainAngle i * (1 - τ t)
  have hτs : ∀ t, shiftTime (timePoint t) = τ t := fun t => rfl
  have hτ : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp (contDiff_apply ℝ ℝ (0 : Fin 1))
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.mul (contDiff_const.sub hτ)
  let H : (Fin 1 → ℝ) → S → (Fin 2 → ℝ) × (Fin 2 → ℝ) := fun t x => turnedLift (θ t) (Ψ x)
  have hH : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) ∞
      (fun z : (Fin 1 → ℝ) × S => H z.1 z.2) := by
    have h1 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
        (fun z : (Fin 1 → ℝ) × S => θ z.1) := hθ.contMDiff.comp contMDiff_fst
    have h2 : ContMDiff (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (𝓡 3) ∞
        (fun z : (Fin 1 → ℝ) × S => Ψ z.2) := hΨ.comp contMDiff_snd
    exact contDiff_turnedLift.comp_contMDiff
      (f := fun z : (Fin 1 → ℝ) × S => (θ z.1, Ψ z.2)) (h1.prodMk_space h2)
  have hdH : ∀ t x v, mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (H t) x v =
      turnedLift (θ t) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) := fun t x v =>
    mfderiv_continuousLinearMap_comp (turnedLift (θ t)) (hΨ.mdifferentiableAt (by simp)) v
  have hinj : ∀ t, Function.Injective (turnedLift (θ t)) := fun t a b hab => by
    rw [← turnedBase_withHeight (θ t) a 0, hab, turnedBase_withHeight]
  have hdinj : ∀ t x, Function.Injective
      (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (H t) x) := fun t x v v' hv => by
    rw [hdH, hdH] at hv
    exact hΨd x (hinj t hv)
  obtain ⟨C, hC⟩ := (isCompact_range hΨ.continuous).isBounded.exists_norm_le
  have hbdd : Bornology.IsBounded (range fun z : (Fin 1 → ℝ) × S => (H z.1 z.2).1) := by
    refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := max C 0)).subset ?_
    rintro _ ⟨⟨t, x⟩, rfl⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (le_max_right C 0)]
    intro k
    refine le_max_of_le_left (le_trans ?_ ((PiLp.norm_apply_le (Ψ x) 2).trans
      (hC _ (mem_range_self x))))
    fin_cases k <;> simp [H, turnedLift]
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)
    · exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)
  let pt : (Fin 1 → ℝ) × S × ℝ → ℝ × EuclideanSpace ℝ (Fin 3) × NormalVector := fun z =>
    (τ z.1, Ψ z.2.1, w z.2.1)
  have hpt : Continuous pt := (hτ.continuous.comp continuous_fst).prodMk
    ((hΨ.continuous.prodMk hw).comp (continuous_fst.comp continuous_snd))
  let g : (Fin 1 → ℝ) × S × ℝ → X' := fun z => N.spaceBase i (pt z)
  let A : ∀ z, ((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ →ₗ[ℝ] E' (g z) := fun z =>
    (N.spaceMap i (pt z)).comp (((turnedBase (θ z.1)).comp (withHeight 2)).prod
      (ContinuousLinearMap.snd ℝ _ _)).toLinearMap
  have hA : Continuous fun z : ((Fin 1 → ℝ) × S × ℝ) × (((Fin 2 → ℝ) × (Fin 2 → ℝ)) × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) (g z.1) (A z.1 z.2) :=
    (N.continuous_spaceMap i).comp ((hpt.comp continuous_fst).prodMk
      ((contDiff_turnedBase.continuous.comp ((hθ.continuous.comp (continuous_fst.comp
        continuous_fst)).prodMk ((withHeight 2).continuous.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd)))
  have hAval : ∀ z (v : TangentSpace (𝓡 2) z.2.1) (d : ℝ),
      A z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (H z.1) z.2.1 v, d) =
        N.spaceMap i (pt z) (mfderiv (𝓡 2) (𝓡 3) Ψ z.2.1 v, d) := fun z v d => by
    rw [hdH]
    exact congrArg (fun a => N.spaceMap i (pt z) (a, d)) (turnedBase_withHeight _ _ _)
  have hker : ∀ x v, inner ℝ (w x).1 (mfderiv (𝓡 2) (𝓡 3) Ψ x v : EuclideanSpace ℝ (Fin 3)) = 0 :=
    fun x v => inner_gradient_eq_zero (T := fun q => h q - c) (by
      rw [fderiv_sub_const]
      exact fderiv_mfderiv_level hh hΨ hmem x v)
  have hfr : ∀ t d, IsFraming φ' o (H t) (fun x => g (t, x, d)) fun x => A (t, x, d) :=
    fun t d => ⟨(N.continuous_spaceBase i).comp (hpt.comp
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))),
      hA.comp (((continuous_const (y := t)).prodMk (continuous_fst.prodMk
        continuous_const)).prodMk continuous_snd), fun x b hb => by
      obtain ⟨y, hy⟩ := N.space_positive i (τ t) (Ψ x) (w x) _ _ (hker x _) (hker x _)
        (by simpa only [w, hgr] using hor x b hb)
      refine ⟨y, fun k => Eq.trans ?_ (hy k)⟩
      fin_cases k
      · exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) (hAval (t, x, d) _ 0)
      · exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) (hAval (t, x, d) _ 0)
      · refine congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) ?_
        exact congrArg (fun a => N.spaceMap i (pt (t, x, d)) (a, (1 : ℝ)))
          ((congrArg (fun v => turnedBase (θ t) (withHeight 2 (v, (1 : ℝ))))
            (map_zero (turnedLift (θ t))).symm).trans (turnedBase_withHeight (θ t) 0 1))⟩
  have hbtw' : ∀ t x, ((I 0).b 0 (timePoint t) < (H t x).2 0 ∧
      (H t x).2 0 < (I 0).a (Fin.last _) (timePoint t)) ∧
      (I 1).b 0 (timePoint t) < (H t x).2 1 ∧ (H t x).2 1 < (I 1).a (Fin.last _) (timePoint t) :=
    fun t x => by simpa [H, turnedLift] using hbtw t x
  obtain ⟨σ, hσI, hσG, hσb⟩ := exists_surfaceSimplex hH (fun t => (hinj t).comp hΨi) hdinj I hbdd
    (fun t x => (hbtw' t x).1) (fun t x => (hbtw' t x).2)
    ((N.continuous_spaceBase i).comp hpt) A hA fun z u d hz => by
      obtain ⟨h1, rfl⟩ := N.spaceMap_eq_zero i _ _ _ (hker _ u) ((hAval z u d).symm.trans hz)
      exact ⟨hΨd z.2.1 (h1.trans (map_zero _).symm), rfl⟩
  obtain ⟨g', A', hB, hBG⟩ := exists_isBand_productGraph hH (fun t => (hinj t).comp hΨi) hbdd
    σ.1.1 (fun t x k hk => by
      rw [hσI, withHeight_snd]
      fin_cases k
      · exact (hbtw' t x).1
      · exact (hbtw' t x).2
      · exact absurd hk (by simp)) hA hfr
  refine ⟨σ, H, g', A', fun t x => rfl, hσb, hσI, hB, ?_, ?_⟩
  · rw [hBG, hσI]
    exact hσG
  · have hpoint : ∀ (t : Fin 1 → ℝ) (x : S) (d : ℝ), (productPoint H (t, x, d)).toInf =
        Total.toInf (((turnedLift (θ t) (Ψ x)).1, ![Ψ x 1, Ψ x 0, d], timePoint t) :
          Total 2 3 1) := fun t x d =>
      congrArg (fun p : (Fin 2 → ℝ) × (Fin 3 → ℝ) =>
        Total.toInf ((p.1, p.2, timePoint t) : Total 2 3 1)) (withHeight_turnedLift (θ t) (Ψ x) d)
    have hvec : ∀ (t : Fin 1 → ℝ) (x : S) v (d : ℝ), extendZeroProd 2 3 (withHeight 2
          (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 2 → ℝ) × (Fin 2 → ℝ)) (H t) x v, d)) =
        extendZeroProd 2 3 ((turnedLift (θ t) (mfderiv (𝓡 2) (𝓡 3) Ψ x v)).1,
          ![(show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) Ψ x v) 1,
            (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡 2) (𝓡 3) Ψ x v) 0, d]) :=
      fun t x v d => by
      rw [hdH]
      exact congrArg (extendZeroProd 2 3) (withHeight_turnedLift _ _ _)
    rw [hσG]
    refine Set.ext fun z => ⟨?_, ?_⟩
    · rintro ⟨⟨t, x, d⟩, hd, v, e, rfl⟩
      refine ⟨timePoint t, Ψ x, mfderiv (𝓡 2) (𝓡 3) Ψ x v, d, e, hne x, sub_eq_zero.2 (hmem x),
        ?_, by rw [fderiv_sub_const]; exact fderiv_mfderiv_level hh hΨ hmem x v,
        Prod.ext (Prod.ext (hpoint t x d) (hvec t x v e)) ?_⟩
      · intro k
        fin_cases k
        · exact ⟨((I 0).lt 0 _).trans (hbtw t x).1.1, (hbtw t x).1.2.trans ((I 0).lt _ _)⟩
        · exact ⟨((I 1).lt 0 _).trans (hbtw t x).2.1, (hbtw t x).2.2.trans ((I 1).lt _ _)⟩
        · exact hd
      · exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) (hAval (t, x, d) v e)
    · rintro ⟨s, q, a, d, e, hq, hT, hb, ha, rfl⟩
      obtain ⟨x, rfl⟩ := hΨr.ge (sub_eq_zero.1 hT)
      rw [fderiv_sub_const] at ha
      obtain ⟨v, rfl⟩ := exists_mfderiv_eq hh hΨ hΨd hmem hor x a ha
      obtain ⟨t, rfl⟩ : ∃ t, timePoint t = s := ⟨_, timePoint_tail s⟩
      refine ⟨(t, x, d), hb 2, v, e,
        Prod.ext (Prod.ext (hpoint t x d) (hvec t x v e)) ?_⟩
      exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) _) (hAval (t, x, d) v e)

omit [MulAction (Matrix.rotationGroup 3) Q']
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  [FiberBundle (EuclideanSpace ℝ (Fin 3)) E'] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 3)) E'] in
/-- **The graph of the product at the time zero** is that of the product of the level of the
turned height, the upward vector going to its gradient. -/
theorem liftGraph_eq_levelProductGraph (i : Fin 2) (hh : ContDiff ℝ ∞ h)
    (hR : ∀ q, h (chainTurn i q) = h q) {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : T = fun q => chainSign i * h q) {c' : ℝ} (hc : c' = chainSign i * c)
    {θ τ : ExtSimplex 0 → ℝ} (hθ : ∀ s, θ s = chainAngle i) (hτ : ∀ s, τ s ≤ 0)
    (I : ∀ k : Fin 3, IntSimplex (surfaceSteps k) 0) {P : EuclideanSpace ℝ (Fin 3) → Prop}
    (hP : ∀ q, T q = c' → P q) (hne : ∀ q, h q = c → ∇ h q ≠ 0)
    {e : Subtype P → OrthonormalFrameB 3 E'} (he : ∀ q, e q = f q.1) :
    N.liftGraph i (fun _ q => h q - c) θ τ I =
      levelProductGraph T c' I (fun q w => w.1 + w.2 • ∇ T q) e := by
  obtain ⟨hiso, hinv, hplane⟩ := chainTurn_properties i
  have hs : chainSign i ≠ 0 := by fin_cases i <;> norm_num [chainSign]
  have hgr : ∀ q, ∇ (fun q => h q - c) q = ∇ h q := fun q => by
    rw [gradient, gradient, fderiv_sub_const]
  have hgT : ∀ q, ∇ T (chainTurn i q) = chainSign i • chainTurn i (∇ h q) :=
    hT ▸ gradient_chainTurn i hh hR
  have hdT : ∀ q a, fderiv ℝ T (chainTurn i q) (chainTurn i a) = chainSign i * fderiv ℝ h q a :=
    fun q a => by
      rw [← InnerProductSpace.toDual_symm_apply (y := fderiv ℝ T _), ← gradient, hgT,
        inner_smul_left, RCLike.conj_to_real, hiso, gradient, InnerProductSpace.toDual_symm_apply]
  have hpoint : ∀ (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (s : ExtSimplex 0),
      Total.toInf (((turnedLift (θ s) q).1, ![q 1, q 0, t], s) : Total 2 3 0) =
        Total.toInf ((fun _ => chainTurn i q 2, ![chainTurn i q 1, chainTurn i q 0, t],
          ExtSimplex.vertex 0) : Total 1 3 0) := fun q t s => by
    rw [hθ, ExtSimplex.eq_vertex_zero s, (hplane q).1, (hplane q).2]
    have h1 := congrArg Prod.fst (extendZeroProd_turnedLift_chainAngle i q)
    exact Prod.ext h1 rfl
  have hvec : ∀ (a : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (s : ExtSimplex 0),
      extendZeroProd 2 3 ((turnedLift (θ s) a).1, ![a 1, a 0, t]) =
        (extendZero 1 fun _ => chainTurn i a 2, ![chainTurn i a 1, chainTurn i a 0, t]) :=
    fun a t s => by
    rw [hθ, (hplane a).1, (hplane a).2]
    have h1 := congrArg Prod.fst (extendZeroProd_turnedLift_chainAngle i a)
    exact Prod.ext h1 rfl
  ext z
  constructor
  · rintro ⟨s, q, a, t, d, hw, hq, hb, ha, rfl⟩
    have hTq : T (chainTurn i q) = c' := by rw [hT, hc]; simp [hR, sub_eq_zero.1 hq]
    rw [fderiv_sub_const] at ha
    refine ⟨⟨chainTurn i q, hP _ hTq⟩, chainTurn i a, t, d, hTq, by rw [hdT, ha, mul_zero], ?_,
      Prod.ext (Prod.ext (hpoint q t s) (hvec a d s)) ?_⟩
    · rw [(hplane q).1, (hplane q).2, ← ExtSimplex.eq_vertex_zero s]
      exact hb
    · refine (N.space_start i (τ s) q _ a d (inner_gradient_eq_zero (T := fun q => h q - c)
        (by rw [fderiv_sub_const]; exact ha)) (hτ s)).trans ?_
      simp only [hgT, hgr, smul_smul]
      rw [he]
  · rintro ⟨⟨q, hPq⟩, u, t, d, hTq, hu, hb, rfl⟩
    obtain ⟨q, rfl⟩ : ∃ r, chainTurn i r = q := ⟨_, hinv q⟩
    obtain ⟨a, rfl⟩ : ∃ a, chainTurn i a = u := ⟨_, hinv u⟩
    have hq : h q = c := by
      rw [hT, hc] at hTq
      simpa [hR, hs] using hTq
    rw [hdT, mul_eq_zero] at hu
    have ha := hu.resolve_left hs
    have hw : ∇ (fun q => h q - c) q ≠ 0 := by rw [hgr]; exact hne q hq
    refine ⟨ExtSimplex.vertex 0, q, a, t, d, hw, sub_eq_zero.2 hq, ?_,
      by rw [fderiv_sub_const]; exact ha,
      Prod.ext (Prod.ext (hpoint q t _).symm (hvec a d _).symm) ?_⟩
    · rw [(hplane q).1, (hplane q).2] at hb
      exact hb
    · refine ((N.space_start i (τ _) q ⟨_, hw⟩ a d (inner_gradient_eq_zero (T := fun q => h q - c)
        (by rw [fderiv_sub_const]; exact ha)) (hτ _)).trans ?_).symm
      simp only [hgT, hgr, smul_smul]
      rw [he]

variable [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [MulAction (Matrix.rotationGroup 2) Q]
  {u : Q → Q'} (hΦ : Stabilise.IsStabilisingIso Φ)

omit [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E']
  [MulAction (Matrix.rotationGroup 3) Q'] in
/-- **The planar surface of a level with the frames of its gradient**, closed, and its
stabilisation. -/
theorem exists_normalSurface (hframe : ∀ y, Stabilise.IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (hh : ContDiff ℝ ∞ h)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ x, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ x)) (hΨr : range Ψ = {q | h q = c})
    (hor : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
      b.orientation = o.toFun x → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ x (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ h (Ψ x)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (I : ∀ i : Fin 3, IntSimplex (surfaceSteps i) 0)
    (hI : ∀ x, ((I 0).b 0 (ExtSimplex.vertex 0) < Ψ x 1 ∧
        Ψ x 1 < (I 0).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      (I 1).b 0 (ExtSimplex.vertex 0) < Ψ x 0 ∧
        Ψ x 0 < (I 1).a (Fin.last _) (ExtSimplex.vertex 0)) :
    ∃ (p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌),
      closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p₀ ∧
      (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀ = q ∧
      IsSurface φ' q o (fun x => planeCoords (Ψ x)) ∧
      (∀ i : Fin (0 + 2), p₀.1.1 i ≍ I (Fin.castSucc i)) ∧
      (∀ x i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ x)).2 i ∧
        (planeCoords (Ψ x)).2 i < (p₀.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p₀.1.2 0) = (range fun x =>
        Total.toInf ((planeCoords (Ψ x)).1, (planeCoords (Ψ x)).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      (∃ (γ : S → X) (A : ∀ x, ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (γ x)),
        Continuous γ ∧
        Continuous (fun z : S × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ z.1) (A z.1 z.2)) ∧
        (∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) x)),
          b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
            (⟨γ x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
              (fun x => planeCoords (Ψ x)) x (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
                TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩) ∧
        ∀ x v, ((Total.toInf ((planeCoords (Ψ x)).1, (planeCoords (Ψ x)).2,
            ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 1 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
            (fun x => planeCoords (Ψ x)) x v)),
          (⟨γ x, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
            (fun x => planeCoords (Ψ x)) x v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈
            p₀.1.2 0) ∧
      p₀.1.2 0 = N.planeGraph (fun _ q => h q - c) p₀.1.1 ∧
      q.1.1 = prodIntervals (k := surfaceSteps) (fun i : Fin 2 => I i.castSucc) ∧
      q.1.2 0 = Stabilise.stabiliseGraph Φ (p₀.1.2 0) := by
  let J : ∀ i : Fin (0 + 2), IntSimplex (loopIndex 2 (zeroIndex 0) i).len 0 := fun i =>
    match i with
    | 0 => I 0
    | 1 => I 1
  have hmem : ∀ x, h (Ψ x) = c := fun x => hΨr.le (mem_range_self x)
  have hgr : ∀ q, ∇ (fun q => h q - c) q = ∇ h q := fun q => by
    rw [gradient, gradient, fderiv_sub_const]
  have hne : ∀ x, ∇ (fun q => h q - c) (Ψ x) ≠ 0 := fun x h0 => by
    rw [hgr] at h0
    exact gradient_ne_zero_of_positive hor x h0
  have hJ : ∀ x (i : Fin (0 + 2)), (J i).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ x)).2 i ∧
      (planeCoords (Ψ x)).2 i < (J i).a (Fin.last _) (ExtSimplex.vertex 0) := fun x i => by
    fin_cases i
    exacts [(hI x).1, (hI x).2]
  obtain ⟨C, hC⟩ := (isCompact_range hΨ.continuous).isBounded.exists_norm_le
  have hzero : ∀ q, h q - c = 0 → ∃ x, Ψ x = q := fun q hq => hΨr.ge (sub_eq_zero.1 hq)
  obtain ⟨σ, hσI, hσG⟩ := N.exists_planeSimplex (G := fun _ q => h q - c)
    ((hh.comp contDiff_snd).sub contDiff_const) J (R := C)
    (fun s q _ hq => by
      obtain ⟨x, rfl⟩ := hzero q hq
      exact (PiLp.norm_apply_le (Ψ x) 2).trans (hC _ (mem_range_self x)))
    (fun s q _ hq => by
      obtain ⟨x, rfl⟩ := hzero q hq
      intro h0
      exact hne x (by rw [gradient, h0, map_zero]))
    (fun s q _ hq i j h1 h2 => by
      obtain ⟨x, rfl⟩ := hzero q hq
      rw [ExtSimplex.eq_vertex_zero s] at h1 h2
      exfalso
      fin_cases i <;> fin_cases j
      · exact not_le.2 (hJ x 0).1 h2
      · exact not_le.2 (hJ x 0).2 h1
      · exact not_le.2 (hJ x 1).1 h2
      · exact not_le.2 (hJ x 1).2 h1)
  let p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌ :=
    ⟨(J, fun _ => σ.graphInf), ⟨1, fun _ => ⟨σ, hσI, rfl⟩⟩,
      fun β β' hh => absurd (Subsingleton.elim (α := Fin 1) β β') hh⟩
  have hG : p₀.1.2 0 = N.planeGraph (fun _ q => h q - c) p₀.1.1 := hσG
  have hde : ∀ x v, mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ)) (fun x => planeCoords (Ψ x)) x
      v = planeCoords (mfderiv (𝓡 2) (𝓡 3) Ψ x v) := fun x v =>
    mfderiv_continuousLinearMap_comp planeCoords (hΨ.mdifferentiableAt (by simp)) v
  have hpl : Function.Injective planeCoords :=
    LeftInverse.injective (g := spaceCoords) spaceCoords_planeCoords
  let w : S → NormalVector := fun x => ⟨_, hne x⟩
  have hw : Continuous w := Continuous.subtype_mk
    ((((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))).symm.continuous.comp
      (hh.continuous_fderiv (by simp))).comp hΨ.continuous).congr fun x => (hgr (Ψ x)).symm) _
  have hker : ∀ x v, fderiv ℝ (fun q => h q - c) (Ψ x) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) = 0 :=
    fun x v => by
      rw [fderiv_sub_const]
      exact fderiv_mfderiv_level hh hΨ hmem x v
  let A : ∀ x, ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (N.planeBase (w x)) := fun x =>
    (N.planeMap (w x)).comp spaceCoords.toLinearMap
  have hAc : Continuous fun z : S × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (N.planeBase (w z.1)) (A z.1 z.2) :=
    N.continuous_planeMap.comp ((hw.comp continuous_fst).prodMk
      (spaceCoords.continuous.comp continuous_snd))
  have hAval : ∀ x v, A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
      (fun x => planeCoords (Ψ x)) x v) = N.planeMap (w x) (mfderiv (𝓡 2) (𝓡 3) Ψ x v) :=
    fun x v => by
      rw [hde]
      exact congrArg (N.planeMap (w x)) (spaceCoords_planeCoords _)
  have hmemG : ∀ x v, ((Total.toInf ((planeCoords (Ψ x)).1, (planeCoords (Ψ x)).2,
        ExtSimplex.vertex (0 : Fin 1)),
      extendZeroProd 1 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun x => planeCoords (Ψ x)) x v)),
      (⟨N.planeBase (w x), A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun x => planeCoords (Ψ x)) x v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈
        p₀.1.2 0 := fun x v => by
    rw [hG]
    refine ⟨ExtSimplex.vertex 0, Ψ x, mfderiv (𝓡 2) (𝓡 3) Ψ x v, hne x, sub_eq_zero.2 (hmem x),
      fun i => ⟨((J i).lt 0 _).trans (hJ x i).1, (hJ x i).2.trans ((J i).lt _ _)⟩, hker x v,
      Prod.ext (Prod.ext rfl (congrArg (extendZeroProd 1 2) (hde x v))) ?_⟩
    exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) _) (hAval x v)
  have hpos : ∀ x (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡 2) x)), b.orientation = o.toFun x → ∃ y : PositiveFrame φ, ∀ i,
      (⟨N.planeBase (w x), A x (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
        (fun x => planeCoords (Ψ x)) x (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨y.proj, y.vec i⟩ := fun x b hb => by
    obtain ⟨y, hy⟩ := N.plane_positive (w x) _ _ (inner_gradient_eq_zero (hker x _))
      (inner_gradient_eq_zero (hker x _)) (by simpa only [w, hgr] using hor x b hb)
    refine ⟨y, fun i => Eq.trans ?_ (hy i)⟩
    fin_cases i <;> exact congrArg (TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) _) (hAval x _)
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p₀.1.2 0) = range fun x =>
      Total.toInf ((planeCoords (Ψ x)).1, (planeCoords (Ψ x)).2,
        ExtSimplex.vertex (0 : Fin 1)) := by
    refine Set.ext fun y => ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      rw [hG] at hz
      obtain ⟨s, q, a, -, hq, -, -, rfl⟩ := hz
      obtain ⟨x, rfl⟩ := hzero q hq
      exact ⟨x, by rw [ExtSimplex.eq_vertex_zero s]⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, hmemG x 0, rfl⟩
  have hIJ : ∀ i : Fin (0 + 2), p₀.1.1 i ≍ I (Fin.castSucc i) := fun i => by
    fin_cases i <;> rfl
  obtain ⟨q, hu, hq, hqs, hqI, hqG⟩ := stabilise_planarVertex hΦ hframe o
    (planeCoords.contMDiff.comp hΨ) (hpl.comp hΨi)
    (fun x v v' hv => hΨd x (hpl ((hde x v).symm.trans (hv.trans (hde x v')))))
    I p₀ hIJ hJ hsupp (N.continuous_planeBase.comp hw) A hAc hpos hmemG
  exact ⟨p₀, q, hu, hq, hqs, hIJ, hJ, hsupp, ⟨_, A, N.continuous_planeBase.comp hw, hAc, hpos,
    hmemG⟩, hG, hqI, hqG⟩

omit [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E]
  [MulAction (Matrix.rotationGroup 2) Q] in
/-- **The shift to one chain.** A surface that stabilises the planar graph of a level with the
frames of its gradient is shifted by frames of normal vectors to the object of the chain `i` at
the level. -/
theorem exists_normalShift [T2Space S] [TopologicalSpace Q'] {f : C(EuclideanSpace ℝ (Fin 3),
      OrthonormalFrameB 3 E')} (N : NormalFrames φ φ' Φ f) (i : Fin 2) (hh : ContDiff ℝ ∞ h)
    (hR : ∀ q, h (chainTurn i q) = h q) {T : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : T = fun q => chainSign i * h q) {m : ℕ} {ts : Fin (m + 1) → ℝ} (hts : Monotone ts)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (k : Fin (m + 1)) (hc : ts k = chainSign i * c)
    (hK : IsCompact {q | T q ∈ Icc (ts k - ρ) (ts k + ρ)})
    (hband : ∀ q, |T q - ts k| ≤ ρ → (|q 0| < 2 ∧ |q 1| < 2) ∧ fderiv ℝ T q ≠ 0)
    {P : EuclideanSpace ℝ (Fin 3) → Prop} (hP : ∀ q, |T q - ts k| < ρ → P q)
    (hf : ∀ q, ∃ y : PositiveFrame φ', ∀ a,
      (⟨(f q).proj, (f q).basis a⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') = ⟨y.proj, y.vec a⟩)
    {t : (((oriented E').obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋m⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hρ)
    (htG : t.1.2 0 = heightGraph T
      (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(Subtype P, EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
      ((consFunctor 0).obj (⦋m⦌, zeroIndex 0)) t)
    {x : (closedCells 2 (n := 1) (oriented E')).Obj}
    (hx : ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋m⦌ k).op).app (op ⦋0⦌) (loopedCell (oriented E') ⦋m⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E')).objZero x)
    {Ψ' : S → EuclideanSpace ℝ (Fin 3)} (hΨe : Ψ' = chainTurn i ∘ Ψ)
    (hΨ : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ) (hΨi : Function.Injective Ψ)
    (hΨd : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z)) (hΨr : range Ψ = {q | h q = c})
    (hor : ∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = o.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ h (Ψ z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    (hΨ' : ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ') (hΨi' : Function.Injective Ψ')
    (hΨd' : ∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ' z))
    (hΨr' : range Ψ' = {q | T q = ts k})
    (hor' : ∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
      b.orientation = o.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
        mfderiv (𝓡 2) (𝓡 3) Ψ' z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
        mfderiv (𝓡 2) (𝓡 3) Ψ' z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
        ∇ T (Ψ' z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det)
    {K : Fin 2 → ℕ} (J : ∀ j, IntSimplex (K j) 0)
    {q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌}
    (hq : IsSurface φ' q o fun z => planeCoords (Ψ z))
    (hqbox : ∀ (s : ExtSimplex 0) (v : Fin 3 → ℝ) t, (![v 1, v 0, t], s) ∈ boxFamily q.1.1 ↔
      (![v 1, v 0], s) ∈ boxFamily J ∧ t ∈ Ioo (0 : ℝ) 1)
    (hqG : q.1.2 0 = Stabilise.stabiliseGraph Φ (N.planeGraph (fun _ v => h v - c) J)) :
    ∃ s : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk x,
      IsLevelShift φ' o T (ts k) ρ Ψ' (fun z => planeCoords (Ψ z)) s ∧
      IsNormalShift N i T (ts k) h c (fun j => (chainIntervals ts hts hρ j).reindex
        (loopIndexMap 2 (vertexIndex k) j).toOrderHom) s := by
  have hTs : ContDiff ℝ ∞ T := hT ▸ contDiff_const.mul hh
  refine exists_isRetimedShift hTs hts hρ hρ1 k hK hband f hP hf htI htG ht hx hΨ' hΨi' hΨd' hΨr'
    hor' hq _ fun p hp hpI hpG => ?_
  obtain ⟨-, hinv, hplane⟩ := chainTurn_properties i
  have hΨ2 : ∀ z, Ψ' z 0 = Ψ z 0 ∧ Ψ' z 1 = Ψ z 1 := fun z => by
    rw [hΨe]
    exact hplane _
  have hbtw : ∀ t z, ((mixIntervals (p.1.1 0) (q.1.1 0)).b 0 (timePoint t) < Ψ z 1 ∧
      Ψ z 1 < (mixIntervals (p.1.1 0) (q.1.1 0)).a (Fin.last _) (timePoint t)) ∧
      (mixIntervals (p.1.1 1) (q.1.1 1)).b 0 (timePoint t) < Ψ z 0 ∧
        Ψ z 0 < (mixIntervals (p.1.1 1) (q.1.1 1)).a (Fin.last _) (timePoint t) := by
    intro t z
    have key : ∀ {a a' v φ : ℝ}, 0 ≤ φ → φ ≤ 1 → a < v → a' < v →
        (1 - φ) * a + φ * a' < v := fun {a a' v φ} h0 h1 ha ha' => by
      rcases h0.eq_or_lt with h | h
      · subst h
        linarith
      · nlinarith
    have key' : ∀ {a a' v φ : ℝ}, 0 ≤ φ → φ ≤ 1 → v < a → v < a' →
        v < (1 - φ) * a + φ * a' := fun {a a' v φ} h0 h1 ha ha' => by
      rcases h0.eq_or_lt with h | h
      · subst h
        linarith
      · nlinarith
    obtain ⟨-, -, -, hpI', -⟩ := hp
    obtain ⟨-, -, -, hqI', -⟩ := hq
    obtain ⟨⟨a0, a1⟩, a2, a3⟩ := hpI' z
    obtain ⟨⟨b0, b1⟩, b2, b3⟩ := hqI' z
    simp only [planeCoords] at a0 a1 a2 a3 b0 b1 b2 b3
    simp at a0 a1 a2 a3 b0 b1 b2 b3
    rw [(hΨ2 z).1] at a2 a3
    rw [(hΨ2 z).2] at a0 a1
    have h0 := Real.smoothTransition.nonneg ((timePoint t).1 1)
    have h1 := Real.smoothTransition.le_one ((timePoint t).1 1)
    exact ⟨⟨key h0 h1 a0 b0, key' h0 h1 a1 b1⟩, key h0 h1 a2 b2, key' h0 h1 a3 b3⟩
  obtain ⟨σ, H, g, A, hH, hσb, hσI, hB, hBG, hσG⟩ := N.exists_normalBand i hh hΨ hΨi hΨd hΨr hor
    (fun j => mixIntervals (p.1.1 j) (q.1.1 j)) hbtw
  have hδ : ∀ j : Fin 2, (SimplexCategory.δ j.rev).toOrderHom 0 = j := fun j => by
    fin_cases j <;> rfl
  have hI : ∀ j : Fin 2, (fun a => (mixIntervals (p.1.1 a) (q.1.1 a)).spatial
      (SimplexCategory.δ j.rev).toOrderHom) = ![p.1.1, q.1.1] j := fun j => by
    funext a
    rw [mixIntervals_spatial_const _ _ j _ (hδ j)]
    fin_cases j <;> rfl
  refine ⟨σ, 2, H, g, A, hσb, hσI, hB, hBG, fun t z => ?_, fun z => ?_, fun z => ?_, ?_, ?_,
    hσI ▸ hσG⟩
  · rw [hH]
    rfl
  · rw [hH, show shiftAngle i (timePoint fun _ => 0) = chainAngle i by
      simp [shiftAngle, shiftTime, timePoint, Real.smoothTransition.zero], hΨe]
    exact extendZeroProd_turnedLift_chainAngle i _
  · rw [hH, show shiftAngle i (timePoint fun _ => 1) = 0 by
      simp [shiftAngle, shiftTime, timePoint, Real.smoothTransition.one]]
    exact extendZeroProd_turnedLift_zero _
  · refine Subtype.ext (Prod.ext ((congrArg (fun J : ∀ a : Fin 3, IntSimplex (surfaceSteps a) 1 =>
      fun a => (J a).spatial (SimplexCategory.δ (1 : Fin 2)).toOrderHom) hσI).trans (hI 0))
      (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans (congrArg
      (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom ⁻¹' ·) hσG) ?_
    rw [N.preimage_liftGraph, show (fun a => (mixIntervals (p.1.1 a) (q.1.1 a)).spatial
      (SimplexCategory.δ (1 : Fin 2)).toOrderHom) = p.1.1 from hI 0]
    refine Eq.trans (N.liftGraph_eq_levelProductGraph i hh hR hT hc (fun s => ?_) (fun s => ?_) _
      (fun v hv => hP v (by simpa [hv] using hρ)) (fun v hv => ?_) fun _ => rfl) hpG.symm
    · simp [shiftAngle,
        shiftTime_map 0 (SimplexCategory.δ (1 : Fin 2)).toOrderHom (hδ 0)]
    · simp [shiftTime_map 0 (SimplexCategory.δ (1 : Fin 2)).toOrderHom (hδ 0)]
    · obtain ⟨z, rfl⟩ := hΨr.ge hv
      exact gradient_ne_zero_of_positive hor z
  · refine Subtype.ext (Prod.ext ((congrArg (fun J : ∀ a : Fin 3, IntSimplex (surfaceSteps a) 1 =>
      fun a => (J a).spatial (SimplexCategory.δ (0 : Fin 2)).toOrderHom) hσI).trans (hI 1))
      (funext fun β => ?_))
    obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
    refine Eq.trans (congrArg
      (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom ⁻¹' ·) hσG) ?_
    rw [N.preimage_liftGraph, show (fun a => (mixIntervals (p.1.1 a) (q.1.1 a)).spatial
      (SimplexCategory.δ (0 : Fin 2)).toOrderHom) = q.1.1 from hI 1, hqG]
    refine (N.stabiliseGraph_planeGraph i _ J _ (fun s v hv t ht' => (hqbox s v t).2 ⟨hv, ht'⟩)
      (fun s v t hv => (hqbox s v t).1 hv) (fun s => ?_) (fun s => ?_)).symm
    · simp [shiftAngle,
        shiftTime_map 1 (SimplexCategory.δ (0 : Fin 2)).toOrderHom (hδ 1)]
    · simp [shiftTime_map 1 (SimplexCategory.δ (0 : Fin 2)).toOrderHom (hδ 1)]

end NormalFrames

variable {g : ℕ} {lam : Fin g → ℝ} {cs : Fin (g + 1) → ℝ} {η r : ℝ} {ts : Fin (g + 2) → ℝ}
  [FiberBundle (EuclideanSpace ℝ (Fin 2)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 2)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 2)) E] [MulAction (Matrix.rotationGroup 2) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3)) E'] [TopologicalSpace Q']
  [MulAction (Matrix.rotationGroup 3) Q'] {u : Q → Q'}

omit [TopologicalSpace S] [CompactSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] in
/-- **A level of the standard tower as a planar surface shifted to both chains.** The level is an
oriented surface in space, positive with the gradient, and a closed planar surface, the graph of
the level with the frames of its gradient, whose stabilisation is shifted to the objects of the two
chains at the level by frames of normal vectors. -/
theorem exists_normalPlanarShifts (hΦ : Stabilise.IsStabilisingIso Φ)
    (hframe : ∀ y, Stabilise.IsStabilisedFrame Φ (φ y) (φ' (u y)))
    (hlam : ∀ i, 0 ≤ lam i) (hlast : cs (Fin.last g) = 0)
    (hreg : ∀ k q, height g lam q ≤ η → |height g lam q - cs k| ≤ η →
      fderiv ℝ (height g lam) q ≠ 0)
    (hregion : ∀ q, height g lam q ≤ η → |q 0| < 2 ∧ |q 1| < 2)
    (hts : Monotone ts) (hr : 0 < r) (hrη : r ≤ η) (hr1 : r ≤ 1) (hsucc : ∀ k, ts k.succ = cs k)
    (F₀ : C(EuclideanSpace ℝ (Fin 3), OrthonormalFrameB 3 E'))
    (hF₀ : ∀ z, ∃ y : PositiveFrame φ', ∀ i,
      (⟨(F₀ z).proj, (F₀ z).basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 3)) E') =
        ⟨y.proj, y.vec i⟩)
    (N : NormalFrames φ φ' Φ F₀)
    {t t' : (((oriented E').obj (1 : ℕ)).obj
      (op (loopIndex 2 ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0))))) _⦋0⦌}
    (htI : t.1.1 = chainIntervals ts hts hr)
    (htG : t.1.2 0 = heightGraph (height g lam) (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
      C({q : EuclideanSpace ℝ (Fin 3) // ts 0 - r < height g lam q ∧
        height g lam q < ts (Fin.last (g + 1)) + r}, EuclideanSpace ℝ (Fin 3)))))
    (ht : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t)
    (htI' : t'.1.1 = chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr)
    (htG' : t'.1.2 0 = heightGraph (fun q => -height g lam q)
      (F₀.comp (⟨Subtype.val, continuous_subtype_val⟩ :
        C({q : EuclideanSpace ℝ (Fin 3) // -ts (Fin.rev 0) - r < -height g lam q ∧
          -height g lam q < -ts (Fin.rev (Fin.last (g + 1))) + r}, EuclideanSpace ℝ (Fin 3)))))
    (ht' : closedCells.HasUnitFaces 2 (n := 1) (oriented E')
      ((consFunctor 0).obj (⦋g + 1⦌, zeroIndex 0)) t')
    {x y : Fin (g + 2) → (closedCells 2 (n := 1) (oriented E')).Obj}
    (hx : ∀ i, ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌)
          (loopedCell (oriented E') ⦋g + 1⦌ t ht) =
      (closedCells 2 (n := 1) (oriented E')).objZero (x i))
    (hy : ∀ i, ((closedCells 2 (n := 1) (oriented E')).zeroSlice.map
        (SimplexCategory.const ⦋0⦌ ⦋g + 1⦌ i).op).app (op ⦋0⦌)
          (loopedCell (oriented E') ⦋g + 1⦌ t' ht') =
      (closedCells 2 (n := 1) (oriented E')).objZero (y i))
    (k : Fin (g + 1)) :
    ∃ (L : ClosedOrientedManifold 2) (Ψ : L.carrier → EuclideanSpace ℝ (Fin 3))
      (p₀ : (((planar E).obj (1 : ℕ)).obj (op (loopIndex 2 (zeroIndex 0)))) _⦋0⦌)
      (q : (((oriented E').obj (1 : ℕ)).obj (op surfaceLevel)) _⦋0⦌)
      (hq : IsSurface φ' q L.orientation fun z => planeCoords (Ψ z))
      (s : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (x k.succ))
      (s' : hoCat.mk (surfaceObj q hq.hasUnitFaces) ≅ hoCat.mk (y k.succ.rev)),
      ContMDiff (𝓡 2) (𝓡 3) ∞ Ψ ∧ Function.Injective Ψ ∧
      (∀ z, Function.Injective (mfderiv (𝓡 2) (𝓡 3) Ψ z)) ∧
      range Ψ = {q | height g lam q = ts k.succ} ∧
      closedCells.HasUnitFaces 2 (n := 0) (planar E) (zeroIndex 0) p₀ ∧
      (Stabilise.stabiliseLevel hΦ).app (op ⦋0⦌) p₀ = q ∧
      (∀ i : Fin (0 + 2), p₀.1.1 i ≍ (chainIntervals ts hts hr (Fin.castSucc i)).reindex
        (loopIndexMap 2 (vertexIndex k.succ) (Fin.castSucc i)).toOrderHom) ∧
      (∀ z i, (p₀.1.1 i).b 0 (ExtSimplex.vertex 0) < (planeCoords (Ψ z)).2 i ∧
        (planeCoords (Ψ z)).2 i < (p₀.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      GraphInf.support (EuclideanSpace ℝ (Fin 2)) E (p₀.1.2 0) = (range fun z =>
        Total.toInf ((planeCoords (Ψ z)).1, (planeCoords (Ψ z)).2,
          ExtSimplex.vertex (0 : Fin 1))) ∧
      (∃ (γ : L.carrier → X) (A : ∀ z, ((Fin 1 → ℝ) × (Fin 2 → ℝ)) →ₗ[ℝ] E (γ z)),
        Continuous γ ∧
        Continuous (fun z : L.carrier × ((Fin 1 → ℝ) × (Fin 2 → ℝ)) =>
          TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ z.1) (A z.1 z.2)) ∧
        (∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
          b.orientation = L.orientation.toFun z → ∃ w : PositiveFrame φ, ∀ i,
            (⟨γ z, A z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
              (fun z => planeCoords (Ψ z)) z (b (Fin.cast finrank_euclideanSpace_fin.symm i)))⟩ :
                TotalSpace (EuclideanSpace ℝ (Fin 2)) E) = ⟨w.proj, w.vec i⟩) ∧
        ∀ z v, ((Total.toInf ((planeCoords (Ψ z)).1, (planeCoords (Ψ z)).2,
            ExtSimplex.vertex (0 : Fin 1)),
          extendZeroProd 1 2 (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
            (fun z => planeCoords (Ψ z)) z v)),
          (⟨γ z, A z (mfderiv (𝓡 2) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 2 → ℝ))
            (fun z => planeCoords (Ψ z)) z v)⟩ : TotalSpace (EuclideanSpace ℝ (Fin 2)) E)) ∈
            p₀.1.2 0) ∧
      IsLevelShift φ' L.orientation (height g lam) (ts k.succ) r Ψ (fun z => planeCoords (Ψ z)) s ∧
      IsLevelShift φ' L.orientation (fun q => -height g lam q) (-ts k.succ.rev.rev) r
        (reflectZ ∘ Ψ) (fun z => planeCoords (Ψ z)) s' ∧
      (∀ z (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (TangentSpace (𝓡 2) z)),
        b.orientation = L.orientation.toFun z → 0 < (Matrix.of fun i j : Fin 3 => (![
          mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 0)),
          mfderiv (𝓡 2) (𝓡 3) Ψ z (b (Fin.cast finrank_euclideanSpace_fin.symm 1)),
          ∇ (height g lam) (Ψ z)] : Fin 3 → EuclideanSpace ℝ (Fin 3)) i j).det) ∧
      p₀.1.2 0 = N.planeGraph (fun _ q => height g lam q - ts k.succ) p₀.1.1 ∧
      IsNormalShift N 0 (height g lam) (ts k.succ) (height g lam) (ts k.succ)
        (fun j => (chainIntervals ts hts hr j).reindex
          (loopIndexMap 2 (vertexIndex k.succ) j).toOrderHom) s ∧
      IsNormalShift N 1 (fun q => -height g lam q) (-ts k.succ.rev.rev) (height g lam) (ts k.succ)
        (fun j => (chainIntervals (fun j => -ts j.rev) (monotone_neg_rev hts) hr j).reindex
          (loopIndexMap 2 (vertexIndex k.succ.rev) j).toOrderHom) s' := by
  obtain ⟨L, Ψ, hΨ, hΨi, hΨd, hΨr, hor, ⟨hΨ', hΨi', hΨd', hΨr', -, hor'⟩, hI⟩ :=
    exists_standardLevel hlam hlast hreg hregion hts hr hrη hr1 hsucc k
  obtain ⟨⟨hK, hK'⟩, hband⟩ := level_band hlam hlast hreg hregion hts hrη hsucc k
  have hh := contDiff_height (g := g) hlam
  have h0 := hts (Fin.zero_le k.succ)
  have h1 := hts (Fin.le_last k.succ)
  obtain ⟨p₀, q, hp₀, hpq, hq, hHEq, hbtw, hsupp, hA, hG, hqI, hqG⟩ :=
    N.exists_normalSurface hΦ hframe hh hΨ hΨi hΨd hΨr hor
      (fun j => (chainIntervals ts hts hr j).reindex
        (loopIndexMap 2 (vertexIndex k.succ) j).toOrderHom) fun z => hI z _ rfl
  have hqbox : ∀ (s : ExtSimplex 0) (v : Fin 3 → ℝ) t, (![v 1, v 0, t], s) ∈ boxFamily q.1.1 ↔
      (![v 1, v 0], s) ∈ boxFamily p₀.1.1 ∧ t ∈ Ioo (0 : ℝ) 1 := fun s v t => by
    have key : ∀ {m : ℕ} (J J' : IntSimplex m 0) (z : ℝ), J = J' →
        (z ∈ Ioo (J.a 0 s) (J.b (Fin.last _) s) ↔ z ∈ Ioo (J'.a 0 s) (J'.b (Fin.last _) s)) :=
      fun _ _ _ h => h ▸ Iff.rfl
    rw [hqI, mem_boxFamily_prodIntervals]
    refine and_congr ⟨fun h j => ?_, fun h j => ?_⟩ Iff.rfl <;> fin_cases j
    · exact (key _ _ _ (eq_of_heq (hHEq 0))).2 (h 0)
    · exact (key _ _ _ (eq_of_heq (hHEq 1))).2 (h 1)
    · exact (key _ _ _ (eq_of_heq (hHEq 0))).1 (h 0)
    · exact (key _ _ _ (eq_of_heq (hHEq 1))).1 (h 1)
  have hqG' := hqG.trans (congrArg (Stabilise.stabiliseGraph Φ) hG)
  obtain ⟨s, hs, hsN⟩ := N.exists_normalShift 0 hh (fun _ => rfl)
    (show height g lam = fun q => chainSign 0 * height g lam q by simp [chainSign]) hts hr hr1
    k.succ (show ts k.succ = chainSign 0 * ts k.succ by simp [chainSign]) hK
    (fun z hz => ⟨(hband z (Or.inl hz)).1, (hband z (Or.inl hz)).2.1⟩)
    (fun z hz => ⟨by linarith [(abs_lt.1 hz).1], by linarith [(abs_lt.1 hz).2]⟩)
    hF₀ htI htG ht (hx k.succ) rfl hΨ hΨi hΨd hΨr hor hΨ hΨi hΨd hΨr hor p₀.1.1 hq hqbox hqG'
  obtain ⟨s', hs', hsN'⟩ := N.exists_normalShift 1 hh (fun q => height_reflectZ g lam q)
    (show (fun z => -height g lam z) = fun q => chainSign 1 * height g lam q by simp [chainSign])
    (monotone_neg_rev hts) hr hr1 k.succ.rev
    (show -ts k.succ.rev.rev = chainSign 1 * ts k.succ by simp [chainSign])
    (by rw [Fin.rev_rev]; exact hK')
    (fun z hz => by
      rw [Fin.rev_rev] at hz
      exact ⟨(hband z (Or.inr hz)).1, (hband z (Or.inr hz)).2.2⟩)
    (fun z hz => by
      rw [Fin.rev_rev, abs_lt] at hz
      rw [Fin.rev_zero, Fin.rev_last]
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    hF₀ htI' htG' ht' (hy k.succ.rev) rfl hΨ hΨi hΨd hΨr hor hΨ' hΨi' hΨd'
    (by rw [Fin.rev_rev] at hΨr' ⊢; exact hΨr') hor' p₀.1.1 hq hqbox hqG'
  exact ⟨L, Ψ, p₀, q, hq, s, s', hΨ, hΨi, hΨd, hΨr, hp₀, hpq, hHEq, hbtw, hsupp, hA, hs, hs',
    hor, hG, hsN, hsN'⟩

end FusionFieldTheory.Handles.Tower
