import Canon.Lemmas.CobordismProgram.Fold.Graph

/-!
# Moving the first position of a framed family

A smooth function `ρ` of the times and the parameters, bounded on the boxes of a framed family,
moves the first coordinate of the family by `ρ`: the moved family consists of the points which
adding `ρ` puts into the family, and its vertical vectors and frames are those which the
derivative of this map puts into those of the family.

## Main definitions

* `CobordismProgram.Fold.moveTriple ρ`: the map of graph spaces.

## Main results

* `CobordismProgram.Fold.exists_strSimplex_move`: the moved family.
-/

open Bundle HigherBord
open scoped ContDiff

namespace CobordismProgram.Fold

noncomputable section

variable {n d l r : ℕ} {k : Fin d → ℕ}

/-- Adding `ρ` to the first position, with its derivative on vectors. -/
def moveTriple (ρ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (z : FrGraph n d l) : FrGraph n d l :=
  ((((Function.update z.1.1.1 0 (z.1.1.1 0 + ρ (z.1.1.2.1, z.1.1.2.2.1))), z.1.1.2),
    (Function.update z.1.2.1 0
      (z.1.2.1 0 + fderiv ℝ ρ (z.1.1.2.1, z.1.1.2.2.1) (z.1.2.2, 0)), z.1.2.2)), z.2)

/-- The fold which adds `ρ` to the first coordinate. -/
def moveFun (ρ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ) :
    ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ :=
  fun q => q.1 + ρ q.2

variable {ρ : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- The fold is smooth. -/
theorem contDiff_moveFun (hρ : ContDiff ℝ ∞ ρ) : ContDiff ℝ ∞ (moveFun ρ) :=
  contDiff_fst.add (hρ.comp contDiff_snd)

/-- Its derivative. -/
theorem fderiv_moveFun (hρ : ContDiff ℝ ∞ ρ) (q u : ℝ × (Fin d → ℝ) × (Fin (l + 1) → ℝ)) :
    fderiv ℝ (moveFun ρ) q u = u.1 + fderiv ℝ ρ q.2 u.2 :=
  congrArg (fun L => L u) ((hasFDerivAt_fst (p := q)).add
    (((hρ.differentiable (by simp)) q.2).hasFDerivAt.comp q hasFDerivAt_snd)).fderiv

/-- Its multiplier is one. -/
theorem multiplier_moveFun (hρ : ContDiff ℝ ∞ ρ) (x : Total (r + 1) d l) :
    multiplier (moveFun ρ) x = 1 := by
  rw [multiplier, fderiv_moveFun hρ]
  show (1 : ℝ) + fderiv ℝ ρ _ (0, 0) = 1
  rw [Prod.mk_zero_zero, map_zero, add_zero]

/-- Its slope is the derivative of `ρ` in the times. -/
theorem slope_moveFun (hρ : ContDiff ℝ ∞ ρ) (x : Total (r + 1) d l) (w : Fin d → ℝ) :
    slope (moveFun ρ) x w = fderiv ℝ ρ (x.2.1, x.2.2.1) (w, 0) := by
  show fderiv ℝ (moveFun ρ) _ (0, w, 0) = _
  rw [fderiv_moveFun hρ, zero_add]
  rfl

/-- The folded point. -/
theorem toInf_foldPoint_moveFun (x : Total (r + 1) d l) :
    (foldPoint (moveFun ρ) x).toInf = (Function.update (extendZero (r + 1) x.1) 0
      (extendZero (r + 1) x.1 0 + ρ (x.2.1, x.2.2.1)), x.2) := by
  rw [foldPoint_eq]
  refine Prod.ext ?_ rfl
  show extendZero (r + 1) (Function.update _ 0 _) = _
  rw [extendZero_update]
  simp [moveFun, extendZero]

/-- The sheared vector in `ℝ^∞`. -/
theorem extendZeroProd_shear_moveFun (hρ : ContDiff ℝ ∞ ρ) (x : Total (r + 1) d l)
    (u : (Fin (r + 1) → ℝ) × (Fin d → ℝ)) :
    extendZeroProd (r + 1) d (shear (moveFun ρ) x u) =
      (Function.update (extendZero (r + 1) u.1) 0
        (extendZero (r + 1) u.1 0 + fderiv ℝ ρ (x.2.1, x.2.2.1) (u.2, 0)), u.2) := by
  refine Prod.ext ?_ (by simp [shear, vecUnit, extendZeroProd])
  show extendZero (r + 1) (shear (moveFun ρ) x u).1 = _
  have : (shear (moveFun ρ) x u).1 =
      Function.update u.1 0 (u.1 0 + fderiv ℝ ρ (x.2.1, x.2.2.1) (u.2, 0)) :=
    funext fun i => by
      rcases eq_or_ne i 0 with rfl | hi
      · simp [shear, vecUnit, slope_moveFun hρ]
      · simp [shear, vecUnit, hi]
  rw [this, extendZero_update]
  simp [extendZero]

variable (σ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
    (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l)

/-- A moved family is bounded where `ρ` is bounded on the boxes. -/
theorem isBounded_foldPoint_moveFun {B : ℝ} (hB : ∀ q ∈ boxFamily σ.I, |ρ (q.1, q.2.1)| ≤ B) :
    Bornology.IsBounded (Prod.fst '' (foldPoint (moveFun ρ) ⁻¹' σ.M)) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
  refine isBounded_iff_forall_norm_le.2 ⟨max 0 C + max 0 B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have h := (norm_le_pi_norm (foldPoint (moveFun ρ) x).1 i).trans (hC _ ⟨_, hx, rfl⟩)
  have hb := hB x.2 (σ.subset_box (foldPoint (moveFun ρ) x) hx)
  rw [foldPoint_eq] at h
  rw [Real.norm_eq_abs] at h ⊢
  rcases eq_or_ne i 0 with rfl | hi
  · simp only [Function.update_self, moveFun] at h
    have h' := (abs_sub (x.1 0 + ρ (x.2.1, x.2.2.1)) (ρ (x.2.1, x.2.2.1)))
    rw [add_sub_cancel_right] at h'
    linarith [le_max_right 0 C, le_max_right 0 B]
  · simp only [Function.update_of_ne hi] at h
    linarith [le_max_right 0 C, le_max_left 0 B]

/-- The frame of the moved family, before it is sheared. -/
def moveFrame (x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M)) (i : Fin (n + 1)) :
    (Fin (r + 1) → ℝ) × (Fin d → ℝ) :=
  frame σ ⟨_, x.2⟩ i - slope (moveFun ρ) x.1 (frame σ ⟨_, x.2⟩ i).2 • vecUnit r d

/-- Sheared it is the frame of the family. -/
theorem shear_moveFrame (x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M)) (i : Fin (n + 1)) :
    shear (moveFun ρ) x.1 (moveFrame σ x i) = frame σ ⟨_, x.2⟩ i := by
  simp [moveFrame, shear_apply, vecUnit]

/-- Sheared it is vertical. -/
theorem shear_moveFrame_mem (x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M)) (i : Fin (n + 1)) :
    shear (moveFun ρ) x.1 (moveFrame σ x i) ∈
      verticalSpace σ.M (foldPoint (moveFun ρ) x.1) := by
  have h := frame_mem σ (⟨foldPoint (moveFun ρ) x.1, x.2⟩ : σ.M) i
  exact (shear_moveFrame σ x i).symm ▸ h

/-- It is continuous. -/
theorem continuous_moveFrame (hρ : ContDiff ℝ ∞ ρ) :
    Continuous (moveFrame (ρ := ρ) σ) := by
  have hp : Continuous fun x : Total (r + 1) d l => (x.2.1, x.2.2.1) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hfold : Continuous (foldPoint (moveFun ρ) : Total (r + 1) d l → Total (r + 1) d l) := by
    rw [funext (foldPoint_eq (r := r) (moveFun ρ))]
    exact ((continuous_fst.update 0 (((continuous_apply 0).comp continuous_fst).add
      (hρ.continuous.comp hp)))).prodMk continuous_snd
  have hf : ∀ i, Continuous fun x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M) => frame σ ⟨_, x.2⟩ i :=
    fun i => ((continuous_apply i).comp (continuous_frame σ)).comp
      ((hfold.comp continuous_subtype_val).subtype_mk fun x => x.2)
  refine continuous_pi fun i => (hf i).sub ?_
  simp only [slope_moveFun hρ]
  exact (((hρ.continuous_fderiv (by simp)).comp (hp.comp continuous_subtype_val)).clm_apply
    ((continuous_snd.comp (hf i)).prodMk continuous_const)).smul continuous_const

/-- The shear puts a combination of the lifted frame into that of the frame. -/
theorem shear_sum_liftVec_moveFrame (hρ : ContDiff ℝ ∞ ρ)
    (x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M)) (a : Fin (n + 1) → ℝ) :
    shear (moveFun ρ) x.1 (∑ i, a i •
        liftVec (vecCoord r d) (vecUnit r d) (multiplier (moveFun ρ) x.1) (moveFrame σ x) i) =
      ∑ i, a i • frame σ ⟨_, x.2⟩ i := by
  simp only [map_sum, map_smul, multiplier_moveFun hρ, liftVec_one, shear_moveFrame]

/-- It is independent. -/
theorem linearIndependent_moveFrame (x : ↥(foldPoint (moveFun ρ) ⁻¹' σ.M)) :
    LinearIndependent ℝ (moveFrame σ x) :=
  LinearIndependent.of_comp (shear (moveFun ρ) x.1)
    ((funext (shear_moveFrame σ x) : shear (moveFun ρ) x.1 ∘ moveFrame σ x = frame σ ⟨_, x.2⟩) ▸
      linearIndependent_frame σ _)

/-- A framed family moved by a smooth function bounded on its boxes is a framed family. -/
theorem exists_strSimplex_move (hρ : ContDiff ℝ ∞ ρ) {B : ℝ}
    (hB : ∀ q ∈ boxFamily σ.I, |ρ (q.1, q.2.1)| ≤ B) :
    ∃ τ : StrSimplex (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (r + 1) (n + 1) d k l,
      τ.I = σ.I ∧ τ.graphInf = moveTriple ρ ⁻¹' σ.graphInf := by
  obtain ⟨τ, hI, -, hG⟩ := exists_strSimplex_preimage σ isOpen_univ
    (contDiff_moveFun hρ).contDiffOn (fun _ _ => trivial) (isBounded_foldPoint_moveFun σ hB)
    (moveFrame σ) (continuous_moveFrame σ hρ)
    (shear_moveFrame_mem σ) (linearIndependent_moveFrame σ)
    (fun x => Or.inl (by rw [multiplier_moveFun hρ]; exact one_ne_zero))
    fun i j x _ _ _ => Or.inl (by rw [multiplier_moveFun hρ]; exact one_ne_zero)
  refine ⟨τ, hI, hG.trans ?_⟩
  ext z
  have hsum := fun x => shear_sum_liftVec_moveFrame σ hρ x
    fun i => (show EuclideanSpace ℝ (Fin (n + 1)) from z.2.2) i
  rw [Set.mem_preimage, mem_graphInf_iff]
  constructor
  · rintro ⟨x, hx, hv⟩
    refine ⟨⟨_, x.2⟩, ?_, ?_⟩
    · rw [toInf_foldPoint_moveFun]
      show (Function.update z.1.1.1 0 _, z.1.1.2) = _
      rw [hx]
      rfl
    · show (Function.update z.1.2.1 0 _, z.1.2.2) = extendZeroProd (r + 1) d _
      rw [show (moveTriple ρ z).2 = z.2 from rfl, ← hsum, extendZeroProd_shear_moveFun hρ, hv, hx]
      rfl
  · rintro ⟨y, hy, hv⟩
    let x : Total (r + 1) d l := (Function.update y.1.1 0 (z.1.1.1 0), z.1.1.2)
    have h2 : z.1.1.2 = y.1.2 := congrArg (fun p : TotalInf d l => p.2) hy
    have h1 : Function.update z.1.1.1 0 (z.1.1.1 0 + ρ (z.1.1.2.1, z.1.1.2.2.1)) =
        extendZero (r + 1) y.1.1 := congrArg Prod.fst hy
    have hz1 : z.1.1.1 = extendZero (r + 1) x.1 := by
      rw [extendZero_update, ← h1, Function.update_idem, Function.update_eq_self]
    have hxy : foldPoint (moveFun ρ) x = y.1 := by
      refine Prod.ext (extendZero_injective _ ?_) h2
      refine (congrArg Prod.fst (toInf_foldPoint_moveFun x)).trans ?_
      rw [← h1, ← hz1]
    have hxM : foldPoint (moveFun ρ) x ∈ σ.M := hxy ▸ y.2
    refine ⟨⟨x, hxM⟩, Prod.ext hz1 rfl, ?_⟩
    have hfr : (⟨foldPoint (moveFun ρ) x, hxM⟩ : σ.M) = y := Subtype.ext hxy
    rw [← hfr, show (moveTriple ρ z).2 = z.2 from rfl, ← hsum ⟨x, hxM⟩,
      extendZeroProd_shear_moveFun hρ] at hv
    have hw2 := congrArg Prod.snd hv
    refine Prod.ext (funext fun i => ?_) hw2
    have hw1 := congrFun (congrArg Prod.fst hv) i
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [moveTriple, Function.update_self] at hw1
      rw [show z.1.2.2 = _ from hw2] at hw1
      exact add_right_cancel hw1
    · simp only [moveTriple, Function.update_of_ne hi] at hw1
      exact hw1

end

end CobordismProgram.Fold
