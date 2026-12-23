import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.LipsAlgebra
import Canon.CobordismGeneral.FramedFunctions.Proofs.Lips.AxisSmall

/-!
# Coordinates at an axis of the lips

For a positive index `i` the coordinates split as the first, those strictly between it and `i`
and the rest, with the coordinate vector of `i` among the rest.  In these coordinates the points
of the axis are the critical points at which the first vector is in the kernel of the block up to
`i`, and where the exclusion holds below `i` it holds at `i` exactly when such a point is good.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.axisCoords`, `axisVec`: the splitting.
* `CobordismGeneral.FramedFunctions.Euclidean.axisHomeo`: the same with parameters.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.fibreDeriv_comp_equiv`: change of coordinates.
* `CobordismGeneral.FramedFunctions.Euclidean.isAxisPoint_iff`, `isAxisGood_iff`.
-/

open Set Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

section Equiv

variable {E E' F F' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F']
  [NormedSpace ℝ F'] {P : Type*}

/-- The derivative along fibres in other linear coordinates of the source and the target. -/
theorem fibreDeriv_comp_equiv (Ψ : E ≃L[ℝ] E') (A : F ≃L[ℝ] F') (k : E' × P → F) :
    fibreDeriv (fun p : E × P ↦ A (k (Ψ p.1, p.2))) =
      fun p ↦ Ψ.symm.arrowCongr A (fibreDeriv k (Ψ p.1, p.2)) := by
  funext p
  change fderiv ℝ (A ∘ ((fun e ↦ k (e, p.2)) ∘ Ψ)) p.1 = _
  rw [A.comp_fderiv, Ψ.comp_right_fderiv]
  ext v
  simp [fibreDeriv]

variable (Ψ : E ≃L[ℝ] E') (k : E' × P → ℝ) (p : E × P) (a b c : E)

/-- The first derivative in other linear coordinates. -/
theorem fibreDeriv_comp_equiv_apply :
    fibreDeriv (fun p : E × P ↦ k (Ψ p.1, p.2)) p a = fibreDeriv k (Ψ p.1, p.2) (Ψ a) := by
  rw [show (fun p : E × P ↦ k (Ψ p.1, p.2)) =
      fun p ↦ ContinuousLinearEquiv.refl ℝ ℝ (k (Ψ p.1, p.2)) from rfl, fibreDeriv_comp_equiv]
  simp

/-- The Hessian in other linear coordinates. -/
theorem hessian_comp_equiv_apply :
    fibreDeriv (fibreDeriv fun p : E × P ↦ k (Ψ p.1, p.2)) p a b =
      fibreDeriv (fibreDeriv k) (Ψ p.1, p.2) (Ψ a) (Ψ b) := by
  rw [show (fun p : E × P ↦ k (Ψ p.1, p.2)) =
      fun p ↦ ContinuousLinearEquiv.refl ℝ ℝ (k (Ψ p.1, p.2)) from rfl, fibreDeriv_comp_equiv,
    fibreDeriv_comp_equiv]
  simp

/-- The third derivative in other linear coordinates. -/
theorem cubic_comp_equiv_apply :
    fibreDeriv (fibreDeriv (fibreDeriv fun p : E × P ↦ k (Ψ p.1, p.2))) p a b c =
      fibreDeriv (fibreDeriv (fibreDeriv k)) (Ψ p.1, p.2) (Ψ a) (Ψ b) (Ψ c) := by
  rw [show (fun p : E × P ↦ k (Ψ p.1, p.2)) =
      fun p ↦ ContinuousLinearEquiv.refl ℝ ℝ (k (Ψ p.1, p.2)) from rfl, fibreDeriv_comp_equiv,
    fibreDeriv_comp_equiv, fibreDeriv_comp_equiv]
  simp

end Equiv

variable {n : ℕ}

/-- The indices strictly between the first and `i`. -/
abbrev Below (i : Fin (n + 1)) : Type := {j : Fin (n + 1) // j ≠ 0 ∧ j < i}

/-- The indices from `i` on. -/
abbrev Above (i : Fin (n + 1)) : Type := {j : Fin (n + 1) // i ≤ j}

/-- The first coordinate, those below `i` and the others. -/
def axisCoords (i : Fin (n + 1)) (hi : i ≠ 0) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] (ℝ × (Below i → ℝ)) × (Above i → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun u ↦ ((u 0, fun j ↦ u j.1), fun j ↦ u j.1)
      invFun := fun p j ↦ if h : i ≤ j then p.2 ⟨j, h⟩
        else if h0 : j ≠ 0 then p.1.2 ⟨j, h0, not_le.1 h⟩ else p.1.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun u ↦ funext fun j ↦ by
        dsimp only
        split_ifs with h h0
        exacts [rfl, rfl, by rw [not_not.1 h0]]
      right_inv := fun p ↦ by
        have h0 : ¬ i ≤ 0 := fun h ↦ hi (Fin.le_zero_iff.1 h)
        refine Prod.ext (Prod.ext ?_ (funext fun j ↦ ?_)) (funext fun j ↦ ?_)
        · simp [h0]
        · simp [j.2.1, not_le.2 j.2.2]
        · simp [j.2] }

/-- The coordinate vector of `i` among the others. -/
def axisVec (i : Fin (n + 1)) : Above i → ℝ := Pi.single ⟨i, le_rfl⟩ 1

variable {i : Fin (n + 1)} (hi : i ≠ 0)

include hi in
/-- The value of the splitting. -/
theorem axisCoords_apply (u : Fin (n + 1) → ℝ) :
    axisCoords i hi u = ((u 0, fun j ↦ u j.1), fun j ↦ u j.1) :=
  rfl

/-- The first coordinate vector. -/
theorem axisCoords_single_zero : axisCoords i hi (Pi.single 0 1) = first := by
  have h0 : ∀ j : Above i, j.1 ≠ 0 := fun j h ↦ hi (Fin.le_zero_iff.1 (h ▸ j.2))
  refine Prod.ext (Prod.ext (by simp [axisCoords_apply]) (funext fun j ↦ ?_))
    (funext fun j ↦ ?_)
  · exact Pi.single_eq_of_ne j.2.1 _
  · exact Pi.single_eq_of_ne (h0 j) _

/-- The block below `i` consists of the vectors treated. -/
theorem mem_flag_iff_axisCoords {u : Fin (n + 1) → ℝ} :
    u ∈ flag (n + 1) i ↔ (axisCoords i hi u).2 = 0 :=
  ⟨fun h ↦ funext fun j ↦ h j.1 j.2, fun h j hj ↦ congrFun h ⟨j, hj⟩⟩

/-- The block up to `i` adds the multiples of its coordinate vector. -/
theorem mem_flag_succ_iff_axisCoords {u : Fin (n + 1) → ℝ} :
    u ∈ flag (n + 1) (i + 1) ↔ (axisCoords i hi u).2 = u i • axisVec i := by
  refine ⟨fun h ↦ funext fun j ↦ ?_, fun h j hj ↦ ?_⟩
  · rcases eq_or_ne j ⟨i, le_rfl⟩ with rfl | hj
    · simp [axisCoords_apply, axisVec]
    · have : i < j.1 := lt_of_le_of_ne j.2 fun h' ↦ hj (Subtype.ext h'.symm)
      simp [axisCoords_apply, axisVec, hj, h j.1 this]
  · have hij : i < j := hj
    have := congrFun h ⟨j, hij.le⟩
    simpa [axisCoords_apply, axisVec, Subtype.ext_iff, hij.ne'] using this

/-- The block up to `i` in the coordinates of the axis. -/
theorem axisCoords_symm_mem_flag_succ (a : ℝ × (Below i → ℝ)) (s : ℝ) :
    (axisCoords i hi).symm (a, s • axisVec i) ∈ flag (n + 1) (i + 1) := by
  generalize hu : (axisCoords i hi).symm (a, s • axisVec i) = u
  rw [ContinuousLinearEquiv.symm_apply_eq] at hu
  have hs : s = u i := by
    simpa [axisCoords_apply, axisVec] using congrFun (congrArg Prod.snd hu) ⟨i, le_rfl⟩
  exact (mem_flag_succ_iff_axisCoords hi).2 (by rw [← hs, ← hu])

/-- The splitting with the parameters. -/
def axisHomeo (l : ℕ) :
    ((ℝ × (Below i → ℝ)) × (Above i → ℝ)) × stdSimplex ℝ (Fin (l + 1)) ≃ₜ Point (n + 1) l :=
  (axisCoords i hi).symm.toHomeomorph.prodCongr (.refl _)

variable {l : ℕ} {f : Point (n + 1) l → ℝ} {p : ((ℝ × (Below i → ℝ)) × (Above i → ℝ)) ×
  stdSimplex ℝ (Fin (l + 1))}

/-- The first derivative in the coordinates of the axis. -/
theorem fibreDeriv_comp_axisHomeo (a : (ℝ × (Below i → ℝ)) × (Above i → ℝ)) :
    fibreDeriv (fun p ↦ f (axisHomeo hi l p)) p a =
      fibreDeriv f (axisHomeo hi l p) ((axisCoords i hi).symm a) :=
  fibreDeriv_comp_equiv_apply (axisCoords i hi).symm f p a

/-- The Hessian in the coordinates of the axis. -/
theorem hessian_comp_axisHomeo (a b : (ℝ × (Below i → ℝ)) × (Above i → ℝ)) :
    fibreDeriv (fibreDeriv fun p ↦ f (axisHomeo hi l p)) p a b =
      fibreDeriv (fibreDeriv f) (axisHomeo hi l p) ((axisCoords i hi).symm a)
        ((axisCoords i hi).symm b) :=
  hessian_comp_equiv_apply (axisCoords i hi).symm f p a b

/-- A point of the axis is a critical point with the first vector in the kernel of the block up
to `i`. -/
theorem isAxisPoint_iff :
    IsAxisPoint (fun p ↦ f (axisHomeo hi l p)) (axisVec i) p ↔
      fibreDeriv f (axisHomeo hi l p) = 0 ∧ ∀ u ∈ flag (n + 1) (i + 1),
        fibreDeriv (fibreDeriv f) (axisHomeo hi l p) (Pi.single 0 1) u = 0 := by
  have he : (axisCoords i hi).symm first = Pi.single 0 1 :=
    (axisCoords i hi).symm_apply_eq.2 (axisCoords_single_zero hi).symm
  have hmem := axisCoords_symm_mem_flag_succ hi
  refine and_congr ⟨fun h ↦ ContinuousLinearMap.ext fun u ↦ ?_,
    fun h ↦ ContinuousLinearMap.ext fun a ↦ ?_⟩ ?_
  · have := DFunLike.congr_fun h (axisCoords i hi u)
    rwa [fibreDeriv_comp_axisHomeo, ContinuousLinearEquiv.symm_apply_apply] at this
  · rw [fibreDeriv_comp_axisHomeo, h]
    rfl
  simp only [hessian_comp_axisHomeo]
  rw [he]
  constructor
  · rintro ⟨h1, h2, h3⟩ u hu
    have hdec : u = u 0 • (axisCoords i hi).symm first +
        (axisCoords i hi).symm (inner₁ (0, (axisCoords i hi u).1.2)) +
        u i • (axisCoords i hi).symm (0, axisVec i) := by
      apply (axisCoords i hi).injective
      simp only [map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]
      refine Prod.ext (Prod.ext ?_ ?_) ?_
      · simp [axisCoords_apply]
      · simp
      · simpa using (mem_flag_succ_iff_axisCoords hi).1 hu
    rw [hdec, he, map_add, map_add, map_smul, map_smul, h2 _, h3, h1]
    simp
  · intro h
    refine ⟨h _ (single_mem_flag (by omega)), fun w ↦ h _ ?_, h _ ?_⟩
    · simpa using hmem (0, w) 0
    · simpa using hmem 0 1

/-- A point is good exactly when the Hessian is positive on the vectors up to `i` without first
coordinate. -/
theorem isAxisGood_iff :
    IsAxisGood (fun p ↦ f (axisHomeo hi l p)) (axisVec i) p ↔
      ∀ u ∈ flag (n + 1) (i + 1), u 0 = 0 → u ≠ 0 →
        0 < fibreDeriv (fibreDeriv f) (axisHomeo hi l p) u u := by
  simp only [IsAxisGood, hessian_comp_axisHomeo]
  constructor
  · intro h u hu hu0 hne
    have hdec : nextVec (axisVec i) ((axisCoords i hi u).1.2, u i) = axisCoords i hi u :=
      Prod.ext (Prod.ext (by simp [axisCoords_apply, hu0]) rfl)
        ((mem_flag_succ_iff_axisCoords hi).1 hu).symm
    have := h ((axisCoords i hi u).1.2, u i) fun h0 ↦ hne ((axisCoords i hi).injective (by
      rw [← hdec, h0, map_zero]
      simp [nextVec]))
    rwa [hdec, ContinuousLinearEquiv.symm_apply_apply] at this
  · intro h ⟨w, s⟩ hne
    have hu0 : (axisCoords i hi).symm (nextVec (axisVec i) (w, s)) 0 = 0 :=
      congrArg (fun a ↦ a.1.1) ((axisCoords i hi).apply_symm_apply (nextVec (axisVec i) (w, s)))
    refine h _ (axisCoords_symm_mem_flag_succ hi _ s) hu0 fun h0 ↦ hne ?_
    rw [ContinuousLinearEquiv.symm_apply_eq, map_zero] at h0
    refine Prod.ext (congrArg (fun a ↦ a.1.2) h0) ?_
    simpa [axisVec] using congrFun (congrArg Prod.snd h0) ⟨i, le_rfl⟩

end CobordismGeneral.FramedFunctions.Euclidean
