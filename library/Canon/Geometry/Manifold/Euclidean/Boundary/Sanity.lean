import Canon.Geometry.Manifold.Euclidean.Boundary
import Mathlib.Topology.PartialHomeomorph.Basic

open Set Filter Topology
open scoped Manifold ContDiff

namespace CoordinateSpace

/-- Membership in `H^n`, unfolded. -/
theorem mem_halfSpace {n : ℕ} {x : Fin n → ℝ} :
    x ∈ halfSpace n ↔ ∀ i : Fin n, (i : ℕ) = 0 → 0 ≤ x i := Iff.rfl

/-- Membership in the interior, unfolded. -/
theorem mem_manifoldInterior {A : Type*} {M : Set (A → ℝ)} {n : ℕ} {x : A → ℝ} :
    x ∈ manifoldInterior M n ↔ ∃ (hx : x ∈ M) (φ : HalfSpaceParametrization M n),
      IsOpen φ.source ∧ (⟨x, hx⟩ : M) ∈ φ.target := Iff.rfl

/-- Membership in the boundary, unfolded. -/
theorem mem_manifoldBoundary {A : Type*} {M : Set (A → ℝ)} {n : ℕ} {x : A → ℝ} :
    x ∈ manifoldBoundary M n ↔ x ∈ M ∧ x ∉ manifoldInterior M n := Iff.rfl

/-- The retraction `ℝ^n → H^n` replacing `x₁` by `max x₁ 0`. -/
noncomputable def clampHalf (n : ℕ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i => if (i : ℕ) = 0 then max (u i) 0 else u i

theorem clampHalf_mem (n : ℕ) (u : Fin n → ℝ) : clampHalf n u ∈ halfSpace n :=
  mem_halfSpace.2 fun i hi => by simp [clampHalf, hi]

theorem clampHalf_of_mem {n : ℕ} {u : Fin n → ℝ} (hu : u ∈ halfSpace n) : clampHalf n u = u := by
  funext i
  simp only [clampHalf]
  split_ifs with hi
  · exact max_eq_left (mem_halfSpace.1 hu i hi)
  · rfl

theorem continuous_clampHalf (n : ℕ) : Continuous (clampHalf n) := by
  refine continuous_pi fun i => ?_
  by_cases hi : (i : ℕ) = 0
  · simpa [clampHalf, hi] using (continuous_apply i).max continuous_const
  · simpa [clampHalf, hi] using continuous_apply i

theorem isOpen_pos (n : ℕ) : IsOpen {y : Fin n → ℝ | ∀ i, 0 < y i} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)

theorem pos_subset_halfSpace (n : ℕ) : {y : Fin n → ℝ | ∀ i, 0 < y i} ⊆ halfSpace n :=
  fun _ hy => mem_halfSpace.2 fun i _ => (hy i).le

theorem uniqueDiffOn_halfSpace (n : ℕ) : UniqueDiffOn ℝ (halfSpace n) := by
  refine uniqueDiffOn_convex ?_ ⟨fun _ => 1, mem_interior.2
    ⟨_, pos_subset_halfSpace n, isOpen_pos n, by simp⟩⟩
  intro x hx y hy a b ha hb _
  refine mem_halfSpace.2 fun i hi => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (mem_halfSpace.1 hx i hi))
    (mul_nonneg hb (mem_halfSpace.1 hy i hi))

/-- The identity parametrization of `H^n` on `W ∩ H^n`, for `W` open. -/
noncomputable def idParam (n : ℕ) (W : Set (Fin n → ℝ)) (hW : IsOpen W) :
    HalfSpaceParametrization (halfSpace n) n where
  toFun u := ⟨clampHalf n u, clampHalf_mem n u⟩
  invFun y := y.1
  source := W ∩ halfSpace n
  target := Subtype.val ⁻¹' W
  map_source' u hu := by
    show clampHalf n u ∈ W
    rw [clampHalf_of_mem hu.2]; exact hu.1
  map_target' y hy := ⟨hy, y.2⟩
  left_inv' u hu := clampHalf_of_mem hu.2
  right_inv' y _ := Subtype.ext (clampHalf_of_mem y.2)
  continuousOn_toFun := ((continuous_clampHalf n).subtype_mk _).continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn
  isRelOpen_source := ⟨W, hW, rfl⟩
  isOpen_target := hW.preimage continuous_subtype_val
  smoothOn a := by
    refine ((contDiff_apply ℝ ℝ a).contDiffOn).congr fun u hu => ?_
    show clampHalf n u a = u a
    rw [clampHalf_of_mem hu.2]
  linearIndependent u hu := by
    have hU : UniqueDiffWithinAt ℝ (W ∩ halfSpace n) u := by
      have := (uniqueDiffOn_halfSpace n).inter hW
      rw [Set.inter_comm] at this
      exact this u hu
    have key (i : Fin n) : partialDerivWithin
        (fun w => ((⟨clampHalf n w, clampHalf_mem n w⟩ : halfSpace n) : Fin n → ℝ))
        (W ∩ halfSpace n) i u = Pi.single i 1 := by
      funext a
      have heq : (fun w => clampHalf n w a) =ᶠ[𝓝[W ∩ halfSpace n] u] fun w => w a :=
        eventually_nhdsWithin_of_forall fun w hw => by
          show clampHalf n w a = w a
          rw [clampHalf_of_mem hw.2]
      show fderivWithin ℝ (fun w => clampHalf n w a) (W ∩ halfSpace n) u (Pi.single i 1) =
        (Pi.single i (1 : ℝ) : Fin n → ℝ) a
      rw [heq.fderivWithin_eq_of_mem hu, (hasFDerivAt_apply a u).hasFDerivWithinAt.fderivWithin hU]
      simp
    convert (Pi.basisFun ℝ (Fin n)).linearIndependent using 1
    funext i
    rw [Pi.basisFun_apply]
    exact key i

/-- The half-space `H^n ⊆ ℝ^n` is a smooth `n`-dimensional manifold-with-boundary. -/
theorem isSmoothManifoldWithBoundary_halfSpace (n : ℕ) :
    IsSmoothManifoldWithBoundary (halfSpace n) n :=
  fun _ _ => ⟨idParam n univ isOpen_univ, trivial⟩

/-- Non-instance: a point of `ℝ^1` is not a `1`-dimensional manifold-with-boundary. -/
theorem not_isSmoothManifoldWithBoundary_singleton :
    ¬ IsSmoothManifoldWithBoundary ({0} : Set (Fin 1 → ℝ)) 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := h 0 (Set.mem_singleton _)
  have hu := φ.map_target hφ
  refine (φ.linearIndependent _ hu).ne_zero 0 ?_
  funext a
  have hc : (fun w => ((φ.toFun w : ({0} : Set (Fin 1 → ℝ))) : Fin 1 → ℝ) a) = fun _ => 0 :=
    funext fun w => by simp [Set.mem_singleton_iff.1 (φ.toFun w).2]
  show fderivWithin ℝ (fun w => ((φ.toFun w : ({0} : Set (Fin 1 → ℝ))) : Fin 1 → ℝ) a)
    φ.source _ (Pi.single 0 1) = 0
  rw [hc]; simp [fderivWithin_const_apply]

/-- Degenerate case: `H^0 = ℝ^0` has empty boundary. -/
theorem manifoldBoundary_halfSpace_zero : manifoldBoundary (halfSpace 0) 0 = ∅ := by
  have hH : halfSpace 0 = univ := eq_univ_of_forall fun x => mem_halfSpace.2 fun i => i.elim0
  refine eq_empty_of_forall_notMem fun x hx => (mem_manifoldBoundary.1 hx).2
    (mem_manifoldInterior.2
      ⟨(mem_manifoldBoundary.1 hx).1, idParam 0 univ isOpen_univ, ?_, trivial⟩)
  show IsOpen (univ ∩ halfSpace 0)
  rw [hH, univ_inter]; exact isOpen_univ

/-- Points of `ℝ^n` with all coordinates positive are interior points of `H^n`. -/
theorem not_mem_manifoldBoundary_halfSpace_of_pos {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) :
    x ∉ manifoldBoundary (halfSpace n) n := by
  intro hb
  refine (mem_manifoldBoundary.1 hb).2 (mem_manifoldInterior.2
    ⟨pos_subset_halfSpace n hx, idParam n _ (isOpen_pos n), ?_, hx⟩)
  show IsOpen (_ ∩ halfSpace n)
  rw [inter_eq_left.2 (pos_subset_halfSpace n)]; exact isOpen_pos n

/-- The origin is a boundary point of `H^1` (Fermat: a coordinate of a parametrization on an open
domain would have a minimum there, so a vanishing derivative, against the rank condition). -/
theorem zero_mem_manifoldBoundary_halfSpace_one :
    (0 : Fin 1 → ℝ) ∈ manifoldBoundary (halfSpace 1) 1 := by
  refine mem_manifoldBoundary.2 ⟨mem_halfSpace.2 fun i _ => by simp, fun hint => ?_⟩
  obtain ⟨hx, φ, hopen, hφ⟩ := mem_manifoldInterior.1 hint
  obtain ⟨u, hu, hφu⟩ : ∃ u ∈ φ.source, ((φ.toFun u : halfSpace 1) : Fin 1 → ℝ) = 0 :=
    ⟨_, φ.map_target hφ, congrArg Subtype.val (φ.right_inv hφ)⟩
  have hmin : IsLocalMin (fun w => ((φ.toFun w : halfSpace 1) : Fin 1 → ℝ) 0) u :=
    Filter.eventually_of_mem (hopen.mem_nhds hu) fun w _ => by
      show ((φ.toFun u : halfSpace 1) : Fin 1 → ℝ) 0 ≤ ((φ.toFun w : halfSpace 1) : Fin 1 → ℝ) 0
      rw [hφu]; exact mem_halfSpace.1 (φ.toFun w).2 0 rfl
  refine (φ.linearIndependent u hu).ne_zero 0 ?_
  funext a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  show fderivWithin ℝ (fun w => ((φ.toFun w : halfSpace 1) : Fin 1 → ℝ) 0) φ.source u
    (Pi.single 0 1) = 0
  rw [fderivWithin_of_isOpen hopen hu, hmin.fderiv_eq_zero]
  try simp

/-- The boundary of `H^1 = [0, ∞)` is the hyperplane `{x₁ = 0} = {0}`. -/
theorem manifoldBoundary_halfSpace_one : manifoldBoundary (halfSpace 1) 1 = {0} := by
  ext x
  refine ⟨fun hx => ?_, fun hx => by
    rw [Set.mem_singleton_iff.1 hx]; exact zero_mem_manifoldBoundary_halfSpace_one⟩
  by_contra hne
  have h0 : x 0 ≠ 0 := fun h => hne (funext fun i => by simp [Subsingleton.elim i 0, h])
  have hpos : 0 < x 0 :=
    lt_of_le_of_ne (mem_halfSpace.1 (mem_manifoldBoundary.1 hx).1 0 rfl) (Ne.symm h0)
  exact not_mem_manifoldBoundary_halfSpace_of_pos
    (fun i => by rw [Subsingleton.elim i 0]; exact hpos) hx

/-- The half-path `t ↦ |t|` in `H^1`, starting at `0`. -/
noncomputable def absPath : HalfPath (halfSpace 1) 0 where
  ε := 1
  ε_pos := one_pos
  toFun t := fun _ => |t|
  smoothOn _ := contDiffOn_id.congr fun t ht => abs_of_nonneg ht.1
  mapsTo t _ := mem_halfSpace.2 fun _ _ => abs_nonneg t
  map_zero := by funext; simp

/-- The velocity of a half-path is one-sided: `t ↦ |t|` has velocity `e₁` (not `0`). -/
theorem absPath_velocity : absPath.velocity = Pi.single 0 1 := by
  funext a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  show derivWithin (fun t : ℝ => |t|) (Ici 0) 0 = (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0
  rw [Pi.single_eq_same]
  have h : (fun t : ℝ => |t|) =ᶠ[𝓝[Ici 0] 0] fun t => t :=
    eventually_nhdsWithin_of_forall fun t ht => abs_of_nonneg ht
  rw [h.derivWithin_eq_of_mem (Set.mem_Ici.2 le_rfl)]
  exact derivWithin_id' (hxs := uniqueDiffWithinAt_Ici 0)

/-- `e₁` is the velocity of a half-path into `H^1` at `0`: `t ↦ |t|` on `[0, 1)`, built in place
(not through `absPath`). A two-sided half-path would have a minimum at `0`, hence velocity `0`. -/
theorem exists_halfPath_velocity_single :
    ∃ p : HalfPath (halfSpace 1) 0, p.velocity = Pi.single 0 1 := by
  refine ⟨{ ε := 1
            ε_pos := one_pos
            toFun := fun t _ => |t|
            smoothOn := fun _ => contDiffOn_id.congr fun t ht => abs_of_nonneg ht.1
            mapsTo := fun t _ => mem_halfSpace.2 fun _ _ => abs_nonneg t
            map_zero := by funext; simp }, ?_⟩
  funext a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  show derivWithin (fun t : ℝ => |t|) (Ici 0) 0 = (Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0
  rw [Pi.single_eq_same]
  have h : (fun t : ℝ => |t|) =ᶠ[𝓝[Ici 0] 0] fun t => t :=
    eventually_nhdsWithin_of_forall fun t ht => abs_of_nonneg ht
  rw [h.derivWithin_eq_of_mem (Set.mem_Ici.2 le_rfl)]
  exact derivWithin_id' (hxs := uniqueDiffWithinAt_Ici 0)

/-- Every tangent vector of the point `{0}` vanishes. -/
theorem eq_zero_of_mem_tangentSpace_singleton {v : Fin 1 → ℝ}
    (hv : v ∈ tangentSpace ({0} : Set (Fin 1 → ℝ)) 0) : v = 0 := by
  obtain ⟨p, rfl⟩ := hv
  funext a
  show deriv (fun t => p.toFun t a) 0 = 0
  have h : (fun t => p.toFun t a) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 p.ε_pos) p.ε_pos] with t ht
    simp [Set.mem_singleton_iff.1 (p.mapsTo ht)]
  rw [h.deriv_eq]; simp

/-- At the boundary point `0` of `H^1`, `e₁` points into `H^1`. -/
theorem isInwardVector_halfSpace_one : IsInwardVector (halfSpace 1) 1 0 (Pi.single 0 1) := by
  refine ⟨zero_mem_manifoldBoundary_halfSpace_one, fun h => ?_, absPath, absPath_velocity⟩
  rw [manifoldBoundary_halfSpace_one] at h
  simpa using congrFun (eq_zero_of_mem_tangentSpace_singleton h) 0

/-- The constant path at `0` in `{0}`. -/
noncomputable def constPath : SmoothPath ({0} : Set (Fin 1 → ℝ)) 0 where
  ε := 1
  ε_pos := one_pos
  toFun _ := 0
  smoothOn _ := contDiffOn_const
  mapsTo _ _ := Set.mem_singleton _
  map_zero := rfl

/-- Non-instance: the zero vector, tangent to `∂H^1`, does not point into `H^1`. -/
theorem not_isInwardVector_zero : ¬ IsInwardVector (halfSpace 1) 1 0 0 := by
  rintro ⟨-, hT, -⟩
  apply hT
  rw [manifoldBoundary_halfSpace_one]
  exact ⟨constPath, funext fun a => by simp [SmoothPath.velocity, constPath]⟩

/-- Non-instance: at the interior point `1` of `H^1` no vector points inward. -/
theorem not_isInwardVector_of_interior :
    ¬ IsInwardVector (halfSpace 1) 1 (fun _ => 1) (Pi.single 0 1) := by
  rintro ⟨h, -⟩
  rw [manifoldBoundary_halfSpace_one] at h
  simpa using congrFun (Set.mem_singleton_iff.1 h) 0

/-- Every half-path into `H^1` from `0` has velocity with nonnegative first coordinate. -/
theorem velocity_nonneg (p : HalfPath (halfSpace 1) 0) : 0 ≤ p.velocity 0 := by
  unfold HalfPath.velocity
  let g : ℝ → ℝ := fun t => p.toFun t 0
  have hd : DifferentiableWithinAt ℝ g (Ico 0 p.ε) 0 :=
    ((p.smoothOn 0).differentiableOn (by simp)) 0 ⟨le_rfl, p.ε_pos⟩
  have hmem : Ico 0 p.ε ∈ 𝓝[Ici 0] (0 : ℝ) := Ico_mem_nhdsGE p.ε_pos
  have hD := (hd.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
  have hg0 : g 0 = 0 := by simp [g, p.map_zero]
  have hT := hasDerivWithinAt_iff_tendsto_slope.1 hD
  have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h; exact ⟨show (0 : ℝ) ≤ t from le_of_lt h, show t ≠ 0 from ne_of_gt h⟩
  rw [hIoi] at hT
  refine ge_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ Ioi_subset_Ici_self hmem] with t ht1 ht2
  rw [slope_def_field, hg0, sub_zero, sub_zero]
  exact div_nonneg (mem_halfSpace.1 (p.mapsTo ht2) 0 rfl) (le_of_lt ht1)

/-- Non-instance: at the boundary point `0` of `H^1`, `-e₁` does not point into `H^1`. -/
theorem not_isInwardVector_neg_e1 : ¬ IsInwardVector (halfSpace 1) 1 0 (-Pi.single 0 1) := by
  rintro ⟨-, -, p, hp⟩
  have := velocity_nonneg p
  rw [hp] at this
  norm_num at this

end CoordinateSpace

namespace Manifold

/-- The volume form `det` on the model manifold `H^{m+1}`. -/
noncomputable def detForm (m : ℕ) :
    VolumeForm (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1)) (m + 1) where
  toFun _ := (PiLp.basisFun 2 ℝ (Fin (m + 1))).det
  finrank_eq := finrank_euclideanSpace_fin
  ne_zero _ := (PiLp.basisFun 2 ℝ (Fin (m + 1))).det_ne_zero
  contMDiffOn_coord x₀ v := by
    refine (contMDiffOn_const (c := (PiLp.basisFun 2 ℝ (Fin (m + 1))).det v)).congr
      fun x _ => ?_
    show (PiLp.basisFun 2 ℝ (Fin (m + 1))).det
      (fun i => tangentCoordChange (𝓡∂ (m + 1)) x₀ x x (v i)) = _
    congr 1
    funext i
    have := tangentCoordChange_self (I := 𝓡∂ (m + 1)) (x := x) (z := x) (v := v i)
      (mem_extChartAt_source (I := 𝓡∂ (m + 1)) x)
    exact this

/-- The standard orientation `[det]` of `H^{m+1}`. -/
noncomputable def stdOrientation (m : ℕ) :
    FormOrientation (𝓡∂ (m + 1)) (EuclideanHalfSpace (m + 1)) (m + 1) :=
  Quotient.mk _ (detForm m)

/-- The boundary point `0` of `H^{m+1}`. -/
def zeroBoundary (m : ℕ) : (𝓡∂ (m + 1)).boundary (EuclideanHalfSpace (m + 1)) :=
  ⟨0, by
    show (𝓡∂ (m + 1)).IsBoundaryPoint (0 : EuclideanHalfSpace (m + 1))
    rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
    show (0 : ℝ) = (extChartAt (𝓡∂ (m + 1)) (0 : EuclideanHalfSpace (m + 1)) 0) 0
    rfl⟩

/-- The nonzero `0`-form with value `c` on the `0`-dimensional boundary hyperplane. -/
noncomputable def signForm (c : ℝ) : boundaryHyperplane 0 [⋀^Fin 0]→ₗ[ℝ] ℝ :=
  AlternatingMap.constOfIsEmpty ℝ _ (Fin 0) c

theorem signForm_ne_zero {c : ℝ} (hc : c ≠ 0) : signForm c ≠ 0 :=
  fun h => hc (by simpa [signForm] using DFunLike.congr_fun h fun i => i.elim0)

/-- Test (`[0, 1]` at `0`, with `o = dx`): the induced orientation of the boundary point `0` of
`H^1` is `-1`, since the outward normal `-∂ₓ` is negatively oriented. -/
theorem boundary_stdOrientation_zero :
    (stdOrientation 0).boundary (zeroBoundary 0) =
      rayOfNeZero ℝ (signForm (-1)) (signForm_ne_zero (by norm_num)) := by
  have h (y : EuclideanHalfSpace (0 + 1)) : boundaryRestriction 0 ((detForm 0).toFun y :
      EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ) = signForm (-1) := by
    show boundaryRestriction 0 (PiLp.basisFun 2 ℝ (Fin (0 + 1))).det = _
    ext v
    simp [boundaryRestriction, signForm, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
      PiLp.basisFun_repr]
  exact (ray_eq_iff _ _).2
    ((congrArg (SameRay ℝ · _) (h (zeroBoundary 0))).mpr (SameRay.refl _))

/-- Test (`[0, 1]` at `1`): in the chart `t ↦ 1 - t` at `1`, `dx` reads `-dx`, and the induced
orientation of the boundary point is `+1`: opposite to the sign at `0`. -/
theorem boundary_neg_stdOrientation_zero :
    (-stdOrientation 0).boundary (zeroBoundary 0) =
      rayOfNeZero ℝ (signForm 1) (signForm_ne_zero one_ne_zero) := by
  have h (y : EuclideanHalfSpace (0 + 1)) : boundaryRestriction 0 ((-detForm 0).toFun y :
      EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ) = signForm 1 := by
    show boundaryRestriction 0 (-(PiLp.basisFun 2 ℝ (Fin (0 + 1))).det) = _
    ext v
    simp [boundaryRestriction, signForm, Module.Basis.det_apply, Module.Basis.toMatrix_apply,
      PiLp.basisFun_repr]
  exact (ray_eq_iff _ _).2
    ((congrArg (SameRay ℝ · _) (h (zeroBoundary 0))).mpr (SameRay.refl _))

/-- Outward normal first (Stokes convention): on `H^2` with `dx ∧ dy`, the induced orientation of
the boundary line `{x = 0}` is `-∂_y`, since `det(-e₁, e₂) = -1` (normal last would give `+1`). -/
theorem boundaryRestriction_det_two :
    boundaryRestriction 1 (PiLp.basisFun 2 ℝ (Fin (1 + 1))).det
      ![⟨EuclideanSpace.single 1 1, by simp [boundaryHyperplane]⟩] = -1 := by
  simp [boundaryRestriction, Module.Basis.det_apply, Matrix.det_fin_two,
    Module.Basis.toMatrix_apply, PiLp.basisFun_repr]

/-- The outward normal `e₁` is not tangent to the boundary. -/
theorem single_zero_not_mem_boundaryHyperplane (m : ℕ) :
    EuclideanSpace.single 0 1 ∉ boundaryHyperplane m := by
  simp [boundaryHyperplane]

section Icc

open Fact.Manifold

/-- In the left chart of `[0, 1]`, the tangent coordinate change from `0` to `z < 1` is the
identity. -/
theorem tangentCoordChange_Icc_bot {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1)
    (v : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) ⊥ z z v = v := by
  have h1 : extChartAt (𝓡∂ 1) z = extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1) := by
    simp only [extChartAt, Icc_chartedSpaceChartAt_of_le_top hz,
      Icc_chartedSpaceChartAt_of_le_top (show ((⊥ : Icc (0 : ℝ) 1) : ℝ) < 1 by
        simp [Set.Icc.coe_bot])]
  have hs : z ∈ (extChartAt (𝓡∂ 1) (⊥ : Icc (0 : ℝ) 1)).source := by
    rw [← h1]; exact mem_extChartAt_source z
  rw [tangentCoordChange_def, h1, ← tangentCoordChange_def]
  exact tangentCoordChange_self hs

/-- From the right chart of `[0, 1]` (at `1`) to the left chart, the tangent coordinate change at
an interior point is `-id`. -/
theorem tangentCoordChange_Icc_top {z : Icc (0 : ℝ) 1} (hz0 : 0 < (z : ℝ)) (hz1 : (z : ℝ) < 1)
    (v : EuclideanSpace ℝ (Fin 1)) : tangentCoordChange (𝓡∂ 1) ⊤ z z v = -v := by
  have hL := Icc_chartedSpaceChartAt_of_le_top hz1
  have hR := Icc_chartedSpaceChartAt_of_top_le
    (show (1 : ℝ) ≤ ((⊤ : Icc (0 : ℝ) 1) : ℝ) by simp [Set.Icc.coe_top])
  set p := extChartAt (𝓡∂ 1) (⊤ : Icc (0 : ℝ) 1) z with hp
  have hp0 : p 0 = 1 - z := by
    simp [hp, hR, IccRightChart_apply]
  have hmem : {y : EuclideanSpace ℝ (Fin 1) | 0 < y 0 ∧ y 0 < 1} ∈ 𝓝 p := by
    refine IsOpen.mem_nhds ?_ ⟨by rw [hp0]; linarith, by rw [hp0]; linarith⟩
    have hc := PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)
  have hrange : range (𝓡∂ 1) ∈ 𝓝 p := by
    rw [range_modelWithCornersEuclideanHalfSpace]
    exact Filter.mem_of_superset hmem fun y hy => hy.1.le
  have heq : (extChartAt (𝓡∂ 1) z ∘ (extChartAt (𝓡∂ 1) (⊤ : Icc (0 : ℝ) 1)).symm) =ᶠ[𝓝 p]
      fun y => WithLp.toLp 2 (fun _ => (1 : ℝ)) - y := by
    filter_upwards [hmem] with y hy
    ext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    simp [hL, hR, IccRightChart_symm_apply,
      IccLeftChart_apply, modelWithCornersEuclideanHalfSpace_symm_apply, max_eq_left hy.1.le,
      max_eq_left (show (0 : ℝ) ≤ 1 - y 0 by linarith)]
  rw [tangentCoordChange_def, fderivWithin_of_mem_nhds hrange, heq.fderiv_eq,
    fderiv_const_sub, fderiv_fun_id]
  simp

/-- A nonzero `1`-form on `ℝ^1` does not vanish on `e₁`. -/
theorem apply_single_ne_zero {f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→ₗ[ℝ] ℝ} (hf : f ≠ 0) :
    f (fun _ => EuclideanSpace.single 0 1) ≠ 0 := by
  intro h
  apply hf
  ext v
  have hv : v = fun i =>
      (v i 0) • (fun _ : Fin 1 => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) i := by
    funext i
    ext j
    obtain rfl : j = 0 := Subsingleton.elim j 0
    simp
  rw [hv, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_smul_univ,
    AlternatingMap.coe_multilinearMap, h, smul_zero, AlternatingMap.zero_apply]

/-- The value of a `1`-form on `-e₁`. -/
theorem apply_neg_single (f : EuclideanSpace ℝ (Fin 1) [⋀^Fin 1]→ₗ[ℝ] ℝ) :
    f (fun _ => -EuclideanSpace.single 0 1) = -f (fun _ => EuclideanSpace.single 0 1) := by
  have := (f : MultilinearMap ℝ (fun _ : Fin 1 => EuclideanSpace ℝ (Fin 1)) ℝ).map_smul_univ
    (fun _ => (-1 : ℝ)) (fun _ => EuclideanSpace.single 0 1)
  simpa using this

/-- A continuous function without zeros on a preconnected set has constant sign there. -/
theorem mul_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {s : Set X} {f : X → ℝ}
    (hs : IsPreconnected s) (hf : ContinuousOn f s) (h0 : ∀ z ∈ s, f z ≠ 0) {a b : X}
    (ha : a ∈ s) (hb : b ∈ s) : 0 < f a * f b := by
  by_contra hn
  rcases mul_nonpos_iff.1 (not_lt.1 hn) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value hb ha hf ⟨h2, h1⟩
    exact h0 z hz hz0
  · obtain ⟨z, hz, hz0⟩ := hs.intermediate_value ha hb hf ⟨h1, h2⟩
    exact h0 z hz hz0

/-- Test (`[0, 1]` on Mathlib's `Icc (0 : ℝ) 1`): for every orientation `o`, the induced
orientations of the boundary points `0` and `1` are opposite. -/
theorem FormOrientation.boundary_Icc_bot_eq_neg_top
    (o : FormOrientation (𝓡∂ 1) (Icc (0 : ℝ) 1) 1) :
    o.boundary ⟨⊥, Icc_isBoundaryPoint_bot⟩ = -o.boundary ⟨⊤, Icc_isBoundaryPoint_top⟩ := by
  rcases o with ⟨α⟩
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1 with he
  let F : Icc (0 : ℝ) 1 → ℝ := fun z =>
    α.toFun z fun i => tangentCoordChange (𝓡∂ 1) ⊥ z z ((fun _ : Fin 1 => e) i)
  let G : Icc (0 : ℝ) 1 → ℝ := fun z =>
    α.toFun z fun i => tangentCoordChange (𝓡∂ 1) ⊤ z z ((fun _ : Fin 1 => e) i)
  have hF : ContinuousOn F (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).source :=
    (α.contMDiffOn_coord ⊥ fun _ => e).continuousOn
  have hG : ContinuousOn G (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).source :=
    (α.contMDiffOn_coord ⊤ fun _ => e).continuousOn
  have hF' {z : Icc (0 : ℝ) 1} (hz : (z : ℝ) < 1) : F z = α.toFun z fun _ => e := by
    simp only [F, tangentCoordChange_Icc_bot hz]
  have hG' {z : Icc (0 : ℝ) 1} (hz0 : 0 < (z : ℝ)) (hz : (z : ℝ) < 1) :
      G z = -α.toFun z fun _ => e := by
    simp only [G, tangentCoordChange_Icc_top hz0 hz]
    exact apply_neg_single _
  have hF0 : F ⊥ = α.toFun ⊥ fun _ => e := by
    simp only [F, tangentCoordChange_self (mem_extChartAt_source _)]
  have hG0 : G ⊤ = α.toFun ⊤ fun _ => e := by
    simp only [G, tangentCoordChange_self (mem_extChartAt_source _)]
  have hne (z : Icc (0 : ℝ) 1) : (α.toFun z fun _ => e) ≠ 0 :=
    apply_single_ne_zero (α.ne_zero z)
  have hbot : ((⊥ : Icc (0 : ℝ) 1) : ℝ) = 0 := Set.Icc.coe_bot (0 : ℝ) 1
  have htop : ((⊤ : Icc (0 : ℝ) 1) : ℝ) = 1 := Set.Icc.coe_top (0 : ℝ) 1
  let h : Icc (0 : ℝ) 1 := ⟨1 / 2, by norm_num, by norm_num⟩
  have hsrcL : (chartAt (EuclideanHalfSpace 1) (⊥ : Icc (0 : ℝ) 1)).source =
      {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1} := by
    rw [Icc_chartedSpaceChartAt_of_le_top (by rw [hbot]; norm_num)]; rfl
  have hsrcR : (chartAt (EuclideanHalfSpace 1) (⊤ : Icc (0 : ℝ) 1)).source =
      {z : Icc (0 : ℝ) 1 | 0 < (z : ℝ)} := by
    rw [Icc_chartedSpaceChartAt_of_top_le (by rw [htop])]; rfl
  let s₁ := projIcc (0 : ℝ) 1 zero_le_one '' Icc 0 (1 / 2)
  let s₂ := projIcc (0 : ℝ) 1 zero_le_one '' Icc (1 / 2) 1
  have hs₁ : s₁ ⊆ {z : Icc (0 : ℝ) 1 | (z : ℝ) < 1} := by
    rintro _ ⟨t, ht, rfl⟩
    have := ht.2; have := ht.1
    simp only [mem_ofPred_eq, coe_projIcc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  have hs₂ : s₂ ⊆ {z : Icc (0 : ℝ) 1 | 0 < (z : ℝ)} := by
    rintro _ ⟨t, ht, rfl⟩
    have := ht.2; have := ht.1
    simp only [mem_ofPred_eq, coe_projIcc]
    rw [min_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  have hp₁ : IsPreconnected s₁ := isPreconnected_Icc.image _ continuous_projIcc.continuousOn
  have hp₂ : IsPreconnected s₂ := isPreconnected_Icc.image _ continuous_projIcc.continuousOn
  have hbot₁ : (⊥ : Icc (0 : ℝ) 1) ∈ s₁ :=
    ⟨0, ⟨le_rfl, by norm_num⟩, Subtype.ext (by simp [hbot])⟩
  have hh₁ : h ∈ s₁ := ⟨1 / 2, ⟨by norm_num, le_rfl⟩, Subtype.ext (by rw [coe_projIcc]; norm_num)⟩
  have htop₂ : (⊤ : Icc (0 : ℝ) 1) ∈ s₂ :=
    ⟨1, ⟨by norm_num, le_rfl⟩, Subtype.ext (by simp [htop])⟩
  have hh₂ : h ∈ s₂ := ⟨1 / 2, ⟨le_rfl, by norm_num⟩, Subtype.ext (by rw [coe_projIcc]; norm_num)⟩
  have h1 : 0 < F ⊥ * F h := by
    refine mul_pos_of_isPreconnected hp₁ (hF.mono (hsrcL ▸ hs₁)) (fun z hz => ?_) hbot₁ hh₁
    rw [hF' (hs₁ hz)]; exact hne z
  have h2 : 0 < G ⊤ * G h := by
    refine mul_pos_of_isPreconnected hp₂ (hG.mono (hsrcR ▸ hs₂)) (fun z hz => ?_) htop₂ hh₂
    by_cases hz1 : (z : ℝ) < 1
    · rw [hG' (hs₂ hz) hz1]; exact neg_ne_zero.2 (hne z)
    · have hz : z = ⊤ := Subtype.ext (by rw [htop]; exact le_antisymm z.2.2 (not_lt.1 hz1))
      subst hz; rw [hG0]; exact hne _
  rw [hF0, hF' (show ((h : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num [h])] at h1
  rw [hG0, hG' (show 0 < ((h : Icc (0 : ℝ) 1) : ℝ) by norm_num [h])
    (show ((h : Icc (0 : ℝ) 1) : ℝ) < 1 by norm_num [h])] at h2
  set A := α.toFun ⊥ fun _ => e
  set B := α.toFun ⊤ fun _ => e
  set C := α.toFun h fun _ => e
  have hAB : A * B < 0 := by nlinarith [mul_pos h1 h2, sq_nonneg C]
  have hA : A ≠ 0 := fun h0 => by simp [h0] at hAB
  have hval (z : Icc (0 : ℝ) 1) (w : Fin 0 → boundaryHyperplane 0) :
      boundaryRestriction 0 (α.toFun z : EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ) w =
        -α.toFun z fun _ => e := by
    show α.toFun z (Matrix.vecCons (-EuclideanSpace.single 0 1)
      fun i => ((w i : boundaryHyperplane 0) : EuclideanSpace ℝ (Fin (0 + 1)))) = _
    have hv : (Matrix.vecCons (-EuclideanSpace.single 0 1) fun i =>
        ((w i : boundaryHyperplane 0) : EuclideanSpace ℝ (Fin (0 + 1)))) = fun _ => -e :=
      funext fun i => by obtain rfl : i = 0 := Subsingleton.elim i 0; rfl
    exact (congrArg (α.toFun z) hv).trans (apply_neg_single _)
  have hc : 0 < B / -A := by
    rcases lt_or_gt_of_ne hA with hA' | hA'
    · exact div_pos (by nlinarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by nlinarith) (by linarith)
  show rayOfNeZero ℝ (boundaryRestriction 0 (α.toFun ⊥ : EuclideanSpace ℝ (Fin (0 + 1))
      [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ)) _ = -rayOfNeZero ℝ (boundaryRestriction 0 (α.toFun ⊤ :
      EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ)) _
  rw [neg_rayOfNeZero, ray_eq_iff]
  have hφ : -boundaryRestriction 0 (α.toFun ⊤ : EuclideanSpace ℝ (Fin (0 + 1))
      [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ) = (B / -A) • boundaryRestriction 0 (α.toFun ⊥ :
      EuclideanSpace ℝ (Fin (0 + 1)) [⋀^Fin (0 + 1)]→ₗ[ℝ] ℝ) := by
    ext w
    rw [AlternatingMap.neg_apply, AlternatingMap.smul_apply, hval, hval, smul_eq_mul, neg_neg,
      div_mul_cancel₀ _ (neg_ne_zero.2 hA)]
  rw [hφ]
  exact SameRay.sameRay_pos_smul_right _ hc

end Icc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H N] [IsManifold I ∞ N] {n : ℕ}

/-- `-M` is not `M`: on a nonempty manifold the reversed orientation differs from `o`. -/
theorem FormOrientation.neg_ne_self [Nonempty N] (o : FormOrientation I N n) : -o ≠ o := by
  rcases o with ⟨α⟩
  intro h
  obtain ⟨x⟩ := ‹Nonempty N›
  have h' : Quotient.mk (VolumeForm.setoid I N (n := n)) (-α) = Quotient.mk _ α := h
  have hx : SameRay ℝ (-α.toFun x) (α.toFun x) := Quotient.exact h' x
  rcases hx with h0 | h0 | ⟨r₁, r₂, h₁, h₂, he⟩
  · exact α.ne_zero x (neg_eq_zero.1 h0)
  · exact α.ne_zero x h0
  · have : (r₁ + r₂) • α.toFun x = 0 := by rw [add_smul, ← he, smul_neg, add_neg_cancel]
    exact α.ne_zero x ((smul_eq_zero.1 this).resolve_left (add_pos h₁ h₂).ne')

/-- `∂(-M) = -∂M`: reversing the orientation of `M` reverses the induced boundary orientation. -/
theorem FormOrientation.boundary_neg {m : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) M] [IsManifold (𝓡∂ (m + 1)) ∞ M]
    (o : FormOrientation (𝓡∂ (m + 1)) M (m + 1)) (x : (𝓡∂ (m + 1)).boundary M) :
    (-o).boundary x = -o.boundary x := by
  rcases o with ⟨α⟩
  show rayOfNeZero ℝ (boundaryRestriction m (-(α.toFun x : EuclideanSpace ℝ (Fin (m + 1))
      [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ))) _ = -rayOfNeZero ℝ (boundaryRestriction m (α.toFun x :
      EuclideanSpace ℝ (Fin (m + 1)) [⋀^Fin (m + 1)]→ₗ[ℝ] ℝ)) _
  rw [neg_rayOfNeZero, ray_eq_iff]
  have e : boundaryRestriction m (-α.toFun x) = -boundaryRestriction m (α.toFun x) := map_neg _ _
  rw [e]

/-- The negative of a volume form is its pointwise negative: `(-ω)_x = -ω_x`. -/
theorem VolumeForm.neg_toFun_apply (α : VolumeForm I N n) (x : N) :
    (-α).toFun x = -α.toFun x :=
  rfl

/-- Negating a volume form twice gives it back. -/
theorem VolumeForm.neg_neg_eq (α : VolumeForm I N n) : - -α = α := by
  rcases α with ⟨f, h₁, h₂, h₃⟩
  show VolumeForm.mk (fun x => - -f x) _ _ _ = _
  congr 1
  funext x
  exact neg_neg (f x)

/-- On a nonempty manifold `-ω` is not a pointwise positive multiple of `ω`: the two forms are
not equivalent, so they represent different orientations. -/
theorem VolumeForm.not_equiv_neg [Nonempty N] (α : VolumeForm I N n) :
    ¬ (VolumeForm.setoid I N (n := n)).r (-α) α := fun h =>
  FormOrientation.neg_ne_self (Quotient.mk _ α) (Quotient.sound h)

/-- The orientation `[ω]` that a volume form represents. -/
def VolumeForm.orientation (α : VolumeForm I N n) : FormOrientation I N n :=
  Quotient.mk _ α

/-- The class of `-ω` is the reversed orientation: `[-ω] = -[ω]`. -/
theorem VolumeForm.orientation_neg (α : VolumeForm I N n) :
    (-α).orientation = -α.orientation :=
  rfl

/-- Value: on `H^{m+1}` the negative of `det` takes the value `-1` on the standard basis, at
every point. -/
theorem neg_detForm_apply_basisFun (m : ℕ) (x : EuclideanHalfSpace (m + 1)) :
    (-detForm m).toFun x (PiLp.basisFun 2 ℝ (Fin (m + 1))) = -1 := by
  show -((PiLp.basisFun 2 ℝ (Fin (m + 1))).det (PiLp.basisFun 2 ℝ (Fin (m + 1)))) = -1
  rw [Module.Basis.det_self]

end Manifold

namespace CoordinateSpace

/-- The identity parametrization of the whole closed half-plane `H^2 = {x ∈ ℝ^2 | x₁ ≥ 0}`,
defined on `U = ℝ^2 ∩ H^2` (which contains boundary points), onto `H^2`; its two partial
derivatives `e₁, e₂` are linearly independent at every point.
Original citation: Milnor, Stasheff, Characteristic Classes, §17.
See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Definition 2.21 (§2.10).
Catalogue: ht-def-manifold-with-boundary-3. -/
noncomputable def halfPlaneChart_prepWitness : HalfSpaceParametrization (halfSpace 2) 2 :=
  idParam 2 univ isOpen_univ

end CoordinateSpace

namespace Manifold

/-- Agreement: for a smooth `n`-manifold-with-boundary `M` modelled on `H^n`, Mathlib's
`TangentBundle (𝓡∂ n) M` is the total space of the fibres `TangentSpace (𝓡∂ n) x = ℝ^n`, each of
dimension `n` (boundary points included), and it is a smooth vector bundle over `M`: a smooth
`n`-plane bundle over `M`, built as for boundaryless manifolds.
Catalogue: ht-def-tangent-bundle-2. -/
theorem tangentBundle_agreement (n : ℕ) [NeZero n] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M] :
    TangentBundle (𝓡∂ n) M =
        Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) (TangentSpace (𝓡∂ n) : M → Type _) ∧
      ContMDiffVectorBundle ∞ (EuclideanSpace ℝ (Fin n))
        (TangentSpace (𝓡∂ n) : M → Type _) (𝓡∂ n) ∧
      ∀ x : M, Module.finrank ℝ (TangentSpace (𝓡∂ n) x) = n :=
  ⟨rfl, inferInstance, fun _ => finrank_euclideanSpace_fin⟩

/-- Agreement: for smooth manifolds `M`, `M'` on the same model, Mathlib's `Sum M M'`
(with `ChartedSpace.sum` and `IsManifold.disjointUnion`) is their topological sum `M + M'`: a
smooth manifold in which `M` and `M'` sit as complementary open subspaces, out of which a map is
continuous iff its restrictions to `M` and to `M'` are, and whose boundary is `∂M + ∂M'`.
Catalogue: ht-not-disjoint-union-of-manifolds. -/
theorem sum_agreement {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M M' : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] :
    IsManifold I ∞ (Sum M M') ∧
      IsOpenEmbedding (Sum.inl : M → Sum M M') ∧ IsOpenEmbedding (Sum.inr : M' → Sum M M') ∧
      IsCompl (range (Sum.inl : M → Sum M M')) (range (Sum.inr : M' → Sum M M')) ∧
      (∀ (Z : Type) [TopologicalSpace Z] (f : Sum M M' → Z),
        Continuous f ↔ Continuous (f ∘ Sum.inl) ∧ Continuous (f ∘ Sum.inr)) ∧
      I.boundary (Sum M M') = Sum.inl '' I.boundary M ∪ Sum.inr '' I.boundary M' :=
  ⟨inferInstance, .inl, .inr, isCompl_range_inl_range_inr, fun _ _ _ => continuous_sum_dom,
    ModelWithCorners.boundary_disjointUnion⟩

end Manifold

namespace CoordinateSpace

/-- The interior points and the boundary points of `M` partition `M`. -/
theorem manifoldInterior_union_manifoldBoundary {A : Type*} (M : Set (A → ℝ)) (n : ℕ) :
    manifoldInterior M n ∪ manifoldBoundary M n = M ∧
      Disjoint (manifoldInterior M n) (manifoldBoundary M n) :=
  ⟨Set.union_sdiff_cancel fun _ hx => (mem_manifoldInterior.1 hx).1, disjoint_sdiff_right⟩

/-- The interior points form an open subset of `M`: a parametrization on an open domain makes
every point of its image, which is open in `M`, an interior point. -/
theorem isOpen_manifoldInterior {A : Type*} (M : Set (A → ℝ)) (n : ℕ) :
    IsOpen {x : M | (x : A → ℝ) ∈ manifoldInterior M n} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨_, φ, hopen, hφ⟩ := mem_manifoldInterior.1 hx
  exact mem_of_superset (φ.isOpen_target.mem_nhds hφ) fun y hy =>
    mem_manifoldInterior.2 ⟨y.2, φ, hopen, hy⟩

/-- The boundary `∂M` is a closed subset of `M`. -/
theorem isClosed_manifoldBoundary {A : Type*} (M : Set (A → ℝ)) (n : ℕ) :
    IsClosed {x : M | (x : A → ℝ) ∈ manifoldBoundary M n} := by
  have h : {x : M | (x : A → ℝ) ∈ manifoldBoundary M n} =
      {x : M | (x : A → ℝ) ∈ manifoldInterior M n}ᶜ := by
    ext x
    simp [mem_manifoldBoundary]
  rw [h]
  exact (isOpen_manifoldInterior M n).isClosed_compl

/-- Supporting hyperplanes detect boundary points: a point of `M ⊆ ℝ^n` at which a non-zero linear
functional attains its minimum over `M` is a boundary point of `M`. (Along a parametrization on
an open domain the functional would have a minimum, so it would kill all `n` partial derivatives,
which span `ℝ^n`.) -/
theorem mem_manifoldBoundary_of_forall_le {n : ℕ} {M : Set (Fin n → ℝ)} {x : Fin n → ℝ}
    (hx : x ∈ M) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (hℓ : ℓ ≠ 0) (hmin : ∀ y ∈ M, ℓ x ≤ ℓ y) :
    x ∈ manifoldBoundary M n := by
  refine mem_manifoldBoundary.2 ⟨hx, fun hint => hℓ ?_⟩
  obtain ⟨_, φ, hopen, hφ⟩ := mem_manifoldInterior.1 hint
  obtain ⟨u, hu, hφu⟩ : ∃ u ∈ φ.source, ((φ.toFun u : M) : Fin n → ℝ) = x :=
    ⟨_, φ.map_target hφ, congrArg Subtype.val (φ.right_inv hφ)⟩
  have hd : DifferentiableAt ℝ (fun w => ((φ.toFun w : M) : Fin n → ℝ)) u :=
    differentiableAt_pi.2 fun a =>
      ((φ.smoothOn a).contDiffAt (hopen.mem_nhds hu)).differentiableAt (by simp)
  have hmin' : IsLocalMin (fun w => ℓ.toContinuousLinearMap ((φ.toFun w : M) : Fin n → ℝ)) u :=
    Filter.Eventually.of_forall fun w => by
      show ℓ ((φ.toFun u : M) : Fin n → ℝ) ≤ ℓ ((φ.toFun w : M) : Fin n → ℝ)
      rw [hφu]
      exact hmin _ (φ.toFun w).2
  have hcomp : fderiv ℝ (fun w => ℓ.toContinuousLinearMap ((φ.toFun w : M) : Fin n → ℝ)) u =
      ℓ.toContinuousLinearMap.comp (fderiv ℝ (fun w => ((φ.toFun w : M) : Fin n → ℝ)) u) :=
    (ℓ.toContinuousLinearMap.hasFDerivAt.comp u hd.hasFDerivAt).fderiv
  have hzero (i : Fin n) :
      ℓ (partialDerivWithin (fun w => ((φ.toFun w : M) : Fin n → ℝ)) φ.source i u) = 0 := by
    have h1 : partialDerivWithin (fun w => ((φ.toFun w : M) : Fin n → ℝ)) φ.source i u =
        fderiv ℝ (fun w => ((φ.toFun w : M) : Fin n → ℝ)) u (Pi.single i 1) := by
      funext a
      show fderivWithin ℝ (fun w => ((φ.toFun w : M) : Fin n → ℝ) a) φ.source u (Pi.single i 1) = _
      rw [fderivWithin_of_isOpen hopen hu, fderiv_pi (fun b => differentiableAt_pi.1 hd b)]
      rfl
    rw [h1]
    have h3 := hmin'.fderiv_eq_zero
    rw [hcomp] at h3
    exact congrArg (fun g => g (Pi.single i 1)) h3
  have hspan := (φ.linearIndependent u hu).span_eq_top_of_card_eq_finrank' (by simp)
  have hker : (⊤ : Submodule ℝ (Fin n → ℝ)) ≤ LinearMap.ker ℓ := by
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hzero i
  exact LinearMap.ext fun v => hker (Submodule.mem_top (x := v))

/-- In every dimension `n + 1 ≥ 1` the boundary of the half-space `H^{n+1}` is the
hyperplane `x₁ = 0`. -/
theorem manifoldBoundary_halfSpace_succ (n : ℕ) :
    manifoldBoundary (halfSpace (n + 1)) (n + 1) = {x | x 0 = 0} := by
  ext x
  constructor
  · intro hx
    by_contra hne
    have hxH := (mem_manifoldBoundary.1 hx).1
    have hpos : 0 < x 0 := lt_of_le_of_ne (mem_halfSpace.1 hxH 0 rfl) (Ne.symm hne)
    have hWo : IsOpen {u : Fin (n + 1) → ℝ | 0 < u 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have hWs : {u : Fin (n + 1) → ℝ | 0 < u 0} ⊆ halfSpace (n + 1) := fun u hu =>
      mem_halfSpace.2 fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact (show 0 < u 0 from hu).le
    refine (mem_manifoldBoundary.1 hx).2 (mem_manifoldInterior.2
      ⟨hxH, idParam (n + 1) _ hWo, ?_, hpos⟩)
    show IsOpen (_ ∩ halfSpace (n + 1))
    rw [inter_eq_left.2 hWs]
    exact hWo
  · intro hx
    have hx0 : x 0 = 0 := hx
    have hxH : x ∈ halfSpace (n + 1) := mem_halfSpace.2 fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      exact hx0.ge
    refine mem_manifoldBoundary_of_forall_le hxH (LinearMap.proj 0) (fun h0 => ?_) fun y hy => ?_
    · simpa using congrArg (fun g : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ => g (Pi.single 0 1)) h0
    · show x 0 ≤ y 0
      rw [hx0]
      exact mem_halfSpace.1 hy 0 rfl

/-- The point `(0, 1)` of the plane is a boundary point of `H^2`, and `(1, 0)` is not. -/
theorem mem_manifoldBoundary_halfSpace_two :
    (![0, 1] : Fin 2 → ℝ) ∈ manifoldBoundary (halfSpace 2) 2 ∧
      (![1, 0] : Fin 2 → ℝ) ∉ manifoldBoundary (halfSpace 2) 2 := by
  rw [manifoldBoundary_halfSpace_succ]
  simp

/-- Both end points of the interval `[0, 1] ⊆ ℝ^1` are boundary points: the boundary is detected
on either side, not only where the first coordinate is least. -/
theorem endpoints_mem_manifoldBoundary_Icc :
    (fun _ => 0 : Fin 1 → ℝ) ∈ manifoldBoundary {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} 1 ∧
      (fun _ => 1 : Fin 1 → ℝ) ∈ manifoldBoundary {x : Fin 1 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1} 1 := by
  constructor
  · refine mem_manifoldBoundary_of_forall_le ⟨le_rfl, zero_le_one⟩ (LinearMap.proj 0)
      (fun h0 => ?_) fun y hy => hy.1
    simpa using congrArg (fun g : (Fin 1 → ℝ) →ₗ[ℝ] ℝ => g (Pi.single 0 1)) h0
  · refine mem_manifoldBoundary_of_forall_le ⟨zero_le_one, le_rfl⟩ (-LinearMap.proj 0)
      (fun h0 => ?_) fun y hy => neg_le_neg hy.2
    simpa using congrArg (fun g : (Fin 1 → ℝ) →ₗ[ℝ] ℝ => g (Pi.single 0 1)) h0

/-- Every point of the unit sphere is a boundary point of the closed unit disc of `ℝ^n`
(Cauchy–Schwarz: the functional `y ↦ -⟨x, y⟩` is least at `x`). -/
theorem sphere_subset_manifoldBoundary_disc (n : ℕ) {x : Fin n → ℝ} (hx : ∑ i, x i ^ 2 = 1) :
    x ∈ manifoldBoundary {y : Fin n → ℝ | ∑ i, y i ^ 2 ≤ 1} n := by
  have hxx : ∑ i, x i * x i = 1 := by simpa [sq] using hx
  refine mem_manifoldBoundary_of_forall_le (show ∑ i, x i ^ 2 ≤ 1 from hx.le)
    (-∑ i, x i • LinearMap.proj i) (fun h0 => ?_) fun y hy => ?_
  · have := congrArg (fun g : (Fin n → ℝ) →ₗ[ℝ] ℝ => g x) h0
    simp [hxx] at this
  · have hy' : ∑ i, y i ^ 2 ≤ 1 := hy
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
    have h1 : (∑ i, x i * y i) ^ 2 ≤ 1 := by
      calc (∑ i, x i * y i) ^ 2 ≤ (∑ i, x i ^ 2) * ∑ i, y i ^ 2 := hcs
        _ ≤ 1 * 1 := by rw [hx]; exact mul_le_mul_of_nonneg_left hy' zero_le_one
        _ = 1 := one_mul 1
    have h2 : ∑ i, x i * y i ≤ 1 := le_of_abs_le ((sq_le_one_iff_abs_le_one _).1 h1)
    simpa [hxx] using h2

end CoordinateSpace

namespace CoordinateSpace

/-- Link with Mathlib: a half-space parametrization is a partial homeomorphism between `ℝ^n` and
`M`, that is, a homeomorphism of its domain onto its image; neither set is asked to be open in
its ambient space. -/
def HalfSpaceParametrization.toPartialHomeomorph {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    (φ : HalfSpaceParametrization M n) : PartialHomeomorph (Fin n → ℝ) M where
  toPartialEquiv := φ.toPartialEquiv
  continuousOn_toFun := φ.continuousOn_toFun
  continuousOn_invFun := φ.continuousOn_invFun

/-- The domain of a half-space parametrization lies in the half-space. -/
theorem HalfSpaceParametrization.source_subset_halfSpace {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    (φ : HalfSpaceParametrization M n) : φ.source ⊆ halfSpace n := by
  obtain ⟨W, -, hW⟩ := φ.isRelOpen_source
  rw [hW]
  exact Set.inter_subset_right

/-- A half-space parametrization is an open map of its domain into `M`: it carries relatively open
subsets of its domain to open subsets of `M`. -/
theorem HalfSpaceParametrization.isOpen_image_inter {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    (φ : HalfSpaceParametrization M n) {V : Set (Fin n → ℝ)} (hV : IsOpen V) :
    IsOpen (φ.toFun '' (φ.source ∩ V)) := by
  have h : φ.toFun '' (φ.source ∩ V) = φ.target ∩ φ.invFun ⁻¹' V := by
    ext y
    constructor
    · rintro ⟨u, ⟨hu, huV⟩, rfl⟩
      refine ⟨φ.map_source hu, ?_⟩
      have hinv : φ.invFun (φ.toFun u) = u := φ.left_inv hu
      show φ.invFun (φ.toFun u) ∈ V
      rw [hinv]
      exact huV
    · rintro ⟨hy, hyV⟩
      exact ⟨φ.invFun y, ⟨φ.map_target hy, hyV⟩, φ.right_inv hy⟩
  rw [h]
  exact φ.continuousOn_invFun.isOpen_inter_preimage φ.isOpen_target hV

/-- The rank condition is not idle: `u ↦ u²` is a smooth homeomorphism of `H^1 = [0, ∞)` onto
itself, but it is the map of no half-space parametrization of `H^1` about `0`, since its
derivative vanishes at `0`. -/
theorem not_exists_halfSpaceParametrization_sq :
    ¬ ∃ φ : HalfSpaceParametrization (halfSpace 1) 1, (0 : Fin 1 → ℝ) ∈ φ.source ∧
      ∀ u, ((φ.toFun u : halfSpace 1) : Fin 1 → ℝ) = fun _ => u 0 ^ 2 := by
  rintro ⟨φ, h0, hφ⟩
  refine (φ.linearIndependent 0 h0).ne_zero 0 ?_
  funext a
  show fderivWithin ℝ (fun w => ((φ.toFun w : halfSpace 1) : Fin 1 → ℝ) a) φ.source 0
    (Pi.single 0 1) = 0
  have hfun : (fun w => ((φ.toFun w : halfSpace 1) : Fin 1 → ℝ) a) =
      fun w : Fin 1 → ℝ => w 0 ^ 2 := funext fun w => by rw [hφ w]
  have hd : HasFDerivAt (fun w : Fin 1 → ℝ => w 0 ^ 2) (0 : (Fin 1 → ℝ) →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun w : Fin 1 → ℝ => w 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0) 0 := hasFDerivAt_apply 0 0
    simpa using h1.pow 2
  obtain ⟨W, hW, hs⟩ := φ.isRelOpen_source
  have hU : UniqueDiffWithinAt ℝ φ.source 0 := by
    have h := (uniqueDiffOn_halfSpace 1).inter hW
    rw [Set.inter_comm, ← hs] at h
    exact h 0 h0
  rw [hfun, hd.hasFDerivWithinAt.fderivWithin hU]
  rfl

/-- Outside the source's range `n ≥ 1`: the `0`-dimensional manifolds-with-boundary are the
discrete subsets. -/
theorem isSmoothManifoldWithBoundary_zero_iff {A : Type*} (M : Set (A → ℝ)) :
    IsSmoothManifoldWithBoundary M 0 ↔ DiscreteTopology M := by
  constructor
  · intro h
    refine discreteTopology_iff_isOpen_singleton.2 fun ⟨x, hx⟩ => ?_
    obtain ⟨φ, hφ⟩ := h x hx
    have ht : φ.target = {⟨x, hx⟩} := by
      refine Set.eq_singleton_iff_unique_mem.2 ⟨hφ, fun y hy => ?_⟩
      rw [← φ.right_inv hy, ← φ.right_inv hφ]
      exact congrArg φ.toFun (Subsingleton.elim _ _)
    rw [← ht]
    exact φ.isOpen_target
  · intro h x hx
    exact ⟨{ toFun := fun _ => ⟨x, hx⟩
             invFun := fun _ => 0
             source := Set.univ ∩ halfSpace 0
             target := {⟨x, hx⟩}
             map_source' := fun _ _ => rfl
             map_target' := fun _ _ => ⟨trivial, fun i => i.elim0⟩
             left_inv' := fun _ _ => Subsingleton.elim _ _
             right_inv' := fun y hy => (Set.mem_singleton_iff.1 hy).symm
             continuousOn_toFun := continuousOn_const
             continuousOn_invFun := continuousOn_const
             isRelOpen_source := ⟨Set.univ, isOpen_univ, rfl⟩
             isOpen_target := isOpen_discrete _
             smoothOn := fun _ => contDiffOn_const
             linearIndependent := fun _ _ => linearIndependent_empty_type }, rfl⟩

/-- A corner is not allowed: the closed quadrant `{x ≥ 0, y ≥ 0}` of the plane is not a smooth
`2`-dimensional manifold-with-boundary. A parametrization about the corner would have, at the
parameter of the corner, a partial derivative in the second direction that vanishes: along that
direction the domain is two-sided, and both coordinates of the map are least there. -/
theorem not_isSmoothManifoldWithBoundary_quadrant :
    ¬ IsSmoothManifoldWithBoundary {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1} 2 := by
  intro h
  obtain ⟨φ, hφ⟩ := h 0 ⟨le_rfl, le_rfl⟩
  obtain ⟨u, hu, hφu⟩ : ∃ u ∈ φ.source,
      ((φ.toFun u : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) : Fin 2 → ℝ) = 0 :=
    ⟨_, φ.map_target hφ, congrArg Subtype.val (φ.right_inv hφ)⟩
  obtain ⟨W, hW, hs⟩ := φ.isRelOpen_source
  have hline : ∀ᶠ t : ℝ in 𝓝 0, u + t • (Pi.single 1 1 : Fin 2 → ℝ) ∈ φ.source := by
    have hc : Continuous fun t : ℝ => u + t • (Pi.single 1 1 : Fin 2 → ℝ) := by fun_prop
    have huW : u ∈ W := (hs ▸ hu : u ∈ W ∩ halfSpace 2).1
    have huH : u ∈ halfSpace 2 := (hs ▸ hu : u ∈ W ∩ halfSpace 2).2
    have h0 : u + (0 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ) ∈ W := by simpa using huW
    filter_upwards [hc.continuousAt.preimage_mem_nhds (hW.mem_nhds h0)] with t ht
    rw [hs]
    refine ⟨ht, mem_halfSpace.2 fun i hi => ?_⟩
    obtain rfl : i = 0 := Fin.ext hi
    simpa using mem_halfSpace.1 huH 0 rfl
  refine (φ.linearIndependent u hu).ne_zero 1 ?_
  funext a
  show fderivWithin ℝ
    (fun w => ((φ.toFun w : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) : Fin 2 → ℝ) a) φ.source u
    (Pi.single 1 1) = 0
  have hdiff : DifferentiableWithinAt ℝ
      (fun w => ((φ.toFun w : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) : Fin 2 → ℝ) a) φ.source u :=
    ((φ.smoothOn a).differentiableOn (by simp)) u hu
  have hγ : HasDerivAt (fun t : ℝ => u + t • (Pi.single 1 1 : Fin 2 → ℝ)) (Pi.single 1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single 1 1 : Fin 2 → ℝ)).const_add u
  have hcomp := hdiff.hasFDerivWithinAt.comp_hasDerivAt_of_eq (0 : ℝ) hγ hline (by simp)
  have hmin : IsLocalMin ((fun w =>
      ((φ.toFun w : {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) : Fin 2 → ℝ) a) ∘
      fun t : ℝ => u + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 :=
    Filter.Eventually.of_forall fun t => by
      have hval := (φ.toFun (u + t • (Pi.single 1 1 : Fin 2 → ℝ))).2
      have h00 : ((φ.toFun (u + (0 : ℝ) • (Pi.single 1 1 : Fin 2 → ℝ)) :
          {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ 0 ≤ x 1}) : Fin 2 → ℝ) a = 0 := by
        rw [zero_smul, add_zero, hφu]; rfl
      show _ ≤ _
      simp only [Function.comp_apply]
      rw [h00]
      fin_cases a
      · exact hval.1
      · exact hval.2
  rw [← hcomp.deriv]
  exact hmin.deriv_eq_zero

end CoordinateSpace

namespace CoordinateSpace

/-- At the boundary point `0` of `H^1`, `-e₁` points out of `H^1`: the half-path
`t ↦ |t|` on `[0, 1)` has velocity `e₁ = -(-e₁)`. -/
theorem isOutwardVector_halfSpace_one : IsOutwardVector (halfSpace 1) 1 0 (-Pi.single 0 1) := by
  refine ⟨zero_mem_manifoldBoundary_halfSpace_one, fun h => ?_, absPath, ?_⟩
  · rw [manifoldBoundary_halfSpace_one] at h
    simpa using congrFun (eq_zero_of_mem_tangentSpace_singleton h) 0
  · rw [absPath_velocity, neg_neg]

/-- The reflection `t ↦ q (-t)`: some smooth path `(-s, 0] → M` ending at `x` has left velocity
`v` iff some half-path `[0, ε) → M` starting at `x` has right velocity `-v`. -/
theorem exists_leftPath_iff_exists_halfPath {A : Type*} {M : Set (A → ℝ)} {x v : A → ℝ} :
    (∃ (s : ℝ) (q : ℝ → A → ℝ), 0 < s ∧ SmoothOn q (Ioc (-s) 0) ∧ MapsTo q (Ioc (-s) 0) M ∧
      q 0 = x ∧ ∀ a, derivWithin (fun t => q t a) (Iic 0) 0 = v a) ↔
    ∃ p : HalfPath M x, p.velocity = -v := by
  constructor
  · rintro ⟨s, q, hs, hq, hqM, hq0, hqv⟩
    refine ⟨{ ε := s
              ε_pos := hs
              toFun := fun t => q (-t)
              smoothOn := fun a => (hq a).comp contDiff_neg.contDiffOn fun t ht =>
                ⟨by linarith [ht.2], neg_nonpos.2 ht.1⟩
              mapsTo := fun t ht => hqM ⟨by linarith [ht.2], neg_nonpos.2 ht.1⟩
              map_zero := by rw [neg_zero]; exact hq0 }, ?_⟩
    funext a
    have e := derivWithin_comp_neg (fun t => q t a) (Set.Ici (0 : ℝ)) 0
    simp only [Set.neg_Ici, neg_zero] at e
    show derivWithin (fun t => q (-t) a) (Set.Ici 0) 0 = -v a
    rw [e, hqv a]
  · rintro ⟨p, hp⟩
    refine ⟨p.ε, fun t => p.toFun (-t), p.ε_pos,
      fun a => (p.smoothOn a).comp contDiff_neg.contDiffOn fun t ht =>
        ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩,
      fun t ht => p.mapsTo ⟨neg_nonneg.2 ht.2, by linarith [ht.1]⟩,
      by show p.toFun (-0) = x; rw [neg_zero]; exact p.map_zero, fun a => ?_⟩
    have h : derivWithin (fun t => p.toFun t a) (Set.Ici 0) 0 = -v a := congrFun hp a
    have e := derivWithin_comp_neg (fun t => p.toFun t a) (Set.Iic (0 : ℝ)) 0
    simp only [Set.neg_Iic, neg_zero] at e
    show derivWithin (fun t => p.toFun (-t) a) (Set.Iic 0) 0 = v a
    rw [e, h, neg_neg]

/-- The set of tangent vectors is symmetric: running a path backwards changes the sign of its
velocity. -/
theorem neg_mem_tangentSpace {A : Type*} {S : Set (A → ℝ)} {x v : A → ℝ}
    (hv : v ∈ tangentSpace S x) : -v ∈ tangentSpace S x := by
  obtain ⟨p, rfl⟩ := hv
  refine ⟨{ ε := p.ε
            ε_pos := p.ε_pos
            toFun := fun t => p.toFun (-t)
            smoothOn := fun a => (p.smoothOn a).comp contDiff_neg.contDiffOn fun t ht =>
              ⟨by linarith [ht.2], by linarith [ht.1]⟩
            mapsTo := fun t ht => p.mapsTo ⟨by linarith [ht.2], by linarith [ht.1]⟩
            map_zero := by rw [neg_zero]; exact p.map_zero }, ?_⟩
  funext a
  show deriv (fun t => p.toFun (-t) a) 0 = -deriv (fun t => p.toFun t a) 0
  have e := deriv_comp_neg (fun t => p.toFun t a) 0
  rw [neg_zero] at e
  exact e

/-- Give-back, in the words of the print: `v` points out of `M` at `x` iff `x ∈ ∂M`, `v` is not
tangent to `∂M`, and `v` is the velocity at `0`, a left derivative, of some smooth path
`q : (-s, 0] → M` ending at `x`. -/
theorem isOutwardVector_iff_exists_leftPath {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    {x v : A → ℝ} :
    IsOutwardVector M n x v ↔ x ∈ manifoldBoundary M n ∧
      v ∉ tangentSpace (manifoldBoundary M n) x ∧
      ∃ (s : ℝ) (q : ℝ → A → ℝ), 0 < s ∧ SmoothOn q (Ioc (-s) 0) ∧ MapsTo q (Ioc (-s) 0) M ∧
        q 0 = x ∧ ∀ a, derivWithin (fun t => q t a) (Iic 0) 0 = v a :=
  and_congr_right fun _ => and_congr_right fun _ => exists_leftPath_iff_exists_halfPath.symm

/-- The path of the print at the origin of `H^1`: `-e₁` is the left derivative at `0` of the path
`t ↦ |t|` on `(-1, 0]`. The right derivative of `|t|` at `0` is `+1` and the two-sided one does
not exist, so a velocity taken on the wrong side, or two-sided, gives another answer. -/
theorem exists_leftPath_halfSpace_one :
    ∃ (s : ℝ) (q : ℝ → Fin 1 → ℝ), 0 < s ∧ SmoothOn q (Ioc (-s) 0) ∧
      MapsTo q (Ioc (-s) 0) (halfSpace 1) ∧ q 0 = 0 ∧
      ∀ a, derivWithin (fun t => q t a) (Iic 0) 0 = (-Pi.single 0 1 : Fin 1 → ℝ) a := by
  refine ⟨1, fun t _ => |t|, one_pos,
    fun _ => contDiff_neg.contDiffOn.congr fun t ht => abs_of_nonpos ht.2,
    fun t _ => mem_halfSpace.2 fun _ _ => abs_nonneg t, funext fun _ => abs_zero, fun a => ?_⟩
  obtain rfl : a = 0 := Subsingleton.elim a 0
  show derivWithin (fun t : ℝ => |t|) (Iic 0) 0 = (-Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0
  rw [Pi.neg_apply, Pi.single_eq_same]
  have h : (fun t : ℝ => |t|) =ᶠ[𝓝[Iic 0] 0] fun t => -t :=
    eventually_nhdsWithin_of_forall fun t ht => abs_of_nonpos ht
  rw [h.derivWithin_eq_of_mem (Set.mem_Iic.2 le_rfl)]
  exact (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0)

/-- The dichotomy of the print: `v` points out of `M` at `x` iff `-v` points into `M` there; the
tangent vectors of `∂M` are closed under negation. -/
theorem isOutwardVector_iff_isInwardVector_neg {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    {x v : A → ℝ} : IsOutwardVector M n x v ↔ IsInwardVector M n x (-v) := by
  unfold IsOutwardVector IsInwardVector
  refine and_congr_right fun _ => and_congr ⟨fun h hv => h ?_, fun h hv => h ?_⟩ Iff.rfl
  · simpa using neg_mem_tangentSpace hv
  · exact neg_mem_tangentSpace hv

/-- The velocity of a half-path depends only on its values on `[0, ε)`, not on the stored values
of its map elsewhere. -/
theorem velocity_congr {A : Type*} {M : Set (A → ℝ)} {x : A → ℝ} (p p' : HalfPath M x)
    (h : ∀ t ∈ Ico 0 (min p.ε p'.ε), p.toFun t = p'.toFun t) : p.velocity = p'.velocity := by
  funext a
  have hmem : Ico 0 (min p.ε p'.ε) ∈ 𝓝[Ici 0] (0 : ℝ) := Ico_mem_nhdsGE (lt_min p.ε_pos p'.ε_pos)
  have heq : (fun t => p.toFun t a) =ᶠ[𝓝[Ici 0] 0] fun t => p'.toFun t a := by
    filter_upwards [hmem] with t ht
    rw [h t ht]
  exact heq.derivWithin_eq (by rw [p.map_zero, p'.map_zero])

/-- Every half-path into `H^{n+1}` that starts on the hyperplane `x₁ = 0` has a velocity with
nonnegative first coordinate. -/
theorem velocity_nonneg_of_eq_zero {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : x 0 = 0)
    (p : HalfPath (halfSpace (n + 1)) x) : 0 ≤ p.velocity 0 := by
  unfold HalfPath.velocity
  have hd : DifferentiableWithinAt ℝ (fun t => p.toFun t 0) (Ico 0 p.ε) 0 :=
    ((p.smoothOn 0).differentiableOn (by simp)) 0 ⟨le_rfl, p.ε_pos⟩
  have hmem : Ico 0 p.ε ∈ 𝓝[Ici 0] (0 : ℝ) := Ico_mem_nhdsGE p.ε_pos
  have hD := (hd.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
  have hg0 : p.toFun 0 0 = 0 := by rw [p.map_zero, hx]
  have hT := hasDerivWithinAt_iff_tendsto_slope.1 hD
  have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
    · intro h; exact ⟨show (0 : ℝ) ≤ t from le_of_lt h, show t ≠ 0 from ne_of_gt h⟩
  rw [hIoi] at hT
  refine ge_of_tendsto hT ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ Ioi_subset_Ici_self hmem] with t ht1 ht2
  rw [slope_def_field, hg0, sub_zero, sub_zero]
  exact div_nonneg (mem_halfSpace.1 (p.mapsTo ht2) 0 rfl) (le_of_lt ht1)

/-- The tangent vectors of the hyperplane `x₁ = 0` at one of its points are the vectors with
vanishing first coordinate. -/
theorem mem_tangentSpace_hyperplane_iff {n : ℕ} {x v : Fin (n + 1) → ℝ} (hx : x 0 = 0) :
    v ∈ tangentSpace {y : Fin (n + 1) → ℝ | y 0 = 0} x ↔ v 0 = 0 := by
  constructor
  · rintro ⟨p, rfl⟩
    show deriv (fun t => p.toFun t 0) 0 = 0
    have h : (fun t => p.toFun t 0) =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.2 p.ε_pos) p.ε_pos] with t ht
      exact p.mapsTo ht
    rw [h.deriv_eq]
    simp
  · intro hv
    refine ⟨{ ε := 1
              ε_pos := one_pos
              toFun := fun t => x + t • v
              smoothOn := fun a => by
                show ContDiffOn ℝ ∞ (fun t : ℝ => x a + t * v a) _
                fun_prop
              mapsTo := fun t _ => by
                show x 0 + t * v 0 = 0
                rw [hx, hv, mul_zero, add_zero]
              map_zero := by simp }, ?_⟩
    funext a
    show deriv (fun t : ℝ => x a + t * v a) 0 = v a
    simp

/-- Test in every dimension: at a boundary point of `H^{n+1}` the vectors that point into
`H^{n+1}` are exactly those with positive first coordinate. -/
theorem isInwardVector_halfSpace_succ_iff {n : ℕ} {x v : Fin (n + 1) → ℝ} (hx : x 0 = 0) :
    IsInwardVector (halfSpace (n + 1)) (n + 1) x v ↔ 0 < v 0 := by
  unfold IsInwardVector
  rw [manifoldBoundary_halfSpace_succ]
  constructor
  · rintro ⟨-, hT, p, rfl⟩
    exact lt_of_le_of_ne (velocity_nonneg_of_eq_zero hx p) fun h =>
      hT ((mem_tangentSpace_hyperplane_iff hx).2 h.symm)
  · intro hv
    refine ⟨hx, fun hT => hv.ne' ((mem_tangentSpace_hyperplane_iff hx).1 hT),
      { ε := 1
        ε_pos := one_pos
        toFun := fun t => x + t • v
        smoothOn := fun a => by
          show ContDiffOn ℝ ∞ (fun t : ℝ => x a + t * v a) _
          fun_prop
        mapsTo := fun t ht => mem_halfSpace.2 fun i hi => by
          obtain rfl : i = 0 := Fin.ext hi
          show 0 ≤ x 0 + t * v 0
          rw [hx, zero_add]
          exact mul_nonneg ht.1 hv.le
        map_zero := by simp }, ?_⟩
    funext a
    show derivWithin (fun t : ℝ => x a + t * v a) (Ici 0) 0 = v a
    have hd : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (x a)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)

/-- Test in every dimension: at a boundary point of `H^{n+1}` the vectors that point out of
`H^{n+1}` are exactly those with negative first coordinate. -/
theorem isOutwardVector_halfSpace_succ_iff {n : ℕ} {x v : Fin (n + 1) → ℝ} (hx : x 0 = 0) :
    IsOutwardVector (halfSpace (n + 1)) (n + 1) x v ↔ v 0 < 0 := by
  rw [isOutwardVector_iff_isInwardVector_neg, isInwardVector_halfSpace_succ_iff hx]
  simp

/-- Non-instance: the zero vector, tangent to `∂H^1`, does not point out of `H^1`. -/
theorem not_isOutwardVector_zero : ¬ IsOutwardVector (halfSpace 1) 1 0 0 := by
  rw [isOutwardVector_halfSpace_succ_iff rfl]
  simp

/-- Non-instance: the inward vector `e₁` does not point out of `H^1`. -/
theorem not_isOutwardVector_e1 : ¬ IsOutwardVector (halfSpace 1) 1 0 (Pi.single 0 1) := by
  rw [isOutwardVector_halfSpace_succ_iff rfl]
  simp

/-- Non-instance: at the interior point `1` of `H^1` no vector points outward. -/
theorem not_isOutwardVector_of_interior :
    ¬ IsOutwardVector (halfSpace 1) 1 (fun _ => 1) (-Pi.single 0 1) := by
  rintro ⟨h, -⟩
  rw [manifoldBoundary_halfSpace_one] at h
  simpa using congrFun (Set.mem_singleton_iff.1 h) 0

/-- In the half-plane `H^2`, at the origin: `e₁` points inward, `-e₁` outward, and `e₂`, which is
tangent to the boundary, does neither. -/
theorem halfSpace_two_vectors :
    IsInwardVector (halfSpace 2) 2 0 ![1, 0] ∧ IsOutwardVector (halfSpace 2) 2 0 ![-1, 0] ∧
      ¬ IsInwardVector (halfSpace 2) 2 0 ![0, 1] ∧ ¬ IsOutwardVector (halfSpace 2) 2 0 ![0, 1] := by
  rw [isInwardVector_halfSpace_succ_iff rfl, isOutwardVector_halfSpace_succ_iff rfl,
    isInwardVector_halfSpace_succ_iff rfl, isOutwardVector_halfSpace_succ_iff rfl]
  simp

end CoordinateSpace

namespace CoordinateSpace

/-- Interior points by open parametrizations. A point `x` lies in `manifoldInterior M n` iff there
are an open `U ⊆ ℝ^n`, not necessarily inside `H^n`, and a map `f : ℝ^n → ℝ^A`, smooth on `U` and of
rank `n` at every point of `U`, that maps `U` homeomorphically onto a neighbourhood `V` of `x` in
`M`: such a map is shrunk to a ball and translated into the interior of `H^n`. So the interior
points are the points near which `M` is a smooth manifold without boundary. -/
theorem mem_manifoldInterior_iff_exists_isOpen {A : Type*} {M : Set (A → ℝ)} {n : ℕ}
    {x : A → ℝ} :
    x ∈ manifoldInterior M n ↔ ∃ (hx : x ∈ M) (U : Set (Fin n → ℝ)) (V : Set M) (h : U ≃ₜ V)
      (f : (Fin n → ℝ) → A → ℝ), IsOpen U ∧ V ∈ 𝓝 (⟨x, hx⟩ : M) ∧
      (∀ u : U, (((h u : V) : M) : A → ℝ) = f u) ∧ SmoothOn f U ∧
      ∀ u ∈ U, LinearIndependent ℝ (fun i : Fin n => partialDeriv f i u) := by
  constructor
  · rintro ⟨hx, φ, hopen, hφ⟩
    refine ⟨hx, φ.source, φ.target, φ.toPartialHomeomorph.toHomeomorphSourceTarget,
      fun u => ((φ.toFun u : M) : A → ℝ), hopen, φ.isOpen_target.mem_nhds hφ, fun _ => rfl,
      φ.smoothOn, fun u hu => ?_⟩
    convert φ.linearIndependent u hu using 1
    funext i a
    simp only [partialDeriv, partialDerivWithin, fderivWithin_of_isOpen hopen hu]
  · classical
    rintro ⟨hx, U, V, h, f, hU, hV, hcoh, hsm, hli⟩
    obtain ⟨O, hOV, hO, hpO⟩ := mem_nhds_iff.1 hV
    obtain ⟨u₀, hu₀⟩ : ∃ u₀ : U, ((h u₀ : V) : M) = ⟨x, hx⟩ :=
      ⟨h.symm ⟨⟨x, hx⟩, hOV hpO⟩, by simp⟩
    have hU' : IsOpen (Subtype.val '' ((fun u : U => ((h u : V) : M)) ⁻¹' O)) :=
      hU.isOpenMap_subtype_val _ (hO.preimage (continuous_subtype_val.comp h.continuous))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU' (u₀ : Fin n → ℝ)
      ⟨u₀, show ((h u₀ : V) : M) ∈ O from hu₀ ▸ hpO, rfl⟩
    obtain ⟨c, hc⟩ : ∃ c : Fin n → ℝ, c = fun _ => r := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : Fin n → ℝ, d = (u₀ : Fin n → ℝ) - c := ⟨_, rfl⟩
    have hSUO : ∀ w ∈ Metric.ball c r, ∃ hw : w + d ∈ U, ((h ⟨w + d, hw⟩ : V) : M) ∈ O := by
      intro w hw
      have hwd : w + d ∈ Metric.ball (u₀ : Fin n → ℝ) r := by
        rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
        have : w + d - (u₀ : Fin n → ℝ) = w - c := by rw [hd]; abel
        rw [this]; exact hw
      obtain ⟨⟨v, hv'⟩, hv, hvw⟩ := hball hwd
      simp only at hvw
      subst hvw
      exact ⟨hv', hv⟩
    have hShalf : Metric.ball c r ⊆ halfSpace n := by
      intro w hw
      show ∀ i : Fin n, (i : ℕ) = 0 → 0 ≤ w i
      intro i _
      have h1 := (dist_le_pi_dist w c i).trans_lt (Metric.mem_ball.1 hw)
      simp only [hc, Real.dist_eq] at h1
      linarith [(abs_sub_lt_iff.1 h1).2]
    have hsu : h.symm ⟨⟨x, hx⟩, hOV hpO⟩ = u₀ := by
      rw [h.symm_apply_eq]; exact Subtype.ext hu₀.symm
    refine ⟨hx,
      { toFun := fun w => if hw : w + d ∈ U then ((h ⟨w + d, hw⟩ : V) : M) else ⟨x, hx⟩
        invFun := fun m => if hm : m ∈ V then ((h.symm ⟨m, hm⟩ : U) : Fin n → ℝ) - d else c
        source := Metric.ball c r
        target := {m | ∃ hm : m ∈ O, ((h.symm ⟨m, hOV hm⟩ : U) : Fin n → ℝ) - d ∈
          Metric.ball c r}
        map_source' := by
          intro w hw
          obtain ⟨hw', hO'⟩ := hSUO w hw
          simp only [dif_pos hw', Set.mem_ofPred_eq]
          refine ⟨hO', ?_⟩
          simp only [Subtype.coe_eta, Homeomorph.symm_apply_apply, add_sub_cancel_right]
          exact hw
        map_target' := by
          rintro m ⟨hm, hb⟩
          simp only [dif_pos (hOV hm)]
          exact hb
        left_inv' := by
          intro w hw
          obtain ⟨hw', -⟩ := hSUO w hw
          simp only [dif_pos hw', Subtype.coe_prop, dite_true, Subtype.coe_eta,
            Homeomorph.symm_apply_apply, add_sub_cancel_right]
        right_inv' := by
          rintro m ⟨hm, -⟩
          simp only [dif_pos (hOV hm), sub_add_cancel, Subtype.coe_prop, dite_true,
            Subtype.coe_eta, Homeomorph.apply_symm_apply]
        continuousOn_toFun := by
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.congr
            (f := fun w : Metric.ball c r => ((h ⟨w.1 + d, (hSUO w.1 w.2).1⟩ : V) : M))
            (continuous_subtype_val.comp (h.continuous.comp
              ((continuous_subtype_val.add continuous_const).subtype_mk _))) fun w => ?_
          simp only [Set.domRestrict, dif_pos (hSUO w.1 w.2).1]
        continuousOn_invFun := by
          refine ContinuousOn.mono (s := V) ?_ fun m ⟨hm, _⟩ => hOV hm
          rw [continuousOn_iff_continuous_domRestrict]
          refine Continuous.congr (f := fun m : V => ((h.symm m : U) : Fin n → ℝ) - d)
            ((continuous_subtype_val.comp h.symm.continuous).sub continuous_const) fun m => ?_
          simp only [Set.domRestrict, dif_pos m.2]
        isRelOpen_source := ⟨Metric.ball c r, Metric.isOpen_ball, (inter_eq_left.2 hShalf).symm⟩
        isOpen_target := by
          have hg : Continuous (fun m : O => ((h.symm ⟨m.1, hOV m.2⟩ : U) : Fin n → ℝ) - d) :=
            (continuous_subtype_val.comp (h.symm.continuous.comp
              (continuous_subtype_val.subtype_mk _))).sub continuous_const
          convert hO.isOpenMap_subtype_val _ (Metric.isOpen_ball.preimage hg) using 1
          ext m
          constructor
          · rintro ⟨hm, hb⟩
            exact ⟨⟨m, hm⟩, hb, rfl⟩
          · rintro ⟨⟨m', hm'⟩, hb, rfl⟩
            exact ⟨hm', hb⟩
        smoothOn := by
          intro a
          refine ((hsm a).comp (contDiff_id.add contDiff_const).contDiffOn
            fun w hw => (hSUO w hw).1).congr fun w hw => ?_
          simp only [dif_pos (hSUO w hw).1, Function.comp, id]
          exact congrFun (hcoh ⟨w + d, (hSUO w hw).1⟩) a
        linearIndependent := by
          intro w hw
          obtain ⟨hw', -⟩ := hSUO w hw
          convert hli (w + d) hw' using 1
          funext i a
          simp only [partialDerivWithin, partialDeriv]
          rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, ← fderiv_comp_add_right d]
          congr 1
          refine Filter.EventuallyEq.fderiv_eq ?_
          filter_upwards [Metric.isOpen_ball.mem_nhds hw] with w' hw''
          simp only [dif_pos (hSUO w' hw'').1]
          exact congrFun (hcoh ⟨w' + d, (hSUO w' hw'').1⟩) a },
      Metric.isOpen_ball, ?_⟩
    refine ⟨hpO, ?_⟩
    show ((h.symm ⟨⟨x, hx⟩, hOV hpO⟩ : U) : Fin n → ℝ) - d ∈ Metric.ball c r
    rw [hsu, hd, sub_sub_cancel]
    exact Metric.mem_ball_self hr

/-- Boundary charts exist: the identity parametrization of all of `H^{n+1}` has a domain that
is not open in `ℝ^{n+1}`. -/
theorem not_isOpen_source_idParam_univ (n : ℕ) :
    ¬ IsOpen (idParam (n + 1) univ isOpen_univ).source := fun hopen => by
  have h0 : (0 : Fin (n + 1) → ℝ) ∈ manifoldBoundary (halfSpace (n + 1)) (n + 1) := by
    rw [manifoldBoundary_halfSpace_succ]
    rfl
  exact (mem_manifoldBoundary.1 h0).2 (mem_manifoldInterior.2
    ⟨(mem_manifoldBoundary.1 h0).1, idParam (n + 1) univ isOpen_univ, hopen, trivial⟩)

end CoordinateSpace

namespace CoordinateSpace

/-- Give-back, in the words of the print: `M` is a smooth `n`-dimensional manifold-with-boundary
iff for every point `x` of `M` there are a relatively open `U ⊆ H^n` and a map `f : ℝ^n → ℝ^A`,
smooth on `U` and of rank `n` at every point of `U`, that maps `U` homeomorphically onto a
neighbourhood `V` of `x` in `M`. Here `V` need not be open and `f` is only used on `U`: the
domain is shrunk to the part sent into an open neighbourhood inside `V`. -/
theorem isSmoothManifoldWithBoundary_iff_exists_homeomorph {A : Type*} {M : Set (A → ℝ)}
    {n : ℕ} :
    IsSmoothManifoldWithBoundary M n ↔ ∀ x (hx : x ∈ M), ∃ (U : Set (Fin n → ℝ)) (V : Set M)
      (h : U ≃ₜ V) (f : (Fin n → ℝ) → A → ℝ), (∃ W, IsOpen W ∧ U = W ∩ halfSpace n) ∧
      V ∈ 𝓝 (⟨x, hx⟩ : M) ∧ (∀ u : U, (((h u : V) : M) : A → ℝ) = f u) ∧ SmoothOn f U ∧
      ∀ u ∈ U, LinearIndependent ℝ (fun i : Fin n => partialDerivWithin f U i u) := by
  constructor
  · intro hM x hx
    obtain ⟨φ, hφ⟩ := hM x hx
    exact ⟨φ.source, φ.target, φ.toPartialHomeomorph.toHomeomorphSourceTarget,
      fun u => ((φ.toFun u : M) : A → ℝ), φ.isRelOpen_source, φ.isOpen_target.mem_nhds hφ,
      fun _ => rfl, φ.smoothOn, φ.linearIndependent⟩
  · classical
    intro hM x hx
    obtain ⟨U, V, h, f, ⟨W, hW, hUW⟩, hV, hcoh, hsm, hli⟩ := hM x hx
    obtain ⟨O, hOV, hO, hxO⟩ := mem_nhds_iff.1 hV
    obtain ⟨W', hW', hW'U⟩ := isOpen_induced_iff.1
      (hO.preimage (continuous_subtype_val.comp h.continuous))
    have hmem : ∀ w (hw : w ∈ U), w ∈ W' ↔ ((h ⟨w, hw⟩ : V) : M) ∈ O := fun w hw => by
      have h1 : (⟨w, hw⟩ : U) ∈ Subtype.val ⁻¹' W' ↔
          (⟨w, hw⟩ : U) ∈ (Subtype.val ∘ fun u : U => (h u : V)) ⁻¹' O := by rw [hW'U]
      exact h1
    have heq : ∀ w ∈ U ∩ W', ∀ a : A,
        (((if hw : w ∈ U then ((h ⟨w, hw⟩ : V) : M) else ⟨x, hx⟩) : M) : A → ℝ) a = f w a :=
      fun w hw a => by
        simp only [dif_pos hw.1]
        exact congrFun (hcoh ⟨w, hw.1⟩) a
    refine ⟨{ toFun := fun w => if hw : w ∈ U then ((h ⟨w, hw⟩ : V) : M) else ⟨x, hx⟩
              invFun := fun m => if hm : m ∈ V then ((h.symm ⟨m, hm⟩ : U) : Fin n → ℝ) else 0
              source := U ∩ W'
              target := O
              map_source' := fun w hw => by
                simp only [dif_pos hw.1]
                exact (hmem w hw.1).1 hw.2
              map_target' := fun m hm => by
                simp only [dif_pos (hOV hm)]
                refine ⟨Subtype.coe_prop _, (hmem _ (Subtype.coe_prop _)).2 ?_⟩
                simp only [Subtype.coe_eta, Homeomorph.apply_symm_apply]
                exact hm
              left_inv' := fun w hw => by
                simp only [dif_pos hw.1, Subtype.coe_prop, dite_true, Subtype.coe_eta,
                  Homeomorph.symm_apply_apply]
              right_inv' := fun m hm => by
                simp only [dif_pos (hOV hm), Subtype.coe_prop, dite_true, Subtype.coe_eta,
                  Homeomorph.apply_symm_apply]
              isRelOpen_source := ⟨W ∩ W', hW.inter hW', by rw [hUW, Set.inter_right_comm]⟩
              isOpen_target := hO
              continuousOn_toFun := by
                refine ContinuousOn.mono (s := U) ?_ Set.inter_subset_left
                rw [continuousOn_iff_continuous_domRestrict]
                refine Continuous.congr (f := fun w : U => ((h w : V) : M))
                  (continuous_subtype_val.comp h.continuous) fun w => ?_
                simp only [Set.domRestrict, dif_pos w.2]
              continuousOn_invFun := by
                refine ContinuousOn.mono (s := V) ?_ hOV
                rw [continuousOn_iff_continuous_domRestrict]
                refine Continuous.congr (f := fun m : V => ((h.symm m : U) : Fin n → ℝ))
                  (continuous_subtype_val.comp h.symm.continuous) fun m => ?_
                simp only [Set.domRestrict, dif_pos m.2]
              smoothOn := fun a => ((hsm a).mono Set.inter_subset_left).congr fun w hw =>
                heq w hw a
              linearIndependent := fun w hw => by
                convert hli w hw.1 using 1
                funext i a
                simp only [partialDerivWithin]
                rw [fderivWithin_congr (fun w' hw' => heq w' hw' a) (heq w hw a),
                  fderivWithin_inter (hW'.mem_nhds hw.2)] }, hxO⟩

end CoordinateSpace

namespace CoordinateSpace

/-- Give-back: the smooth manifolds without boundary, `IsSmoothManifold`, are exactly the
manifolds-with-boundary whose boundary is empty. A parametrization on an open subset of `ℝ^n` is
shrunk and translated into `H^n`; conversely a half-space parametrization with open domain is a
parametrization in the boundaryless sense. -/
theorem isSmoothManifold_iff_manifoldBoundary_eq_empty {A : Type*} {M : Set (A → ℝ)} {n : ℕ} :
    IsSmoothManifold M n ↔ IsSmoothManifoldWithBoundary M n ∧ manifoldBoundary M n = ∅ := by
  constructor
  · intro hM
    have hint : ∀ x ∈ M, x ∈ manifoldInterior M n := fun x hx => by
      obtain ⟨φ, hφ⟩ := hM x hx
      exact mem_manifoldInterior_iff_exists_isOpen.2
        ⟨hx, φ.source, φ.target, φ.toOpenPartialHomeomorph.toHomeomorphSourceTarget,
          fun u => ((φ.toFun u : M) : A → ℝ), φ.open_source, φ.open_target.mem_nhds hφ,
          fun _ => rfl, φ.smoothOn, φ.linearIndependent⟩
    refine ⟨fun x hx => ?_, Set.eq_empty_of_forall_notMem fun x hx => hx.2 (hint x hx.1)⟩
    obtain ⟨hx', ψ, -, hψ⟩ := hint x hx
    exact ⟨ψ, hψ⟩
  · rintro ⟨-, hb⟩ x hx
    have hxi : x ∈ manifoldInterior M n := by
      by_contra h
      exact Set.notMem_empty x (hb ▸ (⟨hx, h⟩ : x ∈ manifoldBoundary M n))
    obtain ⟨hx', φ, hopen, hφ⟩ := hxi
    refine ⟨{ toPartialEquiv := φ.toPartialEquiv
              open_source := hopen
              open_target := φ.isOpen_target
              continuousOn_toFun := φ.continuousOn_toFun
              continuousOn_invFun := φ.continuousOn_invFun
              smoothOn := φ.smoothOn
              linearIndependent := fun u hu => ?_ }, hφ⟩
    convert φ.linearIndependent u hu using 1
    funext i a
    simp only [partialDeriv, partialDerivWithin, fderivWithin_of_isOpen hopen hu]

end CoordinateSpace

namespace CoordinateSpace

/-- The closed interval `[0, 1]`, as a subset of `ℝ^1`. -/
abbrev unitSegment : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}

/-- The retraction of `ℝ^1` onto `[0, 1]`. -/
noncomputable def clampSegment (u : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ => min (max (u 0) 0) 1

theorem clampSegment_mem (u : Fin 1 → ℝ) : clampSegment u ∈ unitSegment :=
  ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩

theorem clampSegment_of_mem {u : Fin 1 → ℝ} (h0 : 0 ≤ u 0) (h1 : u 0 ≤ 1) : clampSegment u = u := by
  funext i
  obtain rfl : i = 0 := Subsingleton.elim i 0
  show min (max (u 0) 0) 1 = u 0
  rw [max_eq_left h0, min_eq_left h1]

theorem continuous_clampSegment : Continuous clampSegment :=
  continuous_pi fun _ => ((continuous_apply 0).max continuous_const).min continuous_const

/-- The identity parametrization of `[0, 1]` on `W ∩ H^1`, for `W` open and to the left of `1`:
a chart of `[0, 1]` about any point other than `1`. -/
noncomputable def segmentParam (W : Set (Fin 1 → ℝ)) (hW : IsOpen W)
    (hW1 : W ⊆ {u | u 0 < 1}) : HalfSpaceParametrization unitSegment 1 where
  toFun u := ⟨clampSegment u, clampSegment_mem u⟩
  invFun y := y.1
  source := W ∩ halfSpace 1
  target := Subtype.val ⁻¹' W
  map_source' u hu := by
    show clampSegment u ∈ W
    rw [clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (hW1 hu.1).le]
    exact hu.1
  map_target' y hy := ⟨hy, mem_halfSpace.2 fun i hi => by
    obtain rfl : i = 0 := Fin.ext hi
    exact y.2.1⟩
  left_inv' u hu := clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (hW1 hu.1).le
  right_inv' y _ := Subtype.ext (clampSegment_of_mem y.2.1 y.2.2)
  continuousOn_toFun := (continuous_clampSegment.subtype_mk _).continuousOn
  continuousOn_invFun := continuous_subtype_val.continuousOn
  isRelOpen_source := ⟨W, hW, rfl⟩
  isOpen_target := hW.preimage continuous_subtype_val
  smoothOn a := by
    refine ((contDiff_apply ℝ ℝ a).contDiffOn).congr fun u hu => ?_
    show clampSegment u a = u a
    rw [clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (hW1 hu.1).le]
  linearIndependent u hu := by
    have hU : UniqueDiffWithinAt ℝ (W ∩ halfSpace 1) u := by
      have h := (uniqueDiffOn_halfSpace 1).inter hW
      rw [Set.inter_comm] at h
      exact h u hu
    refine linearIndependent_unique_iff.2 fun h0 => ?_
    have h1 := congrFun h0 0
    have heq : (fun w => clampSegment w 0) =ᶠ[𝓝[W ∩ halfSpace 1] u] fun w => w 0 :=
      eventually_nhdsWithin_of_forall fun w hw => by
        show clampSegment w 0 = w 0
        rw [clampSegment_of_mem (mem_halfSpace.1 hw.2 0 rfl) (hW1 hw.1).le]
    have h2 : fderivWithin ℝ (fun w => clampSegment w 0) (W ∩ halfSpace 1) u
        (Pi.single (default : Fin 1) 1) = 0 := h1
    rw [heq.fderivWithin_eq_of_mem hu,
      (hasFDerivAt_apply (0 : Fin 1) u).hasFDerivWithinAt.fderivWithin hU] at h2
    simp at h2

/-- The reversed parametrization `u ↦ 1 - u` of `[0, 1]` on `[0, 1) ⊆ H^1`: a chart of `[0, 1]`
about the end point `1`. -/
noncomputable def segmentParamRev : HalfSpaceParametrization unitSegment 1 where
  toFun u := ⟨fun _ => 1 - clampSegment u 0,
    ⟨sub_nonneg.2 (clampSegment_mem u).2, sub_le_self 1 (clampSegment_mem u).1⟩⟩
  invFun y := fun _ => 1 - y.1 0
  source := {u | u 0 < 1} ∩ halfSpace 1
  target := Subtype.val ⁻¹' {y | 0 < y 0}
  map_source' u hu := by
    show 0 < 1 - clampSegment u 0
    rw [clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (le_of_lt hu.1)]
    exact sub_pos.2 hu.1
  map_target' y hy := ⟨show 1 - y.1 0 < 1 from sub_lt_self 1 hy, mem_halfSpace.2 fun i _ =>
    sub_nonneg.2 y.2.2⟩
  left_inv' u hu := by
    funext i
    obtain rfl : i = 0 := Subsingleton.elim i 0
    show 1 - (1 - clampSegment u 0) = u 0
    rw [clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (le_of_lt hu.1)]
    ring
  right_inv' y hy := by
    refine Subtype.ext (funext fun i => ?_)
    obtain rfl : i = 0 := Subsingleton.elim i 0
    have hc : clampSegment (fun _ => 1 - y.1 0) = fun _ => 1 - y.1 0 :=
      clampSegment_of_mem (u := fun _ => 1 - y.1 0) (sub_nonneg.2 y.2.2) (sub_le_self 1 y.2.1)
    show 1 - clampSegment (fun _ => 1 - y.1 0) 0 = y.1 0
    rw [hc]
    ring
  continuousOn_toFun := ((continuous_pi fun _ => continuous_const.sub
    ((continuous_apply 0).comp continuous_clampSegment)).subtype_mk _).continuousOn
  continuousOn_invFun := by
    have h : Continuous fun y : unitSegment => (fun _ => 1 - y.1 0 : Fin 1 → ℝ) :=
      continuous_pi fun _ => continuous_const.sub
        ((continuous_apply (0 : Fin 1)).comp continuous_subtype_val)
    exact h.continuousOn
  isRelOpen_source := ⟨_, isOpen_lt (continuous_apply 0) continuous_const, rfl⟩
  isOpen_target := (isOpen_lt continuous_const (continuous_apply 0)).preimage continuous_subtype_val
  smoothOn a := by
    refine ((contDiff_const (c := (1 : ℝ))).sub (contDiff_apply ℝ ℝ (0 : Fin 1))).contDiffOn.congr
      fun u hu => ?_
    show 1 - clampSegment u 0 = 1 - u 0
    rw [clampSegment_of_mem (mem_halfSpace.1 hu.2 0 rfl) (le_of_lt hu.1)]
  linearIndependent u hu := by
    have hU : UniqueDiffWithinAt ℝ ({u : Fin 1 → ℝ | u 0 < 1} ∩ halfSpace 1) u := by
      have h := (uniqueDiffOn_halfSpace 1).inter
        (isOpen_lt (continuous_apply (0 : Fin 1)) (continuous_const (y := (1 : ℝ))))
      rw [Set.inter_comm] at h
      exact h u hu
    refine linearIndependent_unique_iff.2 fun h0 => ?_
    have h1 := congrFun h0 0
    have heq : (fun w => 1 - clampSegment w 0) =ᶠ[𝓝[{u : Fin 1 → ℝ | u 0 < 1} ∩ halfSpace 1] u]
        fun w => 1 - w 0 :=
      eventually_nhdsWithin_of_forall fun w hw => by
        show 1 - clampSegment w 0 = 1 - w 0
        rw [clampSegment_of_mem (mem_halfSpace.1 hw.2 0 rfl) (le_of_lt hw.1)]
    have h2 : fderivWithin ℝ (fun w => 1 - clampSegment w 0)
        ({u : Fin 1 → ℝ | u 0 < 1} ∩ halfSpace 1) u (Pi.single (default : Fin 1) 1) = 0 := h1
    rw [heq.fderivWithin_eq_of_mem hu,
      ((hasFDerivAt_apply (0 : Fin 1) u).const_sub 1).hasFDerivWithinAt.fderivWithin hU] at h2
    simp at h2

/-- The closed interval `[0, 1] ⊆ ℝ^1` is a smooth `1`-dimensional manifold-with-boundary:
the identity is a chart about every point but `1`, and `u ↦ 1 - u` is a chart about `1`. -/
theorem isSmoothManifoldWithBoundary_unitSegment : IsSmoothManifoldWithBoundary unitSegment 1 := by
  intro x hx
  by_cases h1 : x 0 < 1
  · exact ⟨segmentParam {u | u 0 < 1} (isOpen_lt (continuous_apply 0) continuous_const)
      fun _ hu => hu, h1⟩
  · exact ⟨segmentParamRev, show (0 : ℝ) < x 0 from lt_of_lt_of_le one_pos (not_lt.1 h1)⟩

/-- The boundary of `[0, 1]` consists of its two end points. -/
theorem manifoldBoundary_unitSegment :
    manifoldBoundary unitSegment 1 = {fun _ => 0, fun _ => 1} := by
  ext x
  constructor
  · intro hx
    have hxM := (mem_manifoldBoundary.1 hx).1
    by_contra hne
    have hx0 : x 0 ≠ 0 := fun h => hne (Or.inl (funext fun i => by
      rw [Subsingleton.elim i 0, h]))
    have hx1 : x 0 ≠ 1 := fun h => hne (Or.inr (funext fun i => by
      rw [Subsingleton.elim i 0, h]))
    have hWo : IsOpen {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter
        (isOpen_lt (continuous_apply 0) continuous_const)
    have hWs : {u : Fin 1 → ℝ | 0 < u 0 ∧ u 0 < 1} ⊆ halfSpace 1 := fun u hu =>
      mem_halfSpace.2 fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact hu.1.le
    refine (mem_manifoldBoundary.1 hx).2 (mem_manifoldInterior.2
      ⟨hxM, segmentParam _ hWo fun _ hu => hu.2, ?_,
        ⟨lt_of_le_of_ne hxM.1 (Ne.symm hx0), lt_of_le_of_ne hxM.2 hx1⟩⟩)
    show IsOpen (_ ∩ halfSpace 1)
    rw [inter_eq_left.2 hWs]
    exact hWo
  · rintro (rfl | rfl)
    · exact endpoints_mem_manifoldBoundary_Icc.1
    · exact endpoints_mem_manifoldBoundary_Icc.2

/-- A smooth path in the two-point set `∂[0, 1]` is constant near `0`, so the boundary of the
interval has no tangent vector other than `0`. -/
theorem eq_zero_of_mem_tangentSpace_manifoldBoundary_unitSegment {x v : Fin 1 → ℝ}
    (hv : v ∈ tangentSpace (manifoldBoundary unitSegment 1) x) : v = 0 := by
  obtain ⟨p, rfl⟩ := hv
  funext a
  obtain rfl : a = 0 := Subsingleton.elim a 0
  show deriv (fun t => p.toFun t 0) 0 = 0
  have h0 : (0 : ℝ) ∈ Ioo (-p.ε) p.ε := ⟨neg_lt_zero.2 p.ε_pos, p.ε_pos⟩
  have hval : ∀ t ∈ Ioo (-p.ε) p.ε, p.toFun t 0 = 0 ∨ p.toFun t 0 = 1 := fun t ht => by
    have h : p.toFun t ∈ ({fun _ => 0, fun _ => 1} : Set (Fin 1 → ℝ)) :=
      manifoldBoundary_unitSegment ▸ p.mapsTo ht
    rcases h with h | h
    · exact Or.inl (congrFun h 0)
    · exact Or.inr (congrFun h 0)
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p.toFun t 0) (p.toFun 0 0) < 1 :=
    Metric.tendsto_nhds.1 ((p.smoothOn 0).continuousOn.continuousAt (Ioo_mem_nhds h0.1 h0.2)) 1
      one_pos
  have h : (fun t => p.toFun t 0) =ᶠ[𝓝 0] fun _ => p.toFun 0 0 := by
    filter_upwards [hnear, Ioo_mem_nhds h0.1 h0.2] with t ht1 ht2
    rcases hval t ht2 with h1 | h1 <;> rcases hval 0 h0 with h2 | h2 <;>
      simp [h1, h2, Real.dist_eq] at ht1 ⊢
  rw [h.deriv_eq]
  simp

/-- At the right end point `1` of `[0, 1]`, where the chart `u ↦ 1 - u` reverses the direction,
the positive direction `e₁` points out of the interval and `-e₁` points into it, and not the other
way round. -/
theorem isOutwardVector_unitSegment_one :
    IsOutwardVector unitSegment 1 (fun _ => 1) (Pi.single 0 1) ∧
      IsInwardVector unitSegment 1 (fun _ => 1) (-Pi.single 0 1) ∧
      ¬ IsInwardVector unitSegment 1 (fun _ => 1) (Pi.single 0 1) ∧
      ¬ IsOutwardVector unitSegment 1 (fun _ => 1) (-Pi.single 0 1) := by
  have hb : (fun _ => 1 : Fin 1 → ℝ) ∈ manifoldBoundary unitSegment 1 :=
    endpoints_mem_manifoldBoundary_Icc.2
  have hin : IsInwardVector unitSegment 1 (fun _ => 1) (-Pi.single 0 1) := by
    refine ⟨hb, fun h => ?_,
      { ε := 1
        ε_pos := one_pos
        toFun := fun t _ => 1 - t
        smoothOn := fun _ => (contDiff_const.sub contDiff_id).contDiffOn
        mapsTo := fun t ht => ⟨by show (0 : ℝ) ≤ 1 - t; linarith [ht.2],
          by show 1 - t ≤ (1 : ℝ); linarith [ht.1]⟩
        map_zero := funext fun _ => sub_zero 1 }, ?_⟩
    · simpa using congrFun (eq_zero_of_mem_tangentSpace_manifoldBoundary_unitSegment h) 0
    · funext a
      obtain rfl : a = 0 := Subsingleton.elim a 0
      show derivWithin (fun t : ℝ => 1 - t) (Ici 0) 0 =
        (-Pi.single (0 : Fin 1) (1 : ℝ) : Fin 1 → ℝ) 0
      rw [Pi.neg_apply, Pi.single_eq_same]
      exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
        (uniqueDiffWithinAt_Ici 0)
  have hnot : ¬ IsInwardVector unitSegment 1 (fun _ => 1) (Pi.single 0 1) := by
    rintro ⟨-, -, p, hp⟩
    have hd : DifferentiableWithinAt ℝ (fun t => p.toFun t 0) (Ico 0 p.ε) 0 :=
      ((p.smoothOn 0).differentiableOn (by simp)) 0 ⟨le_rfl, p.ε_pos⟩
    have hmem : Ico 0 p.ε ∈ 𝓝[Ici 0] (0 : ℝ) := Ico_mem_nhdsGE p.ε_pos
    have hT := hasDerivWithinAt_iff_tendsto_slope.1
      (hd.mono_of_mem_nhdsWithin hmem).hasDerivWithinAt
    have hIoi : Ici (0 : ℝ) \ {0} = Ioi 0 := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩; exact lt_of_le_of_ne h1 (Ne.symm h2)
      · intro h; exact ⟨show (0 : ℝ) ≤ t from le_of_lt h, show t ≠ 0 from ne_of_gt h⟩
    rw [hIoi] at hT
    have hle : derivWithin (fun t => p.toFun t 0) (Ici 0) 0 ≤ 0 := by
      refine le_of_tendsto hT ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_mono _ Ioi_subset_Ici_self hmem]
        with t ht1 ht2
      rw [slope_def_field, p.map_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (p.mapsTo ht2).2) (le_of_lt ht1)
    have h1 : derivWithin (fun t => p.toFun t 0) (Ici 0) 0 = (Pi.single 0 1 : Fin 1 → ℝ) 0 :=
      congrFun hp 0
    rw [h1, Pi.single_eq_same] at hle
    exact not_le.2 one_pos hle
  refine ⟨isOutwardVector_iff_isInwardVector_neg.2 hin, hin, hnot, fun h => hnot ?_⟩
  simpa using isOutwardVector_iff_isInwardVector_neg.1 h

end CoordinateSpace
