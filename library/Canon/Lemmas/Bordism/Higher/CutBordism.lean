import Canon.Lemmas.Bordism.Higher.Calculus
import Canon.Lemmas.Bordism.Higher.LocalEquation

/-!
# Hypersurfaces for the embedded bordisms cut at points

Examples of submanifolds of `V × ℝ^n` with their tangent directions, for the bordisms cut at
points of Lurie's model: the whole space `ℝ^0 × ℝ^n`; the hypersurfaces `L(y) = v^2` of
`ℝ × ℝ^n` for a linear form `L`, which are folded over the hyperplane `L = 0`, such as the
parabola `y = v^2` in the plane and the surface `y_0 = v^2 + y_1`; and the line `y = 0` in the
plane, which is not proper over the second coordinate.

## Main definitions

* `HigherBord.keep S`: the projection of `V × ℝ^n` to the coordinates of `ℝ^n` in `S`.
* `HigherBord.sqGraph L`: the hypersurface `L(y) = v^2` of `ℝ × ℝ^n`.
* `HigherBord.flatLine`: the line `y = 0` of `ℝ × ℝ`.
-/

open scoped ContDiff Topology

namespace HigherBord

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A submanifold with a local equation at `x` submerses at `x` onto a space with one point. -/
theorem isSubmersiveOnAt_of_subsingleton {M : Set E} {x : E} {c d : ℕ} {F : E → Fin c → ℝ}
    (hc : c + d = Module.finrank ℝ E) (hF : IsLocalEquation M x F) (hx : x ∈ M) {G : Type*}
    [AddCommGroup G] [Module ℝ G] [Subsingleton G] (p : E →ₗ[ℝ] G) :
    IsSubmersiveOnAt d M p ⊤ x :=
  ⟨hx, c, F, hc, hF, fun _ _ => trivial, fun _ _ => ⟨0, by simp, Subsingleton.elim _ _⟩⟩

/-- A closed subset of a product `V × B` whose part over a compact set `K` is bounded in the
direction of `V` is compact over `K`. -/
theorem isCompact_inter_snd_preimage {V B : Type*} [PseudoMetricSpace V] [ProperSpace V]
    [TopologicalSpace B] [T2Space B] {M : Set (V × B)} (hM : IsClosed M) {K : Set B}
    (hK : IsCompact K) (hb : Bornology.IsBounded (Prod.fst '' (M ∩ Prod.snd ⁻¹' K))) :
    IsCompact (M ∩ Prod.snd ⁻¹' K) :=
  (hb.isCompact_closure.prod hK).of_isClosed_subset
    (hM.inter (hK.isClosed.preimage continuous_snd))
    fun x hx => ⟨subset_closure ⟨x, hx, rfl⟩, hx.2⟩

end General

/-- The projection `V × ℝ^n → ℝ^S` that keeps the coordinates of `ℝ^n` with index in `S`. -/
def keep (V : Type*) [AddCommGroup V] [Module ℝ V] {n : ℕ} (S : Set (Fin n)) :
    V × (Fin n → ℝ) →ₗ[ℝ] (S → ℝ) where
  toFun e := fun j => e.2 j.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A vector of `ℝ^n` with prescribed coordinates in `S` and zero elsewhere. -/
noncomputable def extendBy {n : ℕ} (S : Set (Fin n)) (w : S → ℝ) : Fin n → ℝ := by
  classical exact fun i => if h : i ∈ S then w ⟨i, h⟩ else 0

/-- The coordinates in `S` of the extension of `w` are those of `w`. -/
theorem extendBy_apply {n : ℕ} (S : Set (Fin n)) (w : S → ℝ) (j : S) :
    extendBy S w j.1 = w j := by
  classical
  unfold extendBy
  rw [dif_pos j.2]

/-! ### The whole space -/

section Whole

variable {n : ℕ}

/-- The whole space has the empty list of equations as a local equation at each point. -/
theorem isLocalEquation_univ (x : (Fin 0 → ℝ) × (Fin n → ℝ)) :
    IsLocalEquation (Set.univ : Set ((Fin 0 → ℝ) × (Fin n → ℝ))) x
      (fun _ => (0 : Fin 0 → ℝ)) :=
  ⟨contDiff_const, fun y => ⟨0, Subsingleton.elim _ _⟩, Set.univ, isOpen_univ, Set.mem_univ _,
    by ext e; simp⟩

/-- The whole space `ℝ^0 × ℝ^n` is an `n`-dimensional submanifold. -/
theorem isSubmanifold_univ :
    IsSubmanifold n (Set.univ : Set ((Fin 0 → ℝ) × (Fin n → ℝ))) :=
  fun x _ => ⟨0, _, by simp [Module.finrank_prod], isLocalEquation_univ x⟩

/-- The whole space `ℝ^0 × ℝ^n` submerses onto the coordinates in any set `S`. -/
theorem isSubmersiveOnAt_univ (S : Set (Fin n)) (x : (Fin 0 → ℝ) × (Fin n → ℝ)) :
    IsSubmersiveOnAt n (Set.univ : Set ((Fin 0 → ℝ) × (Fin n → ℝ))) (keep (Fin 0 → ℝ) S) ⊤ x :=
  ⟨Set.mem_univ x, 0, _, by simp [Module.finrank_prod], isLocalEquation_univ x,
    fun _ _ => trivial, fun w _ =>
    ⟨(0, extendBy S w), Subsingleton.elim _ _, funext fun j => extendBy_apply S w j⟩⟩

/-- The whole space `ℝ^0 × ℝ^n` is compact over each compact subset of `ℝ^n`. -/
theorem isCompact_univ_inter {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    IsCompact ((Set.univ : Set ((Fin 0 → ℝ) × (Fin n → ℝ))) ∩ Prod.snd ⁻¹' K) := by
  have h : ((Set.univ : Set ((Fin 0 → ℝ) × (Fin n → ℝ))) ∩ Prod.snd ⁻¹' K) = Set.univ ×ˢ K := by
    ext x
    simp
  rw [h]
  exact isCompact_univ.prod hK

end Whole

/-! ### The hypersurfaces `L(y) = v^2` -/

section SqGraph

variable {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] ℝ)

/-- The hypersurface `L(y) = v^2` of `ℝ × ℝ^n`, with coordinates `(v, y)`. -/
def sqGraph : Set ((Fin 1 → ℝ) × (Fin n → ℝ)) := {x | L x.2 = x.1 0 ^ 2}

/-- The equation `L(y) - v^2` of the hypersurface. -/
def sqGraphEquation (e : (Fin 1 → ℝ) × (Fin n → ℝ)) : Fin 1 → ℝ := fun _ => L e.2 - e.1 0 ^ 2

/-- The hypersurface is closed. -/
theorem isClosed_sqGraph : IsClosed (sqGraph L) :=
  isClosed_eq (L.continuous.comp continuous_snd) (by fun_prop)

/-- The equation of the hypersurface is smooth. -/
theorem contDiff_sqGraphEquation : ContDiff ℝ ∞ (sqGraphEquation L) :=
  contDiff_pi.2 fun _ => (L.contDiff.comp contDiff_snd).sub
    (((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_fst).pow 2)

/-- The derivative of the equation of the hypersurface. -/
theorem fderiv_sqGraphEquation (x e : (Fin 1 → ℝ) × (Fin n → ℝ)) :
    fderiv ℝ (sqGraphEquation L) x e = fun _ => L e.2 - 2 * x.1 0 * e.1 0 := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_sqGraphEquation L).differentiable (by simp) x) fun _ => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have hL : HasDerivAt (fun s : ℝ => L x.2 + s * L e.2) (L e.2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (L e.2)).const_add (L x.2)
  have h : HasDerivAt (fun s : ℝ => L x.2 + s * L e.2 - (x.1 0 + s * e.1 0) ^ 2)
      (L e.2 - 2 * x.1 0 * e.1 0) 0 :=
    (hL.sub (hv.pow 2)).congr_deriv (by norm_num)
  simpa [sqGraphEquation] using h

variable {L}

/-- The equation of the hypersurface is a local equation at each of its points, when the linear
form is not zero. -/
theorem isLocalEquation_sqGraph (hL : ∃ y, L y = 1) (x : (Fin 1 → ℝ) × (Fin n → ℝ)) :
    IsLocalEquation (sqGraph L) x (sqGraphEquation L) := by
  obtain ⟨y₀, hy₀⟩ := hL
  refine ⟨contDiff_sqGraphEquation L, fun c => ⟨(0, c 0 • y₀), ?_⟩, Set.univ, isOpen_univ,
    Set.mem_univ _, ?_⟩
  · rw [fderiv_sqGraphEquation]
    funext i
    rw [Subsingleton.elim i 0]
    simp [hy₀]
  · ext e
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      exact sub_eq_zero.2 h
    · intro h
      exact sub_eq_zero.1 (congrFun h 0)

/-- The hypersurface `L(y) = v^2` of `ℝ × ℝ^n` is an `n`-dimensional submanifold. -/
theorem isSubmanifold_sqGraph (hL : ∃ y, L y = 1) : IsSubmanifold n (sqGraph L) :=
  fun x _ => ⟨1, sqGraphEquation L, by simp [Module.finrank_prod, add_comm],
    isLocalEquation_sqGraph hL x⟩

/-- The hypersurface `L(y) = v^2` is compact over each compact subset of `ℝ^n`: there `v^2` is
bounded. -/
theorem isCompact_sqGraph_inter {K : Set (Fin n → ℝ)} (hK : IsCompact K) :
    IsCompact (sqGraph L ∩ Prod.snd ⁻¹' K) := by
  refine isCompact_inter_snd_preimage (isClosed_sqGraph L) hK ?_
  obtain ⟨C, hC⟩ := (hK.image L.continuous).isBounded.subset_closedBall (0 : ℝ)
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := |C| + 1)).subset ?_
  rintro v ⟨x, ⟨hx, hxK⟩, rfl⟩
  have h1 : L x.2 ≤ |C| := by
    have h2 := hC ⟨x.2, hxK, rfl⟩
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at h2
    exact (le_abs_self _).trans (h2.trans (le_abs_self _))
  have h3 : x.1 0 ^ 2 ≤ |C| := hx ▸ h1
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Subsingleton.elim i 0, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg C, sq_nonneg (x.1 0 - 1), sq_nonneg (x.1 0 + 1)]

/-- The hypersurface `L(y) = v^2` submerses onto the coordinates in `S` at a point where `v` is
not zero, and at every point when some vector with zero coordinates in `S` is not killed by
`L`. -/
theorem isSubmersiveOnAt_sqGraph (hL : ∃ y, L y = 1) (S : Set (Fin n))
    (x : (Fin 1 → ℝ) × (Fin n → ℝ)) (hx : x ∈ sqGraph L)
    (h : x.1 0 ≠ 0 ∨ ∃ y, (∀ i ∈ S, y i = 0) ∧ L y = 1) :
    IsSubmersiveOnAt n (sqGraph L) (keep (Fin 1 → ℝ) S) ⊤ x := by
  refine ⟨hx, 1, sqGraphEquation L, by simp [Module.finrank_prod, add_comm],
    isLocalEquation_sqGraph hL x, fun _ _ => trivial, fun w _ => ?_⟩
  rcases h with hv | ⟨y, hyS, hy⟩
  · refine ⟨(fun _ => L (extendBy S w) / (2 * x.1 0), extendBy S w), ?_,
      funext fun j => extendBy_apply S w j⟩
    rw [fderiv_sqGraphEquation]
    funext i
    show L (extendBy S w) - 2 * x.1 0 * (L (extendBy S w) / (2 * x.1 0)) = 0
    field_simp
    ring
  · refine ⟨(0, extendBy S w - L (extendBy S w) • y), ?_, funext fun j => ?_⟩
    · rw [fderiv_sqGraphEquation]
      funext i
      simp [hy]
    · show (extendBy S w - L (extendBy S w) • y) j.1 = w j
      simp [extendBy_apply, hyS j.1 j.2]

/-- At a point of the hypersurface `L(y) = v^2` where `v = 0`, the projection to the
coordinates in `S` is not submersive when `L` only depends on these coordinates: the
hypersurface is folded there. -/
theorem not_isSubmersiveOnAt_sqGraph (hL : ∃ y, L y = 1) (S : Set (Fin n))
    (hS : ∀ y y' : Fin n → ℝ, (∀ i ∈ S, y i = y' i) → L y = L y')
    {x : (Fin 1 → ℝ) × (Fin n → ℝ)} (hx : x ∈ sqGraph L) (hv : x.1 0 = 0) {d : ℕ} :
    ¬ IsSubmersiveOnAt d (sqGraph L) (keep (Fin 1 → ℝ) S) ⊤ x := by
  rintro ⟨-, c, F, -, hF, -, hT⟩
  obtain ⟨y₀, hy₀⟩ := hL
  obtain ⟨e, he, hpe⟩ := hT (fun j => y₀ j.1) trivial
  have hker := hF.ker_fderiv_eq (isLocalEquation_sqGraph ⟨y₀, hy₀⟩ x) hx
  have he' : fderiv ℝ (sqGraphEquation L) x e = 0 := by
    have : e ∈ LinearMap.ker (fderiv ℝ F x : (Fin 1 → ℝ) × (Fin n → ℝ) →ₗ[ℝ] Fin c → ℝ) := by
      simpa using he
    rw [hker] at this
    simpa using this
  rw [fderiv_sqGraphEquation, hv] at he'
  have h0 : L e.2 - 2 * 0 * e.1 0 = 0 := congrFun he' 0
  have h1 : L e.2 = L y₀ := hS _ _ fun i hi => congrFun hpe ⟨i, hi⟩
  rw [h1, hy₀] at h0
  norm_num at h0

/-- The surface `y_0 = v^2 + y_1` of `ℝ × ℝ^2` is the hypersurface of the difference of the
two coordinate forms. -/
theorem setOf_fold_eq_sqGraph :
    {x : (Fin 1 → ℝ) × (Fin 2 → ℝ) | x.2 0 = x.1 0 ^ 2 + x.2 1} =
      sqGraph (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) := by
  ext x
  show x.2 0 = x.1 0 ^ 2 + x.2 1 ↔ x.2 0 - x.2 1 = x.1 0 ^ 2
  constructor <;> intro h <;> linarith

/-- The difference of the two coordinate forms of `ℝ^2` takes the value `1`. -/
theorem exists_foldForm_eq_one :
    ∃ y, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) y = 1 :=
  ⟨![1, 0], by simp⟩

end SqGraph

/-! ### The line `y = 0` -/

section FlatLine

/-- The line `y = 0` of the plane `ℝ × ℝ`, with coordinates `(v, y)`. -/
def flatLine : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := {x | x.2 0 = 0}

/-- The line `y = 0` is closed. -/
theorem isClosed_flatLine : IsClosed flatLine :=
  isClosed_eq (by fun_prop) continuous_const

/-- The second coordinate is a local equation of the line `y = 0` at each point. -/
theorem isLocalEquation_flatLine (x : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    IsLocalEquation flatLine x (ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)) := by
  refine ⟨(ContinuousLinearMap.snd ℝ (Fin 1 → ℝ) (Fin 1 → ℝ)).contDiff, fun c => ⟨(0, c), ?_⟩,
    Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  · rw [ContinuousLinearMap.fderiv]
    rfl
  · ext e
    simp only [Set.inter_univ, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · intro h
      funext i
      rw [Subsingleton.elim i 0]
      exact h
    · intro h
      exact congrFun h 0

/-- The line `y = 0` is a one-dimensional submanifold of the plane. -/
theorem isSubmanifold_flatLine : IsSubmanifold 1 flatLine :=
  fun x _ => ⟨1, _, by simp [Module.finrank_prod], isLocalEquation_flatLine x⟩

/-- The line `y = 0` is not compact over the point `0`. -/
theorem not_isCompact_flatLine_inter :
    ¬ IsCompact (flatLine ∩ Prod.snd ⁻¹' {(0 : Fin 1 → ℝ)}) := by
  intro h
  obtain ⟨C, hC⟩ := h.isBounded.subset_closedBall (0 : (Fin 1 → ℝ) × (Fin 1 → ℝ))
  have hmem : ((fun _ => |C| + 1, 0) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∈
      flatLine ∩ Prod.snd ⁻¹' {(0 : Fin 1 → ℝ)} := ⟨rfl, rfl⟩
  have h1 := hC hmem
  rw [mem_closedBall_zero_iff] at h1
  have h2 : ‖(fun _ : Fin 1 => |C| + 1)‖ ≤ C := (norm_fst_le _).trans h1
  have h3 : ‖(|C| + 1 : ℝ)‖ ≤ C := (norm_le_pi_norm (fun _ : Fin 1 => |C| + 1) 0).trans h2
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h3
  linarith [le_abs_self C]

end FlatLine

end HigherBord
