import Canon.Lemmas.Bordism.Torus.BaseFrames
import Canon.Lemmas.Bordism.Torus.BaseHyperbolicSaddle

/-!
# The saddle from one circle

`B` has a circle factor.  The circles of the two structures on the hyperboloid that have the saddle
over `B × ℝ²` as a half are the circle of the structure on `B × ℝ²`, up to matrices in the
directions of the circle factor and the plane.  So when the circle of a structure on `B × ℝ²` is
invertible, so is its saddle.

## Main results

* `FurtherTheorems.TorusCircles.CircleInvertible.hyperInvertible`: the circles on the hyperboloid.
* `FurtherTheorems.TorusCircles.CircleInvertible.invVert_saddle`: the saddle.
-/

noncomputable section

open Bundle Set Function CategoryTheory HigherCat HigherCat.TwoFold
  HigherBord HigherBord.Torus
open scoped ContDiff Matrix

namespace FurtherTheorems.TorusCircles

variable {κ : Type} [Fintype κ] [DecidableEq κ] {a : κ → ℕ} {i₀ : κ}
  {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [∀ x, TopologicalSpace (E x)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle ℝ F E] {n : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 1)}
  {Z : (symmMonoidalFun (PBordStrGamma F E n (1 + 1)) C).Obj} {hn : n = ∑ i, a i + 2}
  {N : StructuredSubset F E n (PlaneSpace a)} {hN : N.carrier = sphereProd a ×ˢ univ}

/-- **The structure with the two coordinates of the plane exchanged.** -/
theorem CircleInvertible.swap (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    (hP : CircleInvertible Z hn N hN) : CircleInvertible Z hn (swapStr N hN) hN := by
  refine hP.of_frames hC ha (q := fun _ => 0) continuous_const rfl
    (M := fun p => !![1, 0, 0; 0, p, 1 - p; 0, 1 - p, -p]) (continuous_matrix fun i j => ?_)
    (fun p hp => ?_) (ε := -1) (by norm_num) (Matrix.ext fun i j => ?_)
    fun x u hv hu hv' hu' => N.total_comap _ _ _ _ _ _ hv hu hv' hu' ?_ ?_
  · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · rw [Matrix.det_fin_three]
    simp
    nlinarith
  · fin_cases i <;> fin_cases j <;> simp
  · show planeSwap a (x, 0) = (x, 0)
    rw [planeSwap_apply]
    simp
  · refine (planeSwap_apply u).trans ((frameMap_of i₀ _ _ _ x u).trans ?_).symm
    simp

/-- **The structure composed with the reflection of the circle factor.** -/
theorem CircleInvertible.reflect (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    (hP : CircleInvertible Z hn N hN) : CircleInvertible Z hn (reflectStr ha N hN) hN := by
  refine hP.of_frames hC ha (q := fun _ => 0) continuous_const rfl
    (M := fun p => !![2 * p - 1, 0, p * (1 - p); 0, 1, 0; p * (1 - p), 0, 1 - 2 * p])
    (continuous_matrix fun i j => ?_) (fun p hp => ?_) (ε := -1) (by norm_num)
    (Matrix.ext fun i j => ?_) fun x u hv hu hv' hu' =>
      N.total_comap _ _ _ _ _ _ hv hu hv' hu' rfl ?_
  · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · simp [Matrix.det_fin_three]
    intro h
    have h₁ : 2 * p - 1 = 0 := by nlinarith [sq_nonneg (p * (1 - p))]
    obtain rfl : p = 1 / 2 := by linarith
    norm_num at h
  · fin_cases i <;> fin_cases j <;> norm_num
  · refine (circleReflect_apply (x, 0) u).trans ((frameMap_of i₀ _ _ _ x u).trans ?_).symm
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩))
    simp
    module

/-- **The sheets of the hyperboloid.** -/
theorem CircleInvertible.sheet (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    (hP : CircleInvertible Z hn N hN) {ε : ℝ} (hε : ε ^ 2 = 1) :
    CircleInvertible Z hn (sheetStr ha hn N hN hε) rfl := by
  have hh := sheetHeight_pos 0
  refine hP.of_frames hC ha (q := fun p => ![0, (1 - p) * (ε * sheetHeight 0)])
    (continuous_pi (Fin.forall_fin_two.2 ⟨?_, ?_⟩)) ?_
    (M := fun p => !![p, 0, 1 - p; 0, 1, 0; -((1 - p) * (ε * sheetHeight 0)), 0, p * ε])
    (continuous_matrix fun i j => ?_) (fun p hp => ?_) hε (Matrix.ext fun i j => ?_)
    fun x u hv hu hv' hu' => N.total_comap _ _ _ _ _ _ hv hu hv' hu' ?_ ?_
  · exact continuous_const
  · exact (continuous_const.sub continuous_id).mul continuous_const
  · exact funext (Fin.forall_fin_two.2 ⟨rfl, by simp⟩)
  · fin_cases i <;> fin_cases j <;> simp <;> fun_prop
  · simp [Matrix.det_fin_three]
    intro h
    have h₁ : ε * (p ^ 2 + (1 - p) ^ 2 * sheetHeight 0) = 0 := by linear_combination h
    have h₂ : 0 < p ^ 2 + (1 - p) ^ 2 * sheetHeight 0 := by
      rcases eq_or_ne p 0 with rfl | hp0
      · simpa using hh
      · positivity
    rw [(mul_eq_zero.1 h₁).resolve_right h₂.ne'] at hε
    norm_num at hε
  · fin_cases i <;> fin_cases j <;> simp
  · rw [hyperProj_apply]
    simp [sheetMap, sumSq]
  · rw [ContinuousLinearMap.comp_apply, fderiv_sheetMap_apply, hyperLift_apply]
    refine ((frameMap_of i₀ _ _ _ x u).trans ?_).symm
    refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    · simp [sheetMap, sub_eq_add_neg]
    · simp [sheetMap]
    · simp [sheetMap, sumSq, mul_comm (circleComp i₀ x u.1)]

omit [DecidableEq κ] in
/-- The derivative of the annulus at the waist. -/
theorem fderiv_annulusMap_zero (x : (o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ)
    (u : LineSpace (sphereDims a 1)) : fderiv ℝ annulusMap (x, 0) u =
      (restPart u.1, ![loopPart u.1 0, u.2, loopPart u.1 1]) := by
  have H := (contDiff_annulusMap.differentiable (by simp) (x, 0) :
    DifferentiableAt ℝ (annulusMap (a := a)) (x, 0)).hasFDerivAt
  have hp : ∀ o, HasFDerivAt (fun z : LineSpace (sphereDims a 1) => z.1 o)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims a 1 o + 1) → ℝ) o).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)) (x, 0) := fun o =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun o => Fin (sphereDims a 1 o + 1) → ℝ) o).comp
      (ContinuousLinearMap.fst ℝ _ ℝ)).hasFDerivAt
  have hr : HasFDerivAt (fun z : LineSpace (sphereDims a 1) => √(1 + z.2 ^ 2))
      (0 : LineSpace (sphereDims a 1) →L[ℝ] ℝ) (x, 0) := by
    have h := (((hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : LineSpace (sphereDims a 1)))).pow
      2).const_add 1).sqrt (by norm_num)
    simpa using h
  have hl : ∀ j : Fin (1 + 1), HasFDerivAt (fun z : LineSpace (sphereDims a 1) =>
      √(1 + z.2 ^ 2) * loopPart z.1 j) _ (x, 0) := fun j => hr.mul (hasFDerivAt_pi'.1 (hp none) j)
  refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 H.fst i).unique (hp (some i))) u
  · have h₁ := hasFDerivAt_pi'.1 H.snd j
    fin_cases j
    · refine (DFunLike.congr_fun (h₁.unique (hl 0)) u).trans ?_
      simp
      rfl
    · exact DFunLike.congr_fun (h₁.unique hasFDerivAt_snd) u
    · refine (DFunLike.congr_fun (h₁.unique (hl 1)) u).trans ?_
      simp
      rfl

variable (i₀) in
/-- The linear maps of the circle, the component along the circle factor and the speed along the
line being changed by the matrix `(-p, 1 - p; 1 - p, p)`. -/
def waistMap (p : ℝ) (x : (o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ) :
    LineSpace (sphereDims a 1) →L[ℝ] PlaneSpace a :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u => (restPart u.1 + ((1 - p) * u.2 -
          (1 + p) * circleComp i₀ (restPart x) (restPart u.1)) • circleField i₀ (restPart x),
        loopPart u.1 + ((1 - p) * circleComp i₀ (restPart x) (restPart u.1) + p * u.2) • loopPart x)
      map_add' := fun u v => by
        have h : restPart (u + v).1 = restPart u.1 + restPart v.1 := rfl
        have h' : loopPart (u + v).1 = loopPart u.1 + loopPart v.1 := rfl
        rw [h, h', map_add, Prod.snd_add, Prod.mk_add_mk]
        refine Prod.ext ?_ ?_
        · module
        · module
      map_smul' := fun c u => by
        have h : restPart (c • u).1 = c • restPart u.1 := rfl
        have h' : loopPart (c • u).1 = c • loopPart u.1 := rfl
        rw [h, h', map_smul, Prod.smul_snd, RingHom.id_apply, Prod.smul_mk]
        simp only [smul_eq_mul]
        refine Prod.ext ?_ ?_
        · module
        · module }

variable (i₀) in
/-- The linear maps in coordinates. -/
theorem waistMap_apply (p : ℝ) (x : (o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ)
    (u : LineSpace (sphereDims a 1)) : waistMap i₀ p x u = (restPart u.1 + ((1 - p) * u.2 -
        (1 + p) * circleComp i₀ (restPart x) (restPart u.1)) • circleField i₀ (restPart x),
      loopPart u.1 + ((1 - p) * circleComp i₀ (restPart x) (restPart u.1) + p * u.2) •
        loopPart x) := rfl

variable (i₀) in
/-- The linear maps depend continuously on the time and the point. -/
theorem continuous_waistMap :
    Continuous fun z : ℝ × ((o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ) =>
      waistMap i₀ z.1 z.2 :=
  continuous_clm_apply.2 fun u => by
    have hr : Continuous fun z : ℝ × ((o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ) =>
        restPart z.2 := by fun_prop
    have hc := ((continuous_circleComp i₀).comp hr).clm_apply (continuous_const (y := restPart u.1))
    have hf := (circleField i₀).continuous.comp hr
    simp only [waistMap_apply]
    fun_prop

/-- The linear maps keep tangent vectors. -/
theorem waistMap_mem (ha : a i₀ = 1) (p : ℝ)
    {x : (o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ} {t : ℝ}
    (hx : x ∈ sphereProd (sphereDims a 1)) {u : LineSpace (sphereDims a 1)}
    (hu : u ∈ tangentSpace (sphereProd (sphereDims a 1) ×ˢ (univ : Set ℝ)) (x, t))
    (w : Fin (1 + 1) → ℝ) :
    waistMap i₀ p x u ∈ tangentSpace (sphereProd a ×ˢ univ) (restPart x, w) := by
  refine (mem_tangentSpace_sphereProd (z := (restPart x, w)) fun i => hx (some i)).2 fun i => ?_
  rw [waistMap_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    mul_left_comm (restPart x i _), ← Finset.mul_sum, sum_mul_circleField ha, mul_zero, add_zero]
  exact (mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu (some i)

/-- The linear maps are injective on the tangent spaces. -/
theorem waistMap_eq_zero (ha : a i₀ = 1) {p : ℝ}
    {x : (o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ} {t : ℝ}
    (hx : x ∈ sphereProd (sphereDims a 1)) {u : LineSpace (sphereDims a 1)}
    (hu : u ∈ tangentSpace (sphereProd (sphereDims a 1) ×ˢ (univ : Set ℝ)) (x, t))
    (h : waistMap i₀ p x u = 0) : u = 0 := by
  rw [waistMap_apply, Prod.mk_eq_zero] at h
  obtain ⟨h₁, h₂⟩ := h
  have hc := congrArg (circleComp i₀ (restPart x)) h₁
  rw [map_add, map_smul, circleComp_circleField ha fun i => hx (some i), map_zero, smul_eq_mul,
    mul_one] at hc
  set c := circleComp i₀ (restPart x) (restPart u.1)
  have hd : loopPart x 0 * loopPart u.1 0 + loopPart x 1 * loopPart u.1 1 = 0 :=
    (Fin.sum_univ_two _).symm.trans ((mem_tangentSpace_sphereProd (z := (x, t)) hx).1 hu none)
  have hs : loopPart x 0 ^ 2 + loopPart x 1 ^ 2 = 1 := (Fin.sum_univ_two _).symm.trans (hx none)
  have e₀ : loopPart u.1 0 + ((1 - p) * c + p * u.2) * loopPart x 0 = 0 := congrFun h₂ 0
  have e₁ : loopPart u.1 1 + ((1 - p) * c + p * u.2) * loopPart x 1 = 0 := congrFun h₂ 1
  have ht : (1 - p) * c + p * u.2 = 0 := by
    linear_combination loopPart x 0 * e₀ + loopPart x 1 * e₁ - hd - ((1 - p) * c + p * u.2) * hs
  have hp : 0 < p ^ 2 + (1 - p) ^ 2 := by nlinarith [sq_nonneg (2 * p - 1)]
  have hc0 : c = 0 := (mul_eq_zero.1 (by linear_combination (1 - p) * ht - p * hc :
    (p ^ 2 + (1 - p) ^ 2) * c = 0)).resolve_left hp.ne'
  have hu2 : u.2 = 0 := (mul_eq_zero.1 (by linear_combination p * ht + (1 - p) * hc :
    (p ^ 2 + (1 - p) ^ 2) * u.2 = 0)).resolve_left hp.ne'
  rw [hc0, hu2, mul_zero, mul_zero, sub_zero, zero_smul, add_zero] at h₁
  rw [ht, zero_smul, add_zero] at h₂
  refine Prod.ext (funext fun o => ?_) hu2
  rcases o with _ | i
  exacts [h₂, congrFun h₁ i]

/-- **The waist of the hyperboloid.** -/
theorem CircleInvertible.waist (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    (hP : CircleInvertible Z hn N hN) :
    AxisInvertible Z (waistStr hn (hyperStr ha hn N hN) rfl) := by
  let T : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun p => !![-p, 0, 1 - p; 0, 1, 0; 1 - p, 0, p]
  have hT : Continuous T := continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [T] <;> fun_prop
  have hdet : ∀ p, (T p).det ≠ 0 := fun p => by
    simp [T, Matrix.det_fin_three]
    nlinarith [sq_nonneg (2 * p - 1)]
  have H : IsCentrePath N (waistStr hn (hyperStr ha hn N hN) rfl) (ringStr hn N hN)
      (fun p x => (restPart x, (1 - p) • ![loopPart x 0, 0]))
      fun p x => (frameMap i₀ (T p) (restPart x)).comp (waistMap i₀ p x) := by
    refine ⟨rfl, rfl, by fun_prop, ((continuous_frameMap i₀).comp
      (f := fun z : ℝ × ((o : Option κ) → Fin (sphereDims a 1 o + 1) → ℝ) => (T z.1, restPart z.2))
        (by fun_prop)).clm_comp (continuous_waistMap i₀),
      fun p _ x hx => hN ▸ ⟨fun i => hx (some i), mem_univ _⟩,
      fun p _ x hx u hu => hN ▸ frameMap_mem ha _ (fun i => hx (some i)) (w := 0)
        (waistMap_mem ha p hx hu 0),
      fun p _ x hx u hu h => waistMap_eq_zero ha hx hu
        (frameMap_eq_zero ha (hdet p) (fun i => hx (some i)) h),
      fun x u hv hu hv' hu' => ?_, fun x u hv hu hv' hu' => N.total_comap _ _ _ _ _ _ hv hu hv' hu'
        (by simp) ?_⟩
    · refine (StructuredSubset.total_pullChart _ _ _ _ _ _ _ _ _ _ hv rfl ⟨u, hu⟩
        (annulusMap_mem hv.1) (fderiv_mem_tangentSpace_of_mapsTo (isSubmanifold_sphereDims_line hn)
          hv (contDiff_annulusMap.differentiable (by simp) _) (fun q hq => annulusMap_mem hq.1)
          hu)).trans (N.total_comap _ _ _ _ _ _ _ _ hv' hu' ?_ ?_)
      · rw [hyperProj_apply]
        simp [annulusMap]
      · rw [ContinuousLinearMap.comp_apply, waistMap_apply, fderiv_annulusMap_zero, hyperLift_apply]
        refine ((frameMap_of i₀ _ _ _ _ _).trans ?_).symm
        have hc := circleComp_circleField (i₀ := i₀) ha fun i => hv.1 (some i)
        refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
        · simp [hc, annulusMap]
          module
        · simp [hc, annulusMap]
        · simp [hc, annulusMap]
    · rw [ContinuousLinearMap.comp_apply, waistMap_apply, ringMap_apply]
      refine ((frameMap_of i₀ _ _ _ _ _).trans ?_).symm
      have hc := circleComp_circleField (i₀ := i₀) ha fun i => hv.1 (some i)
      refine Prod.ext ?_ (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
      · simp [hc]
        module
      · simp [hc]
      · simp [hc]
  exact (H.axisInvertible hC).2 hP

/-- **The circles on the hyperboloid** are invertible when the circle of the structure is. -/
theorem CircleInvertible.hyperInvertible (hC : IsSymmetricMonoidalComplete C) (ha : a i₀ = 1)
    (hP : CircleInvertible Z hn N hN) : HyperInvertible Z hn (hyperStr ha hn N hN) rfl :=
  ⟨hP.waist hC ha, fun _ hε => ⟨sheetStr ha hn N hN hε, rfl,
    fun _ _ _ _ _ _ _ => N.total_congr rfl rfl, hP.sheet hC ha hε⟩⟩

/-- **The saddle is invertible** when the circle of the structure is, `B` having a circle factor. -/
theorem CircleInvertible.invVert_saddle (hC : IsSymmetricMonoidalComplete C) (ha : ∃ i, a i = 1)
    (hP : CircleInvertible Z hn N hN)
    (hs : N.Fits (planeMap (fun x _ => x) saddleFun ∘ Prod.snd) Cuts.saddleSlab) :
    InvVert C Z (N.cell _ ((contDiff_planeMap_cupFun_apply 0).comp contDiff_snd) _ hs) := by
  obtain ⟨i₀, ha⟩ := ha
  exact invVert_saddle_of_hyperboloids hC N hN ((hP.reflect hC ha).hyperInvertible hC ha)
    ((hP.swap hC ha).hyperInvertible hC ha) (isHalf_hyperStr_reflectStr ha hn N hN)
    (isHalf_hyperStr_swapStr ha hn N hN) hs

end FurtherTheorems.TorusCircles
