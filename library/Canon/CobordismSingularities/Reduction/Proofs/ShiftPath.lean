import Canon.CobordismProgram.Retract.Proofs.Double.Homotopy
import Canon.CobordismSingularities.Reduction.Proofs.Move

/-!
# The straight path to a shift along an enumeration of coordinates

For a strictly increasing enumeration `e` of coordinates of `ℝ^∞` and a number `c`, the shift
along `e` puts `c` at the first enumerated coordinate, moves the value at each enumerated
coordinate to the next one and leaves the other coordinates alone.  The straight path from the
identity to this shift consists of affine maps that are injective at every time, keep the
coordinates outside the enumeration, carry a finite-dimensional coordinate subspace into one such
subspace, and keep the first enumerated coordinate positive when it is positive and `c` is.

A timed family of self-maps, natural in the maps of vertices, gives a homotopy between its values
at the times zero and one.

## Main definitions

* `CobordismSingularities.Reduction.enumShift e c`, `enumPath e t c`: the shift and the path.
* `CobordismSingularities.Reduction.enumCLM e r R t`: the linear part of the path from `ℝ^r` to
  `ℝ^R`.
* `CobordismSingularities.Reduction.enumTriple e w c`: the path on graph spaces, at the time of
  the weights `w`.
* `CobordismSingularities.Reduction.timedPairing`: the pairing with the interval of a timed
  family of maps.

## Main results

* `CobordismSingularities.Reduction.enumPath_injective`
* `CobordismSingularities.Reduction.extendZero_enumCLM_add`
* `CobordismSingularities.Reduction.exists_stableStrTuple_enumTriple`: a moved tuple is a tuple.
* `CobordismSingularities.Reduction.homotopyClass_eq_of_timed`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherBord Bundle
open CobordismProgram.Retract (interWeight)
open scoped ContDiff

noncomputable section

namespace CobordismSingularities.Reduction

variable {e : ℕ → ℕ} {t c : ℝ}

/-! ### The shift and the path -/

/-- The shift along the enumeration `e`: the value `c` is put at `e 0`, the value at `e i` is
moved to `e (i + 1)` and the coordinates outside the enumeration are kept. -/
def enumShift (e : ℕ → ℕ) (c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  Function.extend e (shiftInf c (v ∘ e)) v

/-- The point at time `t` of the straight path from the identity to the shift along `e`. -/
def enumPath (e : ℕ → ℕ) (t c : ℝ) (v : ℕ → ℝ) : ℕ → ℝ :=
  fun j => (1 - t) * v j + t * enumShift e c v j

/-- The shift at an enumerated coordinate. -/
theorem enumShift_apply (he : Function.Injective e) (v : ℕ → ℝ) (i : ℕ) :
    enumShift e c v (e i) = shiftInf c (v ∘ e) i :=
  he.extend_apply _ _ i

/-- The shift puts the constant at the first enumerated coordinate. -/
theorem enumShift_apply_zero (he : Function.Injective e) (v : ℕ → ℝ) :
    enumShift e c v (e 0) = c :=
  enumShift_apply he v 0

/-- The shift moves each enumerated coordinate to the next one. -/
theorem enumShift_apply_succ (he : Function.Injective e) (v : ℕ → ℝ) (i : ℕ) :
    enumShift e c v (e (i + 1)) = v (e i) :=
  enumShift_apply he v (i + 1)

/-- The shift keeps the coordinates outside the enumeration. -/
theorem enumShift_apply_of_notMem {j : ℕ} (hj : ∀ i, e i ≠ j) (v : ℕ → ℝ) :
    enumShift e c v j = v j :=
  Function.extend_apply' _ _ _ fun ⟨i, hi⟩ => hj i hi

/-- The shift with the constant `0` is additive. -/
theorem enumShift_add (he : Function.Injective e) (v u : ℕ → ℝ) :
    enumShift e c (v + u) = enumShift e c v + enumShift e 0 u := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    cases i <;>
      simp [enumShift_apply_zero he, enumShift_apply_succ he, Pi.add_apply]
  · rw [not_exists] at hj
    simp [enumShift_apply_of_notMem hj]

/-- The shift with the constant `0` is homogeneous. -/
theorem enumShift_smul (he : Function.Injective e) (a : ℝ) (v : ℕ → ℝ) :
    enumShift e 0 (a • v) = a • enumShift e 0 v := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    cases i <;>
      simp [enumShift_apply_zero he, enumShift_apply_succ he, Pi.smul_apply]
  · rw [not_exists] at hj
    simp [enumShift_apply_of_notMem hj]

/-- The path starts at the identity. -/
@[simp]
theorem enumPath_zero (c : ℝ) (v : ℕ → ℝ) : enumPath e 0 c v = v := by
  funext j
  simp [enumPath]

/-- The path ends at the shift. -/
@[simp]
theorem enumPath_one (c : ℝ) (v : ℕ → ℝ) : enumPath e 1 c v = enumShift e c v := by
  funext j
  simp [enumPath]

/-- The path keeps the coordinates outside the enumeration. -/
theorem enumPath_apply_of_notMem {j : ℕ} (hj : ∀ i, e i ≠ j) (t c : ℝ) (v : ℕ → ℝ) :
    enumPath e t c v j = v j := by
  rw [enumPath, enumShift_apply_of_notMem hj]
  ring

/-- The path at the first enumerated coordinate. -/
theorem enumPath_apply_zero (he : Function.Injective e) (t c : ℝ) (v : ℕ → ℝ) :
    enumPath e t c v (e 0) = (1 - t) * v (e 0) + t * c := by
  rw [enumPath, enumShift_apply_zero he]

/-- The path at the later enumerated coordinates. -/
theorem enumPath_apply_succ (he : Function.Injective e) (t c : ℝ) (v : ℕ → ℝ) (i : ℕ) :
    enumPath e t c v (e (i + 1)) = (1 - t) * v (e (i + 1)) + t * v (e i) := by
  rw [enumPath, enumShift_apply_succ he]

/-- The path is affine, its linear part being the path with the constant `0`. -/
theorem enumPath_add (he : Function.Injective e) (t c : ℝ) (v u : ℕ → ℝ) :
    enumPath e t c (v + u) = enumPath e t c v + enumPath e t 0 u := by
  funext j
  simp only [enumPath, enumShift_add he, Pi.add_apply]
  ring

/-- The path with the constant `0` is homogeneous. -/
theorem enumPath_smul (he : Function.Injective e) (t a : ℝ) (v : ℕ → ℝ) :
    enumPath e t 0 (a • v) = a • enumPath e t 0 v := by
  funext j
  simp only [enumPath, enumShift_smul he, Pi.smul_apply, smul_eq_mul]
  ring

/-- At every time the path is injective. -/
theorem enumPath_injective (he : Function.Injective e) (t c : ℝ) :
    Function.Injective (enumPath e t c) := by
  intro v v' h
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    by_cases ht : t = 1
    · subst ht
      have h1 := congrFun h (e (i + 1))
      simpa [enumShift_apply_succ he] using h1
    · induction i with
      | zero =>
        have h1 := congrFun h (e 0)
        rw [enumPath_apply_zero he, enumPath_apply_zero he] at h1
        exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm ht)) (by linarith)
      | succ i ih =>
        have h1 := congrFun h (e (i + 1))
        rw [enumPath_apply_succ he, enumPath_apply_succ he, ih] at h1
        exact mul_left_cancel₀ (sub_ne_zero.2 (Ne.symm ht)) (by linarith)
  · rw [not_exists] at hj
    have h1 := congrFun h j
    rwa [enumPath_apply_of_notMem hj, enumPath_apply_of_notMem hj] at h1

/-- In the unit interval of times a positive first enumerated coordinate stays positive, for a
positive constant. -/
theorem enumPath_apply_zero_pos (he : Function.Injective e) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hc : 0 < c) {v : ℕ → ℝ} (hv : 0 < v (e 0)) : 0 < enumPath e t c v (e 0) := by
  rw [enumPath_apply_zero he]
  rcases ht₀.eq_or_lt with rfl | ht
  · simpa using hv
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht₁) hv.le) (mul_pos ht hc)

/-- In the unit interval of times the path keeps bounds on the coordinates. -/
theorem abs_enumPath_le (he : Function.Injective e) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) {C : ℝ}
    (hc : |c| ≤ C) {v : ℕ → ℝ} (hv : ∀ j, |v j| ≤ C) (j : ℕ) : |enumPath e t c v j| ≤ C := by
  have hs : |enumShift e c v j| ≤ C := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      cases i with
      | zero => rwa [enumShift_apply_zero he]
      | succ i => rw [enumShift_apply_succ he]; exact hv _
    · rw [not_exists] at hj
      rw [enumShift_apply_of_notMem hj]
      exact hv j
  calc |enumPath e t c v j| ≤ |(1 - t) * v j| + |t * enumShift e c v j| := abs_add_le _ _
    _ ≤ (1 - t) * C + t * C := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 ht₁), abs_of_nonneg ht₀]
      exact add_le_add (mul_le_mul_of_nonneg_left (hv j) (sub_nonneg.2 ht₁))
        (mul_le_mul_of_nonneg_left hs ht₀)
    _ = C := by ring

/-! ### Finite dimensions -/

/-- A number of coordinates into which the path carries the first `r` ones. -/
def enumDim (e : ℕ → ℕ) (r : ℕ) : ℕ := max r (e r + 1)

/-- There are at least `r` of these coordinates. -/
theorem le_enumDim (e : ℕ → ℕ) (r : ℕ) : r ≤ enumDim e r := le_max_left _ _

/-- The path carries the sequences supported in the first `r` coordinates into those supported in
the first `R` ones, for `R` at least `enumDim e r`. -/
theorem enumPath_apply_of_le (he : StrictMono e) {r R : ℕ} (hR : enumDim e r ≤ R) (t c : ℝ)
    {v : ℕ → ℝ} (hv : ∀ j, r ≤ j → v j = 0) {j : ℕ} (hj : R ≤ j) : enumPath e t c v j = 0 := by
  have hrj : r ≤ j := (le_enumDim e r).trans (hR.trans hj)
  have hej : e r < j := lt_of_lt_of_le (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _))
    (hR.trans hj)
  rw [enumPath, hv j hrj, mul_zero, zero_add]
  by_cases h : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := h
    cases i with
    | zero => exact absurd hej (not_lt.2 (he.monotone (Nat.zero_le r)))
    | succ i =>
      rw [enumShift_apply_succ he.injective, hv _ (le_trans ?_ (he.le_apply (x := i))), mul_zero]
      have := he.lt_iff_lt.1 hej
      omega
  · rw [not_exists] at h
    rw [enumShift_apply_of_notMem h, hv j hrj, mul_zero]

/-- A sequence extended by zero vanishes beyond its length. -/
theorem extendZero_apply_of_le {r : ℕ} (v : Fin r → ℝ) {j : ℕ} (hj : r ≤ j) :
    extendZero r v j = 0 :=
  dif_neg (not_lt.2 hj)

/-- A sequence that vanishes beyond `R` is the extension by zero of its first `R` terms. -/
theorem extendZero_restrict {R : ℕ} {v : ℕ → ℝ} (hv : ∀ j, R ≤ j → v j = 0) :
    extendZero R (fun i => v i) = v := by
  funext j
  rcases lt_or_ge j R with h | h
  · simp [extendZero, h]
  · simp [extendZero, not_lt.2 h, hv j h]

/-- The linear part of the path at time `t`, from `ℝ^r` to `ℝ^R`. -/
def enumCLM (e : ℕ → ℕ) (he : Function.Injective e) (r R : ℕ) (t : ℝ) :
    (Fin r → ℝ) →L[ℝ] Fin R → ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v i => enumPath e t 0 (extendZero r v) i
      map_add' := fun v v' => by
        have h : extendZero r (v + v') = extendZero r v + extendZero r v' := by
          funext j
          rcases lt_or_ge j r with h | h <;> simp [extendZero, h, not_lt.2]
        funext i
        rw [h, enumPath_add he]
        rfl
      map_smul' := fun a v => by
        have h : extendZero r (a • v) = a • extendZero r v := by
          funext j
          rcases lt_or_ge j r with h | h <;> simp [extendZero, h, not_lt.2]
        funext i
        rw [h, enumPath_smul he]
        rfl }

/-- The translation part of the path at time `t`, in `ℝ^R`. -/
def enumOffset (e : ℕ → ℕ) (R : ℕ) (t c : ℝ) : Fin R → ℝ :=
  fun i => enumPath e t c 0 i

/-- The linear part in coordinates. -/
theorem enumCLM_apply (he : Function.Injective e) (r R : ℕ) (t : ℝ) (v : Fin r → ℝ) (i : Fin R) :
    enumCLM e he r R t v i = enumPath e t 0 (extendZero r v) i :=
  rfl

/-- In `ℝ^∞` the linear part is the path with the constant `0`. -/
theorem extendZero_enumCLM (he : StrictMono e) {r R : ℕ} (hR : enumDim e r ≤ R) (t : ℝ)
    (v : Fin r → ℝ) :
    extendZero R (enumCLM e he.injective r R t v) = enumPath e t 0 (extendZero r v) :=
  extendZero_restrict fun _ hj =>
    enumPath_apply_of_le he hR t 0 (fun _ => extendZero_apply_of_le v) hj

/-- In `ℝ^∞` the linear part followed by the translation is the path. -/
theorem extendZero_enumCLM_add (he : StrictMono e) {r R : ℕ} (hR : enumDim e r ≤ R) (t c : ℝ)
    (v : Fin r → ℝ) :
    extendZero R (enumCLM e he.injective r R t v + enumOffset e R t c) =
      enumPath e t c (extendZero r v) := by
  refine Eq.trans ?_ (extendZero_restrict fun _ hj =>
    enumPath_apply_of_le he hR t c (fun _ => extendZero_apply_of_le v) hj)
  congr 1
  funext i
  rw [Pi.add_apply, enumCLM_apply, enumOffset]
  conv_rhs => rw [← zero_add (extendZero r v), enumPath_add he.injective]
  exact add_comm _ _

/-- The linear part is injective. -/
theorem enumCLM_injective (he : StrictMono e) {r R : ℕ} (hR : enumDim e r ≤ R) (t : ℝ) :
    Function.Injective (enumCLM e he.injective r R t) := fun v v' h =>
  extendZero_injective r (enumPath_injective he.injective t 0 (by
    rw [← extendZero_enumCLM he hR, ← extendZero_enumCLM he hR, h]))

/-- The linear part depends affinely, so smoothly, on the time. -/
theorem enumCLM_eq (he : Function.Injective e) (r R : ℕ) (t : ℝ) :
    enumCLM e he r R t = (1 - t) • enumCLM e he r R 0 + t • enumCLM e he r R 1 := by
  ext v i
  simp only [add_apply, smul_apply, enumCLM_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    enumPath_zero, enumPath_one]
  rfl

/-- The linear part depends smoothly on the time. -/
theorem contDiff_enumCLM (he : Function.Injective e) (r R : ℕ) :
    ContDiff ℝ ∞ (enumCLM e he r R) := by
  rw [funext (enumCLM_eq he r R)]
  exact ((contDiff_const.sub contDiff_id).smul contDiff_const).add
    (contDiff_id.smul contDiff_const)

/-- The translation depends smoothly on the time. -/
theorem contDiff_enumOffset (e : ℕ → ℕ) (R : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ fun t => enumOffset e R t c := by
  refine contDiff_pi.2 fun i => ?_
  unfold enumOffset enumPath
  fun_prop

/-! ### The path on graph spaces -/

section Graph

variable {X : Type} {F : Type} {E : X → Type} {d l l' : ℕ}

/-- The path on the graph space at the time of the weights `w`: points are moved by the path,
vectors by its linear part. -/
def enumTriple (e : ℕ → ℕ) (w : Fin (l + 1) → ℝ) (c : ℝ) (z : GraphInf F E d l) :
    GraphInf F E d l :=
  (((enumPath e (ExtSimplex.stepTime w z.1.1.2.2) c z.1.1.1, z.1.1.2),
    (enumPath e (ExtSimplex.stepTime w z.1.1.2.2) 0 z.1.2.1, z.1.2.2)), z.2)

/-- It commutes with the maps of vertices. -/
theorem map_enumTriple (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (z : GraphInf F E d l') :
    GraphInf.map f (enumTriple e (w ∘ f) c z) = enumTriple e w c (GraphInf.map f z) := by
  simp [enumTriple, GraphInf.map, TotalInf.map, ExtSimplex.stepTime_map]

/-- The preimage of a moved graph under a map of vertices is the moved preimage. -/
theorem preimage_map_enumTriple (f : Fin (l' + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (G : Set (GraphInf F E d l)) :
    GraphInf.map f ⁻¹' (enumTriple e w c '' G) =
      enumTriple e (w ∘ f) c '' (GraphInf.map f ⁻¹' G) := by
  ext z
  constructor
  · rintro ⟨y, hy, hyz⟩
    let y' : GraphInf F E d l' := (((y.1.1.1, z.1.1.2), y.1.2), y.2)
    have h2 : y.1.1.2 = (z.1.1.2.1, ExtSimplex.map f z.1.1.2.2) :=
      congrArg (fun q : GraphInf F E d l => q.1.1.2) hyz
    have hy' : GraphInf.map f y' = y := Prod.ext (Prod.ext (Prod.ext rfl h2.symm) rfl) rfl
    refine ⟨y', show GraphInf.map f y' ∈ G from hy'.symm ▸ hy, ?_⟩
    have h : GraphInf.map f (enumTriple e (w ∘ f) c y') = GraphInf.map f z := by
      rw [map_enumTriple, hy', hyz]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) ?_) ?_
    · exact congrArg (fun q : GraphInf F E d l => q.1.1.1) h
    · exact congrArg (fun q : GraphInf F E d l => q.1.2) h
    · exact congrArg (fun q : GraphInf F E d l => q.2) h
  · rintro ⟨y, hy, rfl⟩
    exact ⟨GraphInf.map f y, hy, (map_enumTriple f w c y).symm⟩

/-- At the weights zero nothing moves. -/
theorem enumTriple_zero (c : ℝ) (z : GraphInf F E d l) :
    enumTriple e (fun _ : Fin (l + 1) => (0 : ℝ)) c z = z := by
  simp [enumTriple, ExtSimplex.stepTime_zero]

/-- At the weights one the point is shifted along the enumeration. -/
theorem enumTriple_one (c : ℝ) (z : GraphInf F E d l) :
    enumTriple e (fun _ : Fin (l + 1) => (1 : ℝ)) c z =
      (((enumShift e c z.1.1.1, z.1.1.2), (enumShift e 0 z.1.2.1, z.1.2.2)), z.2) := by
  simp [enumTriple, ExtSimplex.stepTime_one]

end Graph

section Tuples

variable {n d l m : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The tuple moved along the path at the time of the weights is a tuple. -/
theorem exists_stableStrTuple_enumTriple (he : StrictMono e) (w : Fin (l + 1) → ℝ) (c : ℝ)
    (p : StableStrTuple F E n d m k l) :
    ∃ p' : StableStrTuple F E n d m k l,
      p'.1.1 = p.1.1 ∧ ∀ β, p'.1.2 β = enumTriple e w c '' p.1.2 β := by
  refine exists_stableStrTuple_map p
    (fun y => (enumPath e (ExtSimplex.stepTime w y.2.2) c y.1, y.2)) (fun z => rfl) ?_
    fun r => ⟨r + enumDim e r, fun σ _ _ => ?_⟩
  · intro y _ y' _ h₀
    have h : ((enumPath e (ExtSimplex.stepTime w y.2.2) c y.1, y.2) : TotalInf d l) =
        (enumPath e (ExtSimplex.stepTime w y'.2.2) c y'.1, y'.2) := h₀
    have h2 : y.2 = y'.2 := (congrArg (fun z : TotalInf d l => z.2) h :)
    have h1 : enumPath e (ExtSimplex.stepTime w y.2.2) c y.1 =
        enumPath e (ExtSimplex.stepTime w y'.2.2) c y'.1 :=
      (congrArg (fun z : TotalInf d l => z.1) h :)
    rw [← h2] at h1
    exact Prod.ext (enumPath_injective he.injective _ _ h1) h2
  let T : (Fin d → ℝ) × (Fin (l + 1) → ℝ) → ℝ :=
    fun q => CobordismProgram.Retract.weightTime w q.2
  have hT : ContDiff ℝ ∞ T :=
    (CobordismProgram.Retract.contDiff_weightTime w).comp contDiff_snd
  have hTd : ∀ (q : (Fin d → ℝ) × (Fin (l + 1) → ℝ)) (v : Fin d → ℝ),
      fderiv ℝ T q (v, 0) = 0 := fun q v => by
    have hg := ((CobordismProgram.Retract.contDiff_weightTime w).differentiable (by simp)
      q.2).hasFDerivAt
    refine (congrArg (fun L => L (v, 0)) (hg.comp q hasFDerivAt_snd).fderiv).trans ?_
    simp
  let G : ℝ × (Fin r → ℝ) → Fin (enumDim e r) → ℝ := fun q =>
    enumCLM e he.injective r (enumDim e r) q.1 q.2 + enumOffset e (enumDim e r) q.1 c
  have hG : ContDiff ℝ ∞ G :=
    (((contDiff_enumCLM he.injective r _).comp contDiff_fst).clm_apply contDiff_snd).add
      ((contDiff_enumOffset e _ c).comp contDiff_fst)
  have hderiv : ∀ (x : Ambient r d l) (u : (Fin r → ℝ) × (Fin d → ℝ)),
      fderiv ℝ (fun y : Ambient r d l => G (T y.2, y.1)) x (u.1, u.2, 0) =
        enumCLM e he.injective r (enumDim e r) (T x.2) u.1 := by
    intro x u
    have h1 := ((hG.differentiable (by simp)) (T x.2, x.1)).hasFDerivAt.comp x
      ((((hT.differentiable (by simp)) x.2).hasFDerivAt.comp x hasFDerivAt_snd).prodMk
        hasFDerivAt_fst)
    refine (congrArg (fun L => L (u.1, u.2, 0)) h1.fderiv).trans ?_
    show fderiv ℝ G (T x.2, x.1) (fderiv ℝ T x.2 (u.2, 0), u.1) = _
    rw [hTd]
    have h2 := ((hG.differentiable (by simp)) (T x.2, x.1)).hasFDerivAt.comp x.1
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) (T x.2) x.1)
    have h3 : HasFDerivAt (G ∘ fun v => (T x.2, v))
        (enumCLM e he.injective r (enumDim e r) (T x.2)) x.1 :=
      ((enumCLM e he.injective r (enumDim e r) (T x.2)).hasFDerivAt (x := x.1)).add_const
        (enumOffset e (enumDim e r) (T x.2) c)
    exact congrArg (fun L => L u.1) (h2.unique h3)
  refine exists_strSimplex_affine σ
    (A := fun q => enumCLM e he.injective r (enumDim e r) (T q))
    ((contDiff_enumCLM he.injective r _).comp hT) (fun q => enumCLM_injective he le_rfl _)
    (b := fun q => enumOffset e (enumDim e r) (T q) c) ((contDiff_enumOffset e _ c).comp hT)
    ?_ ?_
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 σ.isBounded
    refine isBounded_iff_forall_norm_le.2 ⟨max (max C 0) |c|, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨ht₀, ht₁⟩ := CobordismProgram.Retract.weightTime_mem_Icc w x.2.2.1
    have hv : ∀ j, |extendZero r x.1 j| ≤ max (max C 0) |c| := fun j => by
      unfold extendZero
      split_ifs
      · exact ((norm_le_pi_norm _ _).trans (hC _ ⟨_, hx, rfl⟩)).trans
          ((le_max_left _ _).trans (le_max_left _ _))
      · simp
    refine (pi_norm_le_iff_of_nonneg (le_trans (abs_nonneg c) (le_max_right _ _))).2 fun i => ?_
    have h := congrFun (extendZero_enumCLM_add he (r := r) le_rfl
      (T (x.2.1, x.2.2.1)) c x.1) i
    simp only [extendZero, i.2, ↓reduceDIte, Fin.eta] at h
    rw [Real.norm_eq_abs]
    exact (congrArg (|·|) h).trans_le
      (abs_enumPath_le he.injective ht₀ ht₁ (le_max_right _ _) hv i)
  · intro x _ u _ v
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl)) rfl
    · exact (extendZero_enumCLM_add he le_rfl (T (x.2.1, x.2.2.1)) c x.1).symm
    · refine ((extendZero_enumCLM he le_rfl (T (x.2.1, x.2.2.1)) u.1).symm).trans ?_
      exact congrArg _ (hderiv x.toAmbient u).symm

end Tuples

/-! ### Homotopies from timed families -/

variable {X Y : SSet.{0}}

/-- The pairing with the interval of a family of maps depending on weights at the vertices,
natural in the maps of vertices. -/
def timedPairing (T : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hT : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map f (T L w x) = T L' (w ∘ f.unop.toOrderHom) (X.map f x)) :
    X ⊗ (Δ[1] : SSet.{0}) ⟶ Y where
  app L := TypeCat.ofHom fun p => T L (interWeight p.2) p.1
  naturality L L' f := by
    ext p : 3
    exact (hT f (interWeight p.2) p.1).symm

/-- Such a family, natural at its ends, gives a homotopy between its values at the weights zero
and at the weights one. -/
def timedHomotopy (T : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hT : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map f (T L w x) = T L' (w ∘ f.unop.toOrderHom) (X.map f x))
    {f₀ f₁ : X ⟶ Y} (h₀ : ∀ L x, T L (fun _ => 0) x = f₀.app L x)
    (h₁ : ∀ L x, T L (fun _ => 1) x = f₁.app L x) : SSet.Homotopy f₀ f₁ where
  h := timedPairing T hT
  h₀ := by
    ext L x
    have hw : interWeight (SSet.ι₀.app L x).2 = fun _ => 0 := funext fun _ => Nat.cast_zero
    exact (congrArg (T L · x) hw).trans (h₀ L x)
  h₁ := by
    ext L x
    have hw : interWeight (SSet.ι₁.app L x).2 = fun _ => 1 := funext fun _ => Nat.cast_one
    exact (congrArg (T L · x) hw).trans (h₁ L x)
  rel := by
    ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- The values of a timed family at the weights zero and at the weights one are homotopic. -/
theorem homotopyClass_eq_of_timed
    (T : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → Y.obj L)
    (hT : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      Y.map f (T L w x) = T L' (w ∘ f.unop.toOrderHom) (X.map f x))
    {f₀ f₁ : X ⟶ Y} (h₀ : ∀ L x, T L (fun _ => 0) x = f₀.app L x)
    (h₁ : ∀ L x, T L (fun _ => 1) x = f₁.app L x) :
    HomotopyClass.mk f₀ = HomotopyClass.mk f₁ :=
  Quot.sound ⟨timedHomotopy T hT h₀ h₁⟩

/-- A map with an inverse up to two timed families is a weak equivalence. -/
theorem isWeakEquivalence_of_timed (f : X ⟶ Y) (g : Y ⟶ X)
    (T : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → X.obj L → X.obj L)
    (hT : ∀ {L L' : SimplexCategoryᵒᵖ} (q : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (x : X.obj L),
      X.map q (T L w x) = T L' (w ∘ q.unop.toOrderHom) (X.map q x))
    (hT₀ : ∀ L x, T L (fun _ => 0) x = x)
    (hT₁ : ∀ L x, T L (fun _ => 1) x = (f ≫ g).app L x)
    (U : ∀ L : SimplexCategoryᵒᵖ, (Fin (L.unop.len + 1) → ℝ) → Y.obj L → Y.obj L)
    (hU : ∀ {L L' : SimplexCategoryᵒᵖ} (q : L ⟶ L') (w : Fin (L.unop.len + 1) → ℝ) (y : Y.obj L),
      Y.map q (U L w y) = U L' (w ∘ q.unop.toOrderHom) (Y.map q y))
    (hU₀ : ∀ L y, U L (fun _ => 0) y = y)
    (hU₁ : ∀ L y, U L (fun _ => 1) y = (g ≫ f).app L y) :
    IsWeakEquivalence f :=
  isWeakEquivalence_of_homotopyInverse f g
    (homotopyClass_eq_of_timed T hT (f₀ := 𝟙 X) hT₀ hT₁).symm
    (homotopyClass_eq_of_timed U hU (f₀ := 𝟙 Y) hU₀ hU₁).symm

end CobordismSingularities.Reduction
