/-
A net of functions on sets of interior points.
-/
import Canon.ConformalNet.Net
import Canon.Lemmas.VonNeumann.Diagonal
import Canon.Lemmas.VonNeumann.NormalMap

/-!
# The subset net

An interval gets the bounded functions on the sets of its interior points, as diagonal operators;
an embedding acts by pulling sets back. The algebra of a double interval then holds two independent
copies of that of an interval, while all intervals see the empty and the full set.

## Main definitions

* `ConformalNet.SubsetNet.value`: evaluation at a set.
* `ConformalNet.SubsetNet.pullback`: the map of functions of a map of index types.
* `ConformalNet.SubsetNet.net`: the net.
-/

open VonNeumannAlgebra Filter Topology
open scoped InnerProductSpace

noncomputable section

namespace ConformalNet.SubsetNet

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

section Diagonal

variable {ι κ μ : Type} [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

/-- The bounded functions on an index type, as diagonal operators. -/
def alg (ι : Type) [DecidableEq ι] : VonNeumannAlgCat.{0} :=
  { space := lp (fun _ : ι => ℂ) 2, alg := DiagonalOperators.diagonal ι }

/-- The operator of an element. -/
def toOp (x : (alg ι).Elements) : lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 := x.1

/-- The value at an index. -/
def entry (x : (alg ι).Elements) (k : ι) : ℂ := toOp x (lp.single 2 k (1 : ℂ)) k

/-- An element multiplies a coordinate vector by its value. -/
theorem toOp_single (x : (alg ι).Elements) (k : ι) :
    toOp x (lp.single 2 k (1 : ℂ)) = entry x k • (lp.single 2 k (1 : ℂ)) := by
  obtain ⟨f, hf⟩ := DiagonalOperators.mem_diagonal_iff.1 x.2
  have h : toOp x (lp.single 2 k (1 : ℂ)) = f k • (lp.single 2 k (1 : ℂ)) := hf k
  rw [entry, h]
  congr 1
  simp

/-- Elements with the same values are equal. -/
theorem ext_entry {x y : (alg ι).Elements} (h : ∀ k, entry x k = entry y k) : x = y :=
  Subtype.ext <| DiagonalOperators.ext_single fun k =>
    (toOp_single x k).trans ((congrArg (· • _) (h k)).trans (toOp_single y k).symm)

/-- A value is bounded by the norm. -/
theorem norm_entry_le (x : (alg ι).Elements) (k : ι) : ‖entry x k‖ ≤ ‖toOp x‖ := by
  have h := (toOp x).le_opNorm (lp.single 2 k (1 : ℂ))
  rw [toOp_single, norm_smul, DiagonalOperators.norm_single_one, mul_one, mul_one] at h
  exact h

/-- Evaluation at an index, a homomorphism. -/
def value (k : ι) : (alg ι).Elements →⋆ₐ[ℂ] ℂ where
  toFun x := entry x k
  map_one' := by
    show (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) k = 1
    simp
  map_mul' x y := by
    have h : toOp x (toOp y (lp.single 2 k (1 : ℂ))) =
        (entry x k * entry y k) • (lp.single 2 k (1 : ℂ)) := by
      rw [toOp_single, map_smul, toOp_single, smul_smul, mul_comm]
    show toOp x (toOp y (lp.single 2 k (1 : ℂ))) k = _
    rw [h]
    simp
  map_zero' := rfl
  map_add' x y := rfl
  commutes' c := by
    show (algebraMap ℂ (lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2) c)
      (lp.single 2 k (1 : ℂ)) k = c
    simp [Algebra.algebraMap_eq_smul_one]
  map_star' x := by
    show entry (star x) k = star (entry x k)
    have hs : toOp (star x) = ContinuousLinearMap.adjoint (toOp x) := rfl
    rw [entry, entry, ← DiagonalOperators.inner_single_apply (toOp (star x)) k, hs,
      ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
      DiagonalOperators.inner_single_apply]
    rfl

/-- The values converge along nets that converge weakly. -/
theorem tendsto_value (k : ι) (x : (alg ι).Elements) :
    Tendsto (value k) (comap toWOT (𝓝 (toWOT x))) (𝓝 (value k x)) := by
  have h := (ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    (tendsto_comap (f := (toWOT : (alg ι).Elements → (alg ι).space →WOT[ℂ] (alg ι).space))
      (x := 𝓝 (toWOT x)))) (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) (lp.single 2 k (1 : ℂ))
  have he : ∀ y : (alg ι).Elements,
      ⟪(lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2), toOp y (lp.single 2 k (1 : ℂ))⟫_ℂ =
        value k y := fun y => DiagonalOperators.inner_single_apply (toOp y) k
  exact (tendsto_congr he).1 ((congrArg 𝓝 (he x)) ▸ h)

/-- A bounded family of numbers gives a diagonal operator. -/
theorem exists_element (c : ι → ℂ) (C : ℝ) (hc : ∀ k, ‖c k‖ ≤ C) :
    ∃ x : (alg ι).Elements, (∀ k, entry x k = c k) ∧ ∀ v, ‖toOp x v‖ ≤ |C| * ‖v‖ := by
  have hcv : ∀ (v : lp (fun _ : ι => ℂ) 2) k, ‖c k * v k‖ ≤ |C| * ‖v k‖ := fun v k => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ((hc k).trans (le_abs_self C)) (norm_nonneg _)
  have hmem : ∀ v : lp (fun _ : ι => ℂ) 2, Memℓp (fun k => c k * v k) 2 := fun v =>
    Memℓp.mono' (g := fun k => |C| * ‖v k‖) ((lp.memℓp v).norm.const_smul |C|) fun k =>
      (hcv v k).trans (le_abs_self _)
  let L : lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 :=
    { toFun := fun v => ⟨fun k => c k * v k, hmem v⟩
      map_add' := fun v w => lp.ext (funext fun k => mul_add (c k) (v k) (w k))
      map_smul' := fun a v => lp.ext (funext fun k => mul_left_comm (c k) a (v k)) }
  have hL : ∀ v, ‖L v‖ ≤ |C| * ‖v‖ := fun v =>
    lp.norm_le_of_forall_sum_le (by norm_num) (by positivity) fun s => by
      simp only [ENNReal.toReal_ofNat, Real.rpow_two, mul_pow]
      refine (Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hcv v k) 2).trans ?_
      simp only [mul_pow, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simpa using lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) v s
  let T := L.mkContinuous |C| hL
  have hT : ∀ k, T (lp.single 2 k (1 : ℂ)) = c k • (lp.single 2 k (1 : ℂ)) := fun k => by
    refine lp.ext (funext fun j => ?_)
    show c j * (lp.single 2 k (1 : ℂ) : lp (fun _ : ι => ℂ) 2) j = _
    by_cases h : j = k
    · subst h
      simp
    · simp [Pi.single_apply, h]
  refine ⟨⟨T, DiagonalOperators.mem_diagonal_iff.2 ⟨c, hT⟩⟩, fun k => ?_, hL⟩
  show T (lp.single 2 k (1 : ℂ)) k = c k
  rw [hT]
  simp

/-- Pulling a function back along a map of index types. -/
theorem exists_pullback (r : κ → ι) (x : (alg ι).Elements) :
    ∃ y : (alg κ).Elements, (∀ k, entry y k = entry x (r k)) ∧ ‖toOp y‖ ≤ ‖toOp x‖ := by
  obtain ⟨y, hy, hb⟩ := exists_element (fun k => entry x (r k)) ‖toOp x‖
    fun k => norm_entry_le x (r k)
  refine ⟨y, hy, (toOp y).opNorm_le_bound (norm_nonneg _) fun v => ?_⟩
  simpa using hb v

/-- The map of functions of a map of index types. -/
def pullback (r : κ → ι) : (alg ι).Elements →ₗ[ℂ] (alg κ).Elements where
  toFun x := (exists_pullback r x).choose
  map_add' x y := ext_entry fun k => by
    rw [(exists_pullback r (x + y)).choose_spec.1]
    show _ = value k (_ + _)
    rw [map_add]
    exact (map_add (value (r k)) x y).trans (congrArg₂ (· + ·)
      ((exists_pullback r x).choose_spec.1 k).symm ((exists_pullback r y).choose_spec.1 k).symm)
  map_smul' a x := ext_entry fun k => by
    rw [(exists_pullback r (a • x)).choose_spec.1]
    show _ = value k (a • _)
    rw [map_smul]
    exact (map_smul (value (r k)) a x).trans
      (congrArg (a • ·) ((exists_pullback r x).choose_spec.1 k).symm)

/-- The values of a pulled back function. -/
theorem value_pullback (r : κ → ι) (x : (alg ι).Elements) (k : κ) :
    value k (pullback r x) = value (r k) x :=
  (exists_pullback r x).choose_spec.1 k

/-- Pulling back preserves the unit. -/
theorem pullback_one (r : κ → ι) : pullback r (1 : (alg ι).Elements) = 1 :=
  ext_entry fun k => (value_pullback r 1 k).trans
    ((map_one (value (r k))).trans (map_one (value k)).symm)

/-- Pulling back preserves products. -/
theorem pullback_mul (r : κ → ι) (x y : (alg ι).Elements) :
    pullback r (x * y) = pullback r x * pullback r y :=
  ext_entry fun k => (value_pullback r (x * y) k).trans ((map_mul (value (r k)) x y).trans
    ((congrArg₂ (· * ·) (value_pullback r x k) (value_pullback r y k)).symm.trans
      (map_mul (value k) _ _).symm))

/-- Pulling back preserves adjoints. -/
theorem pullback_star (r : κ → ι) (x : (alg ι).Elements) :
    pullback r (star x) = star (pullback r x) :=
  ext_entry fun k => (value_pullback r (star x) k).trans ((map_star (value (r k)) x).trans
    ((congrArg star (value_pullback r x k)).symm.trans (map_star (value k) _).symm))

/-- Pulling back along a composite. -/
theorem pullback_pullback (r : κ → ι) (s : μ → κ) (x : (alg ι).Elements) :
    pullback s (pullback r x) = pullback (r ∘ s) x :=
  ext_entry fun k => (value_pullback s _ k).trans
    ((value_pullback r x _).trans (value_pullback (r ∘ s) x k).symm)

/-- Pulling back along the identity. -/
theorem pullback_id (x : (alg ι).Elements) : pullback id x = x :=
  ext_entry fun k => value_pullback id x k

/-- Pulling back along a surjection is injective. -/
theorem pullback_injective {r : κ → ι} (hr : Function.Surjective r) :
    Function.Injective (pullback r) := fun x y h => ext_entry fun i => by
  obtain ⟨k, rfl⟩ := hr i
  exact (value_pullback r x k).symm.trans
    ((congrArg (value k) h).trans (value_pullback r y k))

/-- Pulling back is normal. -/
theorem isNormalMap_pullback (r : κ → ι) :
    IsNormalMap fun x => ((pullback r x : (alg κ).Elements) : (alg κ).space →L[ℂ] (alg κ).space) := by
  have hdense : Dense (Submodule.span ℂ (Set.range fun k : κ =>
      (lp.single 2 k (1 : ℂ) : lp (fun _ : κ => ℂ) 2)) : Set (lp (fun _ : κ => ℂ) 2)) := fun v => by
    refine mem_closure_of_tendsto (lp.hasSum_single (p := 2) (by norm_num) v)
      (Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => ?_)
    have h : (lp.single 2 k (v k) : lp (fun _ : κ => ℂ) 2) = v k • lp.single 2 k (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    exact h ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  refine isNormalMap_of_dense (fun x => ((pullback r x : (alg κ).Elements) : (alg κ).space →L[ℂ]
    (alg κ).space)) (fun x => (exists_pullback r x).choose_spec.2) hdense ?_
  rintro x - _ ⟨k, rfl⟩ _ ⟨j, rfl⟩
  have he : ∀ y : (alg ι).Elements,
      ⟪(lp.single 2 j (1 : ℂ) : lp (fun _ : κ => ℂ) 2),
        toOp (pullback r y) (lp.single 2 k (1 : ℂ))⟫_ℂ =
      value (r k) y * ⟪(lp.single 2 j (1 : ℂ) : lp (fun _ : κ => ℂ) 2), lp.single 2 k (1 : ℂ)⟫_ℂ :=
    fun y => by rw [toOp_single, inner_smul_right, ← value_pullback r y k]; rfl
  refine (tendsto_congr he).2 ?_
  refine (congrArg 𝓝 (he x)).symm ▸ ?_
  exact ((tendsto_value (r k) x).mono_left inf_le_left).mul_const _

end Diagonal

/-- An interior point of an interval. -/
abbrev Point (K : Interval) : Type := Set.Ioo K.lo K.hi

/-- The sets of interior points. -/
def Index (K : Interval) : Type := Set (Point K)

instance (K : Interval) : DecidableEq (Index K) := Classical.decEq _

/-- An embedding sends interior points to interior points. -/
theorem apply_mem {I J : Interval} (f : Interval.Emb I J) (x : Point I) :
    (f ⟨x.1, x.2.1.le, x.2.2.le⟩ : ℝ) ∈ Set.Ioo J.lo J.hi := by
  have hl : (⟨I.lo, I.lo_mem⟩ : I.carrier) < ⟨x.1, x.2.1.le, x.2.2.le⟩ := x.2.1
  have hr : (⟨x.1, x.2.1.le, x.2.2.le⟩ : I.carrier) < ⟨I.hi, I.hi_mem⟩ := x.2.2
  rcases f.isPreserving_or_strictAnti with h | h
  · exact ⟨(f _).2.1.trans_lt (h hl), lt_of_lt_of_le (h hr) (f _).2.2⟩
  · exact ⟨(f _).2.1.trans_lt (h hr), lt_of_lt_of_le (h hl) (f _).2.2⟩

/-- The map of interior points. -/
def point {I J : Interval} (f : Interval.Emb I J) (x : Point I) : Point J :=
  ⟨f ⟨x.1, x.2.1.le, x.2.2.le⟩, apply_mem f x⟩

/-- It is injective. -/
theorem point_injective {I J : Interval} (f : Interval.Emb I J) :
    Function.Injective (point f) := fun x y h => by
  have hf : Function.Injective f.toFun :=
    f.isPreserving_or_strictAnti.elim (fun h => h.injective) fun h => h.injective
  have h' : f ⟨x.1, x.2.1.le, x.2.2.le⟩ = f ⟨y.1, y.2.1.le, y.2.2.le⟩ :=
    Subtype.ext (congrArg (fun p : Point J => (p : ℝ)) h)
  exact Subtype.ext (congrArg (fun p : I.carrier => (p : ℝ)) (hf h'))

/-- Pulling sets back along an embedding. -/
def preimage {I J : Interval} (f : Interval.Emb I J) (s : Index J) : Index I :=
  (point f ⁻¹' (s : Set (Point J)) : Set (Point I))

/-- Every set is pulled back from its image. -/
theorem preimage_surjective {I J : Interval} (f : Interval.Emb I J) :
    Function.Surjective (preimage f) := fun s =>
  ⟨(point f '' (s : Set (Point I)) : Set (Point J)), (point_injective f).preimage_image _⟩

/-- The net of functions on sets of interior points. -/
def net : Net where
  alg K := alg (Index K)
  map f := pullback (preimage f)
  map_one _ := pullback_one _
  map_star _ := pullback_star _
  map_mul _ _ := pullback_mul _
  map_mul_rev _ _ x y :=
    (congrArg _ (Subtype.ext (DiagonalOperators.mul_comm_of_mem_diagonal x.2 y.2))).trans
      (pullback_mul _ y x)
  map_normal _ := isNormalMap_pullback _
  map_injective f := pullback_injective (preimage_surjective f)
  map_id _ x := pullback_id x
  map_comp g f x := (pullback_pullback (preimage f) (preimage g) x).symm

end ConformalNet.SubsetNet

end
