import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Int.Order.Units
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.SetTheory.Cardinal.Basic

/-!
# The inner product space of finitely supported real functions

For a type `ι` the finitely supported functions `ι → ℝ` form a real inner product space with
`⟪x, y⟫ = ∑ i, x i * y i`; for `ι = ℕ` it is the space `ℝ^∞` of countably infinite dimension.
This file gives the space, its diagonal sign operators and the isometries induced by injective
maps of the index type.

## Main definitions

* `EuclideanFinsupp ι`: the inner product space.
* `EuclideanFinsupp.diag s`: the linear isometric equivalence `x ↦ (i ↦ s i * x i)` of a family
  of signs `s : ι → ℤˣ`.
* `EuclideanFinsupp.reindex f`: the linear isometry `x ↦ x ∘ f⁻¹` of an injective map `f`.
-/

open scoped RealInnerProductSpace

/-- The finitely supported functions `ι → ℝ`, as a real inner product space with
`⟪x, y⟫ = ∑ i, x i * y i`. -/
def EuclideanFinsupp (ι : Type*) : Type _ := ι →₀ ℝ

namespace EuclideanFinsupp

variable {ι : Type*}

noncomputable instance : AddCommGroup (EuclideanFinsupp ι) :=
  inferInstanceAs (AddCommGroup (ι →₀ ℝ))

noncomputable instance : Module ℝ (EuclideanFinsupp ι) :=
  inferInstanceAs (Module ℝ (ι →₀ ℝ))

instance : FunLike (EuclideanFinsupp ι) ι ℝ :=
  inferInstanceAs (FunLike (ι →₀ ℝ) ι ℝ)

/-- The function that is `a` at `i` and `0` elsewhere. -/
noncomputable def single (i : ι) (a : ℝ) : EuclideanFinsupp ι :=
  Finsupp.single i a

/-- The sum `∑ i, x i * y i`. -/
noncomputable def dot (x y : EuclideanFinsupp ι) : ℝ :=
  Finsupp.sum (x : ι →₀ ℝ) fun i a => a * y i

theorem dot_eq_sum (x y : EuclideanFinsupp ι) (t : Finset ι)
    (h : (x : ι →₀ ℝ).support ⊆ t) : dot x y = ∑ i ∈ t, x i * y i :=
  Finsupp.sum_of_support_subset _ h _ fun _ _ => zero_mul _

theorem dot_comm (x y : EuclideanFinsupp ι) : dot x y = dot y x := by
  classical
  rw [dot_eq_sum x y _ Finset.subset_union_left, dot_eq_sum y x _ Finset.subset_union_right]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem sum_smul_aux (r : ℝ) (x y : ι →₀ ℝ) :
    (r • x).sum (fun i a => a * y i) = r * x.sum fun i a => a * y i := by
  rw [Finsupp.sum_smul_index' fun _ => zero_mul _, Finsupp.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by simp only [smul_eq_mul, mul_assoc]

private theorem sum_single_aux (i : ι) (a : ℝ) (y : ι →₀ ℝ) :
    (Finsupp.single i a).sum (fun j b => b * y j) = a * y i :=
  Finsupp.sum_single_index (zero_mul _)

noncomputable instance : InnerProductSpace.Core ℝ (EuclideanFinsupp ι) where
  inner x y := dot x y
  conj_inner_symm x y := dot_comm y x
  re_inner_nonneg x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  add_left x y z := Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _
  smul_left x y r := sum_smul_aux r x y
  definite x h := by
    have h' : ∑ i ∈ (x : ι →₀ ℝ).support, x i * x i = 0 := h
    rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _] at h'
    refine Finsupp.ext fun i => ?_
    by_contra hi
    exact hi (mul_self_eq_zero.1 (h' i (Finsupp.mem_support_iff.2 hi)))

noncomputable instance : NormedAddCommGroup (EuclideanFinsupp ι) :=
  InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)

noncomputable instance : InnerProductSpace ℝ (EuclideanFinsupp ι) :=
  InnerProductSpace.ofCore _

theorem inner_eq_sum (x y : EuclideanFinsupp ι) (t : Finset ι)
    (h : (x : ι →₀ ℝ).support ⊆ t) : ⟪x, y⟫ = ∑ i ∈ t, x i * y i :=
  dot_eq_sum x y t h

@[simp]
theorem single_apply_self (i : ι) (a : ℝ) : single i a i = a :=
  Finsupp.single_eq_same

theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (a : ℝ) : single i a j = 0 :=
  Finsupp.single_eq_of_ne h

theorem inner_single_left (i : ι) (a : ℝ) (y : EuclideanFinsupp ι) : ⟪single i a, y⟫ = a * y i :=
  sum_single_aux i a y

theorem norm_single_one (i : ι) : ‖(single i 1 : EuclideanFinsupp ι)‖ = 1 := by
  have h : ‖(single i 1 : EuclideanFinsupp ι)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_single_left, single_apply_self, one_mul]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

/-- The vectors `single i 1` are orthonormal. -/
theorem orthonormal_single : Orthonormal ℝ fun i : ι => (single i 1 : EuclideanFinsupp ι) := by
  classical
  refine orthonormal_iff_ite.2 fun i j => ?_
  rw [inner_single_left, one_mul]
  split_ifs with h
  · rw [h, single_apply_self]
  · exact single_apply_of_ne h 1

/-- Every finite-dimensional real inner product space has a linear isometry into the space of
finitely supported real sequences. -/
theorem nonempty_linearIsometry (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] : Nonempty (V →ₗᵢ[ℝ] EuclideanFinsupp ℕ) := by
  let b := stdOrthonormalBasis ℝ V
  let w : Fin (Module.finrank ℝ V) → EuclideanFinsupp ℕ := fun i => single (i : ℕ) 1
  have hb : Orthonormal ℝ b.toBasis := by
    rw [b.coe_toBasis]
    exact b.orthonormal
  refine ⟨(b.toBasis.constr ℝ w).isometryOfOrthonormal hb ?_⟩
  have h : b.toBasis.constr ℝ w ∘ b.toBasis = w :=
    funext fun i => Module.Basis.constr_basis _ _ _ i
  rw [h]
  exact orthonormal_single.comp _ Fin.val_injective

theorem single_ne_zero (i : ι) {a : ℝ} (h : a ≠ 0) : single i a ≠ 0 := fun h' =>
  h ((single_apply_self i a).symm.trans (congrArg (fun x : EuclideanFinsupp ι => x i) h'))

theorem single_smul (i : ι) (a b : ℝ) : single i (a * b) = a • single i b :=
  (Finsupp.smul_single a i b).symm

@[ext]
theorem ext {x y : EuclideanFinsupp ι} (h : ∀ i, x i = y i) : x = y :=
  Finsupp.ext h

@[simp]
theorem add_apply (x y : EuclideanFinsupp ι) (i : ι) : (x + y) i = x i + y i :=
  rfl

@[simp]
theorem smul_apply (r : ℝ) (x : EuclideanFinsupp ι) (i : ι) : (r • x) i = r * x i :=
  rfl

@[simp]
theorem zero_apply (i : ι) : (0 : EuclideanFinsupp ι) i = 0 :=
  rfl

@[simp]
theorem neg_apply (x : EuclideanFinsupp ι) (i : ι) : (-x) i = -x i :=
  rfl

/-- Two nonzero functions that vanish outside the same index are not orthogonal. -/
theorem inner_ne_zero_of_forall_ne {j : ι} {x y : EuclideanFinsupp ι} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx' : ∀ i, i ≠ j → x i = 0) (hy' : ∀ i, i ≠ j → y i = 0) : ⟪x, y⟫ ≠ 0 := by
  have hne : ∀ {z : EuclideanFinsupp ι}, z ≠ 0 → (∀ i, i ≠ j → z i = 0) → z j ≠ 0 :=
    fun {z} hz hz' h0 => hz (ext fun i => by
      by_cases hi : i = j
      · rw [hi, h0, zero_apply]
      · rw [hz' i hi, zero_apply])
  have hsupp : (x : ι →₀ ℝ).support ⊆ {j} := fun i hi => by
    by_contra hi'
    exact Finsupp.mem_support_iff.1 hi (hx' i fun h => hi' (Finset.mem_singleton.2 h))
  rw [inner_eq_sum _ _ _ hsupp, Finset.sum_singleton]
  exact mul_ne_zero (hne hx hx') (hne hy hy')

/-- An induction principle: a property of the zero function that is preserved by sums and holds
for the functions `single i a` holds for all finitely supported functions. -/
theorem induction {p : EuclideanFinsupp ι → Prop} (x : EuclideanFinsupp ι) (zero : p 0)
    (add : ∀ x y, p x → p y → p (x + y)) (single : ∀ i a, p (single i a)) : p x :=
  Finsupp.induction_linear (motive := p) x zero add single

/-- The space `ℝ^∞` of finitely supported real sequences has countably infinite dimension. -/
theorem rank_nat : Module.rank ℝ (EuclideanFinsupp ℕ) = Cardinal.aleph0 :=
  (rank_finsupp_self' (R := ℝ) (ι := ℕ)).trans Cardinal.mk_nat

/-! ### Diagonal sign operators -/

/-- The function `i ↦ s i * x i`, for a family of signs `s`. -/
noncomputable def diagFun (s : ι → ℤˣ) (x : EuclideanFinsupp ι) : EuclideanFinsupp ι :=
  Finsupp.onFinset (x : ι →₀ ℝ).support (fun i => ((s i : ℤ) : ℝ) * x i) fun _ hi =>
    Finsupp.mem_support_iff.2 fun h => hi (mul_eq_zero_of_right _ h)

@[simp]
theorem diagFun_apply (s : ι → ℤˣ) (x : EuclideanFinsupp ι) (i : ι) :
    diagFun s x i = ((s i : ℤ) : ℝ) * x i :=
  rfl

theorem sign_mul_sign (u : ℤˣ) : (((u : ℤ) : ℝ)) * ((u : ℤ) : ℝ) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]

theorem inner_diagFun (s : ι → ℤˣ) (x y : EuclideanFinsupp ι) :
    ⟪diagFun s x, diagFun s y⟫ = ⟪x, y⟫ := by
  have hs : (diagFun s x : ι →₀ ℝ).support ⊆ (x : ι →₀ ℝ).support :=
    Finsupp.support_onFinset_subset
  rw [inner_eq_sum _ _ _ hs, inner_eq_sum x y _ subset_rfl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagFun_apply, diagFun_apply, mul_mul_mul_comm, sign_mul_sign, one_mul]

/-- The linear isometric equivalence `x ↦ (i ↦ s i * x i)` of a family of signs `s`. -/
noncomputable def diag (s : ι → ℤˣ) : EuclideanFinsupp ι ≃ₗᵢ[ℝ] EuclideanFinsupp ι :=
  LinearEquiv.isometryOfInner
    { toFun := diagFun s
      invFun := diagFun s
      map_add' := fun x y => ext fun i => by
        simp only [diagFun_apply, add_apply, mul_add]
      map_smul' := fun r x => ext fun i => by
        simp only [diagFun_apply, smul_apply, RingHom.id_apply, mul_left_comm]
      left_inv := fun x => ext fun i => by
        simp only [diagFun_apply, ← mul_assoc, sign_mul_sign, one_mul]
      right_inv := fun x => ext fun i => by
        simp only [diagFun_apply, ← mul_assoc, sign_mul_sign, one_mul] }
    (inner_diagFun s)

@[simp]
theorem diag_apply (s : ι → ℤˣ) (x : EuclideanFinsupp ι) (i : ι) :
    diag s x i = ((s i : ℤ) : ℝ) * x i :=
  rfl

theorem diag_single (s : ι → ℤˣ) (i : ι) (a : ℝ) :
    diag s (single i a) = single i (((s i : ℤ) : ℝ) * a) := by
  classical
  refine ext fun j => ?_
  rw [diag_apply]
  by_cases h : j = i
  · subst h
    rw [single_apply_self, single_apply_self]
  · rw [single_apply_of_ne h, single_apply_of_ne h, mul_zero]

theorem diag_one : diag (1 : ι → ℤˣ) = LinearIsometryEquiv.refl ℝ (EuclideanFinsupp ι) :=
  LinearIsometryEquiv.ext fun x => ext fun i => by
    simp only [diag_apply, Pi.one_apply, Units.val_one, Int.cast_one, one_mul,
      LinearIsometryEquiv.coe_refl, id_eq]

theorem diag_mul (s t : ι → ℤˣ) : diag (s * t) = (diag t).trans (diag s) :=
  LinearIsometryEquiv.ext fun x => ext fun i => by
    simp only [diag_apply, Pi.mul_apply, Units.val_mul, Int.cast_mul, mul_assoc,
      LinearIsometryEquiv.coe_trans, Function.comp_apply]

/-- The diagonal action of a group `G` on `EuclideanFinsupp ι` through a family of characters
`χ i : G →* ℤˣ`: the element `g` multiplies the `i`-th coordinate by the sign `χ i g`. -/
noncomputable def diagAct {G : Type*} [Group G] (χ : ι → G →* ℤˣ) :
    G →* (EuclideanFinsupp ι ≃ₗᵢ[ℝ] EuclideanFinsupp ι) where
  toFun g := diag fun i => χ i g
  map_one' := by
    have h : (fun i => χ i 1) = (1 : ι → ℤˣ) := funext fun i => map_one (χ i)
    rw [h, diag_one]
    rfl
  map_mul' g h := by
    have h' : (fun i => χ i (g * h)) = (fun i => χ i g) * fun i => χ i h :=
      funext fun i => map_mul (χ i) g h
    rw [h', diag_mul]
    rfl

@[simp]
theorem diagAct_apply {G : Type*} [Group G] (χ : ι → G →* ℤˣ) (g : G)
    (x : EuclideanFinsupp ι) (i : ι) : diagAct χ g x i = ((χ i g : ℤ) : ℝ) * x i :=
  rfl

theorem diagAct_single {G : Type*} [Group G] (χ : ι → G →* ℤˣ) (g : G) (i : ι) (a : ℝ) :
    diagAct χ g (single i a) = single i (((χ i g : ℤ) : ℝ) * a) :=
  diag_single _ i a

/-- The diagonal action is continuous in the group element when the characters are. -/
theorem continuous_diagAct {G : Type*} [Group G] [TopologicalSpace G] (χ : ι → G →* ℤˣ)
    (hχ : ∀ i, Continuous (χ i)) (x : EuclideanFinsupp ι) :
    Continuous fun g => diagAct χ g x := by
  refine induction (p := fun x => Continuous fun g => diagAct χ g x) x ?_
    (fun x y hx hy => ?_) fun i a => ?_
  · simp only [map_zero]
    exact continuous_const
  · simp only [map_add]
    exact hx.add hy
  · simp only [diagAct_single, single_smul]
    exact ((continuous_of_discreteTopology (f := fun u : ℤˣ => ((u : ℤ) : ℝ))).comp
      (hχ i)).smul continuous_const

/-! ### Isometries induced by injective maps of the index type -/

/-- The linear map `x ↦ x ∘ f⁻¹`, extended by zero outside the range of `f`. -/
noncomputable def reindexLinear (f : ι → ι) : EuclideanFinsupp ι →ₗ[ℝ] EuclideanFinsupp ι :=
  Finsupp.lmapDomain ℝ ℝ f

theorem reindexLinear_single (f : ι → ι) (i : ι) (a : ℝ) :
    reindexLinear f (single i a) = single (f i) a :=
  Finsupp.mapDomain_single

theorem reindexLinear_apply {f : ι → ι} (hf : Function.Injective f) (x : EuclideanFinsupp ι)
    (i : ι) : reindexLinear f x (f i) = x i :=
  Finsupp.mapDomain_apply hf _ _

theorem reindexLinear_apply_of_notMem_range (f : ι → ι) (x : EuclideanFinsupp ι) {j : ι}
    (hj : j ∉ Set.range f) : reindexLinear f x j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ hj

theorem inner_reindexLinear {f : ι → ι} (hf : Function.Injective f) (x y : EuclideanFinsupp ι) :
    ⟪reindexLinear f x, reindexLinear f y⟫ = ⟪x, y⟫ := by
  refine induction (p := fun x => ⟪reindexLinear f x, reindexLinear f y⟫ = ⟪x, y⟫) x ?_
    (fun x x' hx hx' => ?_) fun i a => ?_
  · simp only [map_zero, inner_zero_left]
  · simp only [map_add, inner_add_left, hx, hx']
  · rw [reindexLinear_single, inner_single_left, inner_single_left, reindexLinear_apply hf]

/-- Two maps that send the supports of two functions to disjoint sets move the functions to
orthogonal functions. -/
theorem inner_reindexLinear_of_disjoint {f f' : ι → ι} (x y : EuclideanFinsupp ι)
    (h : ∀ i ∈ (x : ι →₀ ℝ).support, ∀ j ∈ (y : ι →₀ ℝ).support, f i ≠ f' j) :
    ⟪reindexLinear f x, reindexLinear f' y⟫ = 0 := by
  classical
  have hs : (reindexLinear f x : ι →₀ ℝ).support ⊆ (x : ι →₀ ℝ).support.image f :=
    Finsupp.mapDomain_support
  rw [inner_eq_sum _ _ _ hs]
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  have hmem : f i ∉ (reindexLinear f' y : ι →₀ ℝ).support := fun hmem => by
    have hs' : (reindexLinear f' y : ι →₀ ℝ).support ⊆ (y : ι →₀ ℝ).support.image f' :=
      Finsupp.mapDomain_support
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.1 (hs' hmem)
    exact h i hi j hj hji.symm
  rw [show reindexLinear f' y (f i) = 0 from Finsupp.notMem_support_iff.1 hmem, mul_zero]

/-- The linear isometry `x ↦ x ∘ f⁻¹` of an injective map `f` of the index type. -/
noncomputable def reindex (f : ι → ι) (hf : Function.Injective f) :
    EuclideanFinsupp ι →ₗᵢ[ℝ] EuclideanFinsupp ι :=
  (reindexLinear f).isometryOfInner (inner_reindexLinear hf)

/-- Reindexing commutes with the diagonal sign operators of a family of signs that is invariant
under the map. -/
theorem diag_reindexLinear (s : ι → ℤˣ) (f : ι → ι) (hs : ∀ i, s (f i) = s i)
    (x : EuclideanFinsupp ι) : diag s (reindexLinear f x) = reindexLinear f (diag s x) := by
  refine induction (p := fun x => diag s (reindexLinear f x) = reindexLinear f (diag s x)) x ?_
    (fun x x' hx hx' => ?_) fun i a => ?_
  · simp only [map_zero]
  · simp only [map_add, hx, hx']
  · rw [reindexLinear_single, diag_single, diag_single, reindexLinear_single, hs]

end EuclideanFinsupp
