/-
Tensor products of expectations with finite quasi-bases.
-/
import Canon.Lemmas.Subfactor.QuasiBasisNormalMap
import Canon.Lemmas.Subfactor.ExpectationLinearMap
import Canon.Lemmas.VonNeumann.SpatialTensor.Slice
import Canon.Lemmas.VonNeumann.AdjunctionExpectation

/-!
# Tensor products of expectations with finite quasi-bases

An expectation `E` of `M` onto `N` with a finite quasi-basis `b` is `V⋆ π V`: the matrix
`E (b i⋆ x b j)` represents `M` on the range of its value at one, and `V` has the components
`E (b j⋆)`; moreover `V` intertwines the elements of `N`. So the normal map
`(V₁ ⊗ V₂)⋆ (π₁ ⊗ π₂) (V₁ ⊗ V₂)` is an expectation of `M₁ ⊗̄ M₂` onto `N₁ ⊗̄ N₂`, and the products
`b i ⊗ c j` are a quasi-basis for it.

## Main results

* `FieldTheoryResults.ConformalNets.exists_dilation`: the representation and the isometry.
* `FieldTheoryResults.ConformalNets.exists_tensor_quasiBasis`: the expectation of a tensor product.
-/

universe u

open Filter Topology VonNeumannAlgebra Subfactor
open scoped InnerProductSpace

noncomputable section

namespace FieldTheoryResults.ConformalNets

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {n : ℕ} {b : Fin n → H →L[ℂ] H}

/-- The operator on `n` copies of `H` with the given matrix of operators. -/
def matrixCLM (A : Fin n → Fin n → H →L[ℂ] H) :
    PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin n => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ j, A i j ∘L ContinuousLinearMap.proj j ∘L
      (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin n => H).toContinuousLinearMap

omit [CompleteSpace H] in
/-- The entries of the value of a matrix of operators. -/
@[simp] theorem matrixCLM_apply (A : Fin n → Fin n → H →L[ℂ] H)
    (z : PiLp 2 fun _ : Fin n => H) (i : Fin n) : matrixCLM A z i = ∑ j, A i j (z j) := by
  simp [matrixCLM]

/-- The column with the given operators as entries. -/
def columnCLM (A : Fin n → H →L[ℂ] H) : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin n => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi A

omit [CompleteSpace H] in
/-- The entries of the value of a column of operators. -/
@[simp] theorem columnCLM_apply (A : Fin n → H →L[ℂ] H) (v : H) (i : Fin n) :
    columnCLM A v i = A i v := by
  simp [columnCLM]

/-- Products of the matrices `E (b i⋆ x b j)` follow products of the elements. -/
theorem sum_expectation_mul (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b)
    {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M) (i j : Fin n) :
    ∑ k, E (star (b i) * x * b k) * E (star (b k) * y * b j) = E (star (b i) * x * y * b j) := by
  have hm : ∀ k, star (b i) * x * b k ∈ M := fun k =>
    mul_mem (mul_mem (star_mem (hb.mem i)) hx) (hb.mem k)
  have hn : ∀ k, E (star (b k) * y * b j) ∈ N := fun k =>
    hE.map_mem (mul_mem (mul_mem (star_mem (hb.mem k)) hy) (hb.mem j))
  have hyb : y * b j ∈ M := mul_mem hy (hb.mem j)
  calc ∑ k, E (star (b i) * x * b k) * E (star (b k) * y * b j)
      = ∑ k, E (star (b i) * x * b k * E (star (b k) * y * b j)) :=
        Finset.sum_congr rfl fun k _ => (hE.map_mul_right (hm k) (hn k)).symm
    _ = E (∑ k, star (b i) * x * (b k * E (star (b k) * (y * b j)))) := by
        rw [hE.map_sum _ fun k _ => mul_mem (mul_mem (star_mem (hb.mem i)) hx)
          (mul_mem (hb.mem k) (hE.map_mem' (mul_mem (star_mem (hb.mem k)) hyb)))]
        simp only [mul_assoc]
    _ = E (star (b i) * x * y * b j) := by
        rw [← Finset.mul_sum, hb.expansion hyb]
        simp only [mul_assoc]

/-- A quasi-basis expands the unit. -/
theorem sum_mul_expectation_star (hb : IsQuasiBasis M E b) :
    ∑ j, b j * E (star (b j)) = 1 := by
  simpa using hb.expansion (one_mem M)

/-- **An expectation with a finite quasi-basis is `V⋆ π V`**, with `V` intertwining the elements
of the subalgebra. -/
theorem exists_dilation (hE : IsExpectation N M E) (hb : IsQuasiBasis M E b) :
    ∃ (L : Submodule ℂ (PiLp 2 fun _ : Fin n => H)) (_ : CompleteSpace L)
      (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (V : H →L[ℂ] L),
      IsNormalMap (fun x => π x) ∧ ‖V‖ ≤ 1 ∧
        (∀ x : M.toStarSubalgebra,
          E (x : H →L[ℂ] H) = ContinuousLinearMap.adjoint V ∘L π x ∘L V) ∧
        ∀ a : M.toStarSubalgebra, (a : H →L[ℂ] H) ∈ N → π a ∘L V = V ∘L (a : H →L[ℂ] H) := by
  let Θ : M.toStarSubalgebra →
      (PiLp 2 (fun _ : Fin n => H) →L[ℂ] PiLp 2 (fun _ : Fin n => H)) := fun x =>
    matrixCLM fun i j => E (star (b i) * x * b j)
  have hmem : ∀ (x : M.toStarSubalgebra) i j, star (b i) * x * b j ∈ M := fun x i j =>
    mul_mem (mul_mem (star_mem (hb.mem i)) x.2) (hb.mem j)
  have hΘmul : ∀ x y, Θ (x * y) = Θ x * Θ y := fun x y => by
    refine ContinuousLinearMap.ext fun z => PiLp.ext fun i => ?_
    rw [mul_apply_eq_comp]
    simp only [Θ, matrixCLM_apply, map_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show star (b i) * ((x * y : M.toStarSubalgebra) : H →L[ℂ] H) * b j =
      star (b i) * x * y * b j from by simp [mul_assoc],
      ← sum_expectation_mul hE hb x.2 y.2 i j]
    simp only [sum_apply, mul_apply_eq_comp]
  have hΘadd : ∀ x y, Θ (x + y) = Θ x + Θ y := fun x y => by
    refine ContinuousLinearMap.ext fun z => PiLp.ext fun i => ?_
    rw [add_apply, PiLp.add_apply]
    simp only [Θ, matrixCLM_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_apply, ← hE.map_add (hmem x i j) (hmem y i j)]
    simp [mul_add, add_mul]
  have hΘsmul : ∀ (c : ℂ) x, Θ (c • x) = c • Θ x := fun c x => by
    refine ContinuousLinearMap.ext fun z => PiLp.ext fun i => ?_
    rw [smul_apply, PiLp.smul_apply]
    simp only [Θ, matrixCLM_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_apply, ← hE.map_smul c (hmem x i j)]
    simp
  have hΘstar : ∀ x, Θ (star x) = star (Θ x) := fun x => by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
    intro u w
    simp only [Θ, PiLp.inner_apply, matrixCLM_apply, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show star (b j) * ((star x : M.toStarSubalgebra) : H →L[ℂ] H) * b i =
      star (star (b i) * x * b j) from by simp [mul_assoc], hE.map_star (hmem x i j),
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  let L : Submodule ℂ (PiLp 2 fun _ : Fin n => H) := LinearMap.ker (1 - Θ 1).toLinearMap
  have hL : CompleteSpace L :=
    ((1 - Θ 1).isClosed_ker).completeSpace_coe
  have hfix : ∀ z : L, Θ 1 z.1 = z.1 := fun z =>
    (sub_eq_zero.1 (LinearMap.mem_ker.1 z.2)).symm
  have hin : ∀ x w, Θ x w ∈ L := fun x w => LinearMap.mem_ker.2 <| by
    show Θ x w - Θ 1 (Θ x w) = 0
    rw [← mul_apply_eq_comp, ← hΘmul, one_mul, sub_self]
  let π₀ : M.toStarSubalgebra → (L →L[ℂ] L) := fun x =>
    (Θ x ∘L L.subtypeL).codRestrict L fun z => hin x z.1
  have hval : ∀ x (z : L), (π₀ x z).1 = Θ x z.1 := fun x z => rfl
  let π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L) :=
    { toFun := π₀
      map_one' := ContinuousLinearMap.ext fun z => Subtype.ext ((hval 1 z).trans (hfix z))
      map_mul' := fun x y => ContinuousLinearMap.ext fun z => Subtype.ext <| by
        rw [mul_apply_eq_comp, hval, hval, hval, hΘmul, mul_apply_eq_comp]
      map_zero' := ContinuousLinearMap.ext fun z => Subtype.ext <| by
        rw [hval, ← zero_smul ℂ (1 : M.toStarSubalgebra), hΘsmul, smul_apply]
        simp
      map_add' := fun x y => ContinuousLinearMap.ext fun z => Subtype.ext <| by
        rw [hval, hΘadd]
        rfl
      commutes' := fun c => ContinuousLinearMap.ext fun z => Subtype.ext <| by
        rw [hval, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, hΘsmul,
          smul_apply, hfix]
        rfl
      map_star' := fun x => by
        refine (ContinuousLinearMap.eq_adjoint_iff _ _).2 fun u w => ?_
        rw [Submodule.coe_inner, Submodule.coe_inner, hval, hval, hΘstar,
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left] }
  have hπ : ∀ x (z : L) i, (π x z).1 i = ∑ j, E (star (b i) * x * b j) (z.1 j) := fun x z i => by
    show (Θ x z.1) i = _
    simp [Θ]
  have hπn : IsNormalMap fun x => π x := by
    refine ⟨fun x => norm_starAlgHom_le π x, fun x hx => ?_⟩
    rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
    intro v w
    set l := comap toWOT (𝓝 (toWOT x)) ⊓
      𝓟 {y : M.toStarSubalgebra | ‖(y : H →L[ℂ] H)‖ ≤ 1}
    show Tendsto (fun y => ⟪w, π y v⟫_ℂ) l (𝓝 ⟪w, π x v⟫_ℂ)
    simp only [Submodule.coe_inner, PiLp.inner_apply, hπ, inner_sum]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    have hlim : Tendsto
        (fun y : M.toStarSubalgebra => toWOT (⟨_, hmem y i j⟩ : M.toStarSubalgebra)) l
        (𝓝 (toWOT (⟨_, hmem x i j⟩ : M.toStarSubalgebra))) := by
      rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro p q
      have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        ((tendsto_comap (f := fun y : M.toStarSubalgebra => toWOT y)
          (x := 𝓝 (toWOT x))).mono_left (inf_le_left : l ≤ _)) (b j p) (b i q)
      have he : ∀ y : M.toStarSubalgebra, ⟪q, (star (b i) * y * b j) p⟫_ℂ =
          ⟪b i q, (y : H →L[ℂ] H) (b j p)⟫_ℂ := fun y => by
        rw [mul_apply_eq_comp, mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.adjoint_inner_right]
      show Tendsto (fun y : M.toStarSubalgebra => ⟪q, (star (b i) * y * b j) p⟫_ℂ) l
        (𝓝 ⟪q, (star (b i) * x * b j) p⟫_ℂ)
      simp only [he]
      exact h
    have hbd : ∀ᶠ y : M.toStarSubalgebra in l,
        ‖star (b i) * (y : H →L[ℂ] H) * b j‖ ≤ ‖b i‖ * ‖b j‖ :=
      mem_inf_of_right (mem_principal.2 fun y hy => by
        refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        refine (norm_mul_le _ _).trans ?_
        rw [norm_star]
        exact mul_le_of_le_one_right (norm_nonneg _) hy)
    let e : M.toStarSubalgebra →ₗ[ℂ] (H →L[ℂ] H) :=
      { toFun := fun y => E y
        map_add' := fun y z => hE.map_add y.2 z.2
        map_smul' := fun c y => hE.map_smul c y.2 }
    exact IsNormalMap.tendsto e (hb.isNormalMap hE)
      (g := fun y : M.toStarSubalgebra => (⟨_, hmem y i j⟩ : M.toStarSubalgebra)) hbd hlim _ _
  have hcomp : ∀ (x : M.toStarSubalgebra) i v,
      ∑ j, E (star (b i) * x * b j) (E (star (b j)) v) = E (star (b i) * x) v := fun x i v => by
    simp only [← mul_apply_eq_comp, ← sum_apply]
    refine congrArg (fun T : H →L[ℂ] H => T v) ?_
    calc ∑ j, E (star (b i) * x * b j) * E (star (b j))
        = ∑ j, E (star (b i) * x * b j * E (star (b j))) := Finset.sum_congr rfl fun j _ =>
          (hE.map_mul_right (hmem x i j) (hE.map_mem (star_mem (hb.mem j)))).symm
      _ = E (∑ j, star (b i) * x * (b j * E (star (b j)))) := by
          rw [hE.map_sum _ fun j _ => mul_mem (mul_mem (star_mem (hb.mem i)) x.2)
            (mul_mem (hb.mem j) (hE.map_mem' (star_mem (hb.mem j))))]
          simp only [mul_assoc]
      _ = E (star (b i) * x) := by rw [← Finset.mul_sum, sum_mul_expectation_star hb, mul_one]
  let c : H →L[ℂ] PiLp 2 (fun _ : Fin n => H) := columnCLM fun j => E (star (b j))
  have hcL : ∀ v, c v ∈ L := fun v => LinearMap.mem_ker.2 <| by
    refine sub_eq_zero.2 (PiLp.ext fun i => ?_)
    show c v i = Θ 1 (c v) i
    simp only [Θ, c, matrixCLM_apply, columnCLM_apply]
    rw [hcomp 1 i v]
    simp
  let V : H →L[ℂ] L := c.codRestrict L hcL
  have hV : ∀ v i, (V v).1 i = E (star (b i)) v := fun v i => by
    show c v i = _
    simp [c]
  have hπV : ∀ (x : M.toStarSubalgebra) v i, (π x (V v)).1 i = E (star (b i) * x) v := fun x v i => by
    rw [hπ]
    simp only [hV]
    exact hcomp x i v
  have hEV : ∀ x : M.toStarSubalgebra,
      E (x : H →L[ℂ] H) = ContinuousLinearMap.adjoint V ∘L π x ∘L V := fun x => by
    refine ContinuousLinearMap.ext fun v => ext_inner_left ℂ fun w => ?_
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_right]
    simp only [Submodule.coe_inner, PiLp.inner_apply, hπV, hV]
    have hstar : ∀ i, ⟪E (star (b i)) w, E (star (b i) * x) v⟫_ℂ =
        ⟪w, (E (b i) * E (star (b i) * x)) v⟫_ℂ := fun i => by
      rw [hE.map_star (hb.mem i), ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp]
    simp only [hstar, ← inner_sum, ← sum_apply]
    refine congrArg (fun T : H →L[ℂ] H => ⟪w, T v⟫_ℂ) ?_
    conv_lhs => rw [← hb.expansion x.2]
    rw [hE.map_sum _ fun i _ =>
      mul_mem (hb.mem i) (hE.map_mem' (mul_mem (star_mem (hb.mem i)) x.2))]
    exact Finset.sum_congr rfl fun i _ =>
      hE.map_mul_right (hb.mem i) (hE.map_mem (mul_mem (star_mem (hb.mem i)) x.2))
  refine ⟨L, hL, π, V, hπn, ?_, hEV, fun a ha => ?_⟩
  · have h1 : ContinuousLinearMap.adjoint V ∘L V = 1 := by
      have h := hEV 1
      rw [map_one π] at h
      have h' : E (1 : H →L[ℂ] H) = ContinuousLinearMap.adjoint V ∘L V := h
      rw [← h', hE.map_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    have h2 : ‖V v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ),
        ← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, h1,
        one_apply_eq_self]
    rw [one_mul]
    exact ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2).le
  · refine ContinuousLinearMap.ext fun v => Subtype.ext (PiLp.ext fun i => ?_)
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hπV, hV,
      hE.map_mul_right (star_mem (hb.mem i)) ha]
    rfl

open Classical in
set_option maxHeartbeats 1000000 in
/-- The compression of a representation of `M` by an isometry that intertwines the elements of
`N`, with values in `N`, is an expectation of `M` onto `N`. -/
theorem isExpectation_of_compression (hle : N ≤ M) {L : Type u} [NormedAddCommGroup L]
    [InnerProductSpace ℂ L] [CompleteSpace L]
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L)) (V : H →L[ℂ] L)
    (hone : ContinuousLinearMap.adjoint V ∘L V = 1)
    (hN : ∀ z, ContinuousLinearMap.adjoint V ∘L π z ∘L V ∈ N)
    (hint : ∀ a : M.toStarSubalgebra, (a : H →L[ℂ] H) ∈ N →
      π a ∘L V = V ∘L (a : H →L[ℂ] H)) :
    IsExpectation N M fun z =>
      if h : z ∈ M then ContinuousLinearMap.adjoint V ∘L π ⟨z, h⟩ ∘L V else 0 := by
  have hint' : ∀ a : M.toStarSubalgebra, (a : H →L[ℂ] H) ∈ N →
      ContinuousLinearMap.adjoint V ∘L π a = (a : H →L[ℂ] H) ∘L ContinuousLinearMap.adjoint V := by
    intro a ha
    have hs : ((star a : M.toStarSubalgebra) : H →L[ℂ] H) =
        ContinuousLinearMap.adjoint (a : H →L[ℂ] H) := rfl
    have h := congrArg (fun T : H →L[ℂ] L => ContinuousLinearMap.adjoint T)
      (hint (star a) (by rw [hs, ← ContinuousLinearMap.star_eq_adjoint]; exact star_mem ha))
    simpa [ContinuousLinearMap.adjoint_comp, map_star, ContinuousLinearMap.star_eq_adjoint, hs]
      using h
  refine ⟨hle, fun z hz => ?_, fun x hx y hy => ?_, fun c x hx => ?_, fun x hx h0 => ?_,
    fun a ha x hx d hd => ?_, fun a ha => ?_⟩ <;> beta_reduce
  · rw [dif_pos hz]
    exact hN _
  · rw [dif_pos (add_mem hx hy), dif_pos hx, dif_pos hy, ← ContinuousLinearMap.comp_add,
      ← ContinuousLinearMap.add_comp, ← map_add]
    rfl
  · rw [dif_pos (show c • x ∈ M from (c • (⟨x, hx⟩ : M.toStarSubalgebra)).2), dif_pos hx,
      ← ContinuousLinearMap.comp_smul, ← ContinuousLinearMap.smul_comp, ← map_smul]
    rfl
  · rw [dif_pos hx]
    have hs : CFC.sqrt x ∈ M := by
      rw [← commutant_commutant M, mem_commutant_iff]
      intro T hT
      exact (Commute.cfcₙ_nnreal (mem_commutant_iff.1 hT x hx) NNReal.sqrt).eq.symm
    have hx' : (⟨x, hx⟩ : M.toStarSubalgebra) = star ⟨_, hs⟩ * ⟨_, hs⟩ := Subtype.ext <| by
      show x = star (CFC.sqrt x) * CFC.sqrt x
      rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq, CFC.sqrt_mul_sqrt_self x h0]
    rw [hx', map_mul, map_star, ContinuousLinearMap.nonneg_iff_isPositive]
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (star_mul_self_nonneg _)).adjoint_conj V
  · have ha' := hle ha
    have hd' := hle hd
    rw [dif_pos (mul_mem (mul_mem ha' hx) hd'), dif_pos hx,
      show (⟨a * x * d, mul_mem (mul_mem ha' hx) hd'⟩ : M.toStarSubalgebra) =
        ⟨a, ha'⟩ * ⟨x, hx⟩ * ⟨d, hd'⟩ from rfl, map_mul, map_mul]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
    rw [hint ⟨d, hd'⟩ hd]
    simp only [← ContinuousLinearMap.comp_assoc]
    rw [hint' ⟨a, ha'⟩ ha]
  · rw [dif_pos (hle ha), hint ⟨a, hle ha⟩ ha, ← ContinuousLinearMap.comp_assoc, hone]
    exact one_mul a

section Tensor

variable {K L : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

/-- A linear map of `M ⊗̄ N`, bounded and weakly continuous on bounded sets, that vanishes on
elementary tensors vanishes. -/
theorem eq_zero_of_tensor_of_tendsto {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (f : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (L →L[ℂ] L)) (C : ℝ)
    (hbound : ∀ z, ‖f z‖ ≤ C * ‖(z : HilbertTensor H K →L[ℂ] HilbertTensor H K)‖)
    (hlim : ∀ x v w, Tendsto (fun y => ⟪w, f y v⟫_ℂ)
      (comap toWOT (𝓝 (toWOT x)) ⊓
        𝓟 {y : (spatialTensor M N).toStarSubalgebra | ‖(y : HilbertTensor H K →L[ℂ] HilbertTensor H K)‖ ≤ 1})
      (𝓝 ⟪w, f x v⟫_ℂ))
    (h : ∀ x y (hz : HilbertTensor.map x y ∈ spatialTensor M N), x ∈ M → y ∈ N → f ⟨_, hz⟩ = 0)
    (z : (spatialTensor M N).toStarSubalgebra) : f z = 0 := by
  have hc : (0 : ℝ) < max C 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  let c : ℂ := (((max C 1)⁻¹ : ℝ) : ℂ)
  have hc0 : c ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hc.ne')
  have hg : IsNormalMap fun x => (c • f) x := by
    refine ⟨fun x => ?_, fun x _ => ?_⟩
    · beta_reduce
      rw [LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.2 hc), inv_mul_le_iff₀ hc]
      exact (hbound x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro v w
      simpa [inner_smul_right] using (hlim x v w).const_mul c
  have := eq_zero_of_tensor (c • f) hg (fun x y hz hx hy => by
    rw [LinearMap.smul_apply, h x y hz hx hy, smul_zero]) z
  exact (smul_eq_zero.1 this).resolve_left hc0

/-- A map that intertwines the two factors with a normal representation intertwines their tensor
product with it. -/
theorem comp_eq_of_spatialTensor {P : VonNeumannAlgebra H} {R : VonNeumannAlgebra K}
    (ρ : (spatialTensor P R).toStarSubalgebra →⋆ₐ[ℂ] (L →L[ℂ] L))
    (hρ : IsNormalMap fun z => ρ z) (V : HilbertTensor H K →L[ℂ] L)
    (hl : ∀ x : P.toStarSubalgebra,
      V ∘L leftAmp (x : H →L[ℂ] H) = ρ (leftFactor R x) ∘L V)
    (hr : ∀ y : R.toStarSubalgebra,
      V ∘L rightAmp (y : K →L[ℂ] K) = ρ (rightFactor P y) ∘L V)
    (z : (spatialTensor P R).toStarSubalgebra) :
    V ∘L (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) = ρ z ∘L V := by
  refine IsNormalMap.comp_eq_comp_of_generators (Q := spatialTensor P R)
    (G := tensorGenerators P R) le_rfl (spatialTensor P R).toStarSubalgebra.subtype ρ
    (NormalStarAlgHom.id _).isNormal hρ V (fun s hs => ?_) z
  rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · refine ⟨leftFactor R ⟨x, hx⟩, rfl, hl ⟨x, hx⟩, ?_⟩
    rw [show star (leftFactor R (⟨x, hx⟩ : P.toStarSubalgebra)) = leftFactor R (star ⟨x, hx⟩) from
      Subtype.ext (show star (leftAmp x : HilbertTensor H K →L[ℂ] _) = leftAmp (star x) by
        rw [HilbertTensor.leftAmp_eq_map, HilbertTensor.leftAmp_eq_map, HilbertTensor.star_map,
          star_one])]
    exact hl (star ⟨x, hx⟩)
  · refine ⟨rightFactor P ⟨y, hy⟩, rfl, hr ⟨y, hy⟩, ?_⟩
    rw [show star (rightFactor P (⟨y, hy⟩ : R.toStarSubalgebra)) = rightFactor P (star ⟨y, hy⟩) from
      Subtype.ext (show star (rightAmp y : HilbertTensor H K →L[ℂ] _) = rightAmp (star y) by
        rw [HilbertTensor.rightAmp_eq_map, HilbertTensor.rightAmp_eq_map, HilbertTensor.star_map,
          star_one])]
    exact hr (star ⟨y, hy⟩)

/-- An expansion by elements of `M ⊗̄ N` that holds for elementary tensors holds for every element,
when the map in it is normal. -/
theorem sum_mul_eq_of_tensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {ι : Type*}
    [Fintype ι]
    (Φ : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ] (HilbertTensor H K →L[ℂ] HilbertTensor H K))
    (hΦ : IsNormalMap fun z => Φ z) (B : ι → (spatialTensor M N).toStarSubalgebra)
    (h : ∀ x y (hz : HilbertTensor.map x y ∈ spatialTensor M N), x ∈ M → y ∈ N →
      ∑ p, (B p).1 * Φ (star (B p) * ⟨_, hz⟩) = HilbertTensor.map x y)
    (z : (spatialTensor M N).toStarSubalgebra) :
    ∑ p, (B p).1 * Φ (star (B p) * z) = z.1 := by
  let g : (spatialTensor M N).toStarSubalgebra →ₗ[ℂ]
      (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
    { toFun := fun z => ∑ p, (B p).1 * Φ (star (B p) * z) - z.1
      map_add' := fun x y => by
        simp only [mul_add, map_add, Finset.sum_add_distrib, AddMemClass.coe_add]
        exact add_sub_add_comm _ _ _ _
      map_smul' := fun c x => by
        simp only [mul_smul_comm, map_smul, ← Finset.smul_sum, RingHom.id_apply,
          SetLike.val_smul, smul_sub] }
  refine sub_eq_zero.1 (eq_zero_of_tensor_of_tendsto g (∑ p, ‖(B p).1‖ * ‖(B p).1‖ + 1)
    (fun w => ?_) (fun x v w => ?_) (fun x y hz hx hy => sub_eq_zero.2 (h x y hz hx hy)) z)
  · show ‖∑ p, (B p).1 * Φ (star (B p) * w) - w.1‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ((norm_sum_le _ _).trans ?_) le_rfl
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p _ => (norm_mul_le _ _).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((hΦ.1 _).trans ?_) (norm_nonneg _)
    show ‖star (B p).1 * w.1‖ ≤ _
    exact (norm_mul_le _ _).trans (by rw [norm_star])
  set l := comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y : (spatialTensor M N).toStarSubalgebra |
    ‖(y : HilbertTensor H K →L[ℂ] HilbertTensor H K)‖ ≤ 1}
  show Tendsto (fun y => ⟪w, (∑ p, (B p).1 * Φ (star (B p) * y) - y.1) v⟫_ℂ) l
    (𝓝 ⟪w, (∑ p, (B p).1 * Φ (star (B p) * x) - x.1) v⟫_ℂ)
  simp only [sub_apply, inner_sub_right]
  have hid := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
    ((tendsto_comap (f := fun y : (spatialTensor M N).toStarSubalgebra => toWOT y)
      (x := 𝓝 (toWOT x))).mono_left (inf_le_left : l ≤ _))
  refine Tendsto.sub ?_ (hid v w)
  have hadj : ∀ p u, ⟪w, (B p).1 u⟫_ℂ = ⟪ContinuousLinearMap.adjoint (B p).1 w, u⟫_ℂ :=
    fun p u => (ContinuousLinearMap.adjoint_inner_left _ _ _).symm
  simp only [sum_apply, inner_sum, mul_apply_eq_comp, hadj]
  refine tendsto_finsetSum _ fun p _ => ?_
  have key := IsNormalMap.tendsto Φ hΦ (l := l) (g := fun y => star (B p) * y)
    (g₀ := star (B p) * x) (r := ‖(B p).1‖) (mem_inf_of_right (mem_principal.2 fun y hy => ?_)) ?_
    v (ContinuousLinearMap.adjoint (B p).1 w)
  · exact key
  · show ‖star (B p).1 * y.1‖ ≤ _
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star]
    exact mul_le_of_le_one_right (norm_nonneg _) hy
  rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
  intro q r
  show Tendsto (fun y : (spatialTensor M N).toStarSubalgebra =>
    ⟪r, (star (B p).1 * y.1) q⟫_ℂ) l (𝓝 ⟪r, (star (B p).1 * x.1) q⟫_ℂ)
  simp only [mul_apply_eq_comp, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact hid q _

/-- A normal map on a von Neumann algebra is normal on a smaller one. -/
theorem isNormalMap_inclusion {L : Type u} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    [CompleteSpace L] (h : N ≤ M) {f : M.toStarSubalgebra → (L →L[ℂ] L)} (hf : IsNormalMap f) :
    IsNormalMap fun z : N.toStarSubalgebra => f (StarSubalgebra.inclusion h z) := by
  refine ⟨fun z => hf.1 _, fun z hz => (hf.2 _ hz).comp (tendsto_inf.2 ⟨?_, ?_⟩)⟩
  · exact tendsto_comap_iff.2 (tendsto_comap.mono_left inf_le_left)
  · exact tendsto_principal.2 (mem_inf_of_right (mem_principal.2 fun _ hy => hy))

variable {N₁ M₁ : VonNeumannAlgebra H} {N₂ M₂ : VonNeumannAlgebra K}
  {E₁ : (H →L[ℂ] H) → (H →L[ℂ] H)} {E₂ : (K →L[ℂ] K) → (K →L[ℂ] K)} {m : ℕ}
  {b₁ : Fin n → H →L[ℂ] H} {b₂ : Fin m → K →L[ℂ] K}

set_option maxHeartbeats 600000 in
/-- The tensor product of two expectations that are compressions of normal representations by
maps that intertwine the subalgebras. -/
theorem exists_tensor_quasiBasis_of_dilation {L₁ L₂ : Type u} [NormedAddCommGroup L₁]
    [InnerProductSpace ℂ L₁] [CompleteSpace L₁] [NormedAddCommGroup L₂] [InnerProductSpace ℂ L₂]
    [CompleteSpace L₂] (hE₁ : IsExpectation N₁ M₁ E₁) (hb₁ : IsQuasiBasis M₁ E₁ b₁)
    (hE₂ : IsExpectation N₂ M₂ E₂) (hb₂ : IsQuasiBasis M₂ E₂ b₂)
    (π₁ : M₁.toStarSubalgebra →⋆ₐ[ℂ] (L₁ →L[ℂ] L₁)) (hπ₁ : IsNormalMap fun x => π₁ x)
    (V₁ : H →L[ℂ] L₁) (hV₁ : ‖V₁‖ ≤ 1)
    (he₁ : ∀ x : M₁.toStarSubalgebra,
      E₁ (x : H →L[ℂ] H) = ContinuousLinearMap.adjoint V₁ ∘L π₁ x ∘L V₁)
    (hi₁ : ∀ a : M₁.toStarSubalgebra, (a : H →L[ℂ] H) ∈ N₁ →
      π₁ a ∘L V₁ = V₁ ∘L (a : H →L[ℂ] H))
    (π₂ : M₂.toStarSubalgebra →⋆ₐ[ℂ] (L₂ →L[ℂ] L₂)) (hπ₂ : IsNormalMap fun x => π₂ x)
    (V₂ : K →L[ℂ] L₂) (hV₂ : ‖V₂‖ ≤ 1)
    (he₂ : ∀ x : M₂.toStarSubalgebra,
      E₂ (x : K →L[ℂ] K) = ContinuousLinearMap.adjoint V₂ ∘L π₂ x ∘L V₂)
    (hi₂ : ∀ a : M₂.toStarSubalgebra, (a : K →L[ℂ] K) ∈ N₂ →
      π₂ a ∘L V₂ = V₂ ∘L (a : K →L[ℂ] K)) :
    ∃ F, IsExpectation (spatialTensor N₁ N₂) (spatialTensor M₁ M₂) F ∧
      IsQuasiBasis (spatialTensor M₁ M₂) F
        (fun p : Fin n × Fin m => HilbertTensor.map (b₁ p.1) (b₂ p.2)) := by
  classical
  obtain ⟨π, hπn, hπl, hπr⟩ := exists_rep_spatialTensor π₁ hπ₁ π₂ hπ₂
  let V : HilbertTensor H K →L[ℂ] HilbertTensor L₁ L₂ := HilbertTensor.map V₁ V₂
  let Φ : (spatialTensor M₁ M₂).toStarSubalgebra →ₗ[ℂ]
      (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
    { toFun := fun z => ContinuousLinearMap.adjoint V ∘L π z ∘L V
      map_add' := fun x y => by
        rw [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
      map_smul' := fun c x => by
        rw [map_smul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          RingHom.id_apply] }
  have hVn : ‖V‖ ≤ 1 :=
    (HilbertTensor.norm_map_le _ _).trans (mul_le_one₀ hV₁ (norm_nonneg _) hV₂)
  have hVa : ‖ContinuousLinearMap.adjoint V‖ ≤ 1 :=
    (LinearIsometryEquiv.norm_map ContinuousLinearMap.adjoint V).trans_le hVn
  have hΦn : IsNormalMap fun z => Φ z := by
    refine ⟨fun z => ?_, fun z hz => ?_⟩
    · show ‖ContinuousLinearMap.adjoint V ∘L π z ∘L V‖ ≤ _
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_of_le_one_left (norm_nonneg _) hVa).trans ?_
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      exact (mul_le_of_le_one_right (norm_nonneg _) hVn).trans (hπn.1 z)
    · rw [ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto]
      intro v w
      have h := ContinuousLinearMapWOT.tendsto_iff_forall_inner_apply_tendsto.1
        (hπn.2 z hz) (V v) (V w)
      show Tendsto (fun y => ⟪w, ContinuousLinearMap.adjoint V (π y (V v))⟫_ℂ) _
        (𝓝 ⟪w, ContinuousLinearMap.adjoint V (π z (V v))⟫_ℂ)
      simp only [ContinuousLinearMap.adjoint_inner_right]
      exact h
  have hπprod : ∀ (x : M₁.toStarSubalgebra) (y : M₂.toStarSubalgebra),
      π ⟨_, map_mem_spatialTensor x.2 y.2⟩ = HilbertTensor.map (π₁ x) (π₂ y) := fun x y => by
    rw [show (⟨_, map_mem_spatialTensor x.2 y.2⟩ : (spatialTensor M₁ M₂).toStarSubalgebra) =
      leftFactor M₂ x * rightFactor M₁ y from Subtype.ext (HilbertTensor.map_eq_mul _ _),
      map_mul, hπl, hπr, ← HilbertTensor.map_eq_mul]
  have hprod : ∀ (x : H →L[ℂ] H) (y : K →L[ℂ] K) (hx : x ∈ M₁) (hy : y ∈ M₂)
      (hz : HilbertTensor.map x y ∈ spatialTensor M₁ M₂),
      Φ ⟨_, hz⟩ = HilbertTensor.map (E₁ x) (E₂ y) := fun x y hx hy _ => by
    show ContinuousLinearMap.adjoint V ∘L π _ ∘L V = _
    rw [hπprod ⟨x, hx⟩ ⟨y, hy⟩, HilbertTensor.adjoint_map, ← HilbertTensor.map_comp,
      ← HilbertTensor.map_comp, ← he₁ ⟨x, hx⟩, ← he₂ ⟨y, hy⟩]
  have hle : spatialTensor N₁ N₂ ≤ spatialTensor M₁ M₂ := spatialTensor_mono hE₁.le hE₂.le
  let ι : (spatialTensor N₁ N₂).toStarSubalgebra →⋆ₐ[ℂ]
      (spatialTensor M₁ M₂).toStarSubalgebra := StarSubalgebra.inclusion hle
  have hιn : IsNormalMap fun z => π (ι z) := isNormalMap_inclusion hle hπn
  have hint : ∀ z : (spatialTensor N₁ N₂).toStarSubalgebra,
      V ∘L (z : HilbertTensor H K →L[ℂ] HilbertTensor H K) = π (ι z) ∘L V := by
    have hl : ∀ x : N₁.toStarSubalgebra,
        V ∘L leftAmp (x : H →L[ℂ] H) = π (ι (leftFactor N₂ x)) ∘L V := fun x => by
      rw [show ι (leftFactor N₂ x) = leftFactor M₂ ⟨x, hE₁.le x.2⟩ from Subtype.ext rfl, hπl,
        HilbertTensor.leftAmp_eq_map, HilbertTensor.leftAmp_eq_map, ← HilbertTensor.map_comp,
        ← HilbertTensor.map_comp, hi₁ ⟨x, hE₁.le x.2⟩ x.2]
      rfl
    have hr : ∀ y : N₂.toStarSubalgebra,
        V ∘L rightAmp (y : K →L[ℂ] K) = π (ι (rightFactor N₁ y)) ∘L V := fun y => by
      rw [show ι (rightFactor N₁ y) = rightFactor M₁ ⟨y, hE₂.le y.2⟩ from Subtype.ext rfl, hπr,
        HilbertTensor.rightAmp_eq_map, HilbertTensor.rightAmp_eq_map, ← HilbertTensor.map_comp,
        ← HilbertTensor.map_comp, hi₂ ⟨y, hE₂.le y.2⟩ y.2]
      rfl
    exact comp_eq_of_spatialTensor (π.comp ι) hιn V hl hr
  have hone : ContinuousLinearMap.adjoint V ∘L V = 1 := by
    have h₁ : ContinuousLinearMap.adjoint V₁ ∘L V₁ = 1 := by
      have h := he₁ 1
      rw [map_one π₁] at h
      exact h.symm.trans hE₁.map_one
    have h₂ : ContinuousLinearMap.adjoint V₂ ∘L V₂ = 1 := by
      have h := he₂ 1
      rw [map_one π₂] at h
      exact h.symm.trans hE₂.map_one
    rw [HilbertTensor.adjoint_map, ← HilbertTensor.map_comp, h₁, h₂, HilbertTensor.map_one]
  have hN : ∀ z, Φ z ∈ spatialTensor N₁ N₂ := fun z => by
    rw [← commutant_commutant (spatialTensor N₁ N₂), mem_commutant_iff]
    intro T hT
    let g : (spatialTensor M₁ M₂).toStarSubalgebra →ₗ[ℂ]
        (HilbertTensor H K →L[ℂ] HilbertTensor H K) :=
      { toFun := fun z => T * Φ z - Φ z * T
        map_add' := fun x y => by rw [map_add, mul_add, add_mul, add_sub_add_comm]
        map_smul' := fun c x => by
          rw [map_smul, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, smul_sub] }
    refine sub_eq_zero.1 (eq_zero_of_tensor_of_tendsto g (2 * ‖T‖) (fun z => ?_)
      (fun x v w => ?_) (fun x y hz hx hy => ?_) z)
    · refine (norm_sub_le _ _).trans ?_
      refine (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans ?_
      have h := hΦn.1 z
      nlinarith [norm_nonneg T, norm_nonneg (Φ z)]
    · show Tendsto (fun y => ⟪w, (T * Φ y - Φ y * T) v⟫_ℂ) _ (𝓝 ⟪w, (T * Φ x - Φ x * T) v⟫_ℂ)
      simp only [sub_apply, inner_sub_right, mul_apply_eq_comp,
        ← ContinuousLinearMap.adjoint_inner_left T]
      have h := IsNormalMap.tendsto Φ hΦn
        (g := id) (g₀ := x) (r := 1)
        (l := comap toWOT (𝓝 (toWOT x)) ⊓ 𝓟 {y | ‖(y : HilbertTensor H K →L[ℂ] HilbertTensor H K)‖ ≤ 1})
        (mem_inf_of_right (mem_principal.2 fun _ hy => hy)) (tendsto_comap.mono_left inf_le_left)
      exact (h v _).sub (h (T v) w)
    · show T * Φ _ - Φ _ * T = 0
      rw [hprod x y hx hy, sub_eq_zero]
      exact (mem_commutant_iff.1 hT _ (map_mem_spatialTensor (hE₁.map_mem hx)
        (hE₂.map_mem hy))).symm
  refine ⟨_, isExpectation_of_compression hle π V hone hN fun a ha => (hint ⟨a, ha⟩).symm,
    fun p => map_mem_spatialTensor (hb₁.mem p.1) (hb₂.mem p.2), fun z hz => ?_⟩
  have key := sum_mul_eq_of_tensor Φ hΦn
    (fun p : Fin n × Fin m => ⟨_, map_mem_spatialTensor (hb₁.mem p.1) (hb₂.mem p.2)⟩)
    (fun x y hxy hx hy => ?_) ⟨z, hz⟩
  · refine Eq.trans (Finset.sum_congr rfl fun p _ => ?_) key
    beta_reduce
    rw [dif_pos (mul_mem (star_mem (map_mem_spatialTensor (hb₁.mem p.1) (hb₂.mem p.2))) hz)]
    rfl
  have h1 : ∀ p : Fin n × Fin m,
      Φ (star (⟨_, map_mem_spatialTensor (hb₁.mem p.1) (hb₂.mem p.2)⟩ :
          (spatialTensor M₁ M₂).toStarSubalgebra) * ⟨_, hxy⟩) =
        HilbertTensor.map (E₁ (star (b₁ p.1) * x)) (E₂ (star (b₂ p.2) * y)) := fun p => by
    have hm₁ := mul_mem (star_mem (hb₁.mem p.1)) hx
    have hm₂ := mul_mem (star_mem (hb₂.mem p.2)) hy
    rw [show star (⟨_, map_mem_spatialTensor (hb₁.mem p.1) (hb₂.mem p.2)⟩ :
          (spatialTensor M₁ M₂).toStarSubalgebra) * ⟨_, hxy⟩ =
      ⟨_, map_mem_spatialTensor hm₁ hm₂⟩ from Subtype.ext <| by
        show star (HilbertTensor.map (b₁ p.1) (b₂ p.2)) * HilbertTensor.map x y = _
        rw [HilbertTensor.star_map, ← HilbertTensor.map_mul]]
    exact hprod _ _ hm₁ hm₂ _
  simp only [h1, ← HilbertTensor.map_mul, Fintype.sum_prod_type]
  refine HilbertTensor.ext fun u v => ?_
  simp only [sum_apply, HilbertTensor.map_tensorVector]
  conv_rhs => rw [← hb₁.expansion hx, ← hb₂.expansion hy]
  simp only [sum_apply, ← HilbertTensor.tensorCLM_apply, map_sum]
  exact Finset.sum_comm

/-- **The tensor product of two expectations with finite quasi-bases** is an expectation with the
tensor products of the basis elements as a quasi-basis. -/
theorem exists_tensor_quasiBasis (hE₁ : IsExpectation N₁ M₁ E₁) (hb₁ : IsQuasiBasis M₁ E₁ b₁)
    (hE₂ : IsExpectation N₂ M₂ E₂) (hb₂ : IsQuasiBasis M₂ E₂ b₂) :
    ∃ F, IsExpectation (spatialTensor N₁ N₂) (spatialTensor M₁ M₂) F ∧
      IsQuasiBasis (spatialTensor M₁ M₂) F
        (fun p : Fin n × Fin m => HilbertTensor.map (b₁ p.1) (b₂ p.2)) := by
  obtain ⟨L₁, _, π₁, V₁, hπ₁, hV₁, he₁, hi₁⟩ := exists_dilation hE₁ hb₁
  obtain ⟨L₂, _, π₂, V₂, hπ₂, hV₂, he₂, hi₂⟩ := exists_dilation hE₂ hb₂
  exact exists_tensor_quasiBasis_of_dilation hE₁ hb₁ hE₂ hb₂ π₁ hπ₁ V₁ hV₁ he₁ hi₁
    π₂ hπ₂ V₂ hV₂ he₂ hi₂

end Tensor

end FieldTheoryResults.ConformalNets
