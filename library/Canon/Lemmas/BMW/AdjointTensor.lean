import Canon.Lemmas.BMW.AdjointDatum
import Canon.Lemmas.BMW.Generation
import Canon.Lemmas.BMW.MarkovTrace
import Canon.Lemmas.Semisimple.AdjointCorner
import Canon.Lemmas.YangBaxter.WordOperator

/-!
# The tensor representations of a symmetric braiding datum are closed under adjoints

For a braiding datum of Birman–Murakami–Wenzl type over the complex numbers that is symmetric
for a positive weight `w` (`BMW.Datum.IsSymmetric`), the tensor power of the underlying space
carries the positive definite Hermitian form in which the pure tensors of basis vectors are
orthogonal and have the products of the weights of their letters as squared norms. The braiding
at any position is self-adjoint for this form, so the image of the Birman–Murakami–Wenzl
algebra in the tensor representation is closed under adjoints.

* `BMW.toMatrix_adjacentSite_op₂`: the matrix of an operator acting on two neighbouring factors
  of a tensor power, for a basis indexed by any finite type;
* `BMW.weightedAdjoint_toMatrix_adjacentSite_op₂`: it is self-adjoint for the product weights
  when the operator on the tensor square is self-adjoint;
* `BMW.Datum.IsSymmetric.exists_weightedAdjoint_rep`: every operator of the representation has
  an adjoint in the representation;
* `BMW.Datum.IsSymmetric.isSemisimpleRing_of_rep_injective`: an algebra of the tower that acts
  faithfully is semisimple;
* `BMW.Datum.IsSymmetric.exists_markovTrace_mul_ne_zero`: the Markov trace is non-degenerate on
  the image of the representation;
* `BMW.isSemisimpleRing_of_rep_injective`, `BMW.exists_markovTrace_mul_ne_zero`: the last two
  for the data of the vector representations of the odd orthogonal quantum groups at a real
  parameter `q > 1`.
-/

open TensorProduct

namespace BMW

section TensorMatrix

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
  {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V] (b : Module.Basis ι F V)

/-- The matrix, in the basis of pure tensors of basis vectors, of an operator of `V ⊗ V` with
matrix `M` acting on the neighbouring factors `k`, `k + 1` of the `n`-th tensor power of `V`:
the entry at the words `f`, `g` is the entry of `M` at their letters `k`, `k + 1` when the two
words agree elsewhere, and zero otherwise. -/
theorem toMatrix_adjacentSite_op₂ (n : ℕ) (k : Fin (n - 1)) (M : Matrix (ι × ι) (ι × ι) F)
    (f g : Fin n → ι) :
    LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (YangBaxter.adjacentSite F V n k (op₂ b M)) f g =
      if ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → f j = g j then
        M (f ⟨k.val, by omega⟩, f ⟨k.val + 1, by omega⟩)
          (g ⟨k.val, by omega⟩, g ⟨k.val + 1, by omega⟩)
      else 0 := by
  rw [LinearMap.toMatrix_apply, Basis.piTensorProduct_apply, YangBaxter.adjacentSite_tprod,
    op₂_tmul]
  simp only [map_sum, map_smul, YangBaxter.insertTwo_tmul]
  have hne : (⟨k.val, by omega⟩ : Fin n) ≠ ⟨k.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  have key : ∀ x x₁ : ι, (Basis.piTensorProduct fun _ : Fin n => b).repr
      (PiTensorProduct.tprod F (Function.update (Function.update (fun l => b (g l))
        ⟨k.val, by omega⟩ (b x)) ⟨k.val + 1, by omega⟩ (b x₁))) f =
      if (∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → f j = g j) ∧
        x = f ⟨k.val, by omega⟩ ∧ x₁ = f ⟨k.val + 1, by omega⟩ then 1 else 0 := by
    intro x x₁
    have h1 : Function.update (Function.update (fun l => b (g l)) ⟨k.val, by omega⟩ (b x))
        ⟨k.val + 1, by omega⟩ (b x₁) =
        fun l => b (Function.update (Function.update g ⟨k.val, by omega⟩ x)
          ⟨k.val + 1, by omega⟩ x₁ l) := by
      funext l
      by_cases hl1 : l = ⟨k.val + 1, by omega⟩
      · subst hl1
        simp
      · by_cases hl0 : l = ⟨k.val, by omega⟩
        · subst hl0
          simp
        · simp [Function.update_of_ne hl1, Function.update_of_ne hl0]
    rw [h1, ← Basis.piTensorProduct_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp only [YangBaxter.update_update_eq_iff g f hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, key,
    smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hag : ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → f j = g j
  · simp [ite_and]
  · simp [hag]

end TensorMatrix

section Adjoint

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module.Finite ℂ V] (b : Module.Basis ι ℂ V)

/-- The product of the weights of the letters of two words that agree outside two positions:
the ratio of the weights of the words is the ratio of the weights of the letters at these two
positions. -/
theorem prod_mul_eq_prod_mul_of_agree {α : Type*} {n : ℕ} (w : α → ℝ) {i₀ i₁ : Fin n}
    (h : i₀ ≠ i₁) (f g : Fin n → α) (hfg : ∀ j : Fin n, j ≠ i₀ → j ≠ i₁ → f j = g j) :
    (∏ s, w (g s)) * (w (f i₀) * w (f i₁)) = (∏ s, w (f s)) * (w (g i₀) * w (g i₁)) := by
  have h1 : i₁ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩
  have hg : ∏ s, w (g s) =
      w (g i₀) * (w (g i₁) * ∏ s ∈ (Finset.univ.erase i₀).erase i₁, w (g s)) := by
    rw [Finset.mul_prod_erase _ (fun s => w (g s)) h1,
      Finset.mul_prod_erase _ (fun s => w (g s)) (Finset.mem_univ i₀)]
  have hf : ∏ s, w (f s) =
      w (f i₀) * (w (f i₁) * ∏ s ∈ (Finset.univ.erase i₀).erase i₁, w (f s)) := by
    rw [Finset.mul_prod_erase _ (fun s => w (f s)) h1,
      Finset.mul_prod_erase _ (fun s => w (f s)) (Finset.mem_univ i₀)]
  have hrest : ∏ s ∈ (Finset.univ.erase i₀).erase i₁, w (f s) =
      ∏ s ∈ (Finset.univ.erase i₀).erase i₁, w (g s) :=
    Finset.prod_congr rfl fun s hs => by
      rw [hfg s (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hs))
        (Finset.ne_of_mem_erase hs)]
  rw [hg, hf, hrest]
  ring

/-- If the matrix `M` of an operator of `V ⊗ V` is fixed by the adjoint for the weights
`w c * w e` on the basis of `V ⊗ V`, then the matrix of the operator acting on two neighbouring
factors of a tensor power is fixed by the adjoint for the product weights on words. -/
theorem weightedAdjoint_toMatrix_adjacentSite_op₂ (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (M : Matrix (ι × ι) (ι × ι) ℂ)
    (hM : ∀ c e a b', ((w c * w e : ℝ) : ℂ) * M (c, e) (a, b') =
      ((w a * w b' : ℝ) : ℂ) * starRingEnd ℂ (M (a, b') (c, e))) (n : ℕ) (k : Fin (n - 1)) :
    AdjointClosed.weightedAdjoint (fun f : Fin n → ι => ∏ s, w (f s))
        (LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
          (Basis.piTensorProduct fun _ : Fin n => b)
          (YangBaxter.adjacentSite ℂ V n k (op₂ b M))) =
      LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin n => b)
        (Basis.piTensorProduct fun _ : Fin n => b)
        (YangBaxter.adjacentSite ℂ V n k (op₂ b M)) := by
  ext f g
  rw [AdjointClosed.weightedAdjoint_apply, toMatrix_adjacentSite_op₂, toMatrix_adjacentSite_op₂]
  have hne : (⟨k.val, by omega⟩ : Fin n) ≠ ⟨k.val + 1, by omega⟩ := by simp [Fin.ext_iff]
  by_cases hag : ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → f j = g j
  · have hga : ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → g j = f j :=
      fun j h0 h1 => (hag j h0 h1).symm
    rw [if_pos hag, if_pos hga]
    have hprod := prod_mul_eq_prod_mul_of_agree w hne f g hag
    have hWf : (∏ s, w (f s)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun s _ => hw (f s)
    have h0 := hw (f ⟨k.val, by omega⟩)
    have h1 := hw (f ⟨k.val + 1, by omega⟩)
    have hratio : (∏ s, w (g s)) / (∏ s, w (f s)) =
        (w (g ⟨k.val, by omega⟩) * w (g ⟨k.val + 1, by omega⟩)) /
          (w (f ⟨k.val, by omega⟩) * w (f ⟨k.val + 1, by omega⟩)) := by
      rw [div_eq_div_iff hWf (mul_ne_zero h0 h1), hprod, mul_comm]
    rw [hratio]
    have hM' := hM (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩) (g ⟨k.val, by omega⟩)
      (g ⟨k.val + 1, by omega⟩)
    have hc : ((w (f ⟨k.val, by omega⟩) * w (f ⟨k.val + 1, by omega⟩) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero h0 h1)
    rw [Complex.ofReal_div, div_mul_eq_mul_div, div_eq_iff hc, mul_comm _ (Complex.ofReal _)]
    exact hM'.symm
  · have hga : ¬ ∀ j : Fin n, j ≠ ⟨k.val, by omega⟩ → j ≠ ⟨k.val + 1, by omega⟩ → g j = f j :=
      fun h => hag fun j h0 h1 => (h j h0 h1).symm
    rw [if_neg hag, if_neg hga, map_zero, mul_zero]

end Adjoint

namespace Datum

section Symmetric

variable {ι : Type} [Fintype ι] [DecidableEq ι] {V : Type*} [AddCommGroup V] [Module ℂ V]
  (b : Module.Basis ι ℂ V) {d : Datum ℂ ℂ ι}

/-- The tensor power of the charge operator is diagonal in the basis of pure tensors of basis
vectors, with entries the products of the charges of the letters. -/
theorem powμ_piTensorProduct (d : Datum ℂ ℂ ι) (n : ℕ) (f : Fin n → ι) :
    d.powμ b n ((Basis.piTensorProduct fun _ : Fin n => b) f) =
      (∏ s, d.μ (f s)) • (Basis.piTensorProduct fun _ : Fin n => b) f := by
  rw [Basis.piTensorProduct_apply, powμ, PiTensorProduct.map_tprod]
  have h1 : (fun j : Fin n => d.opμ b (b (f j))) = fun j => d.μ (f j) • b (f j) := by
    funext j
    rw [opμ, Matrix.toLin_self]
    simp [Matrix.diagonal_apply]
  rw [h1, MultilinearMap.map_smul_univ]

variable [FiniteDimensional ℂ V] {w : ι → ℝ} (a z : ℂˣ) (ha : (a : ℂ) = -(Complex.I * d.a))
  (hz : (z : ℂ) = Complex.I * (d.q - d.q⁻¹))

/-- For a symmetric datum, every operator of the tensor representation has an adjoint in the
representation, for the Hermitian form on the tensor power in which the pure tensors of basis
vectors are orthogonal with the products of the weights of their letters as squared norms. -/
theorem IsSymmetric.exists_weightedAdjoint_rep (h : d.IsSymmetric w) (k : ℕ)
    (x : BMWAlgebraB ℂ a z k) :
    ∃ y : BMWAlgebraB ℂ a z k,
      LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin k => b)
          (Basis.piTensorProduct fun _ : Fin k => b)
          (d.rep b Complex.I Complex.I_mul_I a z ha hz k y) =
        AdjointClosed.weightedAdjoint (fun f : Fin k → ι => ∏ s, w (f s))
          (LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin k => b)
            (Basis.piTensorProduct fun _ : Fin k => b)
            (d.rep b Complex.I Complex.I_mul_I a z ha hz k x)) := by
  have hw : ∀ i, w i ≠ 0 := fun i => (h.w_pos i).ne'
  have hW : ∀ f : Fin k → ι, ∏ s, w (f s) ≠ 0 := fun f =>
    Finset.prod_ne_zero_iff.mpr fun s _ => hw (f s)
  refine BMWAlgebraB.induction_g a z (C := fun x => ∃ y : BMWAlgebraB ℂ a z k,
      LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin k => b)
          (Basis.piTensorProduct fun _ : Fin k => b)
          (d.rep b Complex.I Complex.I_mul_I a z ha hz k y) =
        AdjointClosed.weightedAdjoint (fun f : Fin k → ι => ∏ s, w (f s))
          (LinearMap.toMatrix (Basis.piTensorProduct fun _ : Fin k => b)
            (Basis.piTensorProduct fun _ : Fin k => b)
            (d.rep b Complex.I Complex.I_mul_I a z ha hz k x)))
    (fun r => ?_) (fun j => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_) x
  · exact AdjointClosed.exists_weightedAdjoint_algebraMap _ _ _ hW r
  · refine ⟨-BMWAlgebraB.g a z j, ?_⟩
    rw [map_neg, rep_g, map_neg, map_smul, AdjointClosed.weightedAdjoint_smul, siteX,
      opX, weightedAdjoint_toMatrix_adjacentSite_op₂ b w hw d.matX h.matX_symm k j,
      Complex.conj_I, neg_smul]
  · exact AdjointClosed.exists_weightedAdjoint_add _ _ _ hx hy
  · exact AdjointClosed.exists_weightedAdjoint_mul _ _ _ hW hx hy

/-- For a symmetric datum, a Birman–Murakami–Wenzl algebra that acts faithfully in the tensor
representation is a semisimple ring. -/
theorem IsSymmetric.isSemisimpleRing_of_rep_injective (h : d.IsSymmetric w) (k : ℕ)
    (hinj : Function.Injective (d.rep b Complex.I Complex.I_mul_I a z ha hz k)) :
    IsSemisimpleRing (BMWAlgebraB ℂ a z k) :=
  AdjointClosed.isSemisimpleRing_of_weightedAdjoint (Basis.piTensorProduct fun _ : Fin k => b)
    (d.rep b Complex.I Complex.I_mul_I a z ha hz k) hinj (fun f : Fin k → ι => ∏ s, w (f s))
    (fun f => Finset.prod_pos fun s _ => h.w_pos (f s))
    (h.exists_weightedAdjoint_rep b a z ha hz k)

/-- For a symmetric datum with non-zero loop value, the Markov trace of the tensor
representation is non-degenerate on the image: an element acting non-trivially has a partner
whose product with it has non-zero Markov trace. -/
theorem IsSymmetric.exists_markovTrace_mul_ne_zero (h : d.IsSymmetric w)
    (hδ : d.loopValue ≠ 0) (k : ℕ) (c : BMWAlgebraB ℂ a z k)
    (hc : d.rep b Complex.I Complex.I_mul_I a z ha hz k c ≠ 0) :
    ∃ y : BMWAlgebraB ℂ a z k,
      d.markovTrace b Complex.I Complex.I_mul_I a z ha hz k (y * c) ≠ 0 := by
  have hμ : ∀ i, 0 < (d.μ i).re ∧ d.μ i = ((d.μ i).re : ℂ) := by
    intro i
    obtain ⟨r, hr, hri⟩ := h.μ_pos i
    rw [hri, Complex.ofReal_re]
    exact ⟨hr, rfl⟩
  obtain ⟨y, hy⟩ := AdjointClosed.exists_trace_mul_ne_zero_of_weightedAdjoint
    (Basis.piTensorProduct fun _ : Fin k => b) (d.rep b Complex.I Complex.I_mul_I a z ha hz k)
    (fun f : Fin k → ι => ∏ s, w (f s)) (fun f : Fin k → ι => ∏ s, (d.μ (f s)).re)
    (fun f => Finset.prod_pos fun s _ => h.w_pos (f s))
    (fun f => Finset.prod_pos fun s _ => (hμ (f s)).1) (d.powμ b k)
    (fun f => by
      rw [powμ_piTensorProduct, Complex.ofReal_prod]
      congr 1
      exact Finset.prod_congr rfl fun s _ => (hμ (f s)).2)
    (h.exists_weightedAdjoint_rep b a z ha hz k) c hc
  refine ⟨y, ?_⟩
  rw [markovTrace_apply]
  exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hδ)) hy

end Symmetric

end Datum

section Point

/-- At a real parameter `q > 1`, an algebra of the tower that acts faithfully in the tensor
representation of the vector representation of an odd orthogonal quantum group is a semisimple
ring. -/
theorem isSemisimpleRing_of_rep_injective (q : ℝ) (hq : 1 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ) (a z : ℂˣ)
    (ha : (a : ℂ) = -(Complex.I * ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).a))
    (hz : (z : ℂ) = Complex.I * (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q -
      ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q⁻¹)) (k : ℕ)
    (hinj : Function.Injective (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).rep
      (Pi.basisFun ℂ (Idx Unit m)) Complex.I Complex.I_mul_I a z ha hz k)) :
    IsSemisimpleRing (BMWAlgebraB ℂ a z k) := by
  obtain ⟨w, hw⟩ := Datum.exists_isSymmetric_unit_iter q (zero_lt_one.trans hq) hqC hzC m
  exact hw.isSemisimpleRing_of_rep_injective _ a z ha hz k hinj

/-- At a real parameter `q > 1`, the Markov trace of the tensor representation of the vector
representation of an odd orthogonal quantum group is non-degenerate on the image: an element
acting non-trivially has a partner whose product with it has non-zero Markov trace. -/
theorem exists_markovTrace_mul_ne_zero (q : ℝ) (hq : 1 < q) (hqC : (q : ℂ) ≠ 0)
    (hzC : (q : ℂ) ^ 2 - 1 ≠ 0) (m : ℕ) (a z : ℂˣ)
    (ha : (a : ℂ) = -(Complex.I * ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).a))
    (hz : (z : ℂ) = Complex.I * (((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q -
      ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).q⁻¹))
    (hδ : ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).loopValue ≠ 0) (k : ℕ)
    (c : BMWAlgebraB ℂ a z k)
    (hc : ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).rep (Pi.basisFun ℂ (Idx Unit m)) Complex.I
      Complex.I_mul_I a z ha hz k c ≠ 0) :
    ∃ y : BMWAlgebraB ℂ a z k, ((Datum.unit ℂ ℂ (q : ℂ) hqC hzC).iter m).markovTrace
      (Pi.basisFun ℂ (Idx Unit m)) Complex.I Complex.I_mul_I a z ha hz k (y * c) ≠ 0 := by
  obtain ⟨w, hw⟩ := Datum.exists_isSymmetric_unit_iter q (zero_lt_one.trans hq) hqC hzC m
  exact hw.exists_markovTrace_mul_ne_zero _ a z ha hz hδ k c hc

end Point

end BMW
