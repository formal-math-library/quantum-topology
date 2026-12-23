/-
The law of Givental's action of products of R-matrices.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.RMatrixLaws
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.MixedSum
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Substitution
import Canon.Lemmas.StableMappingClass.Recon.GraphGlue.Integral
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Assembly

/-!
# The action of `R`-matrices is an action

On Deligne–Mumford data, for a multilinear family of even classes natural in the labels, acting by
`R₂` and then by `R₁` is acting by `R₁R₂`.

Route: the vertices of the second action are sums over graphs with the edges of `R₂`.  The legs of
these graphs receive `R₂⁻¹(ψ)`, which moves onto the legs and edges of `R₁`; then the edge series
add up to `E₂ + (R₂⁻¹ ⊗ R₂⁻¹)E₁`, the edge series of `R₁R₂`.

## Main results

* `RMatrix.invCoeff_of_series_mul`, `RMatrix.edgeCoeff_of_series_mul`: the series of a product.
* `ModuliIntersectionData.IsDeligneMumford.isRMatrixAction_mul_iff`: `R₁(R₂Θ) = (R₁R₂)Θ`.
-/

open Finset TensorProduct AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli
  StableMappingClass.Recon

noncomputable section

namespace RMatrix

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {η : LinearMap.BilinForm ℂ V} {R₁ R₂ R : RMatrix η}

omit [FiniteDimensional ℂ V] in
/-- The inverse series of a product is the product of the inverse series, in the other order. -/
theorem invCoeff_of_series_mul (hR : R.series = R₁.series * R₂.series) (k : ℕ) :
    R.invCoeff k = ∑ i ∈ range (k + 1), R₂.invCoeff (k - i) * R₁.invCoeff i := by
  have hinv : ∀ S : RMatrix η, S.series * PowerSeries.invOfUnit S.series 1 = 1 ∧
      PowerSeries.invOfUnit S.series 1 * S.series = 1 := fun S =>
    ⟨PowerSeries.mul_invOfUnit _ 1 (by rw [S.constantCoeff_series, Units.val_one]),
      PowerSeries.invOfUnit_mul _ 1 (by rw [S.constantCoeff_series, Units.val_one])⟩
  have h : PowerSeries.invOfUnit R.series 1 =
      PowerSeries.invOfUnit R₂.series 1 * PowerSeries.invOfUnit R₁.series 1 := by
    refine left_inv_eq_right_inv (hinv R).2 ?_
    rw [hR, mul_assoc, ← mul_assoc R₂.series, (hinv R₂).1, one_mul, (hinv R₁).1]
  rw [RMatrix.invCoeff, h, PowerSeries.coeff_mul, ← Finset.Nat.sum_antidiagonal_swap,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rfl

/-- **The edge series of a product** is `E₂ + (R₂⁻¹ ⊗ R₂⁻¹)E₁`. -/
theorem edgeCoeff_of_series_mul (hη : η.Nondegenerate) (hs : η.IsSymm)
    (hR : R.series = R₁.series * R₂.series) (a c : ℕ) :
    R.edgeCoeff hη a c = R₂.edgeCoeff hη a c + ∑ i ∈ range (a + 1), ∑ j ∈ range (c + 1),
      TensorProduct.map (R₂.invCoeff (a - i)) (R₂.invCoeff (c - j)) (R₁.edgeCoeff hη i j) := by
  let F := fun (X : ℕ → ℕ → V ⊗[ℂ] V) (a c : ℕ) => ∑ i ∈ range (a + 1), ∑ j ∈ range (c + 1),
    TensorProduct.map (R₂.invCoeff (a - i)) (R₂.invCoeff (c - j)) (X i j)
  refine (eq_edgeCoeff hη hs R (fun a c => R₂.edgeCoeff hη a c + F (R₁.edgeCoeff hη) a c)
    (fun a c => ?_) a c).symm
  have hfst : (if a = 0 then 0 else F (R₁.edgeCoeff hη) (a - 1) c) =
      F (fun i j => if i = 0 then 0 else R₁.edgeCoeff hη (i - 1) j) a c := by
    rcases a with _ | a
    · simp [F]
    · simp [F, Finset.sum_range_succ' _ (a + 1)]
  have hsnd : (if c = 0 then 0 else F (R₁.edgeCoeff hη) a (c - 1)) =
      F (fun i j => if j = 0 then 0 else R₁.edgeCoeff hη i (j - 1)) a c := by
    rcases c with _ | c
    · simp [F]
    · simp [F, Finset.sum_range_succ' _ (c + 1)]
  have hdef : F (R₁.defectCoeff hη) a c =
      TensorProduct.map (R₂.invCoeff a) (R₂.invCoeff c) (η.copairing hη) -
        TensorProduct.map (R.invCoeff a) (R.invCoeff c) (η.copairing hη) := by
    simp only [F, RMatrix.defectCoeff, map_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·) ?_ ?_
    · rw [Finset.sum_eq_single 0 (fun i _ hi => by simp [hi]) (by simp),
        Finset.sum_eq_single 0 (fun j _ hj => by simp [hj]) (by simp)]
      simp
    · rw [invCoeff_of_series_mul hR, invCoeff_of_series_mul hR]
      have hmap : ∀ (A B : ℕ → Module.End ℂ V) (s t : Finset ℕ),
          TensorProduct.map (∑ i ∈ s, A i) (∑ j ∈ t, B j) (η.copairing hη) =
            ∑ j ∈ t, ∑ i ∈ s, TensorProduct.map (A i) (B j) (η.copairing hη) := fun A B s t => by
        show TensorProduct.mapBilinear (RingHom.id ℂ) V V V V (∑ i ∈ s, A i) (∑ j ∈ t, B j)
          (η.copairing hη) = _
        simp only [map_sum, LinearMap.sum_apply, TensorProduct.mapBilinear_apply]
      rw [hmap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Module.End.mul_eq_comp, TensorProduct.map_comp,
        LinearMap.comp_apply]
  calc _ = ((if a = 0 then 0 else R₂.edgeCoeff hη (a - 1) c) +
          (if c = 0 then 0 else R₂.edgeCoeff hη a (c - 1))) +
        ((if a = 0 then 0 else F (R₁.edgeCoeff hη) (a - 1) c) +
          (if c = 0 then 0 else F (R₁.edgeCoeff hη) a (c - 1))) := by
        simp only [F]
        split_ifs <;> simp [add_add_add_comm]
    _ = R₂.defectCoeff hη a c + F (R₁.defectCoeff hη) a c := by
        rw [edgeCoeff_mul_add hη hs, hfst, hsnd]
        refine congrArg (R₂.defectCoeff hη a c + ·) ?_
        simp only [F, ← Finset.sum_add_distrib, ← map_add, edgeCoeff_mul_add hη hs]
    _ = _ := by
        rw [hdef, RMatrix.defectCoeff, RMatrix.defectCoeff]
        abel

end RMatrix

namespace StableMappingClass.Recon

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {r : ℕ} (b : Module.Basis (Fin r) ℂ V)

/-- The coordinates of the value of an operator. -/
theorem repr_apply_eq_sum (A : Module.End ℂ V) (w : V) (l : Fin r) :
    b.repr (A w) l = ∑ u, b.repr w u * b.repr (A (b u)) l := by
  conv_lhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]

/-- The coordinates of a tensor moved by two operators. -/
theorem repr_map_eq_sum (A B : Module.End ℂ V) (t : V ⊗[ℂ] V) (l m : Fin r) :
    (b.tensorProduct b).repr (TensorProduct.map A B t) (l, m) =
      ∑ u, ∑ v, (b.tensorProduct b).repr t (u, v) *
        (b.repr (A (b u)) l * b.repr (B (b v)) m) := by
  conv_lhs => rw [← (b.tensorProduct b).sum_repr t]
  rw [map_sum, map_sum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  rw [map_smul, map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_apply',
    TensorProduct.map_tmul, Module.Basis.tensorProduct_repr_tmul_apply, smul_eq_mul, smul_eq_mul,
    mul_comm (b.repr (B (b v)) m)]

variable {M : ModuliIntersectionData.{1}} {E : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}

/-- A product of powers of `ψ` raises the powers of a sum over graphs. -/
theorem GluingCalculus.psiProduct_mul_graphCoeff (C : GluingCalculus M) (H : IntersectionFacts M)
    (hc : IsVertexClass c) (hE : ∀ x y, E x y = E y x) (N : ℕ) {g n : ℕ} (h : 2 < 2 * g + n)
    (k : Fin n → ℕ) (q : Fin n → ℕ × Fin r) :
    psiProduct M k * graphCoeff M E c N g n q =
      graphCoeff M E c N g n (fun a => ((q a).1 + k a, (q a).2)) := by
  have hl : ∀ l : List (Fin n), l.Nodup →
      (l.map fun a => M.psiClass a ^ k a).prod * graphCoeff M E c N g n q =
        graphCoeff M E c N g n
          (fun a => if a ∈ l then ((q a).1 + k a, (q a).2) else q a) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, mul_assoc, ih hl.2,
        C.psiClass_pow_mul_graphCoeff H hc hE N h]
      refine congrArg _ (funext fun i => ?_)
      rcases eq_or_ne i a with rfl | hi
      · simp [hl.1]
      · simp [hi]
  have h1 := hl (List.finRange n) (List.nodup_finRange n)
  simp only [List.mem_finRange, if_true, ← List.ofFn_eq_map] at h1
  exact h1

end StableMappingClass.Recon

namespace ModuliIntersectionData.IsDeligneMumford

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V}

/-- **`R₁(R₂Θ) = (R₁R₂)Θ`** on Deligne–Mumford data, for a multilinear family `Θ` of even classes
natural in the labels. -/
theorem isRMatrixAction_mul_iff (hM : M.IsDeligneMumford) (hη : η.Nondegenerate) (hs : η.IsSymm)
    {R₁ R₂ R : RMatrix η} (hR : R.series = R₁.series * R₂.series) {Θ Ω₂ : M.ClassFamily V}
    (W : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)))
    (hW : ∀ g n, 2 < 2 * g + n → ∀ v, Θ g n v = W g n v)
    (hWeven : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W g m v))
    (hWrel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W g m v) = W g m (v ∘ σ))
    (h₂ : M.IsRMatrixAction hη R₂ Θ Ω₂) (Ω : M.ClassFamily V) :
    M.IsRMatrixAction hη R₁ Ω₂ Ω ↔ M.IsRMatrixAction hη R Θ Ω := by
  classical
  have H := intersectionFacts_of_isDeligneMumford hM
  have G := graphGlueFacts_of_isDeligneMumford hM
  have C := gluingCalculus_of_isDeligneMumford hM
  have hψ : PsiGluingFacts M := C.toPsiGluingFacts
  let b := Module.finBasis ℂ V
  have hcv := isVertexClass_vertexCoeff hψ W hWeven hWrel b
  have hvan := fun g m (h : 2 < 2 * g + m) q a ha => vertexCoeff_eq_zero W H b (g := g) h q a ha
  have hE₂ := edgeMatrix_symm hη R₂ b hs
  let T : ℕ × Fin (Module.finrank ℂ V) → ℕ × Fin (Module.finrank ℂ V) → ℂ := fun x x' =>
    if x.1 ≤ x'.1 then b.repr (R₂.invCoeff (x'.1 - x.1) (b x.2)) x'.2 else 0
  have hT : ∀ x x', x'.1 < x.1 → T x x' = 0 := fun x x' hx => if_neg (by omega)
  have hE₁ := substMatrix_symm T _ (edgeMatrix_symm hη R₁ b hs)
  -- the vertices of the second action
  let W₂ : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
    fun g n => ∑ N ∈ range (3 * g + n - 2), ∑ p ∈ Fintype.piFinset fun _ : Fin n => nodeIndex g n _,
      ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun a =>
        (b.coord (p a).2).comp (R₂.invCoeff (p a).1)).smulRight
        (graphCoeff M (edgeMatrix hη R₂ b) (vertexCoeff M W b) N g n p)
  have hW₂v : ∀ g n v, W₂ g n v = actionSum W R₂ b hη g n v := fun g n v => by
    simp [W₂, actionSum, legCoeff]
  have hW₂ : ∀ g n, 2 < 2 * g + n → ∀ v, Ω₂ g n v = W₂ g n v := fun g n h v =>
    ((isRMatrixAction_iff W hW R₂ H G hψ hWeven hWrel b Ω₂).1 h₂ g n h v).trans (hW₂v g n v).symm
  have hW₂even : ∀ g m, 2 < 2 * g + m → ∀ v, IsEvenClass (W₂ g m v) := fun g m h v => by
    rw [hW₂v]
    exact IsEvenClass.sum fun N _ => IsEvenClass.sum fun p _ =>
      (C.isEvenClass_graphCoeff H hcv hE₂ N h p).smul _
  have hW₂rel : ∀ g m, 2 < 2 * g + m → ∀ (σ : Equiv.Perm (Fin m)) v,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (W₂ g m v) = W₂ g m (v ∘ σ) :=
    fun g m h σ v => by
      rw [hW₂v, hW₂v, actionSum, actionSum, map_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [map_sum]
      refine Finset.sum_bij' (fun p _ => p ∘ σ) (fun p _ => p ∘ σ.symm) ?_ ?_ ?_ ?_ ?_
      · exact fun p hp => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hp _
      · exact fun p hp => Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.1 hp _
      · exact fun p _ => funext fun a => by simp
      · exact fun p _ => funext fun a => by simp
      · intro p _
        rw [map_smul, C.pullback_relabel_graphCoeff H hcv hE₂ N h]
        refine congrArg (· • _) ?_
        simp only [legCoeff, Function.comp_apply]
        exact (Equiv.prod_comp σ fun a => b.repr (R₂.invCoeff (p a).1 (v a)) (p a).2).symm
  let G₂ : ∀ g n, (Fin n → ℕ × Fin (Module.finrank ℂ V)) → ComplexCohomology (M.space g n) :=
    fun g n q => ∑ N ∈ range (3 * g + n - 2),
      graphCoeff M (edgeMatrix hη R₂ b) (vertexCoeff M W b) N g n q
  have hG₂ : IsVertexClass G₂ :=
    { isEvenClass := fun g m h q => IsEvenClass.sum fun N _ =>
        C.isEvenClass_graphCoeff H hcv hE₂ N h q
      relabel := fun g m h σ q => by
        simp only [G₂, map_sum, C.pullback_relabel_graphCoeff H hcv hE₂ _ h]
      psiClass_mul := fun g m h j q => by
        simp only [G₂, Finset.mul_sum, C.psiClass_mul_graphCoeff H hcv hE₂ _ g m h] }
  -- the vertices of the first action are those of the second graphs with `T` substituted
  have hc₂ : ∀ g n, 2 < 2 * g + n → ∀ p, vertexCoeff M W₂ b g n p =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin n => nodeIndex g n _),
        (∏ a, T (p a) (q a)) • G₂ g n q := by
    intro g n h p
    let I := Fintype.piFinset (fun _ : Fin n => nodeIndex g n (Module.finrank ℂ V))
    let sh : (Fin n → ℕ × Fin (Module.finrank ℂ V)) → Fin n → ℕ × Fin (Module.finrank ℂ V) :=
      fun q a => ((q a).1 + (p a).1, (q a).2)
    calc vertexCoeff M W₂ b g n p = ∑ q ∈ I, (∏ a, T (p a) (sh q a)) • G₂ g n (sh q) := by
          rw [vertexCoeff, ← (isEvenClass_psiProduct _).commute _ |>.eq, hW₂v, actionSum,
            Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.smul_sum, mul_smul_comm, Finset.mul_sum]
          refine congrArg₂ (· • ·) ?_ ?_
          · refine Finset.prod_congr rfl fun a _ => ?_
            simp [T, sh]
          · exact Finset.sum_congr rfl fun N _ => C.psiProduct_mul_graphCoeff H hcv hE₂ N h _ _
      _ = ∑ q ∈ I.image sh, (∏ a, T (p a) (q a)) • G₂ g n q := by
          rw [Finset.sum_image]
          intro q _ q' _ hqq
          funext a
          have := congrFun hqq a
          simp only [sh, Prod.mk.injEq, add_left_inj] at this
          exact Prod.ext this.1 this.2
      _ = ∑ q ∈ I.image sh ∪ I, (∏ a, T (p a) (q a)) • G₂ g n q := by
          refine Finset.sum_subset Finset.subset_union_left fun q hq hq' => ?_
          have hqI := (Finset.mem_union.1 hq).resolve_left hq'
          obtain ⟨a, ha⟩ : ∃ a, (q a).1 < (p a).1 := by
            by_contra hall
            push Not at hall
            refine hq' (Finset.mem_image.2 ⟨fun a => ((q a).1 - (p a).1, (q a).2), ?_, funext
              fun a => Prod.ext (Nat.sub_add_cancel (hall a)) rfl⟩)
            refine Fintype.mem_piFinset.2 fun a => ?_
            have := Fintype.mem_piFinset.1 hqI a
            simp only [nodeIndex, mem_product, mem_range, mem_univ, and_true] at this ⊢
            omega
          rw [Finset.prod_eq_zero (mem_univ a) (hT _ _ ha), zero_smul]
      _ = _ := by
          refine (Finset.sum_subset Finset.subset_union_right fun q _ hq => ?_).symm
          obtain ⟨a, ha⟩ : ∃ a, q a ∉ nodeIndex g n _ := by
            by_contra hall
            push Not at hall
            exact hq (Fintype.mem_piFinset.2 hall)
          rw [show G₂ g n q = 0 from Finset.sum_eq_zero fun N _ => C.graphCoeff_eq_zero_of_le H hcv
            hE₂ N h a q (by simpa [nodeIndex] using ha), smul_zero]
  -- the edge numbers of the product
  have hedge : edgeMatrix hη R b =
      fun x y => substMatrix T (edgeMatrix hη R₁ b) x y + edgeMatrix hη R₂ b x y := by
    funext x y
    simp only [StableMappingClass.Recon.edgeMatrix, RMatrix.edgeCoeff_of_series_mul hη hs hR, map_add,
      map_sum, Finsupp.add_apply, Finsupp.finsetSum_apply, repr_map_eq_sum, substMatrix,
      Finset.sum_product]
    rw [add_comm]
    refine congrArg (· + _) (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun j hj =>
      Finset.sum_congr rfl fun v _ => ?_
    rw [mem_range] at hi hj
    simp [T, Nat.lt_succ_iff.1 hi, Nat.lt_succ_iff.1 hj]
  -- the two sums
  have key : ∀ g n, 2 < 2 * g + n → ∀ v, actionSum W₂ R₁ b hη g n v = actionSum W R b hη g n v := by
    intro g n h v
    let I := Fintype.piFinset (fun _ : Fin n => nodeIndex g n (Module.finrank ℂ V))
    have hleg : ∀ q ∈ I, ∑ p ∈ I, legCoeff R₁ b v p * ∏ a, T (p a) (q a) = legCoeff R b v q := by
      intro q hq
      simp only [I, legCoeff, ← Finset.prod_mul_distrib]
      rw [← Finset.prod_univ_sum (fun _ => nodeIndex g n (Module.finrank ℂ V))
        (fun a x => b.repr (R₁.invCoeff x.1 (v a)) x.2 * T x (q a))]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hqa := Fintype.mem_piFinset.1 hq a
      simp only [nodeIndex, mem_product, mem_range, mem_univ, and_true] at hqa
      rw [RMatrix.invCoeff_of_series_mul hR, LinearMap.sum_apply, map_sum, Finsupp.finsetSum_apply,
        nodeIndex, Finset.sum_product,
        ← Finset.sum_subset (Finset.range_subset_range.2 hqa) fun i _ hi =>
          Finset.sum_eq_zero fun u _ => by
            rw [hT _ _ (by simpa [Nat.lt_succ_iff] using hi), mul_zero]]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Module.End.mul_apply, repr_apply_eq_sum]
      exact Finset.sum_congr rfl fun u _ => by simp [T, Nat.lt_succ_iff.1 (mem_range.1 hi)]
    have hsub := fun N => C.graphCoeff_subst H hG₂ (edgeMatrix_symm hη R₁ b hs) hT hc₂ N g n h
      (3 * g + n - 2) le_rfl
    calc actionSum W₂ R₁ b hη g n v
        = ∑ N ∈ range (3 * g + n - 2), ∑ q ∈ I, legCoeff R b v q •
            graphCoeff M (substMatrix T (edgeMatrix hη R₁ b)) G₂ N g n q := by
          refine Finset.sum_congr rfl fun N _ => ?_
          simp only [hsub, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun q hq => by rw [← Finset.sum_smul, hleg q hq]
      _ = ∑ N ∈ range (3 * g + n - 2), ∑ q ∈ I, legCoeff R b v q •
            graphCoeff M (edgeMatrix hη R b) (vertexCoeff M W b) N g n q := by
          rw [Finset.sum_comm]
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.smul_sum, ← Finset.smul_sum, hedge,
            sum_graphCoeff_eq_sum_graphCoeff_add H G hcv.toIsColouredFamily hvan
              (fun g n _ p => rfl) h q]
      _ = _ := rfl
  rw [isRMatrixAction_iff W₂ hW₂ R₁ H G hψ hW₂even hW₂rel b Ω,
    isRMatrixAction_iff W hW R H G hψ hWeven hWrel b Ω]
  exact forall₄_congr fun g n h v => by rw [key g n h v]

end ModuliIntersectionData.IsDeligneMumford

end
