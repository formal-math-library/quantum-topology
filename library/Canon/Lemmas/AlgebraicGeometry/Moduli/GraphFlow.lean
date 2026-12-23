/-
The sums over stable graphs as a flow.
-/
import Canon.Lemmas.AlgebraicGeometry.Moduli.ActionLaw
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Dilaton
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv

/-!
# The sums over graphs as a flow

Give the graphs with `N` edges the weight `t^N`.  The derivative in `t` of the sum over all graphs
is its push-forward from the curves with one node, contracted there with the edge numbers.

Route: the recursion on the edges, in which the sum with `N + 1` edges has the factor `1/(N + 1)`.

## Main definitions

* `StableMappingClass.Recon.flowSum E c t g n p`: the sum over all graphs, weighted by `t^N`.
* `StableMappingClass.Recon.flowFamily E c b t g n`: the same, as a multilinear map.

## Main results

* `StableMappingClass.Recon.hasDerivAt_flowFamily`: the derivative.
* `StableMappingClass.Recon.flowFamily_mem_naturalFamilies`: the sums are natural in the points.
* `StableMappingClass.Recon.sum_flowFamily_invCoeff`: with `R⁻¹(ψ)` on the legs the sum at `t = 1`
  is that of the action of an `R`-matrix.
-/

open Finset AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {r : ℕ} (E : ℕ × Fin r → ℕ × Fin r → ℂ)
  (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n))

/-- The sum over the graphs, those with `N` edges weighted by `t^N`. -/
def flowSum (t : ℂ) (g n : ℕ) (p : Fin n → ℕ × Fin r) : ComplexCohomology (M.space g n) :=
  ∑ N ∈ range (3 * g + n - 2), t ^ N • graphCoeff M E c N g n p

/-- The powers of `t` multiply at a separating node. -/
theorem sum_pow_smul_edgePair (t : ℂ) {n D : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    (p : Fin n → ℕ × Fin r) {g₁ n₁ g₂ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)
    (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hD : 3 * g₁ + (n₁ + 1) - 2 + (3 * g₂ + (n₂ + 1) - 2) = D + 1) :
    ∑ N ∈ range D, t ^ N • edgePair M E c K F N p g₁ n₁ g₂ n₂ e =
      pairSum K F fun x y => pairClass
        (flowSum E c t g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
        (flowSum E c t g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y)) := by
  let A (x : ℕ × Fin r) (a : ℕ) := ComplexCohomology.pullback
    (ContinuousMap.fst : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₁ (n₁ + 1)))
    (t ^ a • graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
  let B (y : ℕ × Fin r) (a : ℕ) := ComplexCohomology.pullback
    (ContinuousMap.snd : C(M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1), M.space g₂ (n₂ + 1)))
    (t ^ a • graphCoeff M E c a g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y))
  have hA : ∀ x a, 3 * g₁ + (n₁ + 1) - 2 ≤ a → A x a = 0 := fun x a ha => by
    simp only [A, graphCoeff_eq_zero_of_edges E c a _ _ h₁ ha, smul_zero, map_zero]
  have hB : ∀ y a, 3 * g₂ + (n₂ + 1) - 2 ≤ a → B y a = 0 := fun y a ha => by
    simp only [B, graphCoeff_eq_zero_of_edges E c a _ _ h₂ ha, smul_zero, map_zero]
  have h : ∀ N, t ^ N • edgePair M E c K F N p g₁ n₁ g₂ n₂ e =
      pairSum K F fun x y => ∑ ab ∈ antidiagonal N, A x ab.1 * B y ab.2 := fun N => by
    rw [edgePair, ← LinearMap.lsmul_apply (R := ℂ), map_pairSum]
    refine pairSum_congr K F fun x y => ?_
    rw [LinearMap.lsmul_apply, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range, smul_sum]
    refine sum_congr rfl fun a _ => ?_
    simp only [A, B, map_smul]
    rw [smul_mul_smul_comm, ← pow_add, Nat.add_sub_cancel' (Nat.le_of_lt_succ a.2)]
    rfl
  rw [sum_congr rfl fun N _ => h N, ← pairSum_sum]
  refine pairSum_congr K F fun x y => ?_
  rw [pairClass, flowSum, flowSum, map_sum, map_sum]
  refine Eq.trans ?_ (sum_range_sum_antidiagonal (A x) (B y) (hA x) (hB y))
  rw [hD, sum_range_succ, left_eq_add]
  refine sum_eq_zero fun ab hab => ?_
  have := mem_antidiagonal.1 hab
  rcases Nat.lt_or_ge ab.1 (3 * g₁ + (n₁ + 1) - 2) with h3 | h3
  · rw [hB y _ (by omega), mul_zero]
  · rw [hA x _ h3, zero_mul]

/-- The powers of `t` at a non-separating node. -/
theorem sum_pow_smul_edgeLoop (t : ℂ) {n : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    (p : Fin n → ℕ × Fin r) {g' D : ℕ} (hD : 3 * g' + (n + 2) - 2 = D) :
    ∑ N ∈ range D, t ^ N • edgeLoop M E c K F N p g' = pairSum K F fun x y =>
      flowSum E c t g' (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y) := by
  simp only [flowSum, hD, pairSum_sum]
  refine sum_congr rfl fun N _ => ?_
  rw [edgeLoop, ← LinearMap.lsmul_apply (R := ℂ), map_pairSum]
  rfl

/-- The derivative of the sum over the graphs, for basis vectors with powers of `ψ`. -/
theorem hasDerivAt_flowSum {g n : ℕ} (h : 2 < 2 * g + n) (p : Fin n → ℕ × Fin r)
    (φ : Module.Dual ℂ (ComplexCohomology (M.space g n))) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (flowSum E c s g n p)) (φ (boundaryPush M g n
      (fun s => pairSum (3 * g + n - 2) E fun x y => pairClass
        (flowSum E c t s.genusFst (s.legs.card + 1) (Fin.snoc (fun i => p (s.label (.inl i))) x))
        (flowSum E c t s.genusSnd (s.legsᶜ.card + 1)
          (Fin.snoc (fun i => p (s.label (.inr i))) y)))
      fun z => pairSum (3 * g + n - 2) E fun x y => flowSum E c t (z.1 : ℕ) (n + 2)
        (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y))) t := by
  obtain ⟨D, hD⟩ : ∃ D, 3 * g + n - 2 = D + 1 := ⟨3 * g + n - 3, by omega⟩
  have h0 : (fun s : ℝ => φ (flowSum E c s g n p)) =
      fun s : ℝ => ∑ N ∈ range (D + 1), (s : ℂ) ^ N * φ (graphCoeff M E c N g n p) := by
    funext s
    simp only [flowSum, hD, map_sum, map_smul, smul_eq_mul]
  have h1 : HasDerivAt
      (fun s : ℝ => ∑ N ∈ range (D + 1), (s : ℂ) ^ N * φ (graphCoeff M E c N g n p))
      (∑ N ∈ range (D + 1), (N * (t : ℂ) ^ (N - 1)) * φ (graphCoeff M E c N g n p)) t :=
    HasDerivAt.fun_sum fun N _ => ((hasDerivAt_pow N (t : ℂ)).comp_ofReal).mul_const _
  rw [h0]
  refine h1.congr_deriv ?_
  have h2 : ∀ N, (((N + 1 : ℕ) : ℂ) * (t : ℂ) ^ N) * φ (graphCoeff M E c (N + 1) g n p) =
      φ ((t : ℂ) ^ N • boundaryPush M g n
        (fun s => edgePair M E c (3 * g + n - 2) E N p s.genusFst s.legs.card s.genusSnd
          s.legsᶜ.card (splitLabel s))
        (fun z => edgeLoop M E c (3 * g + n - 2) E N p (z.1 : ℕ))) := fun N => by
    rw [graphCoeff_succ, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    push_cast
    field_simp
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel, h2, Nat.cast_zero, zero_mul, add_zero]
  rw [← map_sum]
  refine congrArg φ ?_
  simp only [boundaryPush, smul_comm ((t : ℂ) ^ _) (1 / 2 : ℂ), ← smul_sum]
  refine congrArg _ ?_
  simp only [smul_add, sum_add_distrib, smul_sum]
  rw [sum_comm, sum_comm (s := range D)]
  refine congrArg₂ (· + ·) (sum_congr rfl fun s _ => ?_) (sum_congr rfl fun z _ => ?_)
  · have := s.genus_eq
    have := s.card_add_card_compl
    have := s.stable_fst
    have := s.stable_snd
    simp only [← map_smul, ← map_sum]
    exact congrArg _ (sum_pow_smul_edgePair E c t (3 * g + n - 2) E p (splitLabel s) s.stable_fst
      s.stable_snd (by omega))
  · have := z.2
    simp only [← map_smul, ← map_sum]
    exact congrArg _ (sum_pow_smul_edgeLoop E c t (3 * g + n - 2) E p (by omega))

variable {V : Type} [AddCommGroup V] [Module ℂ V] (b : Module.Basis (Fin r) ℂ V)

/-- The sum over the graphs, those with `N` edges weighted by `t^N`, as a multilinear map. -/
def flowFamily (t : ℂ) (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => V) (ComplexCohomology (M.space g n)) :=
  ∑ j : Fin n → Fin r, ((MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun a =>
    b.coord (j a)).smulRight (flowSum E c t g n fun a => (0, j a))

/-- The values in coordinates. -/
theorem flowFamily_apply (t : ℂ) (g n : ℕ) (x : Fin n → V) :
    flowFamily E c b t g n x =
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) • flowSum E c t g n fun a => (0, j a) := by
  simp [flowFamily]

/-- At `t = 0` there are only the vertices. -/
theorem flowFamily_zero (F : ∀ g n, MultilinearMap ℂ (fun _ : Fin n => V)
    (ComplexCohomology (M.space g n))) {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → V) :
    flowFamily E (vertexCoeff M F b) b 0 g n x = F g n x := by
  have h1 : F g n x = ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) • F g n fun a => b (j a) := by
    conv_lhs => rw [show x = fun a => ∑ i, b.repr (x a) i • b i from
      funext fun a => (b.sum_repr (x a)).symm]
    rw [MultilinearMap.map_sum]
    exact sum_congr rfl fun j _ => MultilinearMap.map_smul_univ (F g n) _ _
  rw [flowFamily_apply, h1]
  refine sum_congr rfl fun j _ => congrArg _ ?_
  rw [flowSum, sum_eq_single_of_mem 0 (mem_range.2 (by omega))
    fun N _ hN => by rw [zero_pow hN, zero_smul], pow_zero, one_smul, graphCoeff_zero, vertexCoeff,
    psiProduct]
  simp

/-- The coordinates of a basis vector at the last place. -/
theorem sum_prod_repr_snoc_smul {A : Type*} [AddCommGroup A] [Module ℂ A] {n : ℕ} (x : Fin n → V)
    (i : Fin r) (f : (Fin (n + 1) → Fin r) → A) :
    ∑ j : Fin (n + 1) → Fin r, (∏ a, b.repr ((Fin.snoc x (b i) : Fin (n + 1) → V) a) (j a)) • f j =
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) • f (Fin.snoc j i) := by
  rw [← (Fin.snocEquiv fun _ => Fin r).sum_comp, Fintype.sum_prod_type, sum_eq_single i]
  · refine sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snocEquiv]
  · intro i' _ hi'
    refine sum_eq_zero fun j _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp [Fin.snocEquiv, hi'.symm]
  · simp

/-- The coordinates of the vectors at the points of the two sides of a node. -/
theorem sum_prod_repr_smul_pairClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {n n₁ n₂ : ℕ} (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (x : Fin n → V)
    (A : (Fin n₁ → Fin r) → ComplexCohomology X) (B : (Fin n₂ → Fin r) → ComplexCohomology Y) :
    ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) •
        pairClass (A fun a => j (e (.inl a))) (B fun a => j (e (.inr a))) =
      pairClass (∑ j, (∏ a, b.repr (x (e (.inl a))) (j a)) • A j)
        (∑ j, (∏ a, b.repr (x (e (.inr a))) (j a)) • B j) := by
  rw [pairClass_sum_smul, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.arrowCongr e.symm (Equiv.refl _)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)) _ _ fun j => ?_
  rw [← e.prod_comp, Fintype.prod_sum_type]
  rfl

variable {E c} (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- The family of the sums is natural in the points. -/
theorem flowFamily_mem_naturalFamilies (t : ℂ) :
    (fun g n x => flowFamily E c b t g n x) ∈ M.naturalFamilies V := fun g n h =>
  ⟨⟨flowFamily E c b t g n, fun _ => rfl⟩, fun σ x => by
    dsimp only
    rw [flowFamily_apply, flowFamily_apply, map_sum]
    refine Fintype.sum_equiv (Equiv.arrowCongr σ.symm (Equiv.refl _)) _ _ fun j => ?_
    rw [map_smul]
    refine congrArg₂ (· • ·) (Equiv.prod_comp σ fun a => b.repr (x a) (j a)).symm ?_
    rw [flowSum, flowSum, map_sum]
    refine sum_congr rfl fun N _ => ?_
    rw [map_smul, C.pullback_relabel_graphCoeff H hc hE N h]
    rfl⟩

/-- Powers of `ψ` at the points. -/
theorem flowFamily_mul_psiProduct (t : ℂ) {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → V)
    (k : Fin n → ℕ) : flowFamily E c b t g n x * psiProduct M k =
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) • flowSum E c t g n fun a => (k a, j a) := by
  rw [← ((isEvenClass_psiProduct k).commute _).eq, flowFamily_apply, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, flowSum, flowSum, mul_sum]
  refine congrArg _ (sum_congr rfl fun N _ => ?_)
  rw [mul_smul_comm, C.psiProduct_mul_graphCoeff H hc hE N h]
  simp

/-- A basis vector with a power of `ψ` at the last point. -/
theorem flowFamily_snoc_mul (t : ℂ) {g n : ℕ} (h : 2 < 2 * g + (n + 1)) (x : Fin n → V)
    (y : ℕ × Fin r) :
    flowFamily E c b t g (n + 1) (Fin.snoc x (b y.2)) * M.psiClass (Fin.last n) ^ y.1 =
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) •
        flowSum E c t g (n + 1) (Fin.snoc (fun a => (0, j a)) y) := by
  have h1 := flowFamily_mul_psiProduct b C H hc hE t h (Fin.snoc x (b y.2))
    (Fin.snoc (fun _ => 0) y.1)
  rw [psiProduct, List.ofFn_succ', List.prod_concat] at h1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_zero, List.ofFn_const, List.prod_replicate,
    one_pow, one_mul] at h1
  rw [h1, sum_prod_repr_snoc_smul b x y.2 fun j => flowSum E c t g (n + 1) fun a =>
    ((Fin.snoc (fun _ => 0) y.1 : Fin (n + 1) → ℕ) a, j a)]
  refine sum_congr rfl fun j _ => congrArg _ (congrArg _ (funext fun a => ?_))
  cases a using Fin.lastCases <;> simp

/-- Basis vectors with powers of `ψ` at the last two points. -/
theorem flowFamily_snoc_snoc_mul (t : ℂ) {g n : ℕ} (h : 2 < 2 * g + (n + 2)) (x : Fin n → V)
    (y z : ℕ × Fin r) :
    flowFamily E c b t g (n + 2) (Fin.snoc (Fin.snoc x (b y.2) : Fin (n + 1) → V) (b z.2)) *
        (M.psiClass (Fin.last n).castSucc ^ y.1 * M.psiClass (Fin.last (n + 1)) ^ z.1) =
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) •
        flowSum E c t g (n + 2)
          (Fin.snoc (Fin.snoc (fun a => (0, j a)) y : Fin (n + 1) → ℕ × Fin r) z) := by
  have h1 := flowFamily_mul_psiProduct b C H hc hE t h
    (Fin.snoc (Fin.snoc x (b y.2) : Fin (n + 1) → V) (b z.2))
    (Fin.snoc (Fin.snoc (fun _ => 0) y.1 : Fin (n + 1) → ℕ) z.1)
  rw [psiProduct, List.ofFn_succ', List.prod_concat, List.ofFn_succ', List.prod_concat] at h1
  simp only [Fin.snoc_castSucc, Fin.snoc_last, pow_zero, List.ofFn_const, List.prod_replicate,
    one_pow, one_mul] at h1
  rw [h1, sum_prod_repr_snoc_smul b _ z.2 fun j => flowSum E c t g (n + 2) fun a =>
    ((Fin.snoc (Fin.snoc (fun _ => 0) y.1 : Fin (n + 1) → ℕ) z.1 : Fin (n + 2) → ℕ) a, j a),
    sum_prod_repr_snoc_smul b x y.2 fun j => flowSum E c t g (n + 2) fun a =>
    ((Fin.snoc (Fin.snoc (fun _ => 0) y.1 : Fin (n + 1) → ℕ) z.1 : Fin (n + 2) → ℕ) a,
      (Fin.snoc j z.2 : Fin (n + 2) → Fin r) a)]
  refine sum_congr rfl fun j _ => congrArg _ (congrArg _ (funext fun a => ?_))
  cases a using Fin.lastCases with
  | last => simp
  | cast a => cases a using Fin.lastCases <;> simp

omit C H hc hE in
/-- The push-forward of a contraction at the node is the contraction of the push-forwards. -/
theorem boundaryPush_pairSum {g n : ℕ} (K : ℕ)
    (Y : ∀ s : Split g n, ℕ × Fin r → ℕ × Fin r → ComplexCohomology
      (M.space s.genusFst (s.legs.card + 1) × M.space s.genusSnd (s.legsᶜ.card + 1)))
    (L : ∀ h : {g' : Fin g // (g' : ℕ) + 1 = g}, ℕ × Fin r → ℕ × Fin r →
      ComplexCohomology (M.space h.1 (n + 2))) :
    boundaryPush M g n (fun s => pairSum K E (Y s)) (fun h => pairSum K E (L h)) =
      ∑ p ∈ range K, ∑ q ∈ range K, ∑ i, ∑ l, (-E (p, i) (q, l) / 2) •
        (-∑ s, splitPush M s (Y s (p, i) (q, l)) - ∑ h, loopPush M h.2 (L h (p, i) (q, l))) := by
  simp only [boundaryPush, map_pairSum, ← pairSum_sum, ← pairSum_add, ← pairSum_smul]
  rw [pairSum, sum_product]
  refine sum_congr rfl fun p _ => ?_
  simp only [sum_product]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [neg_sub_left, add_comm, smul_neg, neg_div, neg_smul, neg_neg, smul_smul, mul_one_div]

/-- **The sums over the graphs move along their push-forward from the curves with one node.** -/
theorem hasDerivAt_flowFamily {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → V)
    (φ : Module.Dual ℂ (ComplexCohomology (M.space g n))) (t : ℝ) :
    HasDerivAt (fun u : ℝ => φ (flowFamily E c b u g n x)) (φ (∑ p ∈ range (3 * g + n - 2),
      ∑ q ∈ range (3 * g + n - 2), ∑ i, ∑ l, (-E (p, i) (q, l) / 2) •
        (-∑ s : Split g n, splitPush M s (pairClass
            (flowFamily E c b t _ _ (Fin.snoc (x ∘ s.label ∘ .inl) (b i)) *
              M.psiClass (Fin.last _) ^ p)
            (flowFamily E c b t _ _ (Fin.snoc (x ∘ s.label ∘ .inr) (b l)) *
              M.psiClass (Fin.last _) ^ q)) -
          ∑ h : {g' : Fin g // (g' : ℕ) + 1 = g}, loopPush M h.2
            (flowFamily E c b t _ _ (Fin.snoc (Fin.snoc x (b i)) (b l)) *
              (M.psiClass (Fin.last n).castSucc ^ p * M.psiClass (Fin.last _) ^ q))))) t := by
  have h1 : HasDerivAt (fun u : ℝ => φ (flowFamily E c b u g n x)) (φ (∑ j : Fin n → Fin r,
      (∏ a, b.repr (x a) (j a)) • boundaryPush M g n
        (fun s => pairSum (3 * g + n - 2) E fun y z => pairClass
          (flowSum E c t s.genusFst (s.legs.card + 1)
            (Fin.snoc (fun i => (0, j (s.label (.inl i)))) y))
          (flowSum E c t s.genusSnd (s.legsᶜ.card + 1)
            (Fin.snoc (fun i => (0, j (s.label (.inr i)))) z)))
        fun w => pairSum (3 * g + n - 2) E fun y z => flowSum E c t (w.1 : ℕ) (n + 2)
          (Fin.snoc (Fin.snoc (fun a => (0, j a)) y : Fin (n + 1) → ℕ × Fin r) z))) t := by
    simp only [flowFamily_apply, map_sum, map_smul, smul_eq_mul]
    exact HasDerivAt.fun_sum fun j _ => (hasDerivAt_flowSum E c h _ φ t).const_mul _
  refine h1.congr_deriv (congrArg φ (Eq.trans ?_ (boundaryPush_pairSum (E := E) _
    (fun s y z => pairClass
      (flowFamily E c b t _ _ (Fin.snoc (x ∘ s.label ∘ .inl) (b y.2)) *
        M.psiClass (Fin.last _) ^ y.1)
      (flowFamily E c b t _ _ (Fin.snoc (x ∘ s.label ∘ .inr) (b z.2)) *
        M.psiClass (Fin.last _) ^ z.1))
    fun _ y z => flowFamily E c b t _ _ (Fin.snoc (Fin.snoc x (b y.2)) (b z.2)) *
      (M.psiClass (Fin.last n).castSucc ^ y.1 * M.psiClass (Fin.last _) ^ z.1))))
  have hsum : ∀ {A : Type 1} [AddCommGroup A] [Module ℂ A]
      (f : (Fin n → Fin r) → ℕ × Fin r → ℕ × Fin r → A),
      ∑ j : Fin n → Fin r, (∏ a, b.repr (x a) (j a)) • pairSum (3 * g + n - 2) E (f j) =
        pairSum (3 * g + n - 2) E fun y z => ∑ j : Fin n → Fin r,
          (∏ a, b.repr (x a) (j a)) • f j y z := fun f => by
    rw [pairSum_sum]
    exact sum_congr rfl fun j _ => map_pairSum _ E (LinearMap.lsmul ℂ _ _) (f j)
  simp only [boundaryPush, smul_comm _ (1 / 2 : ℂ), ← smul_sum]
  refine congrArg _ ?_
  simp only [smul_add, sum_add_distrib, smul_sum]
  refine congrArg₂ (· + ·) (sum_comm.trans (sum_congr rfl fun s _ => ?_))
    (sum_comm.trans (sum_congr rfl fun w _ => ?_))
  · simp only [← map_smul, ← map_sum, hsum]
    refine congrArg _ (pairSum_congr _ E fun y z => ?_)
    rw [flowFamily_snoc_mul b C H hc hE t s.stable_fst, flowFamily_snoc_mul b C H hc hE t
      s.stable_snd]
    exact sum_prod_repr_smul_pairClass b (splitLabel s) x
      (fun j => flowSum E c t s.genusFst (s.legs.card + 1) (Fin.snoc (fun a => (0, j a)) y))
      fun j => flowSum E c t s.genusSnd (s.legsᶜ.card + 1) (Fin.snoc (fun a => (0, j a)) z)
  · simp only [← map_smul, ← map_sum, hsum]
    refine congrArg _ (pairSum_congr _ E fun y z => ?_)
    exact (flowFamily_snoc_snoc_mul b C H hc hE t (by have := w.2; omega) x y z).symm

/-- Substituting `R⁻¹(ψ)x` at `t = 1`. -/
theorem sum_flowFamily_invCoeff [FiniteDimensional ℂ V] {η : LinearMap.BilinForm ℂ V}
    (R : RMatrix η) {g n : ℕ} (h : 2 < 2 * g + n) (x : Fin n → V) :
    ∑ k : Fin n → Fin (3 * g + n - 2), flowFamily E c b 1 g n (fun i => R.invCoeff (k i) (x i)) *
        (List.ofFn fun i => M.psiClass i ^ (k i : ℕ)).prod =
      ∑ N ∈ range (3 * g + n - 2), ∑ p ∈ Fintype.piFinset fun _ => nodeIndex g n r,
        legCoeff R b x p • graphCoeff M E c N g n p := by
  rw [sum_comm]
  simp only [← smul_sum]
  calc _ = ∑ k : Fin n → Fin (3 * g + n - 2), ∑ j : Fin n → Fin r,
        legCoeff R b x (fun a => ((k a : ℕ), j a)) •
          ∑ N ∈ range (3 * g + n - 2), graphCoeff M E c N g n fun a => ((k a : ℕ), j a) := by
        refine sum_congr rfl fun k _ => ?_
        refine (flowFamily_mul_psiProduct b C H hc hE 1 h _ fun a => (k a : ℕ)).trans ?_
        simp only [flowSum, one_pow, one_smul]
        rfl
    _ = _ := by
        rw [← sum_product']
        refine sum_bij' (fun kj _ a => ((kj.1 a : ℕ), kj.2 a))
          (fun p hp => (fun a => ⟨(p a).1, ?_⟩, fun a => (p a).2)) ?_ ?_ ?_ ?_ ?_
        · have := Fintype.mem_piFinset.1 hp a
          simp only [nodeIndex, mem_product, mem_range] at this
          exact this.1
        · exact fun kj _ => Fintype.mem_piFinset.2 fun a => by simp [nodeIndex]
        · exact fun p _ => mem_product.2 ⟨mem_univ _, mem_univ _⟩
        · exact fun kj _ => rfl
        · exact fun p _ => rfl
        · exact fun kj _ => rfl

end StableMappingClass.Recon
