import Canon.Aarhus.Proofs.ForestClosureChords
import Canon.Aarhus.Proofs.ForestClosureDegree
import Canon.Aarhus.Proofs.GaussDeterminant
import Canon.Aarhus.Proofs.StrutPairing
import Canon.Lemmas.Jacobi.Forest.PBWFiltration
import Canon.Lemmas.RingTheory.GradedCompletionExpMul
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# The negative-dimensional integral of a Gaussian

This is the main proposition of part III of the work of Bar-Natan, Garoufalidis, Rozansky and
Thurston. The map `j_n` after the symmetrisation map, in the algebra of trivalent graphs modulo
those of degree greater than `n`, sends a Gaussian series with matrix `Λ` to `det(-Λ)^n` times
its formal Gaussian integral.

## Main definitions

* `Jacobi.closedValue K k n`: the class of `j_n ∘ χ`, a circle counting `-2n`.

## Main results

* `Jacobi.closedValue_of_mul_pow`: its value on a diagram beside a power of a quadratic.
* `Jacobi.sum_closedValue_eq_sum_mul_pow`: its values on the terms of a series.
* `Jacobi.sum_closedValue_eq`: the main proposition.
-/

noncomputable section

open Canon.FiniteType Canon.FiniteType.LeggedGraph

namespace Canon.FiniteType.LeggedGraph

variable {L L' ι : Type} {R : Type} [CommRing R] [Fintype L] [Fintype L'] [Fintype ι] {M : Type*}
  [AddCommGroup M] [Module R M] (φ : LeggedSpace R Empty →ₗ[R] M) (δ : R) (n : ℕ)

/-- The balanced sum beside weighted struts does not see the names of the legs. -/
theorem gaussTerm_mapLegsCls (Λ : Matrix ι ι R) (m : ℕ) {c : L → ι} {c' : L' → ι} (π : L ≃ L')
    (h : ∀ l, c' (π l) = c l) (u : LeggedSpace R L) :
    gaussTerm φ δ n Λ m c' (mapLegsCls R π u) = gaussTerm φ δ n Λ m c u := by
  rw [gaussTerm_apply, gaussTerm_apply]
  refine Finset.sum_congr rfl fun p _ => congrArg _ ?_
  rw [unionCls_mapLegsCls_left]
  refine balancedSum_mapLegsCls φ δ n _ ?_ _
  rintro (l | x)
  · exact h l
  · rfl

/-- One weighted strut taken to the graph. -/
theorem gaussTerm_succ (Λ : Matrix ι ι R) (m : ℕ) (c : L → ι) (u : LeggedSpace R L) :
    gaussTerm φ δ n Λ (m + 1) c u = ∑ a, ∑ b, Λ a b •
      gaussTerm φ δ n Λ m (Sum.elim c ![a, b]) (unionCls R u (cls R strut)) := by
  simp only [gaussTerm_apply, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type', ← (Fin.insertNthEquiv (fun _ => ι × ι) 0).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
  refine congrArg₂ (· • ·) ?_ ?_
  · simp [Fin.prod_univ_succ, Fin.insertNthEquiv]
  rw [cls_struts_succ 0, unionCls_comm (cls R strut) (cls R (struts m)), mapLegsCls_trans]
  conv_lhs => rw [← mapLegsCls_refl u, unionCls_mapLegsCls, unionCls_assoc, mapLegsCls_trans]
  refine balancedSum_mapLegsCls φ δ n _ ?_ _
  rintro ((l | k) | x)
  · rfl
  · fin_cases k <;> simp [strutSplit, strutColour, Fin.insertNthEquiv]
  · simp [strutSplit, strutColour, Fin.insertNthEquiv]

end Canon.FiniteType.LeggedGraph

namespace Jacobi

open TangleSpace TangleDiagram SmallDiagram

variable {K : Type} [Field K] [CharZero K] {k : ℕ}

variable (K k) in
/-- The class in `A(∅)/D_{>n}` of `j_n` of the symmetrisation, a circle counting `-2n`. -/
def closedValue (n : ℕ) : TangleSpace K (colourKinds k) →ₗ[K] Space.Truncated K n :=
  (Space.Truncated.mk K n).toLinearMap ∘ₗ
    LMO.jMap K (fun _ : Fin k => SiteKind.interval) (-(2 * n : K)) n (fun _ => Or.inl rfl) ∘ₗ
      symmetrization K (List.finRange k) (colourKinds k) (fun _ => SiteKind.interval)
        (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩)
        (fun t ht => absurd (List.mem_finRange t) ht)

/-- On a diagram it is the balanced sum. -/
theorem closedValue_of (n : ℕ) (D : TangleDiagram (Colour k)) :
    closedValue K k n (TangleSpace.of K (colourKinds k) D) =
      balancedSum (Space.leglessClass K n) (-(2 * n : K)) n (fun l => (D.legPlaces.symm l).1)
        (Space.legged K D.L (D.graph.cls K)) :=
  LMO.mk_jMap_symmetrization (-(2 * n : K)) n _ _ D

/-- It vanishes above degree `n (k + 1)`. -/
theorem closedValue_eq_zero {n d : ℕ} (hd : n * (k + 1) < d)
    {x : TangleSpace K (colourKinds k)} (hx : x ∈ TangleSpace.degreePart K (colourKinds k) d) :
    closedValue K k n x = 0 :=
  LMO.mk_jMap_eq_zero _ _ (fun _ => Or.inl rfl) hd
    (symmetrization_mem_span (List.nodup_finRange k) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) (P := fun D => D.degree = d)
      (fun _ _ _ h _ => h) hx)

/-- The quadratic `½ ∑ Λ x y • s_{xy}`. -/
def quadratic (Λ : Matrix (Colour k) (Colour k) K) : TangleSpace K (colourKinds k) :=
  (2 : K)⁻¹ • ∑ x, ∑ y, Λ x y • colouredStrut K x y

/-- The colours of the ends of a strut. -/
theorem legPlaces_strandChord (x y : Colour k) :
    ∀ i : Fin 2, ((strandChord x y).legPlaces.symm i).1 = ![x, y] i :=
  Fin.forall_fin_two.2
    ⟨TangleDiagram.site_eq (i := x) (strandChord x y) (List.mem_append_left _
        (by rw [if_pos rfl]; exact List.mem_singleton_self _)),
      TangleDiagram.site_eq (i := y) (strandChord x y) (List.mem_append_right _
        (by rw [if_pos rfl]; exact List.mem_singleton_self _))⟩

omit [CharZero K] in
/-- The graph of a strut. -/
theorem legged_strandChord (x y : Colour k) :
    Space.legged K (strandChord x y).L ((strandChord x y).graph.cls K) = cls K strut := by
  refine (Space.legged_cls _).trans ?_
  refine congrArg _ (LeggedGraph.eq_of_mate fun p => ?_)
  rcases p with ⟨v, -⟩ | i
  · exact v.elim
  · fin_cases i <;> rfl

omit [CharZero K] in
/-- The quadratic times a diagram: the diagram beside one weighted strut. -/
theorem of_mul_quadratic (Λ : Matrix (Colour k) (Colour k) K) (D : TangleDiagram (Colour k)) :
    TangleSpace.of K (colourKinds k) D * quadratic Λ = (2 : K)⁻¹ • ∑ x, ∑ y,
      Λ x y • TangleSpace.of K (colourKinds k) (D.stack (strandChord x y)) := by
  simp only [quadratic, mul_smul_comm, Finset.mul_sum, colouredStrut]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
    congrArg _ (colouredOpenAlgebra.of_mul_of K k D (strandChord x y)))

/-- **Powers of the quadratic.** The value on a diagram beside the `e`-th power of the quadratic
is `2^(-e)` times the balanced sum beside `e` weighted struts. -/
theorem closedValue_of_mul_pow (n : ℕ) (Λ : Matrix (Colour k) (Colour k) K) :
    ∀ (e : ℕ) (D : TangleDiagram (Colour k)),
      closedValue K k n (TangleSpace.of K (colourKinds k) D * quadratic Λ ^ e) =
        (2 : K)⁻¹ ^ e • gaussTerm (Space.leglessClass K n) (-(2 * n : K)) n Λ e
          (fun l => (D.legPlaces.symm l).1) (Space.legged K D.L (D.graph.cls K))
  | 0, D => by
    rw [pow_zero, pow_zero, mul_one, one_smul, closedValue_of, gaussTerm_apply,
      Fintype.sum_unique, Fin.prod_univ_zero, one_smul]
    have hu : ∀ u : LeggedSpace K D.L, unionCls K u (cls K (struts 0)) =
        mapLegsCls K (Equiv.sumEmpty D.L (Fin 0 × Fin 2)).symm u := by
      intro u
      have h0 : cls K (struts 0) =
          mapLegsCls K (Equiv.equivOfIsEmpty Empty (Fin 0 × Fin 2)) (cls K emptyLegged) := by
        rw [mapLegsCls_cls]
        refine congrArg _ (LeggedGraph.eq_of_mate fun p => ?_)
        rcases p with ⟨v, -⟩ | x
        · exact v.elim
        · exact x.1.elim0
      conv_lhs => rw [h0, ← mapLegsCls_refl u, unionCls_mapLegsCls, unionCls_emptyLegged,
        mapLegsCls_trans]
      refine LinearMap.congr_fun (congrArg (mapLegsCls K) (Equiv.ext fun l => ?_)) u
      rfl
    rw [hu]
    exact (balancedSum_mapLegsCls (Space.leglessClass K n) (-(2 * n : K)) n
      (Equiv.sumEmpty D.L (Fin 0 × Fin 2)).symm (c := fun l => (D.legPlaces.symm l).1)
      (fun _ => rfl) _).symm
  | e + 1, D => by
    rw [pow_succ', ← mul_assoc, of_mul_quadratic, smul_mul_assoc, map_smul, Finset.sum_mul,
      gaussTerm_succ, pow_succ', mul_smul]
    refine congrArg _ ?_
    simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [closedValue_of_mul_pow n Λ e, smul_comm]
    refine congrArg _ (congrArg _ ?_)
    rw [show Space.legged K (D.stack (strandChord x y)).L
        ((D.stack (strandChord x y)).graph.cls K) = _ from
      TangleDiagram.legged_stack D (strandChord x y), legged_strandChord]
    refine Eq.trans ?_ (gaussTerm_mapLegsCls (Space.leglessClass K n) (-(2 * n : K)) n Λ e
      (c' := fun l => ((D.stack (strandChord x y)).legPlaces.symm l).1) (Equiv.refl _)
      (fun l => ?_) _)
    · exact congrArg _ (mapLegsCls_refl _).symm
    rcases l with l | i
    · exact TangleDiagram.site_stack_inl D _ l
    · exact (TangleDiagram.site_stack_inr D _ i).trans (legPlaces_strandChord x y i)

/-- On a diagram without strut components the values beside all powers of the quadratic add up to
`det(-Λ)^n` times the pairing with dual struts. -/
theorem sum_closedValue_of_mul_pow {n : ℕ} {Λ : Matrix (Colour k) (Colour k) K} (hΛ : Λ.IsSymm)
    (hdet : IsUnit Λ.det) {N : ℕ} (hN : n * k + 1 ≤ N) {u : TangleSpace K (colourKinds k)}
    (hu : u ∈ strutFreePart K k) :
    ∑ e ∈ Finset.range N, algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
        closedValue K k n (u * quadratic Λ ^ e) =
      (-Λ).det ^ n • Space.Truncated.mk K n (strutPairing Λ⁻¹ u) := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨D, hD, rfl⟩ := hz
    have hN' : n * Fintype.card (Colour k) + 1 ≤ N := by rwa [Fintype.card_fin]
    have hterm : ∀ e, algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
        closedValue K k n (TangleSpace.of K (colourKinds k) D * quadratic Λ ^ e) =
        gaussCoeff K e • gaussTerm (Space.leglessClass K n) (-(2 * n : K)) n Λ e
          (fun l => (D.legPlaces.symm l).1) (Space.legged K D.L (D.graph.cls K)) := by
      intro e
      rw [closedValue_of_mul_pow, smul_smul]
      refine congrArg (· • _) ?_
      rw [gaussCoeff, one_div, mul_inv, map_mul, ← inv_pow, map_pow]
      refine congrArg _ ?_
      rw [map_inv₀, map_ofNat]
    rw [Finset.sum_congr rfl fun e _ => hterm e, ← gaussValue_eq_sum_range _ _ _ _ _ _ hN',
      gaussValue_eq_smul_wick (Λ' := Λ⁻¹) (fun J _ => Space.leglessClass_joinAllPairings K n J) hΛ
        hΛ.inv (Matrix.nonsing_inv_mul _ hdet), gaussScalar_eq_det n hΛ,
      mk_strutPairing_eq_wick _ _ _ _ hD]
  | zero => simp
  | add a b _ _ ha hb =>
    simp only [add_mul, map_add, smul_add, Finset.sum_add_distrib, ha, hb]
  | smul r a _ ha =>
    rw [map_smul, map_smul, smul_comm ((-Λ).det ^ n), ← ha, Finset.smul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [smul_mul_assoc, map_smul, smul_comm]

omit [CharZero K] in
/-- The terms of a power of a series with one term, of degree one, times a series. -/
theorem component_ofHomogeneous_pow_mul (q : TangleSpace.degreePart K (colourKinds k) 1)
    (P : GradedCompletion (TangleSpace.degreePart K (colourKinds k))) :
    ∀ e d : ℕ, GradedCompletion.component _ d (GradedCompletion.ofHomogeneous _ 1 q ^ e * P) =
      if e ≤ d then (q : TangleSpace K (colourKinds k)) ^ e * GradedCompletion.component _ (d - e) P
      else 0
  | 0, d => by simp
  | e + 1, d => by
    rw [pow_succ', mul_assoc, GradedCompletion.component_mul]
    rcases d with _ | d
    · rw [Finset.HasAntidiagonal.antidiagonal_zero, Finset.sum_singleton, GradedCompletion.component_ofHomogeneous,
        if_neg zero_ne_one, zero_mul, if_neg (Nat.not_succ_le_zero e)]
    · rw [Finset.sum_eq_single (1, d)]
      · rw [GradedCompletion.component_ofHomogeneous_self, component_ofHomogeneous_pow_mul q P e d]
        by_cases h : e ≤ d
        · rw [if_pos h, if_pos (Nat.succ_le_succ h), pow_succ', mul_assoc, Nat.succ_sub_succ]
        · rw [if_neg h, if_neg (fun h' => h (Nat.le_of_succ_le_succ h')), mul_zero]
      · rintro ⟨i, j⟩ hp hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
        rw [GradedCompletion.component_ofHomogeneous, if_neg, zero_mul]
        rintro rfl
        exact hne (by simp; omega)
      · exact fun h => absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm 1 d)) h

/-- The classes of `j_n` of the symmetrised terms of a series add up, over any range beyond
`n (k + 1)`, to those of the terms of its perturbation beside the powers of the quadratic. -/
theorem sum_closedValue_eq_sum_mul_pow {n : ℕ} (Λ : Matrix (Colour k) (Colour k) K)
    (G : GradedCompletion (TangleSpace.degreePart K (colourKinds k))) {N : ℕ}
    (hN : n * (k + 1) + 1 ≤ N) :
    ∑ d ∈ Finset.range N, closedValue K k n (GradedCompletion.component _ d G) =
      ∑ f ∈ Finset.range N, ∑ e ∈ Finset.range N, algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
        closedValue K k n
          (GradedCompletion.component _ f (gaussianPerturbation Λ G) * quadratic Λ ^ e) := by
  set P := gaussianPerturbation Λ G with hPdef
  let q : TangleSpace.degreePart K (colourKinds k) 1 :=
    ⟨quadratic Λ, Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => Submodule.sum_mem _
      fun y _ => Submodule.smul_mem _ _ (colouredStrut_mem_degreePart K x y))⟩
  set x := GradedCompletion.ofHomogeneous (TangleSpace.degreePart K (colourKinds k)) 1 q
  have hx : GradedCompletion.component _ 0 x = 0 := by
    rw [GradedCompletion.component_ofHomogeneous, if_neg zero_ne_one]
  have hneg : quadraticExp (-Λ) = GradedCompletion.exp (-x) := by
    rw [quadraticExp, ← map_neg]
    refine congrArg _ (congrArg _ (Subtype.ext ?_))
    simp [q, quadratic]
  have hGP : G = GradedCompletion.exp x * P := by
    rw [hPdef, gaussianPerturbation, hneg, ← mul_assoc, GradedCompletion.exp_mul_exp_neg hx,
      one_mul]
  let F : ℕ → ℕ → Space.Truncated K n := fun e f =>
    algebraMap ℚ K ((e.factorial : ℚ)⁻¹) •
      closedValue K k n (GradedCompletion.component _ f P * quadratic Λ ^ e)
  have hF : ∀ e f, N ≤ e + f → F e f = 0 := by
    intro e f h
    have hm := GradedCompletion.component_mem (e + f) (x ^ e * P)
    rw [component_ofHomogeneous_pow_mul q P e, if_pos (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left, colouredOpenAlgebra.mul_comm K k] at hm
    simp only [F]
    rw [closedValue_eq_zero (by omega) hm, smul_zero]
  have hd : ∀ d, closedValue K k n (GradedCompletion.component _ d G) =
      ∑ e ∈ Finset.range (d + 1), F e (d - e) := by
    intro d
    rw [hGP, GradedCompletion.component_exp_mul hx, map_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [map_smul, component_ofHomogeneous_pow_mul q P e,
      if_pos (Nat.le_of_lt_succ (Finset.mem_range.1 he)), colouredOpenAlgebra.mul_comm K k]
  have hrest : ∀ e, ∑ f ∈ Finset.range (N - e), F e f = ∑ f ∈ Finset.range N, F e f := fun e =>
    Finset.sum_subset (Finset.range_subset_range.2 (Nat.sub_le N e)) fun f _ hf => hF e f (by
      rw [Finset.mem_range, not_lt] at hf
      omega)
  rw [Finset.sum_congr rfl fun d _ => hd d, Finset.sum_range_diag_flip N F,
    Finset.sum_congr rfl fun e _ => hrest e, Finset.sum_comm]

/-- **Main proposition.** For a Gaussian series with matrix `Λ` the classes of `j_n` of the
symmetrised terms add up, over any range beyond `n (k + 1)`, to `det(-Λ)^n` times the classes of
the pairings of the terms of its perturbation with dual struts. -/
theorem sum_closedValue_eq {n : ℕ} {Λ : Matrix (Colour k) (Colour k) K}
    {G : GradedCompletion (TangleSpace.degreePart K (colourKinds k))} (hG : IsGaussian Λ G)
    (hdet : IsUnit Λ.det)
    {N : ℕ} (hN : n * (k + 1) + 1 ≤ N) :
    ∑ d ∈ Finset.range N, closedValue K k n (GradedCompletion.component _ d G) =
      (-Λ).det ^ n • ∑ d ∈ Finset.range N,
        Space.Truncated.mk K n (strutPairing Λ⁻¹
          (GradedCompletion.component _ d (gaussianPerturbation Λ G))) := by
  obtain ⟨hΛ, hP⟩ := hG
  rw [sum_closedValue_eq_sum_mul_pow Λ G hN, Finset.smul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  exact sum_closedValue_of_mul_pow hΛ hdet (by nlinarith) (hP f)

end Jacobi

end
