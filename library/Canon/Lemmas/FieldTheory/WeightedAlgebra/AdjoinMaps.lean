/-
Restriction to a hyperplane and pull back along a projection for theories of densities.
-/
import Canon.Lemmas.FieldTheory.BV.StrictMap
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Adjoin
import Canon.Lemmas.FieldTheory.WeightedAlgebra.Theory

/-!
# Fields of densities and a further coordinate

The fields of a weighted algebra on `ℝⁿ⁺¹` and those of its tensor product on `ℝⁿ⁺²` are related by
the restriction to the hyperplane on which the last coordinate vanishes and by the pull back along
the projection that forgets it.  Both commute with the brackets.

## Main definitions

* `BVTheory.inclusion`, `BVTheory.projection`: the hyperplane and the projection to it.

## Main results

* `BVTheory.WeightedAlgebra.isStrictMap_inclusion`: the restriction is a strict map of theories.
* `BVTheory.WeightedAlgebra.isStrictMap_projection`: so is the pull back.
-/

open scoped ContDiff
open FurtherNotions.PolyDifferential FurtherTheory.BVExamples

noncomputable section

namespace BVTheory

/-- The inclusion of the hyperplane on which the last coordinate vanishes. -/
def inclusion (n : ℕ) : Rn n →L[ℝ] Rn (n + 1) :=
  ∑ i, (EuclideanSpace.proj i).smulRight (EuclideanSpace.single i.castSucc (1 : ℝ))

/-- The projection that forgets the last coordinate. -/
def projection (n : ℕ) : Rn (n + 1) →L[ℝ] Rn n :=
  ∑ i, (EuclideanSpace.proj (Fin.castSucc i)).smulRight (EuclideanSpace.single i (1 : ℝ))

variable {n : ℕ}

theorem inclusion_castSucc (x : Rn n) (i : Fin n) : inclusion n x i.castSucc = x i := by
  simp [inclusion, Pi.single_apply]

theorem inclusion_last (x : Rn n) : inclusion n x (Fin.last n) = 0 := by
  simp [inclusion]

theorem projection_apply (x : Rn (n + 1)) (i : Fin n) : projection n x i = x i.castSucc := by
  simp [projection, Pi.single_apply]

theorem projection_inclusion (x : Rn n) : projection n (inclusion n x) = x := by
  ext i
  rw [projection_apply, inclusion_castSucc]

theorem inclusion_single (i : Fin n) :
    inclusion n (EuclideanSpace.single i 1) = EuclideanSpace.single i.castSucc 1 := by
  ext j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [inclusion_last]
  · simp [inclusion_castSucc]

theorem projection_single_castSucc (i : Fin n) :
    projection n (EuclideanSpace.single i.castSucc 1) = EuclideanSpace.single i 1 := by
  rw [← inclusion_single, projection_inclusion]

theorem projection_single_last :
    projection n (EuclideanSpace.single (Fin.last n) 1) = 0 := by
  ext j
  simp [projection_apply]

/-- The inclusion keeps the norm. -/
theorem norm_inclusion (x : Rn n) : ‖inclusion n x‖ = ‖x‖ := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc, inclusion_castSucc, inclusion_last]

/-- The projection does not raise the norm. -/
theorem norm_projection_le (x : Rn (n + 1)) : ‖projection n x‖ ≤ ‖x‖ := by
  simp only [EuclideanSpace.norm_eq, Fin.sum_univ_castSucc, projection_apply]
  exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))

section Derivatives

variable {k n' : ℕ} {E : FieldBundle n (Rn n)} {E' : FieldBundle n' (Rn n')} {s : Kernel E k}

/-- Arrays in other points and letters are smooth. -/
theorem contDiff_substArray (hs : ContDiff ℝ ∞ s) (L : Rn n' →L[ℝ] Rn n)
    (p : Fin E'.size → Option (Fin E.size)) : ContDiff ℝ ∞ (substArray (E' := E') L p k s) :=
  contDiff_pi.2 fun β => by
    unfold substArray
    split_ifs
    · exact (contDiff_pi.1 hs _).comp
        (contDiff_pi.2 fun j => L.contDiff.comp (contDiff_apply ℝ _ j))
    · exact contDiff_const

/-- Derivatives of an array in other points and letters. -/
theorem slotDeriv_substArray (hs : ContDiff ℝ ∞ s) (L : Rn n' →L[ℝ] Rn n)
    (p : Fin E'.size → Option (Fin E.size)) (i : Fin k) (v : Rn n') :
    slotDeriv i v (substArray (E' := E') L p k s) = substArray L p k (slotDeriv i (L v) s) := by
  funext y β
  rw [slotDeriv_apply i v (contDiff_substArray hs L p)]
  unfold substArray
  split_ifs with h
  · let P : (Fin k → Rn n') →L[ℝ] Fin k → Rn n :=
      ContinuousLinearMap.pi fun j => L.comp (ContinuousLinearMap.proj j)
    have hw : P (Pi.single i v) = Pi.single i (L v) := funext fun j => by
      by_cases hj : j = i
      · subst hj
        simp [P]
      · simp [P, hj]
    have hd := (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k → Fin E.size => ℝ)
      fun i => (p (β i)).get (h i)).hasFDerivAt.comp (P y)
        (hs.differentiable (by simp) (P y)).hasFDerivAt).comp y P.hasFDerivAt).fderiv
    refine (congrArg (· (Pi.single i v)) hd).trans ?_
    show fderiv ℝ s (P y) (P (Pi.single i v)) _ = _
    rw [hw]
    rfl
  · simp

end Derivatives

namespace WeightedAlgebra

section Coefficients

variable (A : WeightedAlgebra n)

theorem adjoin_linearConst_castSucc (i : Fin n) (b a : Fin A.size × Fin 4) :
    A.adjoin.linearConst i.castSucc (finProdFinEquiv b) (finProdFinEquiv a) =
      A.linearConst i b.1 a.1 * if b.2 = a.2 then 1 else 0 := by
  rw [← sum_adjoinGen_castSucc]
  refine (finProdFinEquiv.sum_comp fun g => A.adjoin.gen i.castSucc g *
    A.adjoin.mul g (finProdFinEquiv b) (finProdFinEquiv a)).symm.trans ?_
  simp [Fintype.sum_prod_type, adjoin]

theorem adjoin_linearConst_last (b a : Fin A.size × Fin 4) :
    A.adjoin.linearConst (Fin.last n) (finProdFinEquiv b) (finProdFinEquiv a) =
      if b.1 = a.1 then A.parity b.1 * extMul 1 b.2 a.2 else 0 := by
  rw [← sum_adjoinGen_last]
  refine (finProdFinEquiv.sum_comp fun g => A.adjoin.gen (Fin.last n) g *
    A.adjoin.mul g (finProdFinEquiv b) (finProdFinEquiv a)).symm.trans ?_
  simp [Fintype.sum_prod_type, adjoin]

theorem adjoin_mul (b c a : Fin A.size × Fin 4) :
    A.adjoin.mul (finProdFinEquiv b) (finProdFinEquiv c) (finProdFinEquiv a) =
      (-1) ^ (extDegree b.2 * A.degree c.1) * A.mul b.1 c.1 a.1 * extMul b.2 c.2 a.2 := by
  simp [adjoin, adjoinMul]

theorem adjoin_parity_zero (b : Fin A.size) :
    A.adjoin.parity (finProdFinEquiv (b, 0)) = A.parity b := by
  simp [adjoin, parity, extDegree]

theorem adjoin_weight (b : Fin A.size × Fin 4) :
    A.adjoin.weight (finProdFinEquiv b) = A.weight b.1 := by
  simp [adjoin]

/-- A sum over the components of the tensor product. -/
theorem sum_adjoin_prod (f : Fin A.adjoin.size → ℝ) :
    ∑ b, f b = ∑ b : Fin A.size, ∑ β : Fin 4, f (finProdFinEquiv (b, β)) :=
  (finProdFinEquiv.sum_comp f).symm.trans (Fintype.sum_prod_type _)

end Coefficients

variable (A : WeightedAlgebra (n + 1)) {k : ℕ}

/-- The components of the old algebra in the tensor product. -/
def adjoinLetter (a : Fin A.size) : Option (Fin A.adjoin.size) := some (finProdFinEquiv (a, 0))

/-- The components of the tensor product that lie in the old algebra. -/
def forgetLetter (b : Fin A.adjoin.size) : Option (Fin A.size) :=
  if (finProdFinEquiv.symm b).2 = 0 then some (finProdFinEquiv.symm b).1 else none

theorem forgetLetter_apply (a : Fin A.size) (α : Fin 4) :
    A.forgetLetter (finProdFinEquiv (a, α)) = if α = 0 then some a else none := by
  simp [forgetLetter]

variable {A}

/-- The pull back of an array of the old algebra, by components. -/
theorem substArray_projection (t : Kernel A.fields k) (y : Fin k → Rn (n + 2))
    (b : Fin k → Fin A.size) (β : Fin k → Fin 4) :
    substArray (E' := A.adjoin.fields) (projection _) A.forgetLetter k t y
      (fun j => finProdFinEquiv (b j, β j)) =
        if ∀ j, β j = 0 then t (projection _ ∘ y) b else 0 := by
  unfold substArray
  simp only [forgetLetter_apply]
  split_ifs with h h' h'
  · simp [h']
  · exact absurd (fun j => by_contra fun hj => by simpa [hj] using h j) h'
  · exact absurd (fun j => by simp [h' j]) h
  · rfl

/-- **The restriction** to the hyperplane on which the last coordinate vanishes, in the components
of the old algebra, commutes with the brackets. -/
theorem bracket_substArray_inclusion {s : Kernel A.adjoin.fields k} (hs : ContDiff ℝ ∞ s)
    (x : Rn (n + 1)) (a : Fin A.size) :
    A.bracket k (substArray (E' := A.fields) (inclusion _) A.adjoinLetter k s) x a =
      (A.adjoinLetter a).elim 0 (A.adjoin.bracket k s (inclusion _ x)) := by
  show _ = A.adjoin.bracket k s (inclusion _ x) (finProdFinEquiv (a, 0))
  have hr {k} (t : Kernel A.adjoin.fields k) (y : Fin k → Rn (n + 1)) (α : Fin k → Fin A.size) :
      substArray (E' := A.fields) (inclusion _) A.adjoinLetter k t y α =
        t (inclusion _ ∘ y) fun j => finProdFinEquiv (α j, 0) := dif_pos fun _ => rfl
  rcases k with _ | _ | _ | k
  · rfl
  · have h : ∀ β, extMul 1 β 0 = 0 := by decide
    simp only [bracket, Fin.sum_univ_castSucc (n := n + 1), sum_adjoin_prod,
      adjoin_linearConst_castSucc, adjoin_linearConst_last, h, slotDeriv_substArray hs,
      inclusion_single, hr]
    simp [Function.comp_def]
  · have h : ∀ β γ, extMul β γ 0 = if β = 0 then if γ = 0 then 1 else 0 else 0 := by decide
    have e (b c : Fin A.size) : (![finProdFinEquiv (b, 0), finProdFinEquiv (c, 0)] :
        Fin 2 → Fin A.adjoin.size) = fun j => finProdFinEquiv (![b, c] j, 0) := by
      funext j
      fin_cases j <;> rfl
    have hv : inclusion (n + 1) (firstVector n) = firstVector (n + 1) := inclusion_single 0
    simp only [bracket, sum_adjoin_prod, slotDeriv_substArray hs, adjoin_mul, adjoin_weight, h, hv,
      hr]
    simp [adjoin_parity_zero, e, extDegree, Function.comp_def]
  · rfl

/-- **The pull back** along the projection that forgets the last coordinate, with values in the old
algebra, commutes with the brackets. -/
theorem bracket_substArray_projection {s : Kernel A.fields k} (hs : ContDiff ℝ ∞ s)
    (x : Rn (n + 2)) (a : Fin A.adjoin.size) :
    A.adjoin.bracket k (substArray (E' := A.adjoin.fields) (projection _) A.forgetLetter k s) x a =
      (A.forgetLetter a).elim 0 (A.bracket k s (projection _ x)) := by
  obtain ⟨⟨a, α⟩, rfl⟩ := finProdFinEquiv.surjective a
  have ha : (A.forgetLetter (finProdFinEquiv (a, α))).elim 0 (A.bracket k s (projection _ x)) =
      if α = 0 then A.bracket k s (projection _ x) a else 0 := by
    rw [forgetLetter_apply]
    split_ifs <;> rfl
  rw [ha]
  rcases k with _ | _ | _ | k
  · exact (ite_self _).symm
  · have h0 (y β) : slotDeriv (E := A.fields) 0 0 s y β = 0 := by
      rw [slotDeriv, Pi.single_zero, map_zero]
      rfl
    have e (t : Kernel A.fields 1) (b : Fin A.size) (β : Fin 4) :
        substArray (E' := A.adjoin.fields) (projection _) A.forgetLetter 1 t (fun _ => x)
          (fun _ => finProdFinEquiv (b, β)) =
            if β = 0 then t (fun _ => projection _ x) fun _ => b else 0 :=
      (substArray_projection t _ (fun _ => b) fun _ => β).trans (if_congr (forall_const _) rfl rfl)
    simp only [bracket, Fin.sum_univ_castSucc (n := n + 1), sum_adjoin_prod,
      adjoin_linearConst_castSucc, adjoin_linearConst_last,
      slotDeriv_substArray hs, projection_single_castSucc, projection_single_last, e]
    simp [h0, eq_comm]
  · have h : ∀ α, extMul 0 0 α = if α = 0 then 1 else 0 := by decide
    have hv : projection (n + 1) (firstVector (n + 1)) = firstVector n :=
      projection_single_castSucc 0
    have e (t : Kernel A.fields 2) (b c : Fin A.size) (β γ : Fin 4) :
        substArray (E' := A.adjoin.fields) (projection _) A.forgetLetter 2 t (fun _ => x)
          ![finProdFinEquiv (b, β), finProdFinEquiv (c, γ)] =
          if β = 0 ∧ γ = 0 then t (fun _ => projection _ x) ![b, c] else 0 := by
      have hj : (![finProdFinEquiv (b, β), finProdFinEquiv (c, γ)] : Fin 2 → Fin A.adjoin.size) =
          fun j => finProdFinEquiv (![b, c] j, ![β, γ] j) := by
        funext j
        fin_cases j <;> rfl
      rw [hj]
      exact (substArray_projection t _ ![b, c] ![β, γ]).trans (if_congr Fin.forall_fin_two rfl rfl)
    simp only [bracket, sum_adjoin_prod, slotDeriv_substArray hs, adjoin_mul, adjoin_weight, hv, e]
    simp [adjoin_parity_zero, extDegree, h, Fin.sum_univ_four]
  · exact (ite_self _).symm

variable (A)

/-- The restriction to the hyperplane is a strict map of theories. -/
theorem isStrictMap_inclusion :
    IsStrictMap A.adjoin.theory A.theory (inclusion _) A.adjoinLetter where
  proj_eq _ := rfl
  proj_eq' _ := rfl
  contMDiff := (inclusion _).contDiff.contMDiff
  degree_eq b a h := by
    obtain rfl := Option.some_injective _ h
    simp [adjoin, extDegree]
  bracket_substArray _ _ hs := bracket_substArray_inclusion (isSmoothKernel_iff_contDiff.1 hs)

/-- The pull back along the projection is a strict map of theories. -/
theorem isStrictMap_projection :
    IsStrictMap A.theory A.adjoin.theory (projection _) A.forgetLetter where
  proj_eq _ := rfl
  proj_eq' _ := rfl
  contMDiff := (projection _).contDiff.contMDiff
  degree_eq b a h := by
    obtain ⟨⟨b, β⟩, rfl⟩ := finProdFinEquiv.surjective b
    rw [forgetLetter_apply] at h
    split_ifs at h with hβ
    obtain rfl := Option.some_injective _ h
    simp [hβ, adjoin, extDegree]
  bracket_substArray _ _ hs := bracket_substArray_projection (isSmoothKernel_iff_contDiff.1 hs)

end WeightedAlgebra

end BVTheory
