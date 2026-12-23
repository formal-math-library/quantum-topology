/-
The symbol of the transpose of a generalised Laplacian, and of its sum over the places of an array.
-/
import Canon.Lemmas.FieldTheory.BV.Quantum.Parametrix.Transpose

/-!
# The symbol of the transpose of a generalised Laplacian

The commutator of a generalised Laplacian with a function, taken twice, is a symmetric operator
of order zero, so the transpose has the same symbol.  In the places of an array the symbols are
multiples of the projectors to the bundle in these places; completed on the complement of the
external power by a multiple of the identity their sum is definite.

## Main results

* `BVTheory.IsGeneralisedLaplacian.exists_transpose_symbol`: the symbol of the transpose.
* `BVTheory.eq_zero_of_sum_slotProject_eq_zero`: the definiteness.
-/

open scoped Manifold ContDiff Matrix
open MeasureTheory Function

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- An operator of order zero acts pointwise. -/
theorem IsDiffOpOfOrder.apply_of_order_zero {N : ℕ} {C : (M → Fin N → ℝ) → M → Fin N → ℝ}
    (h : IsDiffOpOfOrder (𝓡 n) 0 C) {u : M → Fin N → ℝ}
    (hu : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ u) (x : M) : C u x = C (fun _ => u x) x := by
  classical
  let v : M → Fin N → ℝ := u - fun _ => u x
  have hva : ∀ a, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => v y a := fun a =>
    (contMDiff_pi_space.1 hu a).sub contMDiff_const
  have hv : ContMDiff (𝓡 n) 𝓘(ℝ, Fin N → ℝ) ∞ v := hu.sub contMDiff_const
  have e : v = ∑ a, (fun y => v y a) • fun _ : M => (Pi.single a (1 : ℝ) : Fin N → ℝ) := by
    funext y b
    simp [Finset.sum_apply, Pi.single_apply]
  have h0 : C v x = 0 := by
    rw [e, h.map_sum Finset.univ fun a _ => (hva a).smul contMDiff_const, Finset.sum_apply]
    refine Finset.sum_eq_zero fun a _ => ?_
    have h2 := congrFun (sub_eq_zero.1 (h.commutator_eq_zero (hva a)
      (u := fun _ : M => (Pi.single a (1 : ℝ) : Fin N → ℝ)) contMDiff_const)) x
    rw [h2]
    simp [v]
  conv_lhs => rw [show u = v + fun _ => u x by simp [v]]
  rw [h.map_add _ _ hv contMDiff_const, Pi.add_apply, h0, zero_add]

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {E : FieldBundle n M} {μ : Measure M} {D : FieldOp E}

/-- **The symbol of the transpose of a generalised Laplacian.**  On the product of a map with
the square of a function that vanishes at a point it is minus twice the metric on the
differential times the projection of the value of the map. -/
theorem IsGeneralisedLaplacian.exists_transpose_symbol (hμ : IsSmoothPositiveDensity n μ)
    (hD : IsGeneralisedLaplacian D) (x : M) :
    ∃ g : QuadraticForm ℝ (TangentSpace (𝓡 n) x →L[ℝ] ℝ), g.PosDef ∧
      ∀ f : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f → f x = 0 →
        ∀ u : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ u →
          BVTheory.transpose μ D ((f * f) • u) x =
            (-2 * g (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f x)) • (E.proj x).mulVec (u x) := by
  choose g hg hsymb using hD.exists_metric
  refine ⟨g x, hg x, fun f hf hfx u hu => ?_⟩
  have hC : IsDiffOpOfOrder (𝓡 n) 0 (commutator f (commutator f D)) :=
    (hD.isDiffOp.commutator_right hf).commutator_right hf
  let c : M → ℝ := fun y => -2 * g y (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f y)
  have hCu : ∀ w : M → Fin E.size → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, Fin E.size → ℝ) ∞ w →
      ∀ y, commutator f (commutator f D) w y = c y • (E.proj y).mulVec (w y) := fun w hw y => by
    rw [hC.apply_of_order_zero hw y]
    exact hsymb y f hf (w y)
  obtain ⟨-, hB, hpair⟩ := hD.isDiffOp.transpose_spec hμ
  set B := BVTheory.transpose μ D
  have hfs : ∀ g' ∈ [f, f], ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g' := by simpa using hf
  have hBu := (contMDiff_iteratedCommutator hB.contMDiff_apply [f, f] hfs u hu).1
  have e : iteratedCommutator [f, f] B u = commutator f (commutator f D) u := by
    refine eq_of_forall_test_integral_eq hμ hBu (hC.contMDiff_apply u hu) fun w hw hwc => ?_
    have h := integral_iteratedCommutator_eq hμ hD.isDiffOp hB.contMDiff_apply hpair [f, f] hfs
      w u hw hwc hu
    simp only [List.length_cons, List.length_nil, show ((-1 : ℝ)) ^ (0 + 1 + 1) = 1 by norm_num,
      one_mul] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show ∑ a, commutator f (commutator f D) w y a * u y a = _
    simp only [hCu w hw y, hCu u hu y, Pi.smul_apply, smul_eq_mul]
    calc ∑ a, c y * E.projectField w y a * u y a = c y * ∑ a, E.projectField w y a * u y a := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _
      _ = c y * ∑ a, w y a * E.projectField u y a := by rw [FieldBundle.sum_projectField_mul]
      _ = ∑ a, w y a * (c y * E.projectField u y a) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  have e2 := iteratedCommutator_apply_of_eq_zero (A := B) [f, f] x (by simpa using hfx) u
  rw [show [f, f].prod = f * f by simp] at e2
  rw [← e2, e, hCu u hu x]

variable {k : ℕ} (x : Fin k → M) (i : Fin k) (v : (Fin k → Fin E.size) → ℝ)

/-- The projector to the bundle in one place of a word. -/
def FieldBundle.slotProject (E : FieldBundle n M) (x : Fin k → M) (i : Fin k)
    (v : (Fin k → Fin E.size) → ℝ) : (Fin k → Fin E.size) → ℝ :=
  fun α => ∑ c, E.proj (x i) (α i) c * v (update α i c)

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projector in one place is orthogonal. -/
theorem sum_mul_slotProject :
    ∑ α, v α * E.slotProject x i v α = ∑ α, E.slotProject x i v α ^ 2 := by
  classical
  let e := (Equiv.funSplitAt i (Fin E.size)).symm
  have hu : ∀ a c γ, update (e (a, γ)) i c = e (c, γ) := fun a c γ => funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [e]
    · simp [e, hj]
  have hi : ∀ a γ, e (a, γ) i = a := fun a γ => by simp [e]
  rw [← e.sum_comp, ← e.sum_comp (fun α => E.slotProject x i v α ^ 2), Fintype.sum_prod_type,
    Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [FieldBundle.slotProject, hu, hi]
  set w : Fin E.size → ℝ := fun c => v (e (c, γ))
  change w ⬝ᵥ (E.proj (x i) *ᵥ w) = ∑ a, (E.proj (x i) *ᵥ w) a ^ 2
  conv_lhs => rw [← E.proj_mul_proj (x i), ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, E.proj_transpose]
  exact Finset.sum_congr rfl fun a _ => (sq _).symm

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection to the external power absorbs the projector in one place. -/
theorem projectKernel_slotProject :
    E.projectKernel (fun _ => E.slotProject x i v) x = E.projectKernel (fun _ => v) x := by
  classical
  funext α
  let e := (Equiv.funSplitAt i (Fin E.size)).symm
  have hu : ∀ a c γ, update (e (a, γ)) i c = e (c, γ) := fun a c γ => funext fun j => by
    rcases eq_or_ne j i with rfl | hj
    · simp [e]
    · simp [e, hj]
  have hi : ∀ a γ, e (a, γ) i = a := fun a γ => by simp [e]
  have hsplit : ∀ a γ, ∏ j, E.proj (x j) (α j) (e (a, γ) j) =
      E.proj (x i) (α i) a * ∏ j : {j // j ≠ i}, E.proj (x j) (α j) (γ j) := fun a γ => by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_comm,
      Finset.prod_subtype (Finset.univ.erase i) (p := fun j => j ≠ i) (by simp), hi]
    exact congrArg _ (Finset.prod_congr rfl fun j _ => by simp [e, j.2])
  simp only [FieldBundle.projectKernel, FieldBundle.slotProject]
  rw [← e.sum_comp, ← e.sum_comp (fun β => (∏ j, E.proj (x j) (α j) (β j)) * v β),
    Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun γ _ => ?_
  simp only [hu, hi, hsplit, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp : ∑ a, E.proj (x i) (α i) a * E.proj (x i) a c = E.proj (x i) (α i) c :=
    congrFun (congrFun (E.proj_mul_proj (x i)) (α i)) c
  conv_rhs => rw [← hp, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by ring

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The projection to the external power is symmetric. -/
theorem sum_mul_projectKernel_comm (w : (Fin k → Fin E.size) → ℝ) :
    ∑ α, v α * E.projectKernel (fun _ => w) x α =
      ∑ α, w α * E.projectKernel (fun _ => v) x α := by
  simp only [FieldBundle.projectKernel, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.prod_congr rfl fun j _ =>
    show E.proj (x j) (b j) (a j) = E.proj (x j) (a j) (b j) from
      congrFun (congrFun (E.proj_transpose (x j)) (a j)) (b j)]
  ring

omit [IsManifold (𝓡 n) ∞ M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- **Definiteness.**  Nonnegative multiples, one positive, of the projectors in the places,
completed by a positive multiple of the complement of the external power, form a definite map. -/
theorem eq_zero_of_sum_slotProject_eq_zero {G : Fin k → ℝ} {t : ℝ} (hG : ∀ j, 0 ≤ G j)
    (hGi : 0 < G i) (ht : 0 < t)
    (h : ∑ α, v α * (∑ j, G j * E.slotProject x j v α +
      t * (v α - E.projectKernel (fun _ => v) x α)) = 0) : v = 0 := by
  set w := E.projectKernel (fun _ => v) x
  have hww : E.projectKernel (fun _ => w) x = w :=
    congrFun (projectKernel_projectKernel (E := E) fun _ => v) x
  have h1 : ∑ α, w α ^ 2 = ∑ α, v α * w α := by
    rw [← hww, sum_mul_projectKernel_comm x v w]
    exact Finset.sum_congr rfl fun α _ => by rw [hww, sq]
  have h2 : ∑ α, (v α - w α) ^ 2 = ∑ α, v α * (v α - w α) := by
    simp only [sub_sq, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [h1, Finset.sum_congr rfl fun α _ => mul_assoc 2 (v α) (w α), ← Finset.mul_sum,
      Finset.sum_congr rfl fun α _ => sq (v α)]
    ring
  have e : ∑ α, v α * (∑ j, G j * E.slotProject x j v α + t * (v α - w α)) =
      ∑ j, G j * ∑ α, E.slotProject x j v α ^ 2 + t * ∑ α, (v α - w α) ^ 2 := by
    simp only [← sum_mul_slotProject, h2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun α _ => by
      ring) (Finset.sum_congr rfl fun α _ => by ring)
  rw [e] at h
  have hsq : ∀ f : (Fin k → Fin E.size) → ℝ, 0 ≤ ∑ α, f α ^ 2 := fun f =>
    Finset.sum_nonneg fun α _ => sq_nonneg _
  obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg
    (Finset.sum_nonneg fun j _ => mul_nonneg (hG j) (hsq _))
    (mul_nonneg ht.le (hsq _))).1 h
  have hP : E.slotProject x i v = 0 := funext fun α => by
    have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_nonneg (hG j) (hsq _)).1 h3 i
      (Finset.mem_univ i)
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
      ((mul_eq_zero.1 this).resolve_left hGi.ne') α (Finset.mem_univ α))
  have hw : w = 0 := by
    show E.projectKernel (fun _ => v) x = 0
    rw [← projectKernel_slotProject x i v, hP]
    funext α
    simp [FieldBundle.projectKernel]
  funext α
  have := sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1
    ((mul_eq_zero.1 h4).resolve_left ht.ne') α (Finset.mem_univ α))
  simpa [hw] using this

end BVTheory
