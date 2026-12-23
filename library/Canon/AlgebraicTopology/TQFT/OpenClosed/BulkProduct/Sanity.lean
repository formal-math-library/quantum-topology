/-
Tests for the bulk product of open-closed topological field theories.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkProduct
import Canon.AlgebraicTopology.TQFT.OpenClosed.BulkProduct.Widening.Pants
import Canon.AlgebraicTopology.TQFT.OpenClosed.FieldTheory.Sanity
import Canon.Lemmas.OpenClosedTFT.DisjointAnnuli
import Canon.Lemmas.OpenClosedTFT.RankOneProducts
import Mathlib.Analysis.Normed.Module.Connected

/-!
Tests for the bulk product: the scalar theory multiplies and the zero map is not its bulk
product; a bulk product is unique; in a theory the value on one pants fixes it and its degree is
zero, and it is graded commutative; the first listed string gives the first argument; an odd
output is refused; surfaces other than the pants do not matter.
-/

noncomputable section

namespace OpenClosedTopologicalFieldTheory.BulkProductSanity

open Set TensorProduct OpenClosedBorderedSurface OpenClosedTopologicalFieldTheory
open scoped Manifold ContDiff

variable {L : Type}

/-- **The scalar theory.**  Its bulk product is the multiplication of numbers. -/
theorem isBulkProduct_scalarTheory (L : Type) :
    IsBulkProduct (fun _ : Option (L × L) => ℂ) (scalarTheory L).grading
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h) (LinearMap.mul ℂ ℂ) := by
  refine ⟨fun S inc out h _ x => ?_, fun e f x hx y hy => ?_⟩
  · exact (scalarTheory_state S h x).trans (Fin.prod_univ_two x)
  · change x ∈ (evenGrading ℂ).part e at hx
    change y ∈ (evenGrading ℂ).part f at hy
    change x * y ∈ (evenGrading ℂ).part (e + f)
    rcases zmodTwo_eq_zero_or_one e with rfl | rfl
    · rcases zmodTwo_eq_zero_or_one f with rfl | rfl
      · exact Submodule.mem_top
      · rw [(Submodule.mem_bot ℂ).1 hy, mul_zero]
        exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot ℂ).1 hx, zero_mul]
      exact Submodule.zero_mem _

/-- **One bulk product.**  Two bulk products of the same products are equal, as there is a
pants. -/
theorem isBulkProduct_unique {H : Option (L × L) → Type} [∀ s, AddCommGroup (H s)]
    [∀ s, Module ℂ (H s)] {G : ∀ s, SuperVectorSpace ℂ (H s)}
    {Φ : ∀ {m n : ℕ} {a : Fin m → Option (L × L)} {b : Fin n → Option (L × L)}
      (S : OpenClosedBorderedSurface.{0} L) {inc : Fin m → Fin S.n} {out : Fin n → Fin S.n},
      IsEnumeration S a b inc out → ((⨂[ℂ] i, H (a i)) →ₗ[ℂ] ⨂[ℂ] j, H (b j))}
    {C C' : H none →ₗ[ℂ] H none →ₗ[ℂ] H none} (hC : IsBulkProduct H G Φ C)
    (hC' : IsBulkProduct H G Φ C') : C = C' := by
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h1 := hC.1 _ _ _ OpenClosedPants.isEnumeration_pants
    ⟨OpenClosedPants.pantsHomeomorph⟩ ![x, y]
  have h2 := hC'.1 _ _ _ OpenClosedPants.isEnumeration_pants
    ⟨OpenClosedPants.pantsHomeomorph⟩ ![x, y]
  exact h1.symm.trans h2

/-- **The zero map is not the bulk product of the scalar theory.** -/
theorem not_isBulkProduct_scalarTheory_zero (L : Type) :
    ¬ IsBulkProduct (fun _ : Option (L × L) => ℂ) (scalarTheory L).grading
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h) 0 := fun h => by
  have he := LinearMap.congr_fun₂
    (isBulkProduct_unique (isBulkProduct_scalarTheory L) h) (1 : ℂ) (1 : ℂ)
  have he' : (1 : ℂ) * 1 = 0 := he
  rw [one_mul] at he'
  exact one_ne_zero he'

/-- **The sign is fixed.**  Minus the multiplication is not the bulk product of the scalar
theory. -/
theorem not_isBulkProduct_scalarTheory_neg (L : Type) :
    ¬ IsBulkProduct (fun _ : Option (L × L) => ℂ) (scalarTheory L).grading
      (fun {_ _ _ _} S {_ _} h => (scalarTheory L).Φ S h) (-LinearMap.mul ℂ ℂ) := fun h => by
  have he := LinearMap.congr_fun₂
    (isBulkProduct_unique (isBulkProduct_scalarTheory L) h) (1 : ℂ) (1 : ℂ)
  have he' : (1 : ℂ) * 1 = -((1 : ℂ) * 1) := he
  norm_num at he'

/-- **Graded commutativity.**  In a theory with even metrics the bulk product of two homogeneous
states is their product in the other order, with the sign `-1` when both are odd. -/
theorem isBulkProduct_graded_comm (T : OpenClosedTopologicalFieldTheory.{0} L)
    (hT : ¬ ComplementaryLemmas.OpenClosedTFT.HasOddMetric T.grading T.Φ)
    {C : T.H none →ₗ[ℂ] T.H none →ₗ[ℂ] T.H none}
    (hC : IsBulkProduct T.H T.grading (fun {_ _ _ _} S {_ _} h => T.Φ S h) C)
    {e f : ZMod 2} {x y : T.H none} (hx : x ∈ (T.grading none).part e)
    (hy : y ∈ (T.grading none).part f) : C x y = (-1 : ℂ) ^ (e * f).val • C y x := by
  have hxy : ∀ i, (![x, y] : Fin 2 → T.H none) i ∈
      (T.grading none).part ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h0 := OpenClosedPants.isEnumeration_pants (L := L)
  have h1 := congrArg (PiTensorProduct.subsingletonEquiv (0 : Fin 1))
    (Sanity.Φ_swap_inc T hT h0 hxy)
  rw [map_smul, hC.1 _ _ _ h0 ⟨OpenClosedPants.pantsHomeomorph⟩,
    hC.1 _ _ _ (Sanity.isEnumeration_comp_inc _ h0 (Equiv.swap 0 1))
      ⟨OpenClosedPants.pantsHomeomorph⟩] at h1
  exact h1

/-- The map `x, y ↦ (x₁ y₂) • v` on the plane: it is not symmetric in `x` and `y`. -/
def firstSecond (v : ℂ × ℂ) : ℂ × ℂ →ₗ[ℂ] ℂ × ℂ →ₗ[ℂ] ℂ × ℂ :=
  LinearMap.mk₂ ℂ (fun x y => (x.1 * y.2) • v)
    (fun x x' y => by simp [add_mul, add_smul]) (fun c x y => by simp [mul_assoc, smul_smul])
    (fun x y y' => by simp [mul_add, add_smul]) (fun c x y => by simp [mul_left_comm, smul_smul])

/-- The functional of the `i`-th input: the first coordinate for the first input, the second
coordinate for the others. -/
def slotFunctional {m : ℕ} (i : Fin m) : ℂ × ℂ →ₗ[ℂ] ℂ :=
  if (i : ℕ) = 0 then LinearMap.fst ℂ ℂ ℂ else LinearMap.snd ℂ ℂ ℂ

/-- The state which the rank-one product of `slotFunctional` gives for two inputs. -/
theorem rankOne_slot_state (v : ℂ × ℂ) (x : Fin 2 → ℂ × ℂ) :
    PiTensorProduct.subsingletonEquiv (0 : Fin 1)
      (rankOneProduct slotFunctional (fun _ : Fin 1 => v) (⨂ₜ[ℂ] i, x i)) =
        firstSecond v (x 0) (x 1) := by
  rw [rankOneProduct_tprod, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod,
    Fin.prod_univ_two]
  rfl

/-- **The first listed string gives the first argument.**  For the products on the plane which
multiply the first coordinate of the first input by the second of the others, the bulk product
sends `x, y` to `(x₁ y₂) • (1, 0)`; with the arguments exchanged it is not the bulk product. -/
theorem isBulkProduct_firstSecond (L : Type) :
    IsBulkProduct (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => evenGrading (ℂ × ℂ))
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      (firstSecond (1, 0)) ∧
    ¬ IsBulkProduct (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => evenGrading (ℂ × ℂ))
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      (firstSecond (1, 0)).flip := by
  have h : IsBulkProduct (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => evenGrading (ℂ × ℂ))
      (fun {_ _ _ _} _ {_ _} _ => rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)))
      (firstSecond (1, 0)) := by
    refine ⟨fun S inc out _ _ x => rankOne_slot_state _ x, fun e f x hx y hy => ?_⟩
    rcases zmodTwo_eq_zero_or_one e with rfl | rfl
    · rcases zmodTwo_eq_zero_or_one f with rfl | rfl
      · exact Submodule.mem_top
      · rw [(Submodule.mem_bot ℂ).1 hy, map_zero]
        exact Submodule.zero_mem _
    · rw [(Submodule.mem_bot ℂ).1 hx, map_zero]
      exact Submodule.zero_mem _
  refine ⟨h, fun h' => ?_⟩
  have he := congrArg Prod.fst (LinearMap.congr_fun₂ (isBulkProduct_unique h h')
    ((1 : ℂ), (0 : ℂ)) ((0 : ℂ), (1 : ℂ)))
  simp [firstSecond] at he

/-- **An odd output is refused.**  Products on the superplane which send two even states to the
odd state `(0, 1)` have no bulk product. -/
theorem not_exists_isBulkProduct_odd_output (L : Type) :
    ¬ ∃ C, IsBulkProduct (fun _ : Option (L × L) => ℂ × ℂ) (fun _ => superPlane)
      (fun {_ _ _ _} _ {_ _} _ =>
        rankOneProduct (fun _ => LinearMap.fst ℂ ℂ ℂ) fun _ => ((0 : ℂ), (1 : ℂ))) C := by
  rintro ⟨C, hC⟩
  have h1 := hC.1 _ _ _ (OpenClosedPants.isEnumeration_pants (L := L))
    ⟨OpenClosedPants.pantsHomeomorph⟩ fun _ => ((1 : ℂ), (0 : ℂ))
  rw [rankOneProduct_tprod, map_smul, PiTensorProduct.subsingletonEquiv_apply_tprod] at h1
  have h2 := hC.2 0 0 ((1 : ℂ), (0 : ℂ)) (mem_superPlane_zero.2 rfl) ((1 : ℂ), (0 : ℂ))
    (mem_superPlane_zero.2 rfl)
  rw [← h1, add_zero, mem_superPlane_zero] at h2
  simp at h2

/-- The model of the pants is connected: every point is joined to the outer circle by a vertical
segment. -/
theorem isPreconnected_pantsModel :
    IsPreconnected (Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1)) := by
  set M := Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1)
  have hsphere : Metric.sphere (0 : ℂ) 4 ⊆ M := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨mem_closedBall_zero_iff.2 hz.le, ?_⟩
    rintro (h | h) <;> rw [Metric.mem_ball, dist_eq_norm] at h
    · have := norm_sub_norm_le z 2
      norm_num at this
      linarith
    · have := norm_sub_norm_le z (-2)
      norm_num at this h
      linarith
  have hs : IsPreconnected (Metric.sphere (0 : ℂ) 4) :=
    isPreconnected_sphere (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 4
  refine isPreconnected_of_forall ((4 : ℝ) : ℂ) fun z hz => ?_
  obtain ⟨σ, hσ, hσim⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ 0 ≤ σ * z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, one_mul 1, by linarith⟩
    · exact ⟨-1, by norm_num, by linarith⟩
  have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.1 hz.1
  have hre : z.re ^ 2 + z.im ^ 2 ≤ 16 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    nlinarith [norm_nonneg z]
  set h := Real.sqrt (16 - z.re ^ 2)
  have hh : h ^ 2 = 16 - z.re ^ 2 := Real.sq_sqrt (by nlinarith [sq_nonneg z.im])
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have him : σ * z.im ≤ h := Real.le_sqrt_of_sq_le (by nlinarith [hσ])
  let γ : ℝ → ℂ := fun t => ⟨z.re, σ * t⟩
  have hγ : Continuous γ := by
    have : γ = fun t : ℝ => (z.re : ℂ) + (σ * t : ℝ) * Complex.I := by
      funext t
      apply Complex.ext <;> simp [γ]
    rw [this]
    fun_prop
  have hend : γ h ∈ Metric.sphere (0 : ℂ) 4 := by
    rw [mem_sphere_zero_iff_norm]
    have h2 : ‖γ h‖ ^ 2 = 4 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      show z.re * z.re + σ * h * (σ * h) = 4 ^ 2
      linear_combination (h ^ 2) * hσ + hh
    nlinarith [norm_nonneg (γ h)]
  refine ⟨γ '' Icc (σ * z.im) h ∪ Metric.sphere 0 4, ?_, Or.inr (by simp),
    Or.inl ⟨σ * z.im, ⟨le_rfl, him⟩, ?_⟩, ?_⟩
  · rintro w (⟨t, ⟨ht1, ht2⟩, rfl⟩ | hw)
    · have hsq : (σ * t) ^ 2 = t ^ 2 := by linear_combination t ^ 2 * hσ
      have hzsq : (σ * z.im) ^ 2 = z.im ^ 2 := by linear_combination z.im ^ 2 * hσ
      refine ⟨mem_closedBall_zero_iff.2 ?_, ?_⟩
      · have h2 : ‖γ t‖ ^ 2 ≤ 4 ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          show z.re * z.re + σ * t * (σ * t) ≤ 4 ^ 2
          nlinarith
        nlinarith [norm_nonneg (γ t)]
      · rintro (hb | hb)
        · refine hz.2 (Or.inl ?_)
          rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
          have h1 := Complex.sq_norm (γ t - 2)
          have h2 := Complex.sq_norm (z - 2)
          rw [Complex.normSq_apply] at h1 h2
          simp only [γ, Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat,
            sub_zero] at h1 h2 hb
          nlinarith [norm_nonneg (γ t - 2), norm_nonneg (z - 2)]
        · refine hz.2 (Or.inr ?_)
          rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
          have h1 := Complex.sq_norm (γ t - -2)
          have h2 := Complex.sq_norm (z - -2)
          rw [Complex.normSq_apply] at h1 h2
          simp only [γ, sub_neg_eq_add, Complex.add_re, Complex.add_im, Complex.re_ofNat,
            Complex.im_ofNat, add_zero] at h1 h2 hb ⊢
          nlinarith [norm_nonneg (γ t + 2), norm_nonneg (z + 2)]
    · exact hsphere hw
  · apply Complex.ext
    · rfl
    · show σ * (σ * z.im) = z.im
      rw [← mul_assoc, hσ, one_mul]
  · exact (isPreconnected_Icc.image γ hγ.continuousOn).union (γ h)
      ⟨h, ⟨him, le_rfl⟩, rfl⟩ hend hs

/-- The model of the pants is a connected space. -/
theorem connectedSpace_pantsModel :
    ConnectedSpace ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1)) := by
  refine Subtype.connectedSpace ⟨⟨(OpenClosedPants.pantsHomeomorph
    (ULift.up ⟨0, OpenClosedPants.zero_mem_pants⟩)).1, Subtype.coe_prop _⟩,
    isPreconnected_pantsModel⟩

/-- **Degree zero in a theory.**  A map which is the product of every closed pants of a theory
has degree zero, so it is the bulk product. -/
theorem isBulkProduct_of_forall_pants (T : OpenClosedTopologicalFieldTheory.{0} L)
    (C : T.H none →ₗ[ℂ] T.H none →ₗ[ℂ] T.H none)
    (hC : ∀ (S : OpenClosedBorderedSurface.{0} L) (inc : Fin 2 → Fin S.n)
      (out : Fin 1 → Fin S.n) (h : IsEnumeration S (fun _ => none) (fun _ => none) inc out),
      Nonempty (S.W ≃ₜ
        ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1))) →
        ∀ x : Fin 2 → T.H none,
          PiTensorProduct.subsingletonEquiv (0 : Fin 1) (T.Φ S h (⨂ₜ[ℂ] i, x i)) =
            C (x 0) (x 1)) :
    IsBulkProduct T.H T.grading (fun {_ _ _ _} S {_ _} h => T.Φ S h) C := by
  refine ⟨hC, fun e f x hx y hy => ?_⟩
  have hxy : ∀ i, (![x, y] : Fin 2 → T.H none) i ∈
      (T.grading none).part ((![e, f] : Fin 2 → ZMod 2) i) := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have hp := connectedSpace_pantsModel
  have : ConnectedSpace (OpenClosedPants.pants L ![true, true, false]).W :=
    OpenClosedPants.pantsHomeomorph.symm.surjective.connectedSpace
      OpenClosedPants.pantsHomeomorph.symm.continuous
  have h1 := Sanity.Φ_mem_part T (fun _ => ⟨⟨fun z => (OpenClosedPants.pantsHomeomorph z : ℂ),
    continuous_subtype_val.comp OpenClosedPants.pantsHomeomorph.continuous,
    Subtype.val_injective.comp OpenClosedPants.pantsHomeomorph.injective⟩,
    fun _ => Or.inl ⟨rfl, rfl⟩⟩) OpenClosedPants.isEnumeration_pants hxy
  rw [hC _ _ _ OpenClosedPants.isEnumeration_pants ⟨OpenClosedPants.pantsHomeomorph⟩,
    Fin.sum_univ_two] at h1
  exact h1

open scoped Classical in
/-- **Other surfaces do not matter.**  Products which are those of `firstSecond` on the pants and
zero on every other surface have this map as bulk product, although on two annuli, one of whose
four circles bears a label, two incoming and one outgoing closed string have the product zero. -/
theorem isBulkProduct_only_pants :
    IsBulkProduct (fun _ : Option (Unit × Unit) => ℂ × ℂ) (fun _ => evenGrading (ℂ × ℂ))
      (fun {_ _ _ _} S {_ _} _ =>
        if Nonempty (S.W ≃ₜ
          ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1)))
        then rankOneProduct slotFunctional fun _ => ((1 : ℂ), (0 : ℂ)) else 0)
      (firstSecond (1, 0)) ∧
    ∃ (S : OpenClosedBorderedSurface.{0} Unit) (inc : Fin 2 → Fin S.n) (out : Fin 1 → Fin S.n),
      IsEnumeration S (fun _ => none) (fun _ => none) inc out ∧
        ¬ Nonempty (S.W ≃ₜ
          ↥(Metric.closedBall (0 : ℂ) 4 \ (Metric.ball 2 1 ∪ Metric.ball (-2) 1))) := by
  refine ⟨⟨fun S inc out _ hS x => ?_, (isBulkProduct_firstSecond Unit).1.2⟩, ?_⟩
  · beta_reduce
    rw [if_pos hS]
    exact rankOne_slot_state _ x
  · have := connectedSpace_pantsModel
    refine ⟨OpenClosedAnnulus.twoAnnuli ![true, true, false, false] ![none, none, none, some ()],
      (![0, 1] : Fin 2 → Fin 4), (![2] : Fin 1 → Fin 4), ?_,
      OpenClosedAnnulus.not_nonempty_homeomorph_twoAnnuli _ _ _⟩
    refine OpenClosedAnnulus.isEnumeration_twoAnnuli _ _ _ _ (by decide)
      (Function.injective_of_subsingleton _) ?_ ?_ ?_ ?_
    · intro i
      fin_cases i <;> exact ⟨rfl, rfl⟩
    · intro j
      fin_cases j
      exact ⟨rfl, rfl⟩
    · intro k hl hε
      fin_cases k
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact absurd hε (by decide)
      · exact absurd hε (by decide)
    · intro k hl hε
      fin_cases k
      · exact absurd hε (by decide)
      · exact absurd hε (by decide)
      · exact ⟨0, rfl⟩
      · exact absurd hl (by decide)

end OpenClosedTopologicalFieldTheory.BulkProductSanity

end
