/-
Quadratic boundary terms given by forms on pairs of boundary points.
-/
import Canon.Lemmas.FieldTheory.BVBFV.ClosureDerivation
import Canon.Lemmas.FieldTheory.BVBFV.Equivalence.LinearTerm
import Canon.Lemmas.FieldTheory.BVBFV.Glued.Linear
import Canon.Lemmas.Manifold.LocalCohomology.ExternalWedge

/-!
# Quadratic boundary terms

A smooth form `k` of degree `e` on pairs of boundary points gives the quadratic functional of a
`𝔹`- and an `𝔸`-field with the signs of the effective action.  It is a formal functional with
smooth kernels, of degree `e - n`, the boundary derivation sends it to the functional of
`(-1) ^ (n + 1) dk`, and for an external product it is the product of two linear functionals, up
to a sign.

## Main results

* `BVBFV.pairIntegral`, `BVBFV.kernelTermFunctional`: the functional of a kernel.
* `BVBFV.derivation_kernelTermFunctional`: its derivative.
* `BVBFV.kernelTermFunctional_externalWedge`: external products.
-/

open scoped Manifold ContDiff
open Module Manifold.LocalCohomology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {V : ℤ → Type} [∀ g, AddCommGroup (V g)]
  [∀ g, Module ℝ (V g)] {e p q : ℕ}

/-- The integral `∫ π₁*β ∧ k ∧ π₂*α` over the pairs of boundary points. -/
def pairIntegral (k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ)
    (β : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ)
    (α : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ) : ℝ :=
  Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
    (Manifold.wedgeForms (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst β)
      (Manifold.wedgeForms k (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α)))

variable {k k' : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ}
  {β β' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin p]→L[ℝ] ℝ}
  {α α' : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}

/-- The integral vanishes unless the degrees fill the pairs of boundary points. -/
theorem pairIntegral_eq_zero_of_degree (h : p + (e + q) ≠ n + n) : pairIntegral k β α = 0 := by
  simp [pairIntegral, Manifold.integral, Module.finrank_prod, h]

/-- Additivity in the first field. -/
theorem pairIntegral_add_left (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hβ' : Manifold.IsSmoothForm (𝓡 n) β')
    (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    pairIntegral k (β + β') α = pairIntegral k β α + pairIntegral k β' α := by
  rw [pairIntegral, Manifold.pullback_add]
  exact integral_wedgeForms_add_left _ (hβ.pullback contMDiff_fst)
    (hβ'.pullback contMDiff_fst)
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk (hα.pullback contMDiff_snd))

/-- Additivity in the second field. -/
theorem pairIntegral_add_right (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hα : Manifold.IsSmoothForm (𝓡 n) α)
    (hα' : Manifold.IsSmoothForm (𝓡 n) α') :
    pairIntegral k β (α + α') = pairIntegral k β α + pairIntegral k β α' := by
  rw [pairIntegral, Manifold.pullback_add, wedgeForms_add_right_fields]
  exact integral_wedgeForms_add_right _ (hβ.pullback contMDiff_fst)
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk (hα.pullback contMDiff_snd))
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk (hα'.pullback contMDiff_snd))

/-- Additivity in the kernel. -/
theorem pairIntegral_add (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hk' : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k')
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    pairIntegral (k + k') β α = pairIntegral k β α + pairIntegral k' β α := by
  rw [pairIntegral, show Manifold.wedgeForms (k + k')
      (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α) =
    Manifold.wedgeForms k (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α) +
      Manifold.wedgeForms k' (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd α) from
    funext fun _ => Manifold.WedgeAlgebra.wedgeAt_add_left _ _ _]
  exact integral_wedgeForms_add_right _ (hβ.pullback contMDiff_fst)
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk (hα.pullback contMDiff_snd))
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk' (hα.pullback contMDiff_snd))

/-- Homogeneity in the kernel. -/
theorem pairIntegral_smul (c : ℝ) : pairIntegral (c • k) β α = c * pairIntegral k β α := by
  rw [pairIntegral, wedgeForms_smul_left, integral_wedgeForms_smul_right]
  rfl

/-- Homogeneity in the first field. -/
theorem pairIntegral_smul_left (c : ℝ) : pairIntegral k (c • β) α = c * pairIntegral k β α := by
  rw [pairIntegral, Manifold.pullback_smul, integral_wedgeForms_smul_left]
  rfl

/-- Homogeneity in the second field. -/
theorem pairIntegral_smul_right (c : ℝ) : pairIntegral k β (c • α) = c * pairIntegral k β α := by
  rw [pairIntegral, Manifold.pullback_smul, wedgeForms_smul_right,
    integral_wedgeForms_smul_right]
  rfl

/-- The kernel does not care about the name of its degree. -/
theorem pairIntegral_castForm {e' : ℕ} (h : e = e') :
    pairIntegral (castForm h k) β α = pairIntegral k β α := by
  subst h
  rfl

/-- An external product integrates to the product of the integrals. -/
theorem pairIntegral_externalWedge {a c : ℕ}
    {A : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    {C : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin c]→L[ℝ] ℝ}
    (hA : Manifold.IsSmoothForm (𝓡 n) A) (hC : Manifold.IsSmoothForm (𝓡 n) C)
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hα : Manifold.IsSmoothForm (𝓡 n) α) :
    pairIntegral (externalWedge A C) β α =
      boundaryWedgeIntegral β A * boundaryWedgeIntegral C α := by
  by_cases hdeg : p + (a + c + q) = n + n
  swap
  · rw [pairIntegral_eq_zero_of_degree hdeg]
    by_cases hk : p + a = n
    · rw [boundaryWedgeIntegral_eq_zero_of_degree C α (by omega), mul_zero]
    · rw [boundaryWedgeIntegral_eq_zero_of_degree β A hk, zero_mul]
  rw [pairIntegral, externalWedge, wedgeForms_assoc, wedgeForms_castForm_right, integral_castForm,
    ← integral_castForm _ (Nat.add_assoc p a (c + q)).symm, ← wedgeForms_assoc,
    ← Manifold.WedgeAlgebra.pullback_wedgeForms, ← Manifold.WedgeAlgebra.pullback_wedgeForms]
  by_cases hk : p + a = n
  · exact Manifold.WedgeAlgebra.integral_wedgeForms_fst_snd _ _ (by simpa using hk)
      (by simp; omega)
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hβ hA).continuousInCharts _)
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hC hα).continuousInCharts _)
  · rw [boundaryWedgeIntegral_eq_zero_of_degree β A hk, zero_mul]
    have hz : Manifold.wedgeForms (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst
          (Manifold.wedgeForms β A))
        (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (Manifold.wedgeForms C α)) = 0 := by
      funext z
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · exact Manifold.BoundaryKernel.wedgeForms_eq_zero_right
          (Manifold.BoundaryKernel.pullback_eq_zero_apply
            (PolarisedManifold.alternating_eq_zero (by omega) _))
      · exact Manifold.BoundaryKernel.wedgeForms_eq_zero_left
          (Manifold.BoundaryKernel.pullback_eq_zero_apply
            (PolarisedManifold.alternating_eq_zero (by omega) _))
    rw [hz]
    exact Manifold.BoundaryKernel.integral_eq_zero _ fun _ => rfl

/-- Stokes' theorem on the pairs of boundary points. -/
theorem pairIntegral_extDeriv (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hβ : Manifold.IsSmoothForm (𝓡 n) β) (hα : Manifold.IsSmoothForm (𝓡 n) α)
    (hdeg : p + (e + q) + 1 = n + n) :
    pairIntegral k (Manifold.extDeriv (𝓡 n) β) α +
        (-1 : ℝ) ^ p * pairIntegral (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k) β α +
      (-1 : ℝ) ^ (p + e) * pairIntegral k β (Manifold.extDeriv (𝓡 n) α) = 0 := by
  set Ψ := Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.fst : P.N × P.N → P.N) β
  set φ := Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) (Prod.snd : P.N × P.N → P.N) α
  have hΨ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) Ψ := hβ.pullback contMDiff_fst
  have hφ : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) φ := hα.pullback contMDiff_snd
  have hkφ := Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk hφ
  have hdim : p + (e + q) + 1 =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) := by
    simp; omega
  have h0 := Manifold.integral_extDeriv_wedgeForms
    (P.boundaryOrientation.prod P.boundaryOrientation) hdim hΨ hkφ
  rw [Manifold.integral_extDeriv_eq_zero _ hdim
    (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hΨ hkφ), extDeriv_wedgeForms_eq hk hφ,
    integral_wedgeForms_add_right _ hΨ (isSmoothForm_castForm _
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk.extDeriv hφ))
      ((Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hk hφ.extDeriv).const_smul _),
    wedgeForms_castForm_right, integral_castForm, integral_wedgeForms_smul_right,
    Manifold.extDeriv_pullback hβ contMDiff_fst, Manifold.extDeriv_pullback hα contMDiff_snd] at h0
  rw [pow_add]
  unfold pairIntegral
  linear_combination -h0

variable (V) in
/-- One order of the functional of a kernel: the `𝔹`-field first. -/
def orderedKernelTerm (k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ) :
    ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point →
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℝ
  | ⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩ =>
      (-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q) + (n + e) * q) * pairIntegral k β.1 α.1
  | _, _ => 0

variable (V) in
/-- The quadratic functional of a kernel on pairs of boundary points, with the signs of the
effective action. -/
def kernelTermFunctional
    (k : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin e]→L[ℝ] ℝ) :
    List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point → ℂ
  | [x, y] => ((orderedKernelTerm V k x y +
      koszulSign ℝ (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1)
        (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1) *
          orderedKernelTerm V k y x : ℝ) : ℂ)
  | _ => 0

/-- It is supported on pairs. -/
theorem kernelTermFunctional_of_length
    (l : List ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) (hl : l.length ≠ 2) :
    kernelTermFunctional V k l = 0 := by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩
  · rfl
  · rfl
  · simp at hl
  · rfl

/-- The ordered term is bilinear. -/
theorem orderedKernelTerm_linear (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (i : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Index)
    (v v' : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).space i) (c : ℝ)
    (y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    (orderedKernelTerm V k ⟨i, v + v'⟩ y =
        orderedKernelTerm V k ⟨i, v⟩ y + orderedKernelTerm V k ⟨i, v'⟩ y ∧
      orderedKernelTerm V k y ⟨i, v + v'⟩ =
        orderedKernelTerm V k y ⟨i, v⟩ + orderedKernelTerm V k y ⟨i, v'⟩) ∧
    (orderedKernelTerm V k ⟨i, c • v⟩ y = c * orderedKernelTerm V k ⟨i, v⟩ y ∧
      orderedKernelTerm V k y ⟨i, c • v⟩ = c * orderedKernelTerm V k y ⟨i, v⟩) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rcases i with i | q | p <;> rcases y with ⟨j | q' | p', w⟩ <;>
      simp only [orderedKernelTerm, add_zero]
    exact (congrArg _ (pairIntegral_add_left hk v.2.1 v'.2.1 w.2.1)).trans (mul_add _ _ _)
  · rcases y with ⟨j | q' | p', w⟩ <;> rcases i with i | q | p <;>
      simp only [orderedKernelTerm, add_zero]
    exact (congrArg _ (pairIntegral_add_right hk w.2.1 v.2.1 v'.2.1)).trans (mul_add _ _ _)
  · rcases i with i | q | p <;> rcases y with ⟨j | q' | p', w⟩ <;>
      simp only [orderedKernelTerm, mul_zero]
    exact (congrArg _ (pairIntegral_smul_left c)).trans (mul_left_comm _ _ _)
  · rcases y with ⟨j | q' | p', w⟩ <;> rcases i with i | q | p <;>
      simp only [orderedKernelTerm, mul_zero]
    exact (congrArg _ (pairIntegral_smul_right c)).trans (mul_left_comm _ _ _)

/-- **The functional of a smooth kernel is a formal functional.** -/
theorem kernelTermFunctional_mem (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k) :
    kernelTermFunctional V k ∈
      formalFunctionals ((GradedSpace.ofDegrees V).prod (boundaryFields P)) ℂ := by
  refine ⟨fun pre post i v v' => ?_, fun pre post i c v => ?_, fun pre post x y => ?_⟩
  · by_cases hlen : pre.length + post.length = 1
    swap
    · simp [kernelTermFunctional_of_length (k := k) (pre ++ _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨a, _ | ⟨a', pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp at hlen <;> try omega
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := orderedKernelTerm_linear hk i v v' 1 z
      simp only [List.nil_append, kernelTermFunctional, h₁, h₂]
      push_cast
      ring
    · obtain ⟨⟨h₁, h₂⟩, -⟩ := orderedKernelTerm_linear hk i v v' 1 a
      simp only [List.cons_append, List.nil_append, kernelTermFunctional, h₁, h₂]
      push_cast
      ring
  · by_cases hlen : pre.length + post.length = 1
    swap
    · simp [kernelTermFunctional_of_length (k := k) (pre ++ _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨a, _ | ⟨a', pre⟩⟩ <;> rcases post with _ | ⟨z, _ | ⟨z', post⟩⟩ <;>
      simp at hlen <;> try omega
    · obtain ⟨-, h₁, h₂⟩ := orderedKernelTerm_linear hk i v v c z
      simp only [List.nil_append, kernelTermFunctional, h₁, h₂, Complex.real_smul]
      push_cast
      ring
    · obtain ⟨-, h₁, h₂⟩ := orderedKernelTerm_linear hk i v v c a
      simp only [List.cons_append, List.nil_append, kernelTermFunctional, h₁, h₂,
        Complex.real_smul]
      push_cast
      ring
  · by_cases hlen : pre.length + post.length = 0
    swap
    · simp [kernelTermFunctional_of_length (k := k) (pre ++ _ :: _ :: post) (by simp; omega)]
    rcases pre with _ | ⟨z, pre⟩ <;> rcases post with _ | ⟨z', post⟩ <;> simp at hlen
    set O := orderedKernelTerm V k
    set a := ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1
    set b := ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1
    show ((O x y + koszulSign ℝ a b * O y x : ℝ) : ℂ) =
      koszulSign ℂ a b * ((O y x + koszulSign ℝ b a * O x y : ℝ) : ℂ)
    rw [koszulSign_comm (R := ℝ) b a, show koszulSign ℂ a b = ((koszulSign ℝ a b : ℝ) : ℂ) by
      simp [koszulSign], ← Complex.ofReal_mul]
    refine congrArg Complex.ofReal ?_
    linear_combination (-(O x y)) * koszulSign_mul_self (R := ℝ) a b

/-- The ordered term joins only fields whose degrees add to that of the kernel less `n`. -/
theorem orderedKernelTerm_eq_zero_of_degree
    (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point)
    (h : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1 +
      ((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree y.1 ≠ (e : ℤ) - n) :
    orderedKernelTerm V k x y = 0 := by
  rcases x with ⟨i | q | p, v⟩ <;> rcases y with ⟨j | q' | p', w⟩ <;> try rfl
  refine mul_eq_zero_of_right _ (pairIntegral_eq_zero_of_degree fun hdeg => h ?_)
  show (n : ℤ) - 1 - p + (1 - q') = e - n
  omega

/-- **The degree of the functional of a kernel.** -/
theorem hasDegree_kernelTermFunctional :
    HasDegree ((e : ℤ) - n) (kernelTermFunctional V k) := fun l hl => by
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> try rfl
  simp only [GradedSpace.listDegree, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at hl
  simp [kernelTermFunctional, orderedKernelTerm_eq_zero_of_degree x y hl,
    orderedKernelTerm_eq_zero_of_degree (k := k) y x (by rwa [add_comm])]

/-- It does not see residual fields. -/
theorem insertion_kernelTermFunctional (g : ℤ) (v : V g) :
    insertion (leftPoint (boundaryFields P) v) (kernelTermFunctional V k) = 0 := by
  funext l
  rcases l with _ | ⟨⟨i | q | p, w⟩, _ | ⟨z, l⟩⟩ <;> try rfl
  all_goals simp [insertion, kernelTermFunctional, leftPoint, orderedKernelTerm]

/-- It is linear in the kernel. -/
theorem kernelTermFunctional_add (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (hk' : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k') :
    kernelTermFunctional V (k + k') = kernelTermFunctional V k + kernelTermFunctional V k' := by
  have h : ∀ x y, orderedKernelTerm V (k + k') x y =
      orderedKernelTerm V k x y + orderedKernelTerm V k' x y := by
    intro x y
    rcases x with ⟨i | q | p, v⟩ <;> rcases y with ⟨j | q' | p', w⟩ <;>
      simp only [orderedKernelTerm, add_zero]
    exact (congrArg _ (pairIntegral_add hk hk' v.2.1 w.2.1)).trans (mul_add _ _ _)
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> try exact (add_zero _).symm
  simp only [kernelTermFunctional, Pi.add_apply, h]
  push_cast
  ring

/-- It is homogeneous in the kernel. -/
theorem kernelTermFunctional_smul (c : ℝ) :
    kernelTermFunctional V (c • k) = (c : ℂ) • kernelTermFunctional V k := by
  have h : ∀ x y, orderedKernelTerm V (c • k) x y = c * orderedKernelTerm V k x y := by
    intro x y
    rcases x with ⟨i | q | p, v⟩ <;> rcases y with ⟨j | q' | p', w⟩ <;>
      simp only [orderedKernelTerm, mul_zero]
    exact (congrArg _ (pairIntegral_smul c)).trans (mul_left_comm _ _ _)
  funext l
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, l⟩⟩⟩ <;> try exact (smul_zero (c : ℂ)).symm
  simp only [kernelTermFunctional, Pi.smul_apply, h, smul_eq_mul]
  push_cast
  ring

/-- **The functional of a smooth kernel has smooth kernels.** -/
theorem hasKernels_kernelTermFunctional (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k) :
    HasKernels (kernelTermFunctional V k) := by
  have hord : ∀ i : Fin 2 → (boundaryFields P).Index,
      (fun β : ∀ l, (boundaryFields P).space (i l) =>
        (orderedKernelTerm V k (boundaryPoint V (β 0)) (boundaryPoint V (β 1)) : ℂ)) ∈
          kernelFunctions i := by
    intro i
    obtain ⟨j, j', rfl⟩ : ∃ j j', i = ![j, j'] :=
      ⟨i 0, i 1, funext fun l => by fin_cases l <;> rfl⟩
    rcases j with p | p <;> rcases j' with q | q
    · exact (kernelFunctions _).zero_mem
    · exact (kernelFunctions _).zero_mem
    · convert ofReal_mul_mem_kernelFunctions (kernelValue_mem_kernelFunctions
        ![(Sum.inr p : (boundaryFields P).Index), Sum.inl q] (isSmoothKernel_pairKernel hk))
        ((-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q) + (n + e) * q) * (-1) ^ (e * p)) using 1
      funext β
      refine congrArg Complex.ofReal ?_
      rw [kernelValue_pairKernel hk]
      have he : ((-1 : ℝ) ^ (e * p)) * (-1) ^ (e * p) = 1 := by rw [← mul_pow]; norm_num
      show _ * pairIntegral k _ _ = _ * ((-1 : ℝ) ^ (e * p) * pairIntegral k _ _)
      rw [mul_assoc _ ((-1 : ℝ) ^ (e * p)), ← mul_assoc ((-1 : ℝ) ^ (e * p)), he, one_mul]
      rfl
    · exact (kernelFunctions _).zero_mem
  intro r m i
  rcases m with _ | _ | _ | m
  · exact mem_kernelFunctions_zero i _
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    rcases r with _ | ⟨x, _ | ⟨y, r⟩⟩
    · rfl
    · exact congrFun (insertion_kernelTermFunctional x.1.down x.2) _
    · exact kernelTermFunctional_of_length _ (by simp [residualList])
  · rcases r with _ | ⟨x, r⟩
    · convert (kernelFunctions i).add_mem (hord i)
        ((kernelFunctions i).smul_mem (koszulSign ℂ ((boundaryFields P).degree (i 0))
          ((boundaryFields P).degree (i 1)))
          (comp_perm_mem_kernelFunctions (i := i) (Equiv.swap (0 : Fin 2) 1)
            (hord fun l => i (Equiv.swap (0 : Fin 2) 1 l)))) using 1
      funext β
      simp [boundaryValue, residualList, kernelTermFunctional, boundaryPoint, koszulSign]
      rfl
    · convert (kernelFunctions i).zero_mem using 1
      funext β
      exact kernelTermFunctional_of_length _ (by simp [residualList])
  · convert (kernelFunctions i).zero_mem using 1
    funext β
    exact kernelTermFunctional_of_length _ (by simp [residualList]; omega)

/-- A field sent by the vector field, against a kernel. -/
theorem pairIntegral_signed_left (a : ℤ) (s : Set P.N) (hs : IsClopen s) (v : formsOn P s p) :
    pairIntegral k (((((a.negOnePow : ℤˣ) : ℤ)) • formsOnDeriv P s hs p) v).1 α =
      (-1 : ℝ) ^ a * pairIntegral k (Manifold.extDeriv (𝓡 n) v.1) α := by
  rw [← boundaryDerivative_sign, ← pairIntegral_smul_left]
  refine congrArg (fun θ => pairIntegral k θ α) ?_
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- A field sent by the vector field, against a kernel, on the right. -/
theorem pairIntegral_signed_right (a : ℤ) (s : Set P.N) (hs : IsClopen s) (v : formsOn P s q) :
    pairIntegral k β (((((a.negOnePow : ℤˣ) : ℤ)) • formsOnDeriv P s hs q) v).1 =
      (-1 : ℝ) ^ a * pairIntegral k β (Manifold.extDeriv (𝓡 n) v.1) := by
  rw [← boundaryDerivative_sign, ← pairIntegral_smul_right]
  refine congrArg (fun θ => pairIntegral k β θ) ?_
  exact (Int.cast_smul_eq_zsmul ℝ _ _).symm

/-- The sign identity of the derivative of a kernel term on a `𝔹`- and an `𝔸`-field. -/
theorem kernelTerm_stokes (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) :
    (-1 : ℝ) ^ ((n : ℤ) - 1 - p) * ((-1) ^ (n + 1) *
          (-1) ^ ((p + 1 + n) * (1 + q) + (n + e) * q) *
          pairIntegral k (Manifold.extDeriv (𝓡 n) β.1) α.1) +
      (-1 : ℝ) ^ ((n : ℤ) - 1 - p) * ((-1 : ℝ) ^ ((1 : ℤ) - q) * ((-1) ^ (n + 1) *
          (-1) ^ ((p + n) * (1 + (q + 1)) + (n + e) * (q + 1)) *
          pairIntegral k β.1 (Manifold.extDeriv (𝓡 n) α.1))) =
      (-1) ^ (n + 1) * ((-1) ^ (n + 1) * (-1) ^ ((p + n) * (1 + q) + (n + (e + 1)) * q) *
        pairIntegral (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k) β.1 α.1) := by
  by_cases hdeg : p + (e + q) + 1 = n + n
  swap
  · rw [pairIntegral_eq_zero_of_degree (by omega), pairIntegral_eq_zero_of_degree (by omega),
      pairIntegral_eq_zero_of_degree (by omega)]
    ring
  have hst := pairIntegral_extDeriv hk β.2.1 α.2.1 hdeg
  set I1 := pairIntegral k (Manifold.extDeriv (𝓡 n) β.1) α.1
  set I2 := pairIntegral (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k) β.1 α.1
  set I3 := pairIntegral k β.1 (Manifold.extDeriv (𝓡 n) α.1)
  have hsq : ∀ j : ℕ, ((-1 : ℝ) ^ j) * (-1) ^ j = 1 := fun j => by rw [← mul_pow]; norm_num
  have hz₁ : (-1 : ℝ) ^ ((n : ℤ) - 1 - p) = -((-1) ^ n * (-1) ^ p) := by
    rw [show (n : ℤ) - 1 - p = ((n + 1 + p : ℕ) : ℤ) - 2 * ((p + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_sub₀ (by norm_num), zpow_natCast, zpow_mul, show ((-1 : ℝ) ^ (2 : ℤ)) = 1 by norm_num,
      one_zpow, div_one, pow_add, pow_add]
    ring
  have hz₂ : (-1 : ℝ) ^ ((1 : ℤ) - q) = -(-1 : ℝ) ^ q := by
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_one, div_eq_mul_inv, ← inv_pow]
    norm_num
  rw [hz₁, hz₂]
  set S := (-1 : ℝ) ^ ((p + n) * (1 + q) + (n + e) * q) with hS
  have hA : (-1 : ℝ) ^ ((p + 1 + n) * (1 + q) + (n + e) * q) = -((-1) ^ q * S) := by
    rw [hS, show (p + 1 + n) * (1 + q) + (n + e) * q =
      q + ((p + n) * (1 + q) + (n + e) * q) + 1 by ring, pow_succ, pow_add]
    ring
  have hB : (-1 : ℝ) ^ ((p + n) * (1 + (q + 1)) + (n + e) * (q + 1)) =
      (-1) ^ p * (-1) ^ e * S := by
    rw [hS, show (p + n) * (1 + (q + 1)) + (n + e) * (q + 1) =
      p + e + (n + n) + ((p + n) * (1 + q) + (n + e) * q) by ring, pow_add, pow_add, pow_add,
      Even.neg_one_pow (⟨n, rfl⟩ : Even (n + n)), mul_one]
  have hC : (-1 : ℝ) ^ ((p + n) * (1 + q) + (n + (e + 1)) * q) = (-1) ^ q * S := by
    rw [hS, show (p + n) * (1 + q) + (n + (e + 1)) * q =
      q + ((p + n) * (1 + q) + (n + e) * q) by ring, pow_add]
  rw [hA, hB, hC, pow_succ (-1 : ℝ) n]
  rw [pow_add] at hst
  have hN := hsq n
  have hP := hsq p
  linear_combination (-((-1 : ℝ) ^ p * (-1) ^ q * S)) * ((-1 : ℝ) ^ n * (-1) ^ n) * hst +
    (-1 : ℝ) ^ q * S * I2 * ((-1 : ℝ) ^ n * (-1) ^ n) * hP

/-- The derivation of a kernel term on two entries. -/
theorem derivation_kernelTermFunctional_pair
    (x y : ((GradedSpace.ofDegrees V).prod (boundaryFields P)).Point) :
    derivation (boundaryDerivative P) (kernelTermFunctional V k) [x, y] =
      (((boundaryDerivative P).apply x).map fun z => kernelTermFunctional V k [z, y]).sum +
        koszulSign ℂ (-1) (((GradedSpace.ofDegrees V).prod (boundaryFields P)).degree x.1) *
          (((boundaryDerivative P).apply y).map fun z => kernelTermFunctional V k [x, z]).sum := by
  rw [derivation_cons, derivation_cons, derivation_nil, mul_zero, add_zero]
  rfl

/-- The Koszul sign of the derivation past a `𝔹`-field. -/
theorem koszulSign_neg_one_field (a : ℤ) :
    koszulSign ℂ (-1) a = (((-1 : ℝ) ^ a : ℝ) : ℂ) := by
  rw [koszulSign, neg_one_mul, Int.negOnePow_neg, ← boundaryDerivative_sign]
  simp

/-- The derivative of a kernel term on a `𝔹`- and an `𝔸`-field. -/
theorem derivation_kernelTermFunctional_BA (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k)
    (β : formsOn P P.bPart p) (α : formsOn P P.aPart q) :
    derivation (boundaryDerivative (V := V) P) (kernelTermFunctional V k)
        [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] =
      ((-1 : ℂ) ^ (n + 1)) * kernelTermFunctional V (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k)
        [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩] := by
  rw [derivation_kernelTermFunctional_pair, koszulSign_neg_one_field]
  simp only [boundaryDerivative, GradedMap.apply, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, add_zero, kernelTermFunctional, orderedKernelTerm, mul_zero]
  rw [show ((-1 : ℂ) ^ (n + 1)) = (((-1 : ℝ) ^ (n + 1) : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  refine congrArg Complex.ofReal ?_
  have h1 := pairIntegral_signed_left (k := k) (α := α.1) ((n : ℤ) - 1 - p) P.bPart
    P.isClopen_aPart.compl β
  have h2 := pairIntegral_signed_right (k := k) (β := β.1) ((1 : ℤ) - q) P.aPart
    P.isClopen_aPart α
  refine Eq.trans ?_ (kernelTerm_stokes hk β α)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine (congrArg _ h1).trans ?_
    ring
  · refine congrArg _ ((congrArg _ h2).trans ?_)
    ring

/-- **The boundary derivation of a kernel term** is the term of the derivative. -/
theorem derivation_kernelTermFunctional (hk : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) k) :
    derivation (boundaryDerivative P) (kernelTermFunctional V k) =
      ((-1 : ℂ) ^ (n + 1)) •
        kernelTermFunctional V (Manifold.extDeriv ((𝓡 n).prod (𝓡 n)) k) := by
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [derivation_eq_zero_of_length _ (fun m hm => kernelTermFunctional_of_length m hm) l hl,
      Pi.smul_apply, kernelTermFunctional_of_length l hl, smul_zero]
  have hD := derivation_mem (boundaryDerivative (V := V) P)
    (kernelTermFunctional_mem (V := V) hk)
  have hR := kernelTermFunctional_mem (V := V) hk.extDeriv
  match l, hl with
  | [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inl q), α⟩], _ =>
    exact derivation_kernelTermFunctional_BA hk β α
  | [⟨Sum.inr (Sum.inl q), α⟩, ⟨Sum.inr (Sum.inr p), β⟩], _ =>
    refine (hD.2.2 [] [] _ _).trans ?_
    rw [Pi.smul_apply, smul_eq_mul]
    refine ((congrArg _ (derivation_kernelTermFunctional_BA hk β α)).trans ?_).trans
      (congrArg _ (hR.2.2 [] [] _ _).symm)
    exact mul_left_comm _ _ _
  | [⟨Sum.inl i, v⟩, ⟨Sum.inl j, w⟩], _ =>
    rw [derivation_kernelTermFunctional_pair]
    simp [boundaryDerivative, GradedMap.apply, kernelTermFunctional, orderedKernelTerm]
  | [⟨Sum.inl i, v⟩, ⟨Sum.inr j, w⟩], _ =>
    rw [derivation_kernelTermFunctional_pair]
    rcases j with q | p <;>
      simp [boundaryDerivative, GradedMap.apply, kernelTermFunctional, orderedKernelTerm]
  | [⟨Sum.inr j, w⟩, ⟨Sum.inl i, v⟩], _ =>
    rw [derivation_kernelTermFunctional_pair]
    rcases j with q | p <;>
      simp [boundaryDerivative, GradedMap.apply, kernelTermFunctional, orderedKernelTerm]
  | [⟨Sum.inr (Sum.inl q), α⟩, ⟨Sum.inr (Sum.inl q'), α'⟩], _ =>
    rw [derivation_kernelTermFunctional_pair]
    simp [boundaryDerivative, GradedMap.apply, kernelTermFunctional, orderedKernelTerm]
  | [⟨Sum.inr (Sum.inr p), β⟩, ⟨Sum.inr (Sum.inr p'), β'⟩], _ =>
    rw [derivation_kernelTermFunctional_pair]
    simp [boundaryDerivative, GradedMap.apply, kernelTermFunctional, orderedKernelTerm]

/-- The sign relating the functional of an external product to the product of linear ones. -/
def productSign (n a c : ℕ) : ℂ :=
  (-1) ^ (n + 1) * (-1) ^ (a * (1 + n + c) + (n + a + c) * (n + c))

theorem productSign_ne_zero (n a c : ℕ) : productSign n a c ≠ 0 := by
  simp [productSign]

/-- The parity of the sign of an external product. -/
theorem neg_one_pow_product {n p q a c : ℕ} (hp : p + a = n) (hq : c + q = n) :
    (-1 : ℂ) ^ ((p + n) * (1 + q) + (n + (a + c)) * q) =
      (-1) ^ (a * (1 + n + c) + (n + a + c) * (n + c)) := by
  subst hp
  refine neg_one_pow_congr ?_
  have e := congrArg Even hq
  simp only [Nat.even_add, eq_iff_iff] at e
  simp only [Nat.even_add, Nat.even_mul, Nat.not_even_one]
  revert e
  generalize Even p = P'
  generalize Even q = Q'
  generalize Even a = A'
  generalize Even c = C'
  intro e
  by_cases hP : P' <;> by_cases hQ : Q' <;> by_cases hA : A' <;> by_cases hC : C' <;>
    simp [hP, hQ, hA, hC] at e ⊢

/-- **The functional of an external product** is the product of two linear functionals. -/
theorem kernelTermFunctional_externalWedge {a c : ℕ} (h : a + c = e)
    {A : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin a]→L[ℝ] ℝ}
    {C : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin c]→L[ℝ] ℝ}
    (hA : Manifold.IsSmoothForm (𝓡 n) A) (hC : Manifold.IsSmoothForm (𝓡 n) C) :
    kernelTermFunctional V (castForm h (externalWedge A C)) =
      productSign n a c • mul (linearB V A) (linearA V C) := by
  subst h
  set W := (GradedSpace.ofDegrees V).prod (boundaryFields P)
  have hO : ∀ x y : W.Point, ((orderedKernelTerm V (externalWedge A C) x y : ℝ) : ℂ) =
      productSign n a c * (linearB V A [x] * linearA V C [y]) := by
    intro x y
    rcases x with ⟨i | q | p, v⟩ <;> rcases y with ⟨j | q' | p', w⟩ <;>
      simp only [orderedKernelTerm, linearB, linearA, Complex.ofReal_zero, zero_mul, mul_zero]
    rw [pairIntegral_externalWedge hA hC v.2.1 w.2.1]
    by_cases hp : p + a = n ∧ c + q' = n
    · have he := neg_one_pow_product hp.1 hp.2
      rw [productSign]
      push_cast
      rw [he]
    · rcases not_and_or.1 hp with h' | h'
      · rw [boundaryWedgeIntegral_eq_zero_of_degree _ A h']
        simp
      · rw [boundaryWedgeIntegral_eq_zero_of_degree C _ h']
        simp
  funext l
  by_cases hl : l.length = 2
  swap
  · rw [castForm, kernelTermFunctional_of_length l hl, Pi.smul_apply,
      mul_eq_zero_of_length linearB_of_length linearA_of_length l hl, smul_zero]
  obtain ⟨x, y, rfl⟩ : ∃ x y, l = [x, y] := List.length_eq_two.1 hl
  have hmul : mul (linearB V A) (linearA V C) [x, y] = linearB V A [x] * linearA V C [y] +
      koszulSign ℂ (W.degree x.1) (W.degree y.1) * (linearB V A [y] * linearA V C [x]) := by
    have hB : IsLinearFunctional (linearB V A) ((a : ℤ) - 1) :=
      ⟨linearB_of_length, fun b => twist_of_hasDegree hasDegree_linearB b⟩
    rw [mul_linear_cons hB, mul_linear_cons hB, mul_linear_nil hB]
    simp only [insertion, mul_zero, add_zero]
    by_cases hy : W.degree y.1 = (a : ℤ) - 1
    · rw [← hy, koszulSign_comm (W.degree y.1)]
    · rw [show linearB V A [y] = 0 from hasDegree_linearB _ (by
        simpa [GradedSpace.listDegree] using hy)]
      ring
  rw [Pi.smul_apply, hmul, smul_eq_mul]
  show ((orderedKernelTerm V (externalWedge A C) x y + _ *
    orderedKernelTerm V (externalWedge A C) y x : ℝ) : ℂ) = _
  rw [Complex.ofReal_add, Complex.ofReal_mul, hO, hO,
    show ((koszulSign ℝ (W.degree x.1) (W.degree y.1) : ℝ) : ℂ) =
      koszulSign ℂ (W.degree x.1) (W.degree y.1) by simp [koszulSign]]
  ring

end BVBFV
