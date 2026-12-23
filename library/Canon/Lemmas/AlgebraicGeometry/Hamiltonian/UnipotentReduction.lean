/-
The reduction of the cotangent bundle of `SL₂` by a unipotent subgroup at a character.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearAdjoint
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Interface
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SlTwo.Cap
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.SpecialLinearPoints
import Canon.Lemmas.StatementNotions.CotangentPoints

/-!
# Reduction by a unipotent subgroup

The group `SL₂` times the slice of the matrices `!![0, 1; t, 0]` is the reduction of the cotangent
bundle of `SL₂` by the lower triangular unipotent matrices, which act on the right, at a character
that is not zero.

## Main definitions

* `HamiltonianAlgebra.IsReductionAt T N 𝔫 χ Z`: reduction by a set of points at a level.

## Main results

* `HamiltonianAlgebra.IsSliceBundle.exists_isReductionAt`.
-/

noncomputable section

open ComplexAlgebraicGroup HopfAlgebra

namespace HamiltonianAlgebra

variable {G : ComplexAlgebraicGroup}

section Reduction

variable {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- The functions whose classes modulo `I` are fixed by the points in `N`. -/
def fixedModulo (a : HamiltonianAction P G) (N : Set G.Point) (I : Ideal A) : Subalgebra ℂ A where
  carrier := {x | ∀ n ∈ N, a.act n x - x ∈ I}
  add_mem' {x y} hx hy n hn := by
    rw [map_add, add_sub_add_comm]
    exact add_mem (hx n hn) (hy n hn)
  mul_mem' {x y} hx hy n hn := by
    rw [map_mul, show a.act n x * a.act n y - x * y =
      a.act n x * (a.act n y - y) + y * (a.act n x - x) by ring]
    exact add_mem (I.mul_mem_left _ (hy n hn)) (I.mul_mem_left _ (hx n hn))
  algebraMap_mem' r n _ := by
    rw [AlgHom.commutes, sub_self]
    exact I.zero_mem

/-- The ideal of the level set at which the moment map restricts to the form `χ` on `𝔫`. -/
def levelIdeal (a : HamiltonianAction P G) (𝔫 : Submodule ℂ G.LieAlg)
    (χ : Module.Dual ℂ G.LieAlg) : Ideal A :=
  Ideal.span ((fun ξ ↦ a.comoment ξ - algebraMap ℂ A (χ ξ)) '' 𝔫)

end Reduction

/-- The action of the first copy of the group. -/
abbrev leftAction (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)) :
    HamiltonianAction T.poisson G :=
  T.action (.inl ())

/-- The action of the second copy of the group. -/
abbrev rightAction (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)) :
    HamiltonianAction T.poisson G :=
  T.action (.inr ())

/-- The Hamiltonian algebra `Z` of `G` is the reduction of the Hamiltonian algebra `T` of `G × G` by
the points `N` of the second copy at the level `χ` of its moment map on `𝔫`: its functions are the
functions on the level set fixed by `N`, with the bracket, the action and the moment map of the
first copy that `T` induces. -/
def IsReductionAt (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G))
    (N : Set G.Point) (𝔫 : Submodule ℂ G.LieAlg) (χ : Module.Dual ℂ G.LieAlg)
    (Z : HamiltonianAlgebra fun _ : Unit ↦ G) : Prop :=
  ∃ π : fixedModulo T.rightAction N (levelIdeal T.rightAction 𝔫 χ) →ₐ[ℂ] Z.carrier,
    Function.Surjective π ∧ (∀ z, π z = 0 ↔ z.1 ∈ levelIdeal T.rightAction 𝔫 χ) ∧
    (∀ z w, ∃ r, r.1 = T.poisson.bracket z.1 w.1 ∧ π r = Z.poisson.bracket (π z) (π w)) ∧
    (∀ g z, ∃ r, r.1 = T.leftAction.act g z.1 ∧ π r = (Z.action ()).act g (π z)) ∧
    ∀ ξ, ∃ r, r.1 = T.leftAction.comoment ξ ∧ π r = (Z.action ()).comoment ξ

section Substitution

variable [Algebra.Smooth ℂ G.functions]

/-- A function that vanishes where the fibre coordinates are those that `p` gives lies in the ideal
of the differences. -/
theorem mem_span_of_cotangentEval (p : G.LieAlg →ₗ[ℂ] G.CotangentFunctions)
    {x : G.CotangentFunctions}
    (h : ∀ g ν, cotangentEval g ((cotangentEval g ν).toLinearMap ∘ₗ p) x = 0) :
    x ∈ Ideal.span (Set.range fun ξ ↦ fibreFunction ξ - p ξ) := by
  set I := Ideal.span (Set.range fun ξ ↦ fibreFunction ξ - p ξ)
  let σ : G.CotangentFunctions →ₐ[ℂ] G.CotangentFunctions :=
    Algebra.TensorProduct.productMap Algebra.TensorProduct.includeLeft (SymmetricAlgebra.lift p)
  have hI : ∀ ξ, fibreFunction ξ - p ξ ∈ I := fun ξ ↦ Ideal.subset_span ⟨ξ, rfl⟩
  have hf : ∀ f, σ (baseFunction f) = baseFunction f := fun f ↦ by simp [σ]
  have hξ : ∀ ξ, σ (fibreFunction ξ) = p ξ := fun ξ ↦
    (Algebra.TensorProduct.productMap_apply_tmul _ _ _ _).trans
      (by rw [map_one, one_mul, SymmetricAlgebra.lift_ι_apply])
  have hσ : σ x = 0 := FurtherTheory.GinzburgKazhdan.ext_cotangentEval fun g ν ↦ by
    rw [map_zero, ← h g ν]
    refine DFunLike.congr_fun (cotangentFunctions_algHom_ext (F := (cotangentEval g ν).comp σ)
      (fun f ↦ ?_) fun ξ ↦ ?_) x
    · rw [AlgHom.comp_apply, hf, FurtherTheory.GinzburgKazhdan.cotangentEval_baseFunction,
        FurtherTheory.GinzburgKazhdan.cotangentEval_baseFunction]
    · rw [AlgHom.comp_apply, hξ, FurtherTheory.GinzburgKazhdan.cotangentEval_fibreFunction]
      rfl
  have key : (Ideal.Quotient.mkₐ ℂ I).comp σ = Ideal.Quotient.mkₐ ℂ I := by
    refine cotangentFunctions_algHom_ext (A := G.CotangentFunctions ⧸ I) (fun f ↦ ?_) fun ξ ↦ ?_
    · rw [AlgHom.comp_apply, hf]
    · rw [AlgHom.comp_apply, hξ]
      exact (Ideal.Quotient.eq.2 (hI ξ)).symm
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (DFunLike.congr_fun key x).symm.trans
    ((congrArg (Ideal.Quotient.mkₐ ℂ I) hσ).trans (map_zero _))

end Substitution

section SlTwo

open GarsideBaxter.MooreTachikawa GarsideBaxter.MooreTachikawa.SlTwo
open SlTwo (Lie mat mat_e mat_h mat_f tangentE tangentH tangentF smooth_functions)

/-- The lower triangular unipotent matrices. -/
def lowerUnipotent : Set (specialLinear 2).Point :=
  {n | ∃ s : ℂ, (pointMatrix n).1 = !![1, 0; s, 1]}

/-- A function vanishing at the forms with value one at `f` is a multiple of the difference. -/
theorem mem_span_of_level {x : (specialLinear 2).CotangentFunctions}
    (h : ∀ g ν, ν tangentF = 1 → cotangentEval g ν x = 0) :
    x ∈ Ideal.span {fibreFunction tangentF - 1} := by
  have := smooth_functions
  let p : Lie →ₗ[ℂ] (specialLinear 2).CotangentFunctions :=
    { toFun ξ := fibreFunction ξ - mat ξ 1 0 • (fibreFunction tangentF - 1)
      map_add' ξ η := by
        simp only [fibreFunction, map_add, TensorProduct.tmul_add, Matrix.add_apply, add_smul]
        abel
      map_smul' c ξ := by
        simp only [fibreFunction, map_smul, TensorProduct.tmul_smul, Matrix.smul_apply, smul_eq_mul,
          RingHom.id_apply, smul_sub, mul_smul] }
  refine Ideal.span_le.2 ?_ (mem_span_of_cotangentEval p fun g ν ↦ h g _ ?_)
  · rintro _ ⟨ξ, rfl⟩
    simp only [p, LinearMap.coe_mk, AddHom.coe_mk, sub_sub_cancel]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span rfl)
  · simp [p, mat_f]

/-- A function vanishing on the slice lies in the ideal of its two equations. -/
theorem mem_span_of_slice {x : (specialLinear 2).CotangentFunctions}
    (h : ∀ g t, cotangentEval g (capForm t) x = 0) :
    x ∈ Ideal.span {fibreFunction tangentH, fibreFunction tangentF - 1} := by
  have := smooth_functions
  let p : Lie →ₗ[ℂ] (specialLinear 2).CotangentFunctions :=
    { toFun ξ := mat ξ 0 1 • fibreFunction tangentE + mat ξ 1 0 • 1
      map_add' ξ η := by
        simp only [map_add, Matrix.add_apply, add_smul]
        abel
      map_smul' c ξ := by
        simp only [map_smul, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_add, mul_smul] }
  refine Ideal.span_le.2 ?_ (mem_span_of_cotangentEval p fun g ν ↦ ?_)
  · rintro _ ⟨ξ, rfl⟩
    have e : fibreFunction ξ - p ξ =
        mat ξ 0 0 • fibreFunction tangentH + mat ξ 1 0 • (fibreFunction tangentF - 1) := by
      have hξ : fibreFunction ξ = mat ξ 0 1 • fibreFunction tangentE +
          mat ξ 0 0 • fibreFunction tangentH + mat ξ 1 0 • fibreFunction tangentF := by
        conv_lhs => rw [SlTwo.eq_combination ξ]
        simp only [fibreFunction, map_add, map_smul, TensorProduct.tmul_add,
          TensorProduct.tmul_smul]
      rw [hξ]
      simp only [p, LinearMap.coe_mk, AddHom.coe_mk, smul_sub]
      abel
    show fibreFunction ξ - p ξ ∈ _
    rw [e]
    exact add_mem (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Or.inl rfl)))
      (Submodule.smul_of_tower_mem _ _ (Ideal.subset_span (Or.inr rfl)))
  · rw [← h g (ν tangentE)]
    refine congrArg (cotangentEval g · x) (LinearMap.ext fun ξ ↦ ?_)
    simp [p, capForm_apply]
    ring

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ specialLinear 2)
    fun _ : Unit ↦ specialLinear 2)} {e : (specialLinear 2).CotangentFunctions ≃ₐ[ℂ] T.carrier}

/-- The level set is where `f` has the value one. -/
theorem levelIdeal_eq (hT : T.IsCotangentTrivialization e) :
    levelIdeal T.rightAction (Submodule.span ℂ {tangentF}) (-traceDual !![0, 1; 0, 0]) =
      Ideal.span {e (fibreFunction tangentF) - 1} := by
  have key : ∀ c : ℂ, T.rightAction.comoment (c • tangentF) - algebraMap ℂ T.carrier
      ((-traceDual !![0, 1; 0, 0] : Module.Dual ℂ Lie) (c • tangentF)) =
        (-c) • (e (fibreFunction tangentF) - 1) := fun c ↦ by
    have h₁ : T.rightAction.comoment tangentF = -e (fibreFunction tangentF) :=
      hT.comoment_right tangentF
    have h₂ : traceDual !![0, 1; 0, 0] tangentF = 1 := by
      change (!![0, 1; 0, 0] * mat tangentF).trace = _
      simp [mat_f, Matrix.trace_fin_two]
    rw [map_smul, h₁, LinearMap.neg_apply, map_smul, h₂, smul_neg, smul_eq_mul, mul_one, map_neg,
      Algebra.algebraMap_eq_smul_one, neg_smul, smul_sub]
    abel
  refine le_antisymm (Ideal.span_le.2 ?_) (Ideal.span_le.2 ?_)
  · rintro _ ⟨ξ, hξ, rfl⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hξ
    show T.rightAction.comoment (c • tangentF) - _ ∈ _
    rw [key]
    exact Submodule.smul_of_tower_mem _ _ (Ideal.subset_span rfl)
  · rintro _ rfl
    exact Ideal.subset_span ⟨(-1 : ℂ) • tangentF, Submodule.smul_mem _ _
      (Submodule.mem_span_singleton_self _), (key (-1)).trans (by simp)⟩

/-- The adjoint action of a lower triangular unipotent matrix on the standard triple. -/
theorem adjoint_of_lowerUnipotent {n : (specialLinear 2).Point} {s : ℂ}
    (hn : (pointMatrix n).1 = !![1, 0; s, 1]) :
    PointDerivation.adjoint n tangentF = tangentF ∧
      PointDerivation.adjoint n tangentH = tangentH + (2 * s) • tangentF ∧
      PointDerivation.adjoint n tangentE = tangentE - s • tangentH - s ^ 2 • tangentF := by
  have key : ∀ ξ : Lie, mat (PointDerivation.adjoint n ξ) =
      !![1, 0; s, 1] * mat ξ * !![1, 0; -s, 1] := fun ξ ↦ by
    refine (SpecialLinearFunctions.tangentMatrix_adjoint_point n ξ).trans ?_
    change (pointMatrix n).1 * mat ξ * (pointMatrix n).1.adjugate = _
    rw [hn, Matrix.adjugate_fin_two_of, neg_zero]
  refine ⟨SlTwo.mat_injective ?_, SlTwo.mat_injective ?_, SlTwo.mat_injective ?_⟩
  all_goals
    rw [key]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat_e, mat_h, mat_f] <;> ring

/-- The derivatives of the entries along `f`. -/
theorem bracket_fibre_entry (hT : T.IsCotangentTrivialization e) (i : Fin 2) :
    T.poisson.bracket (e (fibreFunction tangentF)) (e (baseFunction (entryFunction 2 i 0))) =
        -e (baseFunction (entryFunction 2 i 1)) ∧
      T.poisson.bracket (e (fibreFunction tangentF)) (e (baseFunction (entryFunction 2 i 1))) =
        0 := by
  have key : ∀ j, T.poisson.bracket (e (fibreFunction tangentF))
      (e (baseFunction (entryFunction 2 i j))) =
        -e (baseFunction (∑ k, mat tangentF k j • entryFunction 2 i k)) := fun j ↦
    (hT.bracket_fibre_base tangentF (entryFunction 2 i j)).trans
      (congrArg (fun f ↦ -e (baseFunction f)) (leftInvariant_entry tangentF i j))
  refine ⟨(key 0).trans ?_, (key 1).trans ?_⟩ <;> simp [mat_f, Fin.sum_univ_two]

/-- The right translates of the entries. -/
theorem act_entry (hT : T.IsCotangentTrivialization e) {n : (specialLinear 2).Point} {s : ℂ}
    (hn : (pointMatrix n).1 = !![1, 0; s, 1]) (i : Fin 2) :
    T.rightAction.act n (e (baseFunction (entryFunction 2 i 0))) =
        e (baseFunction (entryFunction 2 i 0)) + s • e (baseFunction (entryFunction 2 i 1)) ∧
      T.rightAction.act n (e (baseFunction (entryFunction 2 i 1))) =
        e (baseFunction (entryFunction 2 i 1)) := by
  have key : ∀ j, T.rightAction.act n (e (baseFunction (entryFunction 2 i j))) =
      e (baseFunction (∑ k, (pointMatrix n).1 k j • entryFunction 2 i k)) := fun j ↦
    (hT.act_right_base n (entryFunction 2 i j)).trans
      (congrArg (fun f ↦ e (baseFunction f)) (rightShift_entryFunction n i j))
  rw [key, key, hn]
  constructor <;> simp [Fin.sum_univ_two, TensorProduct.add_tmul, ← TensorProduct.smul_tmul']

/-- The functions whose brackets with `f` lie in the ideal `I`. -/
def commutant (P : PoissonAlgebra ℂ T.carrier) (f : T.carrier) (I : Ideal T.carrier) :
    Subalgebra ℂ T.carrier where
  carrier := {x | P.bracket f x ∈ I}
  add_mem' {x y} hx hy := by
    show P.bracket f (x + y) ∈ I
    rw [map_add]
    exact add_mem hx hy
  mul_mem' {x y} hx hy := by
    show P.bracket f (x * y) ∈ I
    rw [P.leibniz]
    exact add_mem (I.mul_mem_right _ hx) (I.mul_mem_left _ hy)
  algebraMap_mem' r := by
    have h : P.bracket f 1 = 0 := by simpa using P.leibniz f 1 1
    show P.bracket f (algebraMap ℂ T.carrier r) ∈ I
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]
    exact I.zero_mem

/-- Every function on the slice bundle extends to a function on the level set that is fixed by the
lower triangular unipotent matrices. -/
theorem exists_mem_fixedModulo (hT : T.IsCotangentTrivialization e) {B : Type} [CommRing B]
    [Algebra ℂ B] (π : T.carrier →ₐ[ℂ] B) (hH : π (e (fibreFunction tangentH)) = 0)
    (hF : π (e (fibreFunction tangentF)) = 1) {I : Ideal T.carrier}
    (hI : e (fibreFunction tangentF) - 1 ∈ I) (x : T.carrier) :
    ∃ y ∈ fixedModulo T.rightAction lowerUnipotent I ⊓
      commutant T.poisson (e (fibreFunction tangentF)) I, π y = π x := by
  set M := fixedModulo T.rightAction lowerUnipotent I ⊓
    commutant T.poisson (e (fibreFunction tangentF)) I
  let η : Lie →ₗ[ℂ] T.carrier := e.toAlgHom.toLinearMap ∘ₗ
    TensorProduct.mk ℂ (specialLinear 2).functions _ 1 ∘ₗ SymmetricAlgebra.ι ℂ Lie
  have hact : ∀ (n : (specialLinear 2).Point) ξ, T.rightAction.act n (η ξ) =
      η (PointDerivation.adjoint n ξ) := hT.act_right_fibre
  have hbr : ∀ ξ ζ, T.poisson.bracket (η ξ) (η ζ) = -η ⁅ξ, ζ⁆ := hT.bracket_fibre
  have hH' : T.poisson.bracket (η tangentF) (η tangentH) = -(2 * η tangentF) := by
    rw [hbr, ← lie_skew, SlTwo.lie_h_f, neg_neg, map_nsmul, two_smul, two_mul]
  have hE' : T.poisson.bracket (η tangentF) (η tangentE) = η tangentH := by
    rw [hbr, ← lie_skew, SlTwo.lie_e_f, map_neg, neg_neg]
  have hHn : ∀ {n : (specialLinear 2).Point} {s : ℂ}, (pointMatrix n).1 = !![1, 0; s, 1] →
      T.rightAction.act n (η tangentH) =
        η tangentH + 2 * algebraMap ℂ T.carrier s * η tangentF := fun hn ↦ by
    rw [hact, (adjoint_of_lowerUnipotent hn).2.1, map_add, map_smul, Algebra.smul_def, map_mul,
      map_ofNat]
  have hEn : ∀ {n : (specialLinear 2).Point} {s : ℂ}, (pointMatrix n).1 = !![1, 0; s, 1] →
      T.rightAction.act n (η tangentE) = η tangentE - algebraMap ℂ T.carrier s * η tangentH -
        algebraMap ℂ T.carrier s ^ 2 * η tangentF := fun hn ↦ by
    rw [hact, (adjoint_of_lowerUnipotent hn).2.2, map_sub, map_sub, map_smul, map_smul,
      Algebra.smul_def, Algebra.smul_def, map_pow]
  have hη : ∀ ξ, η ξ = mat ξ 0 1 • η tangentE + mat ξ 0 0 • η tangentH + mat ξ 1 0 • η tangentF :=
    fun ξ ↦ by
      conv_lhs => rw [SlTwo.eq_combination ξ, map_add, map_add, map_smul, map_smul, map_smul]
  change π (η tangentH) = 0 at hH
  change π (η tangentF) = 1 at hF
  change η tangentF - 1 ∈ I at hI
  have hc : 2 * algebraMap ℂ T.carrier (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℂ T.carrier) 2, ← map_mul,
      show 2 * (1 / 2 : ℂ) = 1 by norm_num, map_one]
  have hbc : T.poisson.bracket (η tangentF) (algebraMap ℂ T.carrier (1 / 2)) = 0 := by
    have h : T.poisson.bracket (η tangentF) 1 = 0 := by
      simpa using T.poisson.leibniz (η tangentF) 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h, smul_zero]
  have hac : ∀ n, T.rightAction.act n (algebraMap ℂ T.carrier (1 / 2)) =
    algebraMap ℂ T.carrier (1 / 2) := fun n ↦ AlgHom.commutes _ _
  generalize algebraMap ℂ T.carrier (1 / 2) = c at hc hbc hac
  have hbase : ∀ i j, ∃ y ∈ M, π y = π (e (baseFunction (entryFunction 2 i j))) := by
    intro i
    obtain ⟨h₀, h₁⟩ := bracket_fibre_entry hT i
    change T.poisson.bracket (η tangentF) _ = _ at h₀ h₁
    have hn := fun {n s} (hn : (pointMatrix n).1 = !![1, 0; s, 1]) ↦ act_entry hT hn i
    refine Fin.forall_fin_two.2 ?_
    generalize e (baseFunction (entryFunction 2 i 0)) = x at h₀ hn
    generalize e (baseFunction (entryFunction 2 i 1)) = y at h₀ h₁ hn
    refine ⟨⟨x - c * (η tangentH * y), ⟨?_, ?_⟩, ?_⟩, y, ⟨?_, ?_⟩, rfl⟩
    · rintro n ⟨s, hs⟩
      rw [map_sub, map_mul, map_mul, hac, (hn hs).1, (hn hs).2, hHn hs, Algebra.smul_def]
      convert I.mul_mem_left (-algebraMap ℂ T.carrier s * y) hI using 1
      linear_combination -(algebraMap ℂ T.carrier s * y * η tangentF) * hc
    · show T.poisson.bracket (η tangentF) (x - c * (η tangentH * y)) ∈ I
      rw [map_sub, T.poisson.leibniz, T.poisson.leibniz, hbc, hH', h₀, h₁]
      convert I.mul_mem_left y hI using 1
      linear_combination η tangentF * y * hc
    · rw [map_sub, map_mul, map_mul, hH, zero_mul, mul_zero, sub_zero]
    · rintro n ⟨s, hs⟩
      rw [(hn hs).2, sub_self]
      exact I.zero_mem
    · show T.poisson.bracket (η tangentF) y ∈ I
      rw [h₁]
      exact I.zero_mem
  have hE : η tangentE + c ^ 2 * η tangentH ^ 2 ∈ M := by
    refine ⟨?_, ?_⟩
    · rintro n ⟨s, hn⟩
      rw [map_add, map_mul, map_pow, map_pow, hac, hEn hn, hHn hn]
      convert I.mul_mem_left (algebraMap ℂ T.carrier s * η tangentH +
        algebraMap ℂ T.carrier s ^ 2 * η tangentF) hI using 1
      linear_combination (2 * c + 1) * (algebraMap ℂ T.carrier s * η tangentH * η tangentF +
        algebraMap ℂ T.carrier s ^ 2 * η tangentF ^ 2) * hc
    · show T.poisson.bracket (η tangentF) (η tangentE + c ^ 2 * η tangentH ^ 2) ∈ I
      rw [map_add, T.poisson.leibniz, pow_two, pow_two, T.poisson.leibniz, T.poisson.leibniz, hbc,
        hH', hE']
      convert I.mul_mem_left (-η tangentH) hI using 1
      linear_combination -(2 * c + 1) * η tangentH * η tangentF * hc
  have hfibre : ∀ ξ, ∃ y ∈ M, π y = π (η ξ) := fun ξ ↦ by
    refine ⟨mat ξ 0 1 • (η tangentE + c ^ 2 * η tangentH ^ 2) + algebraMap ℂ _ (mat ξ 1 0),
      add_mem (M.smul_mem hE _) (M.algebraMap_mem _), ?_⟩
    rw [hη ξ]
    simp [hH, hF, Algebra.algebraMap_eq_smul_one]
  obtain ⟨w, rfl⟩ := e.surjective x
  suffices h : (⊤ : Subalgebra ℂ (specialLinear 2).CotangentFunctions) ≤
      (M.map π).comap (π.comp e.toAlgHom) from h (Algebra.mem_top (x := w))
  rw [← adjoin_cotangentFunctions]
  refine Algebra.adjoin_le ?_
  rintro _ (⟨f, rfl⟩ | ⟨ξ, rfl⟩)
  · suffices h : (⊤ : Subalgebra ℂ (specialLinear 2).functions) ≤ (M.map π).comap
        ((π.comp e.toAlgHom).comp Algebra.TensorProduct.includeLeft) from
      h (Algebra.mem_top (x := f))
    rw [← adjoin_entryFunction]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact hbase i j
  · exact hfibre ξ

/-- A function fixed by the lower triangular unipotent matrices on the level set vanishes there when
it vanishes on the slice. -/
theorem mem_of_mem_fixedModulo (hT : T.IsCotangentTrivialization e) {x : T.carrier}
    (hx : x ∈ fixedModulo T.rightAction lowerUnipotent
      (Ideal.span {e (fibreFunction tangentF) - 1}))
    (h : ∀ g t, cotangentEval g (capForm t) (e.symm x) = 0) :
    x ∈ Ideal.span {e (fibreFunction tangentF) - 1} := by
  suffices e.symm x ∈ Ideal.span {fibreFunction tangentF - 1} by
    obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 this
    exact Ideal.mem_span_singleton'.2 ⟨e y, by
      rw [← map_one e, ← map_sub, ← map_mul, hy, e.apply_symm_apply]⟩
  refine mem_span_of_level fun g ν hν ↦ ?_
  have hdet : (!![1, 0; -ν tangentH / 2, 1] : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := by
    simp [Matrix.det_fin_two]
  let n : (specialLinear 2).Point := SpecialLinearFunctions.lift _ hdet
  have hn : (pointMatrix n).1 = !![1, 0; -ν tangentH / 2, 1] := pointMatrix_lift _ hdet
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (hx n ⟨_, hn⟩)
  have h₁ : cotangentEval g ν (e.symm (T.rightAction.act n x)) = cotangentEval g ν (e.symm x) := by
    refine sub_eq_zero.1 ?_
    rw [← map_sub, ← map_sub, ← hy, map_mul, map_mul, map_sub e.symm, e.symm_apply_apply, map_one,
      map_sub, map_one, FurtherTheory.GinzburgKazhdan.cotangentEval_fibreFunction, hν, sub_self,
      mul_zero]
  have h₂ : ν ∘ₗ PointDerivation.adjoint n = capForm (ν (PointDerivation.adjoint n tangentE)) := by
    obtain ⟨hF, hH, -⟩ := adjoint_of_lowerUnipotent hn
    refine LinearMap.ext fun ξ ↦ ?_
    rw [capForm_apply]
    conv_lhs => rw [SlTwo.eq_combination ξ]
    simp only [LinearMap.comp_apply, map_add, map_smul, hF, hH, hν, smul_eq_mul]
    ring
  exact h₁.symm.trans ((StatementNotions.cotangentEval_act_right hT n g ν x).trans (h₂ ▸ h _ _))

/-- **Reduction by the unipotent radical.**  The group `SL₂` times the slice of the matrices
`!![0, 1; t, 0]` is the reduction of the cotangent bundle by the lower triangular unipotent
matrices, acting on the right, at the character of the upper triangular nilpotent matrix. -/
theorem IsSliceBundle.exists_isReductionAt {Z : HamiltonianAlgebra fun _ : Unit ↦ specialLinear 2}
    (hZ : IsSliceBundle (Set.range fun t : ℂ ↦ traceDual !![0, 1; t, 0]) Z) :
    ∃ T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ specialLinear 2)
        fun _ : Unit ↦ specialLinear 2), T.IsCotangent ∧ T.IsReductionAt lowerUnipotent
          (Submodule.span ℂ {tangentF}) (-traceDual !![0, 1; 0, 0]) Z := by
  obtain ⟨-, T, e, π, hT, hπ, hker, -, hbr, hact, hmom⟩ := isSliceBundle_iff.1 hZ
  refine ⟨T, ⟨e, hT⟩, ?_⟩
  have hI := levelIdeal_eq hT
  rw [IsReductionAt, hI]
  set F := e (fibreFunction tangentF)
  set H := e (fibreFunction tangentH)
  set I : Ideal T.carrier := Ideal.span {F - 1}
  set M := fixedModulo T.rightAction lowerUnipotent I
  have hFI : F - 1 ∈ I := Ideal.subset_span rfl
  have hker' : ∀ x, π x = 0 ↔ ∀ g t, cotangentEval g (capForm t) (e.symm x) = 0 := fun x ↦ by
    have h := hker (e.symm x)
    rw [e.apply_symm_apply] at h
    exact h.trans (forall_congr' fun g ↦ Set.forall_mem_range)
  have hν : ∀ g t ξ, cotangentEval g (capForm t) (e.symm (e (fibreFunction ξ))) =
      mat ξ 1 0 + t * mat ξ 0 1 := fun g t ξ ↦ by
    rw [e.symm_apply_apply, FurtherTheory.GinzburgKazhdan.cotangentEval_fibreFunction,
      capForm_apply]
  have hπF : π F = 1 := by
    refine sub_eq_zero.1 ?_
    rw [← map_one π, ← map_sub, hker']
    intro g t
    rw [map_sub, map_sub, hν, map_one, map_one, mat_f]
    simp
  have hπH : π H = 0 := (hker' H).2 fun g t ↦ by
    rw [hν, mat_h]
    simp
  have hπI : ∀ x ∈ I, π x = 0 := fun x hx ↦ by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    rw [map_mul, map_sub, hπF, map_one, sub_self, mul_zero]
  have hone : ∀ x, T.poisson.bracket x (1 : T.carrier) = 0 := fun x ↦ by
    simpa using T.poisson.leibniz x 1 1
  have hex := exists_mem_fixedModulo hT π hπH hπF hFI
  have hM : ∀ x ∈ M, T.poisson.bracket F x ∈ I := fun x hx ↦ by
    obtain ⟨y, hy, hxy⟩ := hex x
    have h : x - y ∈ I := mem_of_mem_fixedModulo hT (sub_mem hx hy.1)
      ((hker' _).1 (by rw [map_sub, hxy, sub_self]))
    have h' : T.poisson.bracket F (x - y) ∈ I := T.poisson.bracket_mem_span (by
      rintro _ rfl
      rw [map_sub, T.poisson.bracket_self, hone, sub_self]
      exact zero_mem _) h
    have := add_mem h' hy.2
    rwa [map_sub, sub_add_cancel] at this
  have hMI : ∀ x ∈ M, ∀ y ∈ I, T.poisson.bracket x y ∈ I := fun x hx y hy ↦
    T.poisson.bracket_mem_span (by
      rintro _ rfl
      rw [map_sub, hone, sub_zero, T.poisson.bracket_swap]
      exact neg_mem (hM x hx)) hy
  have hIM : ∀ y ∈ I, y ∈ M := fun y hy n ⟨s, hn⟩ ↦ by
    have hF : T.rightAction.act n F = F := (hT.act_right_fibre n tangentF).trans
      (congrArg (fun ξ ↦ e (fibreFunction ξ)) (adjoint_of_lowerUnipotent hn).1)
    refine sub_mem ?_ hy
    obtain ⟨x, rfl⟩ := Ideal.mem_span_singleton'.1 hy
    rw [map_mul, map_sub, hF, map_one]
    exact I.mul_mem_left _ hFI
  have hFH : T.poisson.bracket F H = -(2 * F) := by
    rw [hT.bracket_fibre, ← lie_skew, SlTwo.lie_h_f, neg_neg]
    simp [F, fibreFunction, two_smul, two_mul, TensorProduct.tmul_add]
  refine ⟨π.comp M.val, fun z ↦ ?_, fun z ↦ ⟨fun hz ↦ ?_, fun hz ↦ hπI _ hz⟩, fun z w ↦ ?_,
    fun g z ↦ ?_, fun ξ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := hπ z
    obtain ⟨y, hy, hxy⟩ := hex x
    exact ⟨⟨y, hy.1⟩, hxy⟩
  · exact mem_of_mem_fixedModulo hT z.2 ((hker' _).1 hz)
  · have hb : T.poisson.bracket z.1 w.1 ∈ M := fun n hn ↦ by
      have h : T.rightAction.act n (T.poisson.bracket z.1 w.1) =
          T.poisson.bracket (T.rightAction.act n z.1) (T.rightAction.act n w.1) := by
        rw [HamiltonianAction.act_apply, T.rightAction.act_bracket, ← HamiltonianAction.act_apply,
          ← HamiltonianAction.act_apply]
      have h' := add_mem (hMI _ (add_mem z.2 (hIM _ (z.2 n hn))) _ (w.2 n hn))
        (neg_mem (hMI _ w.2 _ (z.2 n hn)))
      rw [← T.poisson.bracket_swap, add_sub_cancel, map_sub, map_sub, LinearMap.sub_apply,
        sub_add_sub_cancel] at h'
      exact h ▸ h'
    refine ⟨⟨_, hb⟩, rfl, ?_⟩
    show π (T.poisson.bracket z.1 w.1) = Z.poisson.bracket (π z.1) (π w.1)
    let c : T.carrier := (1 / 2 : ℂ) • T.poisson.bracket z.1 H
    have hexp : ∀ x, π (T.poisson.bracket (z.1 + c * (F - 1)) x) =
        π (T.poisson.bracket z.1 x) + π c * π (T.poisson.bracket F x) := fun x ↦ by
      rw [map_add, LinearMap.add_apply, map_add, T.poisson.bracket_swap (c * (F - 1)) x,
        T.poisson.leibniz, map_sub, hone, sub_zero, T.poisson.bracket_swap F x]
      simp only [map_neg, map_add, map_mul, map_sub, map_one, hπF]
      ring
    have htan : ∀ x, π x = 0 → π (T.poisson.bracket (z.1 + c * (F - 1)) x) = 0 := fun x hx ↦ by
      obtain ⟨p, q, hpq⟩ := Ideal.mem_span_pair.1 (mem_span_of_slice ((hker' x).1 hx))
      have hx' : x = e p * H + e q * (F - 1) := by
        rw [← e.apply_symm_apply x, ← hpq, map_add, map_mul, map_mul, map_sub, map_one]
      have h₁ : π (T.poisson.bracket (z.1 + c * (F - 1)) H) = 0 := by
        rw [hexp, hFH, show π c = algebraMap ℂ Z.carrier (1 / 2) * π (T.poisson.bracket z.1 H) from
          (map_smul π _ _).trans (Algebra.smul_def _ _), map_neg, map_mul, map_ofNat, hπF]
        have h : algebraMap ℂ Z.carrier (1 / 2) * 2 = 1 := by
          rw [← map_ofNat (algebraMap ℂ Z.carrier) 2, ← map_mul,
            show (1 / 2 : ℂ) * 2 = 1 by norm_num, map_one]
        linear_combination -π (T.poisson.bracket z.1 H) * h
      have h₂ : π (T.poisson.bracket (z.1 + c * (F - 1)) F) = 0 := by
        rw [hexp, T.poisson.bracket_self, T.poisson.bracket_swap, map_neg, hπI _ (hM _ z.2)]
        simp
      generalize z.1 + c * (F - 1) = a at h₁ h₂ ⊢
      rw [hx', map_add, T.poisson.leibniz, T.poisson.leibniz, map_sub, hone, sub_zero]
      simp only [map_add, map_mul, map_sub, map_one, hπH, hπF, h₁, h₂]
      ring
    have h := hbr _ htan w.1
    rw [hexp, hπI _ (hM _ w.2), mul_zero, add_zero] at h
    rw [h, map_add, map_mul, map_sub, hπF, map_one, sub_self, mul_zero, add_zero]
  · have hb : T.leftAction.act g z.1 ∈ M := fun n hn ↦ by
      have h : T.rightAction.act n (T.leftAction.act g z.1) =
          T.leftAction.act g (T.rightAction.act n z.1) :=
        T.act_comm (.inr ()) (.inl ()) (by simp) n g z.1
      have hF : T.leftAction.act g F = F := hT.act_left_fibre g tangentF
      obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 (z.2 n hn)
      rw [h, ← map_sub, ← hy, map_mul, map_sub, map_one, hF]
      exact I.mul_mem_left _ hFI
    exact ⟨⟨_, hb⟩, rfl, hact g z.1⟩
  · have hb : T.leftAction.comoment ξ ∈ M := fun n hn ↦ by
      have h : T.rightAction.act n (T.leftAction.comoment ξ) = T.leftAction.comoment ξ :=
        T.act_comoment (.inr ()) (.inl ()) (by simp) n ξ
      rw [h, sub_self]
      exact I.zero_mem
    exact ⟨⟨_, hb⟩, rfl, hmom ξ⟩

end SlTwo

end HamiltonianAlgebra

end
