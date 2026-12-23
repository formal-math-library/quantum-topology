import Canon.Algebra.Lie.BelavinDrinfeld.Trigonometric.Statements
import Canon.Algebra.Lie.YangBaxter.Trichotomy.Proofs.Trichotomy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Classification
import Canon.Lemmas.Lie.TrigonometricRMatrix.Extraction
import Canon.Lemmas.Lie.TrigonometricRMatrix.PoleMonodromy
import Canon.Lemmas.Lie.TrigonometricRMatrix.Reduction
import Canon.Lemmas.Lie.TwistedRMatrix.Exhaustion

/-!
# The classification of trigonometric solutions

## Main results

* `LieAlgebra.BelavinDrinfeld.trigonometric_classification_proved`: the theorem.
-/

noncomputable section

open TensorProduct Module Set FurtherNotions

namespace LieAlgebra.BelavinDrinfeld

/-- The extension of a triple keeps the sum of nonnegative coefficients: both sets of labels miss a
label, and a relation among all the labels is a multiple of their positive marks. -/
theorem sum_eq_of_maps {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [IsSimple ℂ g] {B : LinearMap.BilinForm ℂ g} {H : LieSubalgebra ℂ g} [H.IsCartanSubalgebra]
    {b : (IsKilling.rootSystem H).Base} {θ : H.root} (hθ : ∀ β, b.height β ≤ b.height θ)
    (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ)) {c c' : T.source → ℕ}
    (hm : T.Maps (∑ γ, c γ • extendedSimpleRoot b θ hθ γ)
      (∑ γ, c' γ • extendedSimpleRoot b θ hθ γ)) : ∑ γ, c γ = ∑ γ, c' γ := by
  classical
  obtain ⟨d, h1, h2⟩ := hm
  have hd : ∀ γ, d γ = c γ := fun γ ↦ by
    have := Fintype.linearIndependent_iffₛ.mp
      (linearIndependent_extendedSimpleRoot hθ T.exists_notMem_source)
      (fun γ ↦ (c γ : ℂ)) (fun γ ↦ (d γ : ℂ))
      (by simpa only [Nat.cast_smul_eq_nsmul, Int.cast_smul_eq_zsmul] using h1) γ
    exact_mod_cast this.symm
  let lift (f : T.source → ℕ) (o : Option b.support) : ℤ :=
    if h : o ∈ T.source then f ⟨o, h⟩ else 0
  have hlift : ∀ f, ∀ o ∉ T.source, lift f o = 0 := fun f o ho ↦ dif_neg ho
  have hval : ∀ f (γ : T.source), lift f γ = f γ := fun f γ ↦ dif_pos γ.2
  let u := T.pushCoeff (lift c)
  have hu : labelSum b θ (u + -lift c') = 0 := by
    rw [labelSum_add, labelSum_neg]
    simp only [labelSum_def (hθ := hθ), u]
    rw [T.sum_pushCoeff, T.sum_source (hlift c'), add_neg_eq_zero]
    simp only [hval, natCast_zsmul]
    rw [h2]
    simp only [hd, natCast_zsmul]
  obtain ⟨a, ha, -, hc⟩ := exists_eq_mul_of_labelSum_eq_zero hθ hu
  have hnn : ∀ o, 0 ≤ u o ∧ 0 ≤ lift c' o := fun o ↦ by
    simp only [u, lift, BelavinDrinfeldTriple.pushCoeff]
    constructor <;> split_ifs <;> positivity
  obtain ⟨o₁, ho₁⟩ := T.exists_notMem_source
  obtain ⟨o₂, ho₂⟩ := T.exists_notMem_target
  have e₁ := hc o₁
  have e₂ := hc o₂
  rw [Pi.add_apply, Pi.neg_apply, hlift c' o₁ ho₁] at e₁
  rw [Pi.add_apply, Pi.neg_apply, show u o₂ = 0 from T.pushCoeff_of_notMem _ ho₂] at e₂
  have hm0 : (u + -lift c') none = 0 := by
    refine le_antisymm (nonpos_of_mul_nonpos_left ?_ (zero_lt_one.trans_le (ha o₂)))
      (nonneg_of_mul_nonneg_left ?_ (zero_lt_one.trans_le (ha o₁)))
    · linarith [(hnn o₂).2]
    · linarith [(hnn o₁).1]
  have huv : u = lift c' := funext fun o ↦ by
    have e := hc o
    rw [hm0, zero_mul, Pi.add_apply, Pi.neg_apply] at e
    linarith
  have hsum := congrArg (fun f : Option b.support → ℤ ↦ ∑ o, f o • (1 : ℤ)) huv
  simp only [u] at hsum
  rw [T.sum_pushCoeff, T.sum_source (hlift c')] at hsum
  simp only [hval, smul_eq_mul, mul_one] at hsum
  exact_mod_cast hsum

/-- The classification by Belavin and Drinfeld of trigonometric solutions.

Route: a triple of the extended diagram has one isomorphism by the isomorphism theorem for the
subalgebras of roots (`triple_wellDefined`), and its tensor solves the equation as the series of a
family of operators on a periodic grading (`isLoopCayley_tripleOperator`,
`IsLoopCayley.trigonometricRMatrix_solution`).  The operator of a triple of a Coxeter automorphism
is the map whose graph the pairs of weight vectors generate
(`IsCoxeterAutomorphism.exists_isTripleExtension`), and its tensor is such a series too
(`IsCoxeterAutomorphism.isSolution`).  Conversely the trichotomy
(`belavinDrinfeld_trichotomy_proved`) and the monodromy
(`exists_monodromy_of_mem_poleSet`) make a solution equivalent to the kernel
of such a family on the eigenspaces of an automorphism of finite order
(`exists_isLoopCayley_of_trigonometric`, `exists_isLoopCayley_of_monodromy`).  For an inner
monodromy the Cartan subalgebra fixed by the family, the levels
of the roots and the triple of the labels are `IsLoopCayley.exists_framed`,
`IsLevelFrame.exists_standard` and `IsLevelFrame.exists_triple`, the change to the root vectors
of the labels is `LieAlgebra.BelavinDrinfeld.exists_rescale`.  For any monodromy an element with the
value one on all simple weights of the family gives the Coxeter automorphism
(`exists_isCoxeterFrame`) and its triple (`exists_equivalent_coxeterRMatrix`).  Departure: the
solutions are compared through the Cayley equations of the operators degree by degree, not through
subalgebras of the loop algebra, and the conjugation to standard levels is read off the additive
levels of the roots (`exists_standard_level`) instead of Borel subalgebras of the loop algebra.
-/
theorem trigonometric_classification_proved {g : Type*} [LieRing g] [LieAlgebra ℂ g]
    [FiniteDimensional ℂ g] [IsSimple ℂ g] (B : LinearMap.BilinForm ℂ g) (hB : B.Nondegenerate)
    (hB_symm : B.IsSymm) (hB_inv : B.lieInvariant g) (H : LieSubalgebra ℂ g)
    [H.IsCartanSubalgebra] (b : (IsKilling.rootSystem H).Base) (θ : H.root)
    (hθ : ∀ β : H.root, b.height β ≤ b.height θ) (E F : Option b.support → g)
    (hEF : ∀ o, E o ∈ rootSpace H (extendedSimpleRoot b θ hθ o) ∧
      F o ∈ rootSpace H (-extendedSimpleRoot b θ hθ o) ∧ B (E o) (F o) = 1) :
    (∀ e : Dual ℂ H → g, IsNormalisedRootVectors B H e →
      (∑ j ∈ Finset.range ((b.height θ).toNat + 1),
          coxeterCasimir B b e ((b.height θ).toNat + 1) (j : ZMod ((b.height θ).toNat + 1)) =
        casimirTensor B) ∧
      coxeterCasimir B b e ((b.height θ).toNat + 1) 0 =
        TensorProduct.map (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (cartanCasimir B H)) ∧
    (∀ T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ),
      (∃ o, o ∉ T.source) ∧
      LinearIndependent ℂ (fun γ : T.source => extendedSimpleRoot b θ hθ γ) ∧
      (∀ x, IsSourceRoot hθ T.source x →
        ∃ β : H.root, T.Maps x ((IsKilling.rootSystem H).root β)) ∧
      (∀ c c' : T.source → ℕ, IsSourceRoot hθ T.source (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) →
        T.Maps (∑ γ, c γ • extendedSimpleRoot b θ hθ γ) (∑ γ, c' γ • extendedSimpleRoot b θ hθ γ) →
        ∑ γ, c γ = ∑ γ, c' γ) ∧
      ∃! ϑ, IsTripleIsomorphism T E F ϑ) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e e' : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsNormalisedRootVectors B H e' → IsTripleIsomorphism T E F ϑ →
      trigonometricRMatrix T e ϑ r₀ = trigonometricRMatrix T e' ϑ r₀) ∧
    (∀ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) ϑ (r₀ : H ⊗[ℂ] H), IsNormalisedRootVectors B H e →
      IsTripleIsomorphism T E F ϑ → IsCompatibleCartanPart T r₀ →
      IsDifferenceYangBaxterSolution (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsNondegenerateOn (trigonometricRMatrix T e ϑ r₀) univ ∧
        IsTrigonometric (trigonometricRMatrix T e ϑ r₀)) ∧
    (∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
      IsTrigonometric r →
      (∀ (p : ℂ) (A : g ≃ₗ⁅ℂ⁆ g), poleSet r = AddSubgroup.zmultiples p →
        ((fun u => r (u + p)) =ᶠ[Filter.codiscrete ℂ]
          fun u => LinearMap.rTensor g (A : g →ₗ[ℂ] g) (r u)) →
        ∃ φ : ℂ → g ≃ₗ⁅ℂ⁆ g, (∀ x, φ 0 x = x) ∧
          (∀ (x : g) (ξ : Dual ℂ g), Differentiable ℂ fun u => ξ (φ u x)) ∧ φ 1 = A) →
      ∃ (T : BelavinDrinfeldTriple (H.dualForm B) (extendedSimpleRoot b θ hθ))
        (e : Dual ℂ H → g) (ϑ : rootSubalgebra (extendedSimpleRoot b θ hθ) T.source ≃ₗ⁅ℂ⁆
          rootSubalgebra (extendedSimpleRoot b θ hθ) T.target) (r₀ : H ⊗[ℂ] H),
        IsNormalisedRootVectors B H e ∧ IsTripleIsomorphism T E F ϑ ∧
          IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (trigonometricRMatrix T e ϑ r₀)) ∧
    (∀ (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (A : LieSubalgebra ℂ g) (hC : IsCoxeterAutomorphism C h A)
        (T : BelavinDrinfeldTriple (A.dualForm B) ((↑) : simpleWeights hC → Dual ℂ A)),
      (∃ ϑ, IsTripleExtension T ϑ) ∧
      ∀ (ϑ : End ℂ g) (r₀ : A ⊗[ℂ] A), IsTripleExtension T ϑ → IsCompatibleCartanPart T r₀ →
        IsDifferenceYangBaxterSolution (coxeterRMatrix B C h ϑ r₀) univ ∧
          IsNondegenerateOn (coxeterRMatrix B C h ϑ r₀) univ ∧
          IsTrigonometric (coxeterRMatrix B C h ϑ r₀)) ∧
    ∀ r : ℂ → g ⊗[ℂ] g, IsDifferenceYangBaxterSolution r univ → IsNondegenerateOn r univ →
      IsTrigonometric r →
      ∃ (C : g ≃ₗ⁅ℂ⁆ g) (h : ℕ) (A : LieSubalgebra ℂ g) (hC : IsCoxeterAutomorphism C h A)
        (T : BelavinDrinfeldTriple (A.dualForm B) ((↑) : simpleWeights hC → Dual ℂ A))
        (ϑ : End ℂ g) (r₀ : A ⊗[ℂ] A), IsTripleExtension T ϑ ∧ IsCompatibleCartanPart T r₀ ∧
          IsHolomorphicallyEquivalent r (coxeterRMatrix B C h ϑ r₀) := by
  refine ⟨fun e he => ?_, fun T =>
      let ⟨h₁, h₂, h₃, h₄⟩ := triple_wellDefined hB hB_symm hB_inv hθ hEF T
      ⟨h₁, h₂, h₃, fun _ _ _ hm => sum_eq_of_maps hθ T hm, h₄⟩,
    fun T e e' ϑ r₀ he he' _ => trigonometricRMatrix_independent T e e' ϑ r₀ he he',
    fun T e ϑ r₀ he hϑ hr₀ => trigonometricRMatrix_isSolution hB hB_symm hB_inv hθ hEF T e ϑ r₀
      he hϑ hr₀, fun r hr hnd htrig hmon => ?_,
    fun C h A hC T => ⟨hC.exists_isTripleExtension hB hB_inv T,
      fun ϑ r₀ hϑ hr₀ => hC.isSolution hB hB_inv hB_symm hϑ hr₀⟩, fun r hr hnd htrig => ?_⟩
  · obtain ⟨c, hc, hBκ⟩ := IsSimple.exists_eq_mul_killingForm hB hB_inv
    exact ⟨sum_range_coxeterCasimir hc hBκ he _, coxeterCasimir_zero hθ⟩
  · obtain ⟨R, hR, hrR, htri⟩ :=
      belavinDrinfeld_trichotomy_proved isOpen_univ isConnected_univ (mem_univ (0 : ℂ)) r hr hnd
    obtain ⟨p, -, hpole⟩ := htrig.2
    obtain ⟨A₁, hA₁⟩ :=
      exists_monodromy_of_mem_poleSet hr hnd (γ := p)
        (by rw [hpole]; exact AddSubgroup.mem_zmultiples p)
    obtain ⟨A, hA0, hAd, hA1⟩ := hmon p A₁ hpole hA₁
    have hAp : (fun u => r (u + p)) =ᶠ[Filter.codiscrete ℂ]
        fun u => LinearMap.rTensor g (A 1 : g →ₗ[ℂ] g) (r u) := hA1.symm ▸ hA₁
    obtain ⟨N, V, G, A', r', hG, hA'0, hA'd, hA'N, hfix, hr', heq⟩ :=
      exists_isLoopCayley_of_trigonometric hr hnd htrig hpole hA0 hAd hAp hR hrR htri
    obtain ⟨T, e, ϑ, r₀, he, hϑ, hr₀, heq'⟩ := exists_equivalent_trigonometricRMatrix hB hB_symm
      hB_inv hθ hEF hG A' hA'0 hA'd hA'N hfix hr'
    refine ⟨T, e, ϑ, r₀, he, hϑ, hr₀, heq.trans heq' ?_⟩
    have : Nontrivial g := LieAlgebra.IsSimple.nontrivial ℂ g
    exact (hG.isTrigonometric_solution (IsKilling.killingForm_nondegenerate ℂ g)
      ⟨LieModule.traceForm_comm ℂ g g⟩ (LieModule.traceForm_lieInvariant ℂ g g) hr').1.1
  · obtain ⟨R, hR, hrR, htri⟩ :=
      belavinDrinfeld_trichotomy_proved isOpen_univ isConnected_univ (mem_univ (0 : ℂ)) r hr hnd
    exact exists_equivalent_coxeterRMatrix hB hB_symm hB_inv hr hnd htrig hR hrR htri

end LieAlgebra.BelavinDrinfeld

end
