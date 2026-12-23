/-
The two Hamiltonian actions on the cotangent bundle of a smooth group.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Action
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentCoaction
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation

/-!
# The actions on the cotangent bundle

For a smooth group the points separate functions, so the two Hamiltonian actions on
`ℂ[G] ⊗ Sym 𝔤` with the canonical bracket, by translations and by the adjoint action, are
checked on points and generators.

## Main results

* `ComplexAlgebraicGroup.exists_rightAction`, `ComplexAlgebraicGroup.exists_leftAction`: the two
  actions.
-/

noncomputable section

open Coalgebra TensorProduct WithConv HopfAlgebra RightComodule

namespace ComplexAlgebraicGroup

variable {G : ComplexAlgebraicGroup}

variable {P : PoissonAlgebra ℂ G.CotangentFunctions}

/-- The action by right translations and the adjoint action, with comoment map `η ↦ -η`. -/
theorem exists_rightAction [Algebra.Smooth ℂ G.functions]
    (hbb : ∀ f f', P.bracket (baseFunction f) (baseFunction f') = 0)
    (hfb : ∀ η f, P.bracket (fibreFunction η) (baseFunction f) =
      -baseFunction (PointDerivation.leftInvariant η f))
    (hff : ∀ η η', P.bracket (fibreFunction η) (fibreFunction η') = -fibreFunction ⁅η, η'⁆) :
    ∃ a : HamiltonianAction P G,
      (∀ g f, a.act g (baseFunction f) = baseFunction (rightShift g f)) ∧
      (∀ g η, a.act g (fibreFunction η) = fibreFunction (PointDerivation.adjoint g η)) ∧
      ∀ η, a.comoment η = -fibreFunction η := by
  obtain ⟨Q, hQ, hQι, hQinf⟩ := G.exists_fibreCoaction
  have hS : (RightComodule.self ℂ G.functions).IsAlgebraCoaction :=
    ⟨Bialgebra.comul_one, fun x y ↦ Bialgebra.comul_mul x y⟩
  have hR := hS.isAlgebraCoaction_tensor hQ
  have hbase : ∀ g f, hR.point g (baseFunction f) = baseFunction (rightShift g f) := fun g f ↦ by
    rw [IsAlgebraCoaction.point_tensor, Algebra.TensorProduct.map_tmul, map_one,
      show hS.point g f = rightShift g f from rfl]
  have hfibre : ∀ g η, hR.point g (fibreFunction η) =
      fibreFunction (PointDerivation.adjoint g η) := fun g η ↦ by
    rw [IsAlgebraCoaction.point_tensor, Algebra.TensorProduct.map_tmul, map_one,
      IsAlgebraCoaction.point_apply, hQι]
  have hbf : ∀ η f, P.bracket (baseFunction f) (fibreFunction η) =
      baseFunction (PointDerivation.leftInvariant η f) := fun η f ↦ by
    rw [P.bracket_skew_and_leibniz.1, hfb, neg_neg]
  let μ : G.LieAlg →ₗ[ℂ] G.CotangentFunctions :=
    -((TensorProduct.mk ℂ G.functions (SymmetricAlgebra ℂ G.LieAlg) 1) ∘ₗ
      SymmetricAlgebra.ι ℂ G.LieAlg)
  have hμ : ∀ η, μ η = -fibreFunction η := fun η ↦ rfl
  refine ⟨
    { coaction := hS.tensor hQ
      coact_one := hR.coact_one
      coact_mul := hR.coact_mul
      act_bracket := fun g a c ↦ ?_
      comoment := μ
      comoment_lie := fun ξ η ↦ by simp only [hμ, map_neg, LinearMap.neg_apply, neg_neg, hff]
      comoment_adjoint := fun g ξ ↦ ?_
      bracket_comoment := fun ξ ↦ ?_ }, hbase, hfibre, hμ⟩
  · change (hS.tensor hQ).reynolds g.toLinearMap _ = P.bracket
      ((hS.tensor hQ).reynolds g.toLinearMap a) ((hS.tensor hQ).reynolds g.toLinearMap c)
    simp only [← hR.point_apply]
    refine P.map_bracket_of_generators _ adjoin_cotangentFunctions ?_ a c
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩) _ (⟨f', rfl⟩ | ⟨η', rfl⟩) <;>
      simp only [hbase, hfibre, hbb, hfb, hbf, hff, map_neg, map_zero, rightShift_leftInvariant,
        adjoint_lie]
  · change (hS.tensor hQ).reynolds g.toLinearMap _ = _
    rw [← hR.point_apply, hμ, hμ, map_neg, hfibre]
  · have hξ := HamiltonianAction.isPointDerivation_toForm ξ
    change ∀ a, P.bracket (μ ξ) a =
      (hS.tensor hQ).infinitesimal (PointDerivation.toForm ℂ G.functions ξ) a
    refine LinearMap.eq_of_leibniz_of_generators adjoin_cotangentFunctions (P.leibniz _)
      (hR.infinitesimal_mul hξ) ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · rw [hμ, map_neg, LinearMap.neg_apply, hfb, neg_neg, baseFunction, baseFunction,
        hS.infinitesimal_tensor_tmul hQ hξ]
      simp [infinitesimal_apply, hQ.coact_one, Algebra.TensorProduct.one_def, hξ.map_one,
        PointDerivation.leftInvariant_apply, RightComodule.self]
    · rw [hμ, map_neg, LinearMap.neg_apply, hff, neg_neg, fibreFunction, fibreFunction,
        hS.infinitesimal_tensor_tmul hQ hξ, hQinf]
      simp [infinitesimal_apply, hS.coact_one, Algebra.TensorProduct.one_def, hξ.map_one]

/-- The action by left translations, with the comoment map `ξ ↦ ((g, ν) ↦ ν (Ad g⁻¹ ξ))`,
which the right action fixes. -/
theorem exists_leftAction [Algebra.Smooth ℂ G.functions]
    (hbb : ∀ f f', P.bracket (baseFunction f) (baseFunction f') = 0)
    (hfb : ∀ η f, P.bracket (fibreFunction η) (baseFunction f) =
      -baseFunction (PointDerivation.leftInvariant η f))
    (hff : ∀ η η', P.bracket (fibreFunction η) (fibreFunction η') = -fibreFunction ⁅η, η'⁆)
    (r : HamiltonianAction P G)
    (hrb : ∀ g f, r.act g (baseFunction f) = baseFunction (rightShift g f))
    (hrf : ∀ g η, r.act g (fibreFunction η) = fibreFunction (PointDerivation.adjoint g η))
    (hrμ : ∀ η, r.comoment η = -fibreFunction η) :
    ∃ a : HamiltonianAction P G,
      (∀ g f, a.act g (baseFunction f) = baseFunction (leftShift (pointInv g) f)) ∧
      (∀ g η, a.act g (fibreFunction η) = fibreFunction η) ∧
      (∀ g ξ, restrictFibre g (a.comoment ξ) =
        SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ)) ∧
      ∀ g ξ, r.act g (a.comoment ξ) = a.comoment ξ := by
  obtain ⟨Φ, hΦ, hΦ'⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
  obtain ⟨Q, hQ, hQg, hQinf⟩ := G.exists_leftTranslation
  have hT : (trivialAlgebra ℂ G.functions (SymmetricAlgebra ℂ G.LieAlg)).IsAlgebraCoaction :=
    isAlgebraCoaction_trivialAlgebra
  have hL := hQ.isAlgebraCoaction_tensor hT
  have htmul : ∀ g f s, hL.point g (f ⊗ₜ s) = leftShift (pointInv g) f ⊗ₜ s := fun g f s ↦ by
    rw [IsAlgebraCoaction.point_tensor, Algebra.TensorProduct.map_tmul,
      IsAlgebraCoaction.point_apply, IsAlgebraCoaction.point_apply, hQg]
    simp [RightComodule.reynolds_apply]
  have hbase : ∀ g f, hL.point g (baseFunction f) = baseFunction (leftShift (pointInv g) f) :=
    fun g f ↦ htmul g f 1
  have hfibre : ∀ g η, hL.point g (fibreFunction η) = fibreFunction η := fun g η ↦ by
    simp [fibreFunction, htmul]
  have hbf : ∀ η f, P.bracket (baseFunction f) (fibreFunction η) =
      baseFunction (PointDerivation.leftInvariant η f) := fun η f ↦ by
    rw [P.bracket_skew_and_leibniz.1, hfb, neg_neg]
  have hres_L : ∀ g h x, restrictFibre h (hL.point g x) =
      restrictFibre (toConv (pointInv g) * toConv h).ofConv x := fun g h x ↦ by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul f s => simp [htmul, restrictFibre, apply_leftShift]
  have hres_R : ∀ g h, (restrictFibre h).comp (r.act g) =
      (SymmetricAlgebra.lift (SymmetricAlgebra.ι ℂ G.LieAlg ∘ₗ PointDerivation.adjoint g)).comp
        (restrictFibre (toConv h * toConv g).ofConv) := fun g h ↦ by
    refine AlgHom.ext_of_adjoin_eq_top adjoin_cotangentFunctions ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hrb]
      simp [restrictFibre, baseFunction, apply_rightShift]
    · rw [AlgHom.comp_apply, AlgHom.comp_apply, hrf]
      simp [restrictFibre, fibreFunction]
  let μ₀ : G.LieAlg ⊗[ℂ] G.functions →ₗ[ℂ] G.CotangentFunctions :=
    TensorProduct.map (antipode ℂ) (SymmetricAlgebra.ι ℂ G.LieAlg) ∘ₗ
      (TensorProduct.comm ℂ G.LieAlg G.functions).toLinearMap
  let μ : G.LieAlg →ₗ[ℂ] G.CotangentFunctions := μ₀ ∘ₗ Φ
  have hμ : ∀ g ξ, restrictFibre g (μ ξ) =
      SymmetricAlgebra.ι ℂ _ (PointDerivation.adjoint (pointInv g) ξ) := fun g ξ ↦ by
    rw [← hΦ]
    simp only [μ, μ₀, LinearMap.comp_apply]
    induction Φ ξ using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul ζ c => simp [restrictFibre, pointInv, antipodeAlgHom]
  have hadj : ∀ g ξ, hL.point g (μ ξ) = μ (PointDerivation.adjoint g ξ) := fun g ξ ↦
    restrictFibre_ext fun h ↦ by
      have hgg : pointInv (pointInv g) = g :=
        show ((toConv g)⁻¹)⁻¹.ofConv = g by rw [inv_inv]
      rw [hres_L, hμ, hμ, PointDerivation.adjoint_adjoint, pointInv_mul, hgg]
  have hinv : ∀ g ξ, r.act g (μ ξ) = μ ξ := fun g ξ ↦
    restrictFibre_ext fun h ↦ by
      rw [← AlgHom.comp_apply, hres_R, AlgHom.comp_apply, hμ, hμ, SymmetricAlgebra.lift_ι_apply,
        LinearMap.comp_apply, PointDerivation.adjoint_adjoint, pointInv_mul]
      congr 3
      rw [toConv_ofConv, ← mul_assoc, toConv_pointInv, mul_inv_cancel, one_mul]
  have hμ₀ : ∀ h f t, restrictFibre h (P.bracket (μ₀ t) (baseFunction f)) =
      -algebraMap ℂ _ (PointDerivation.toForm ℂ G.functions
        (TensorProduct.rid ℂ _ ((pointInv h).toLinearMap.lTensor _ t)) (leftShift h f)) := by
    intro h f t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, LinearMap.add_apply, hu, hv, neg_add]
    | tmul ζ c =>
      have e : μ₀ (ζ ⊗ₜ c) = baseFunction (antipode ℂ c) * fibreFunction ζ := by
        simp [μ₀, baseFunction, fibreFunction]
      rw [e, P.bracket_skew_and_leibniz.2, hbb, hfb, mul_zero, add_zero]
      simp [baseFunction, restrictFibre, apply_leftInvariant, pointInv, antipodeAlgHom,
        Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm]
  have hgen : ∀ ξ a, P.bracket (μ ξ) a =
      (hQ.tensor hT).infinitesimal (PointDerivation.toForm ℂ G.functions ξ) a := fun ξ ↦ by
    have hξ := HamiltonianAction.isPointDerivation_toForm ξ
    refine LinearMap.eq_of_leibniz_of_generators adjoin_cotangentFunctions (P.leibniz _)
      (hL.infinitesimal_mul hξ) ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · refine restrictFibre_ext fun h ↦ ?_
      rw [show μ ξ = μ₀ (Φ ξ) from rfl, hμ₀, hΦ, PointDerivation.adjoint_apply,
        conjugation_pointInv_leftShift, baseFunction,
        hQ.infinitesimal_tensor_tmul hT hξ, infinitesimal_trivialAlgebra hξ, tmul_zero, add_zero]
      simp [restrictFibre, hQinf, Algebra.algebraMap_eq_smul_one]
    · have hz : P.bracket (r.comoment η) (μ ξ) = 0 := by
        rw [r.bracket_comoment_eq_infinitesimal, infinitesimal_of_mem_invariants _
          (HamiltonianAction.isPointDerivation_toForm η) (r.mem_invariants fun g ↦ hinv g ξ)]
      rw [hrμ, map_neg, LinearMap.neg_apply, neg_eq_zero] at hz
      rw [P.bracket_skew_and_leibniz.1, hz, neg_zero, fibreFunction,
        hQ.infinitesimal_tensor_tmul hT hξ, infinitesimal_trivialAlgebra hξ, tmul_zero, add_zero]
      simp [infinitesimal_apply, hQ.coact_one, Algebra.TensorProduct.one_def, hξ.map_one]
  refine ⟨
    { coaction := hQ.tensor hT
      coact_one := hL.coact_one
      coact_mul := hL.coact_mul
      act_bracket := fun g a c ↦ ?_
      comoment := μ
      comoment_lie := fun ξ η ↦ ?_
      comoment_adjoint := fun g ξ ↦ ?_
      bracket_comoment := hgen }, hbase, hfibre, hμ, hinv⟩
  · change (hQ.tensor hT).reynolds g.toLinearMap _ = P.bracket
      ((hQ.tensor hT).reynolds g.toLinearMap a) ((hQ.tensor hT).reynolds g.toLinearMap c)
    simp only [← hL.point_apply]
    refine P.map_bracket_of_generators _ adjoin_cotangentFunctions ?_ a c
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩) _ (⟨f', rfl⟩ | ⟨η', rfl⟩) <;>
      simp only [hbase, hfibre, hbb, hfb, hbf, hff, map_neg, map_zero, leftShift_leftInvariant]
  · have hc : (hQ.tensor hT).coact (μ η) = μ.rTensor G.functions (Φ η) :=
      tensor_ext_of_forall_point fun g ↦ by
        rw [rid_lTensor_rTensor, hΦ, ← hadj, IsAlgebraCoaction.point_apply, reynolds_apply]
    rw [hgen, infinitesimal_apply, hc, rid_lTensor_rTensor, hΦ']
  · change (hQ.tensor hT).reynolds g.toLinearMap _ = _
    rw [← hL.point_apply, hadj]

end ComplexAlgebraicGroup
