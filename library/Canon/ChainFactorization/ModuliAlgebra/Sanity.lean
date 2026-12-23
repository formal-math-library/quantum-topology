/-
Tests for the moduli algebra and the quantum moment map.
-/
import Canon.ChainFactorization.ModuliAlgebra
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentEquation
import Canon.Lemmas.ChainFactorization.CharacterVariety.MomentInvariance
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusMomentMap
import Canon.Lemmas.ChainFactorization.CharacterVariety.TorusRepresentation
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.DiagonalPoint
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.LoopCommutation
import Canon.Lemmas.FurtherTheory.CharacterVariety.Grading
import Canon.Lemmas.FurtherTheory.CharacterVariety.LoopSubalgebra
import Canon.Lemmas.FurtherTheory.CharacterVariety.MomentFamily
import Canon.Lemmas.FurtherTheory.CharacterVariety.SLTwoTuples
import Canon.Lemmas.Hopf.Representation
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.CoendExists
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.DifferentialOperators
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.DisjointUnion
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.MomentCentre
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.TorusMappingClass
import Canon.Lemmas.QuantumGroup.FrobeniusTorusExample
import Canon.Lemmas.QuantumGroup.LusztigRep.VectorBraid
import Canon.Lemmas.QuantumGroup.RestrictedHopf
import Canon.Models.FurtherNotions.ModuliAlgebra.MomentMap
import Mathlib.Algebra.Group.Commutator

/-!
# Tests for the moduli algebra

* The matrices of the loops satisfy the defining equations, and the boundary matrix has the
  values expected for few handles.
* The entries of the matrices generate the algebra, and the quantum group acts on them by
  `h · ξ (X) = ξ (∑ S (h₁) X h₂)`, with the values for `SL₂`; for the disc the algebra is `ℂ`.
* For every group and every unit `q` the algebra is `O_q(G) ^ (⊗ 2 g)` as a space, where the algebra
  `O_q(G)` of a loop is universal among the algebras with such matrices; it is not zero, and it is
  an algebra object of `Rep_q(G)`, with its grading by weights.
* For every group and every unit `q` the loops satisfy the reflection equation
  `R₂₁ X R X = X R₂₁ X R`, and the boundary matrices give a homomorphism from `O_q(G)`, which
  commutes with the quantum group and satisfies the moment map equation; their quantum traces are
  central among the invariants.
* For every group and every unit `q` it is the graph algebra built from the coend algebra of
  `Rep_q(G)`, and the boundary matrices are the values of a quantum moment map of that algebra; in
  genus `g + h` it is the braided tensor product of the algebras of genus `g` and `h`.
* For every group and every unit `q` the mapping class group of the punctured torus acts, with the
  values of its standard generators.
* For `GL_N` the relations of the two loops of the punctured torus are those of quantum
  differential operators.
* For a torus with trivial braiding the monomials in the loop entries are linearly independent.
* On objects of `Rep(G)` the boundary matrix is central and has as values the products of
  commutators; for `SL₂` at `q = 1` every tuple of matrices is a point.
* For a torus the algebra acts on the functions on `Λ ^ g` by quantum tori, all boundary matrices
  by `1`.
-/

noncomputable section

open scoped commutatorElement

namespace ChainFactorization.ModuliAlgebraTests

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization.ModuliGenerators

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) {g : ℕ}

/-- The inverses in the relations are `rMatrixInv` and its exchange. -/
theorem inverse_rMatrix (V W : FreeLusztigRep G ℂ q) :
    Ring.inverse (rMatrix D V W) = rMatrixInv D V W ∧
      Ring.inverse (rMatrixOp D V W) = rMatrixOpInv D V W := by
  constructor
  · exact Ring.inverse_unit ⟨rMatrix D V W, rMatrixInv D V W, rMatrix_mul_rMatrixInv D V W,
      rMatrixInv_mul_rMatrix D V W⟩
  · refine Ring.inverse_unit ⟨rMatrixOp D V W, rMatrixOpInv D V W, ?_, ?_⟩ <;>
      refine LinearMap.ext fun t => ?_ <;>
      simp [rMatrixOp, rMatrixOpInv, ← Module.End.mul_apply (rMatrix D W V),
        ← Module.End.mul_apply (rMatrixInv D W V)]

/-- A matrix over the free algebra whose entries are relations is zero in the moduli algebra. -/
theorem map_eq_zero {E : Type*} [AddCommGroup E] [Module ℂ E] [Module.Free ℂ E]
    (t : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g))
    (ht : ∀ ξ, Relator D g (entriesOf t ξ)) :
    (moduliAlgebra.mk D g).toLinearMap.lTensor E
      t = 0 := by
  let b := Module.Free.chooseBasis ℂ E
  refine (TensorProduct.equivFinsuppOfBasisLeft b).injective ?_
  rw [map_zero]
  ext i
  have key : ∀ s : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
      TensorProduct.equivFinsuppOfBasisLeft b
        ((moduliAlgebra.mk D g).toLinearMap.lTensor E s) i =
      moduliAlgebra.mk D g (entriesOf s (b.coord i)) := by
    intro s
    induction s using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul, b.coord_apply]
    | add u v hu hv => simp [hu, hv]
  rw [key]
  exact PresentedAlgebra.mk_eq_zero (ModuliGenerators.action G q g) {r | Relator D g r} (ht _)

/-- Two matrices over the free algebra whose difference has relations as entries are equal in
the moduli algebra. -/
theorem map_eq_of_relator {E : Type*} [Ring E] [Algebra ℂ E]
    (s t : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g))
    (h : ∀ ξ, Relator D g (entriesOf (s - t) ξ)) :
    Algebra.TensorProduct.map (AlgHom.id ℂ E)
        (moduliAlgebra.mk D g) s =
      Algebra.TensorProduct.map (AlgHom.id ℂ E)
        (moduliAlgebra.mk D g) t := by
  have hl : ∀ u : E ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
      Algebra.TensorProduct.map (AlgHom.id ℂ E)
        (moduliAlgebra.mk D g) u =
      (moduliAlgebra.mk D g).toLinearMap.lTensor E u := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp
    | add u v hu hv => simp [hu, hv]
  rw [← sub_eq_zero, ← map_sub, hl]
  exact map_eq_zero D _ h

/-- The matrix of a constant in the moduli algebra. -/
abbrev const' {M : Type*} [AddCommGroup M] [Module ℂ M] (f : M) :
    M ⊗[ℂ] moduliAlgebra D g :=
  f ⊗ₜ[ℂ] 1

/-- The matrices of a loop and of its inverse are inverse to each other. -/
theorem loopMatrix_mul_inv (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) :
    loopMatrix D g l V * loopMatrix D g l.inv V = 1 ∧
      loopMatrix D g l.inv V * loopMatrix D g l V = 1 := by
  have h : ∀ m : SurfaceLoop g, loopMatrix D g m V * loopMatrix D g m.inv V = 1 := by
    intro m
    rw [← sub_eq_zero, loopMatrix, loopMatrix, ← map_mul,
      ← map_one (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V))
        (moduliAlgebra.mk D g)), ← map_sub]
    exact map_eq_zero D _ fun ξ => Relator.mulInv m V ξ
  exact ⟨h l, by simpa using h l.inv⟩

/-- The matrices of the generating loops are `1` on a trivial object. -/
theorem loopMatrix_unit (i : Fin g) (V : FreeLusztigRep G ℂ q)
    (hV : ∀ h v, V.obj.ρ h v = Coalgebra.counit (R := ℂ) h • v) (hV₀ : V.obj.weight 0 = ⊤) :
    loopMatrix D g (.a i) V = 1 ∧ loopMatrix D g (.b i) V = 1 := by
  constructor <;>
    rw [← sub_eq_zero, loopMatrix,
      ← map_one (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V))
        (moduliAlgebra.mk D g)), ← map_sub]
  · exact map_eq_zero D _ fun ξ => Relator.unit _ ⟨i, Or.inl rfl⟩ V hV hV₀ ξ
  · exact map_eq_zero D _ fun ξ => Relator.unit _ ⟨i, Or.inr rfl⟩ V hV hV₀ ξ

/-- The matrices of a generating loop on a tensor product are `R⁻¹ X_V R X_W`. -/
theorem loopMatrix_fusion (i : Fin g) (V W : FreeLusztigRep G ℂ q) :
    (show Module.End ℂ (V.obj.V ⊗[ℂ] W.obj.V) ⊗[ℂ] moduliAlgebra D g from
        loopMatrix D g (.a i) (V ⊗ W)) =
      const' D (rMatrixInv D V W) * leftFactor W.obj.V (loopMatrix D g (.a i) V) *
        const' D (rMatrix D V W) * rightFactor V.obj.V (loopMatrix D g (.a i) W) := by
  rw [← (inverse_rMatrix D V W).1]
  have h := map_eq_of_relator D _ _ fun ξ => Relator.fusion (.a i) ⟨i, Or.inl rfl⟩ V W ξ
  simp only [const, const', leftFactor, rightFactor, loopMatrix] at h ⊢
  refine h.trans ?_
  simp [← Algebra.TensorProduct.map_comp, ← AlgHom.comp_apply]

/-- The exchange relation of the two loops of a handle: `A_V R B_W = R B_W R₂₁ A_V R`. -/
theorem loopMatrix_handle (i : Fin g) (V W : FreeLusztigRep G ℂ q) :
    leftFactor W.obj.V (loopMatrix D g (.a i) V) * const' D (rMatrix D V W) *
        rightFactor V.obj.V (loopMatrix D g (.b i) W) =
      const' D (rMatrix D V W) * rightFactor V.obj.V (loopMatrix D g (.b i) W) *
        const' D (rMatrixOp D V W) * leftFactor W.obj.V (loopMatrix D g (.a i) V) *
        const' D (rMatrix D V W) := by
  have h := map_eq_of_relator D _ _ fun ξ => Relator.handle i V W ξ
  simp only [const, const', leftFactor, rightFactor, loopMatrix] at h ⊢
  simpa [← Algebra.TensorProduct.map_comp, ← AlgHom.comp_apply] using h

/-- The boundary matrix of the disc is `1`. -/
theorem momentMatrix_zero (V : FreeLusztigRep G ℂ q) : momentMatrix D 0 V = 1 := by
  simp [momentMatrix]

/-- For one handle the boundary matrix is `θ⁻² B A⁻¹ B⁻¹ A`. -/
theorem momentMatrix_one (V : FreeLusztigRep G ℂ q) :
    momentMatrix D 1 V = twistSqInv D V ⊗ₜ[ℂ] 1 * loopMatrix D 1 (.b 0) V *
      loopMatrix D 1 (.aInv 0) V * loopMatrix D 1 (.bInv 0) V * loopMatrix D 1 (.a 0) V := by
  simp [momentMatrix, handleMatrix]

/-- For two handles the handle `0` comes first. -/
theorem momentMatrix_two (V : FreeLusztigRep G ℂ q) :
    momentMatrix D 2 V = handleMatrix D 2 0 V * handleMatrix D 2 1 V := by
  simp [momentMatrix, List.ofFn_succ]

/-- The moduli algebra of the disc is `ℂ`. -/
theorem algebraMap_surjective_zero :
    Function.Surjective (algebraMap ℂ (moduliAlgebra D 0)) := by
  intro a
  obtain ⟨t, ht⟩ := RingQuot.mkAlgHom_surjective ℂ
    (PresentedRel (ModuliGenerators.action G q 0) {r | Relator D 0 r}) a
  obtain rfl : moduliAlgebra.mk D 0 t = a := ht
  have hE : ∀ x : Space G q 0, x = 0 := fun x => DFinsupp.ext fun j => by
    obtain ⟨l, -⟩ := j
    cases l <;> rename_i i <;> exact i.elim0
  induction t using TensorAlgebra.induction with
  | algebraMap c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
  | ι x => exact ⟨0, by rw [hE x]; simp⟩
  | mul s t hs ht =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨d, hd⟩ := ht
    exact ⟨c * d, by rw [map_mul, hc, hd, map_mul]⟩
  | add s t hs ht =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨d, hd⟩ := ht
    exact ⟨c + d, by rw [map_add, hc, hd, map_add]⟩

/-- The entry `ξ` of the matrix of a loop is the class of the generator `ξ` at that loop. -/
theorem entriesOf_loopMatrix [DecidableEq (SurfaceLoop g × FreeLusztigRep G ℂ q)]
    (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)) :
    entriesOf (loopMatrix D g l V) ξ =
      moduliAlgebra.mk D g (TensorAlgebra.ι ℂ (DFinsupp.single (l, V) ξ)) := by
  have key : ∀ t : Module.End ℂ V.obj.V ⊗[ℂ] TensorAlgebra ℂ (Space G q g),
      entriesOf (Algebra.TensorProduct.map (AlgHom.id ℂ _) (moduliAlgebra.mk D g) t) ξ =
        moduliAlgebra.mk D g (entriesOf t ξ) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul e a => simp [entriesOf_tmul]
    | add u v hu hv => simp [hu, hv]
  rw [loopMatrix, key, matrix, universalMatrix, entriesOf_ofEntries]
  simp only [LinearMap.comp_apply, DFinsupp.lsingle_apply]
  congr! 3

/-- The quantum group acts on an entry `ξ` of the matrix `X` of a loop by
`h · ξ (X) = ξ (∑ S (h₁) X h₂)`. -/
theorem action_entriesOf_loopMatrix (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
    (ξ η : Module.Dual ℂ (Module.End ℂ V.obj.V)) (h : RestrictedUq G.latticeDatum ℂ q)
    {ι : Type*} (s : Finset ι) (h₁ h₂ : ι → RestrictedUq G.latticeDatum ℂ q)
    (hs : ∑ i ∈ s, h₁ i ⊗ₜ[ℂ] h₂ i = Coalgebra.comul h)
    (hη : ∀ M, η M = ∑ i ∈ s, ξ (V.obj.ρ (HopfAlgebra.antipode ℂ (h₁ i)) * M * V.obj.ρ (h₂ i))) :
    (moduliAlgebra.action D g).act h (entriesOf (loopMatrix D g l V) ξ) =
      entriesOf (loopMatrix D g l V) η := by
  classical
  obtain rfl : η = coadjointAction V.obj.ρ h ξ := LinearMap.ext fun M => by
    rw [hη, coadjointAction_apply, conjMap_apply _ s h₁ h₂ hs, map_sum]
  rw [entriesOf_loopMatrix, entriesOf_loopMatrix]
  show PresentedAlgebra.actLinear _ _ h (PresentedAlgebra.mk _ _ _) = _
  rw [PresentedAlgebra.actLinear_mk, tensorAct_ι]
  erw [entryAction_single (fun j : SurfaceLoop g × FreeLusztigRep G ℂ q => j.2.obj.ρ) h (l, V) ξ]
  rfl

/-- With its ring and algebra structures the moduli algebra is generated by the entries of the
matrices of the loops. -/
theorem adjoin_entries_eq_top :
    letI := moduliAlgebra.ring D g
    letI := moduliAlgebra.algebra D g
    Algebra.adjoin ℂ {x : moduliAlgebra D g | ∃ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q)
      (ξ : Module.Dual ℂ (Module.End ℂ V.obj.V)), x = entriesOf (loopMatrix D g l V) ξ} = ⊤ := by
  classical
  refine eq_top_iff.2 fun a _ => ?_
  obtain ⟨t, ht⟩ := RingQuot.mkAlgHom_surjective ℂ
    (PresentedRel (ModuliGenerators.action G q g) {r | Relator D g r}) a
  obtain rfl : moduliAlgebra.mk D g t = a := ht
  induction t using TensorAlgebra.induction with
  | algebraMap c => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ c
  | ι x =>
    induction x using DFinsupp.induction with
    | h0 => simp
    | ha j ξ f _ _ hf =>
      rw [map_add, map_add]
      refine add_mem ?_ (hf trivial)
      obtain ⟨l, V⟩ := j
      rw [← entriesOf_loopMatrix]
      exact Algebra.subset_adjoin ⟨l, V, ξ, rfl⟩
  | mul s t hs ht => rw [map_mul]; exact mul_mem (hs trivial) (ht trivial)
  | add s t hs ht => rw [map_add]; exact add_mem (hs trivial) (ht trivial)
section Reflection

variable (V W : FreeLusztigRep G ℂ q)

/-- The matrices of a loop `a i` or `b i` intertwine morphisms. -/
theorem loopMatrix_natural (l : SurfaceLoop g) (hl : l ∈ positiveLoops g)
    {U U' : FreeLusztigRep G ℂ q} (f : U ⟶ U') :
    (LinearMap.llcomp ℂ U.obj.V U.obj.V U'.obj.V f.hom.1).rTensor _ (loopMatrix D g l U) =
      (LinearMap.lcomp ℂ U'.obj.V f.hom.1).rTensor _ (loopMatrix D g l U') := by
  have : Module.Finite ℂ U.obj.V := U.property.1
  have : Module.Finite ℂ U'.obj.V := U'.property.1
  have h := map_eq_zero D _ fun ξ => Relator.naturality l hl f ξ
  rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply, ← LinearMap.comp_apply,
    LinearMap.lTensor_comp_rTensor, LinearMap.lTensor_comp_rTensor,
    ← LinearMap.rTensor_comp_lTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.comp_apply, LinearMap.comp_apply] at h
  exact h

/-- **The reflection equation** of one loop `l = a i` or `b i`, for every group and every unit `q`:
`R₂₁ X_V R X_W = X_W R₂₁ X_V R`. -/
theorem loopMatrix_reflection_equation (l : SurfaceLoop g) (hl : l ∈ positiveLoops g) :
    const' D (rMatrixOp D V W) * leftFactor W.obj.V (loopMatrix D g l V) *
        const' D (rMatrix D V W) * rightFactor V.obj.V (loopMatrix D g l W) =
      rightFactor V.obj.V (loopMatrix D g l W) * const' D (rMatrixOp D V W) *
        leftFactor W.obj.V (loopMatrix D g l V) * const' D (rMatrix D V W) := by
  have h := congrArg (exchangeFactors D V W) (commute_loopMatrix_left D W V l hl).eq
  simp only [crossed, map_mul, exchangeFactors_leftFactor, exchangeFactors_rightFactor,
    (exchangeFactors_rUnit D V W).1, (exchangeFactors_rUnit D V W).2.1] at h
  simpa [rUnit, rOpUnit, mul_assoc] using h.symm

/-- **The moment map equation** in every genus, for every group and every unit `q`: past the
boundary matrix, the matrix `R X R⁻¹` of a loop becomes `R₂₁⁻¹ X R₂₁`. -/
theorem momentMatrix_mul (l : SurfaceLoop g) :
    leftFactor W.obj.V (momentMatrix D g V) *
        (const' D (rMatrix D V W) * rightFactor V.obj.V (loopMatrix D g l W) *
          const' D (rMatrixInv D V W)) =
      const' D (rMatrixOpInv D V W) * rightFactor V.obj.V (loopMatrix D g l W) *
          const' D (rMatrixOp D V W) * leftFactor W.obj.V (momentMatrix D g V) :=
  (momentMatrix_mul_loopMatrix D V W l).eq

/-- **The quantum traces of the boundary matrix are central among the invariants** of the quantum
group, for every group and every unit `q`: they are invariant, and they commute with every
invariant, as all entries of the boundary matrix do. -/
theorem momentMatrix_trace_central :
    let c := entriesOf (momentMatrix D g V) (LinearMap.trace ℂ V.obj.V ∘ₗ
      LinearMap.mulLeft ℂ (V.obj.ρ (.K G.latticeDatum ℂ q (-G.twoRhoCoweight))))
    (∀ h, (moduliAlgebra.action D g).act h c = Coalgebra.counit (R := ℂ) h • c) ∧
      ∀ a, (∀ h, (moduliAlgebra.action D g).act h a = Coalgebra.counit (R := ℂ) h • a) →
        Commute c a ∧ ∀ ξ, Commute (entriesOf (momentMatrix D g V) ξ) a :=
  ⟨FurtherNotions.ModuliAlgebra.act_entriesOf_momentMatrix_trace D V, fun _ ha =>
    ⟨FurtherNotions.ModuliAlgebra.commute_entriesOf_momentMatrix D V ha _,
      FurtherNotions.ModuliAlgebra.commute_entriesOf_momentMatrix D V ha⟩⟩

end Reflection

section GLOne

open TorusModel QuantumGroup.FrobeniusExample

/-- For `GL₁` at a cube root of unity the moduli algebra acts on the functions on `ℤ ^ g` with
the loop matrices as above and all boundary matrices `1`. -/
theorem exists_model_glOne :
    ∀ g : ℕ, ∃ φ : moduliAlgebra datum g →ₐ[ℂ] Op ℤ g,
      (∀ l V, Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (loopMatrix datum g l V) =
        loopMat datum l V) ∧
        ∀ V : FreeLusztigRep (ReductiveDatum.torus ℤ) ℂ zeta,
          Algebra.TensorProduct.map (AlgHom.id ℂ _) φ (momentMatrix datum g V) = 1 :=
  fun _ => ⟨torusModel datum, map_torusModel_loopMatrix datum, map_torusModel_momentMatrix datum⟩

/-- For `GL₁` at a cube root of unity the matrices of the two loops of the torus do not
commute. -/
theorem loopMatrix_not_commute :
    loopMatrix datum 1 (.a 0) basicLine * loopMatrix datum 1 (.b 0) basicLine ≠
      loopMatrix datum 1 (.b 0) basicLine * loopMatrix datum 1 (.a 0) basicLine := by
  intro h
  have h1 := congrArg (Algebra.TensorProduct.map (AlgHom.id ℂ _) (torusModel datum)) h
  simp only [map_mul, map_torusModel_loopMatrix, loopMat, diag_mul] at h1
  have h2 := congrArg (fun t => entriesOf t basicEntry) h1
  simp only [entriesOf_diag_basicLine, loopOp, opA_mul_opB] at h2
  have h3 := congrFun (LinearMap.congr_fun h2 fun _ => (1 : ℂ)) fun _ => (0 : ℤ)
  have h4 : ((((zeta * zeta)⁻¹ : ℂˣ) : ℂ)) = 1 := by
    simpa [opA, opB, RibbonDatum.bicharacter, datum] using h3
  have h5 : zeta ^ 2 = 1 := by
    rw [pow_two]
    exact inv_eq_one.1 (Units.val_eq_one.1 h4)
  have h6 := orderOf_dvd_of_pow_eq_one h5
  rw [orderOf_zeta] at h6
  norm_num at h6

end GLOne

section Torus

open TorusMomentMap

variable [IsEmpty I]

/-- The exponents of the monomials in the entries of the loops on the lines. -/
abbrev Exponents (Λ : Type*) (g : ℕ) := (Fin g → Λ) × (Fin g → Λ)

/-- The ordered monomial of exponents `p` in the entries of the loops on the lines. -/
def loopMonomial (D : RibbonDatum G ℂ q) (p : Exponents Λ g) : moduliAlgebra D g :=
  (List.ofFn fun i =>
    loopScalar D g (.a i) (p.1 i) * loopScalar D g (.b i) (p.2 i)).prod

/-- **For a torus with `q^B = 1` the monomials in the entries of the loops are linearly
independent**, as in `O(T) ^ (⊗ 2g)`. -/
theorem linearIndependent_loopMonomial (hB : ∀ x y : Λ, D.bicharacter x y = 1) :
    LinearIndependent ℂ (loopMonomial (g := g) D) := by
  let ev : (Exponents Λ g) → (Multiplicative (Exponents Λ g) →* ℂˣ) →* ℂ :=
    fun p =>
    { toFun := fun φ => (φ (Multiplicative.ofAdd p) : ℂ)
      map_one' := by simp
      map_mul' := fun _ _ => by simp }
  have hev : Function.Injective ev := by
    intro p p' h
    by_contra hne
    obtain ⟨f, hf⟩ := not_forall.1
      (mt (Module.forall_dual_apply_eq_zero_iff ℤ (p - p')).1 (sub_ne_zero.2 hne))
    have h2 := DFunLike.congr_fun h
      ((zpowersHom ℂˣ (Units.mk0 2 two_ne_zero)).comp f.toAddMonoidHom.toMultiplicative)
    simp only [ev, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.comp_apply] at h2
    have h3 : ((2 : ℂ)) ^ f p = (2 : ℂ) ^ f p' := by simpa using h2
    have h4 := congrArg (fun z : ℂ => ‖z‖) h3
    simp only [norm_zpow, Complex.norm_ofNat] at h4
    exact hf (by rw [map_sub, zpow_right_injective₀ (by norm_num) (by norm_num) h4, sub_self])
  have key : ∀ φ : Multiplicative (Exponents Λ g) →* ℂˣ, ∃ χ : moduliAlgebra D g →ₐ[ℂ] ℂ,
      ∀ p, χ (loopMonomial D p) = ev p φ := by
    intro φ
    let α : Fin g → Λ → ℂˣ := fun i x => φ (Multiplicative.ofAdd (Pi.single i x, 0))
    let β : Fin g → Λ → ℂˣ := fun i x => φ (Multiplicative.ofAdd (0, Pi.single i x))
    let u : SurfaceLoop g → Λ → ℂˣ := fun l => match l with
      | .a i => α i
      | .b i => β i
      | .aInv i => fun x => (α i x)⁻¹
      | .bInv i => fun x => (β i x)⁻¹
    have hu : ∀ l x y, u l (x + y) = u l x * u l y := by
      intro l x y
      have hα : ∀ i, α i (x + y) = α i x * α i y := fun i => by
        simp only [α, ← map_mul, ← ofAdd_add]
        refine congrArg φ (congrArg Multiplicative.ofAdd ?_)
        exact Prod.ext ((Pi.single_add (f := fun _ : Fin g => Λ) i x y).trans rfl)
          (add_zero (0 : Fin g → Λ)).symm
      have hβ : ∀ i, β i (x + y) = β i x * β i y := fun i => by
        simp only [β, ← map_mul, ← ofAdd_add]
        refine congrArg φ (congrArg Multiplicative.ofAdd ?_)
        exact Prod.ext (add_zero (0 : Fin g → Λ)).symm
          ((Pi.single_add (f := fun _ : Fin g => Λ) i x y).trans rfl)
      cases l <;> simp [u, hα, hβ, mul_comm]
    have hinv : ∀ l x, u l.inv x = (u l x)⁻¹ := fun l x => by
      cases l <;> simp [u, SurfaceLoop.inv]
    obtain ⟨χ, hχ⟩ := exists_diagonalPoint (D := D) hB u hu hinv
    have hs : ∀ l x, χ (loopScalar D g l x) = (u l x : ℂ) := fun l x => by
      refine (hχ l (line G q x) (lineEntry G q x)).trans ?_
      change ((line G q x).obj.degreeScale fun x => (u l x : ℂ)) (vec G q x) = (u l x : ℂ)
      rw [LusztigRep.degreeScale_of_mem _ _ (mem_weight_line x _)]
      exact mul_one (u l x : ℂ)
    refine ⟨χ, fun p => ?_⟩
    rw [loopMonomial, map_list_prod, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_def, map_mul, hs]
    change ∏ i : Fin g, ((α i (p.1 i) : ℂ) * (β i (p.2 i) : ℂ)) =
      ((φ (Multiplicative.ofAdd p) : ℂˣ) : ℂ)
    simp only [← Units.val_mul, ← Units.coe_prod, α, β, ← map_mul, ← map_prod, ← ofAdd_add,
      ← ofAdd_sum]
    congr 3
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  choose χ hχ using key
  have hlin := (linearIndependent_monoidHom (Multiplicative (Exponents Λ g) →* ℂˣ) ℂ).comp ev hev
  let E : moduliAlgebra D g →ₗ[ℂ] (Multiplicative (Exponents Λ g) →* ℂˣ) → ℂ :=
    LinearMap.pi fun φ => (χ φ).toLinearMap
  refine LinearIndependent.of_comp E ?_
  have e : E ∘ loopMonomial D =
      (fun (f : (Multiplicative (Exponents Λ g) →* ℂˣ) →* ℂ) => ⇑f) ∘ ev :=
    funext fun p => funext fun φ => hχ φ p
  rw [e]
  exact hlin

/-- For `GL₁` with trivial braiding the monomials are linearly independent at every `q`. -/
theorem linearIndependent_loopMonomial_glOne (q : ℂˣ) (g : ℕ) :
    LinearIndependent ℂ (loopMonomial (g := g) (flatDatum q)) :=
  linearIndependent_loopMonomial _ (bicharacter_flatDatum q)

end Torus

section Classical

variable (V : FreeLusztigRep G ℂ q)

variable {D} (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)

/-- The matrix of a loop at a point of the moduli algebra. -/
def loopAt (χ : moduliAlgebra D g →ₐ[ℂ] ℂ) (l : SurfaceLoop g) : (Module.End ℂ V.obj.V)ˣ where
  val := matrixValue χ (loopMatrix D g l V)
  inv := matrixValue χ (loopMatrix D g l.inv V)
  val_inv := by rw [← map_mul, loopMatrix_mul_loopMatrix_inv, map_one]
  inv_val := by rw [← map_mul, loopMatrix_inv_mul_loopMatrix, map_one]

include hq hD in
/-- **The classical limit**: on an object of `Rep(G)`, at every point of the moduli algebra,
the boundary matrix is the product of the commutators of the matrices of `b i` and `aInv i`. -/
theorem matrixValue_momentMatrix (hV : V.obj.smallInvariants = ⊤)
    (χ : moduliAlgebra D g →ₐ[ℂ] ℂ) :
    matrixValue χ (momentMatrix D g V) =
      ((List.ofFn fun i : Fin g =>
        ⁅loopAt V χ (.b i), loopAt V χ (.aInv i)⁆).prod : (Module.End ℂ V.obj.V)ˣ) := by
  rw [momentMatrix, map_list_prod, ← Units.coeHom_apply, map_list_prod, List.map_ofFn,
    List.map_ofFn]
  refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
  simp [handleMatrix, commutatorElement_def, loopAt, twistSqInv_eq_one hq hD hV,
    ← Algebra.TensorProduct.one_def, SurfaceLoop.inv]

include hq hD in
/-- **The boundary matrix is central on `Rep(G)`**: on an object of `Rep(G)` the coefficients of
`μ_q` commute with the whole moduli algebra. -/
theorem coef_momentMatrix_mem_center (hV : V.obj.smallInvariants = ⊤) (v : V.obj.V)
    (φ : Module.Dual ℂ V.obj.V) :
    coef (momentMatrix D g V) v φ ∈ Subalgebra.center ℂ (moduliAlgebra D g) := by
  classical
  have : Module.Finite ℂ V.obj.V := V.property.1
  let b := Module.Free.chooseBasis ℂ V.obj.V
  let C := Subalgebra.center ℂ (moduliAlgebra D g)
  let F := Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.obj.V)) C.val
  have hl : ∀ l : SurfaceLoop g, loopMatrix D g l V ∈ F.range := fun l => by
    refine ⟨∑ i, ∑ j, LinearMap.smulRight (b.coord j) (b i) ⊗ₜ[ℂ]
      (⟨_, coef_loopMatrix_mem_center hq hD l V hV (b j) (b.coord i)⟩ : C), eq_of_coef b ?_⟩
    intro i j
    simp [F, coef, entriesOf_tmul, apply_ite, Finsupp.single_apply, Finset.sum_ite_eq]
  obtain ⟨t, ht⟩ : momentMatrix D g V ∈ F.range := by
    refine list_prod_mem fun X hX => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hX
    simp only [handleMatrix, twistSqInv_eq_one hq hD hV, ← Algebra.TensorProduct.one_def, one_mul]
    exact mul_mem (mul_mem (mul_mem (hl _) (hl _)) (hl _)) (hl _)
  rw [← ht]
  exact (congrArg (· ∈ C) (entriesOf_map C.val t _)).mpr (entriesOf t _).2

end Classical


section SLTwoAction

open FurtherTheory.CharacterVariety

/-- The vector representation of `SL₂` as an object of finite rank. -/
abbrev slTwoVector (q : ℂˣ) : FreeLusztigRep ReductiveDatum.sl2 ℂ q :=
  ⟨LusztigRep.sl2Vector ℂ q, inferInstanceAs (Module.Finite ℂ (Fin 2 → ℂ)),
    inferInstanceAs (Module.Free ℂ (Fin 2 → ℂ))⟩

/-- The matrix of a loop on the vector representation of `SL₂`, in its basis. -/
abbrev slTwoMatrix {q : ℂˣ} (D : RibbonDatum ReductiveDatum.sl2 ℂ q) {g : ℕ} (l : SurfaceLoop g) :
    Matrix (Fin 2) (Fin 2) (moduliAlgebra D g) :=
  .of fun i j => entriesOf (loopMatrix D g l (slTwoVector q))
    ((LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
      LinearMap.applyₗ (R := ℂ) (Pi.single j 1 : Fin 2 → ℂ))

/-- **The action for `SL₂`**: the values of `E` and `F` on the entries of the matrix of a loop on
the vector representation. -/
theorem action_slTwoMatrix {q : ℂˣ} (D : RibbonDatum ReductiveDatum.sl2 ℂ q) {g : ℕ}
    {l : SurfaceLoop g} (hl : l ∈ positiveLoops g)
    {x : Matrix (Fin 2) (Fin 2) (moduliAlgebra D g)} (hx : x = slTwoMatrix D l) :
    x 1 0 ≠ 0 ∧
      x.map ((moduliAlgebra.action D g).act (RestrictedUq.E _ ℂ q 0 1)) =
        !![-(q : ℂ) ^ 2 • x 1 0, x 0 0 - x 1 1; 0, x 1 0] ∧
      x.map ((moduliAlgebra.action D g).act (RestrictedUq.F _ ℂ q 0 1)) =
        !![(q : ℂ) • x 0 1, 0; (q : ℂ)⁻¹ • (x 1 1 - x 0 0), -(q : ℂ)⁻¹ • x 0 1] := by
  subst hx
  let ρ := (slTwoVector q).obj.ρ
  let e : Fin 2 → Fin 2 → ℂ := fun i => Pi.single i 1
  let ξ : Fin 2 → Fin 2 → Module.Dual ℂ (Module.End ℂ (Fin 2 → ℂ)) := fun i j =>
    LinearMap.proj i ∘ₗ LinearMap.applyₗ (R := ℂ) (e j)
  have hv : ∀ v : Fin 2 → ℂ, v = v 0 • e 0 + v 1 • e 1 := LusztigRep.sl2Vector_eq_add ℂ
  have hE : ∀ v : Fin 2 → ℂ, ρ (RestrictedUq.E _ ℂ q 0 1) v = v 1 • e 0 := fun v => by
    conv_lhs => rw [hv v, map_add, map_smul, map_smul]
    refine (congrArg₂ (fun a b : Fin 2 → ℂ => v 0 • a + v 1 • b)
      (LusztigRep.sl2Vector_E_single_zero ℂ q 0 one_ne_zero)
      (LusztigRep.sl2Vector_E_single_one ℂ q 0)).trans ?_
    rw [smul_zero, zero_add]
  have hF : ∀ v : Fin 2 → ℂ, ρ (RestrictedUq.F _ ℂ q 0 1) v = v 0 • e 1 := fun v => by
    conv_lhs => rw [hv v, map_add, map_smul, map_smul]
    refine (congrArg₂ (fun a b : Fin 2 → ℂ => v 0 • a + v 1 • b)
      (LusztigRep.sl2Vector_F_single_zero ℂ q 0)
      (LusztigRep.sl2Vector_F_single_one ℂ q 0)).trans ?_
    rw [smul_zero, add_zero]
  have hK : ∀ (μ : ℤ →+ ℤ) (v : Fin 2 → ℂ),
      ρ (RestrictedUq.K ReductiveDatum.sl2.latticeDatum ℂ q μ) v =
        ((q ^ μ 1 : ℂˣ) * v 0 : ℂ) • e 0 + ((q ^ μ (-1) : ℂˣ) * v 1 : ℂ) • e 1 := fun μ v => by
    conv_lhs => rw [hv v, map_add, map_smul, map_smul]
    refine (congrArg₂ (fun a b : Fin 2 → ℂ => v 0 • a + v 1 • b)
      ((slTwoVector q).obj.K_apply μ 1 _ (LusztigRep.sl2Vector_single_zero_mem ℂ q 1))
      ((slTwoVector q).obj.K_apply μ (-1) _ (LusztigRep.sl2Vector_single_one_mem ℂ q 1))).trans ?_
    simp only [smul_smul, mul_comm, e]
  have hμ : ReductiveDatum.sl2.latticeDatum.root 0 (1 : ℤ) = 1 := by
    simp [ReductiveDatum.sl2, CartanDatum.typeA, CartanDatum.ofSymm]
  have hk : ∀ v : Fin 2 → ℂ, ρ (RestrictedUq.K _ ℂ q (ReductiveDatum.sl2.latticeDatum.root 0)) v =
      ((q : ℂ) * v 0) • e 0 + ((q : ℂ)⁻¹ * v 1) • e 1 := fun v => by rw [hK, map_neg, hμ]; simp
  have hk' : ∀ v : Fin 2 → ℂ, ρ (RestrictedUq.K _ ℂ q (-ReductiveDatum.sl2.latticeDatum.root 0)) v =
      ((q : ℂ)⁻¹ * v 0) • e 0 + ((q : ℂ) * v 1) • e 1 := fun v => by
    rw [hK, map_neg, AddMonoidHom.neg_apply, hμ]; simp
  have key : ∀ (u : RestrictedUq ReductiveDatum.sl2.latticeDatum ℂ q)
      (h₁ h₂ : Fin 2 → RestrictedUq ReductiveDatum.sl2.latticeDatum ℂ q),
      ∑ k, h₁ k ⊗ₜ[ℂ] h₂ k = Coalgebra.comul u →
      ∀ i j (η : Module.Dual ℂ (Module.End ℂ (Fin 2 → ℂ))), (∀ M : Module.End ℂ (Fin 2 → ℂ), η M =
        ∑ k, ρ (HopfAlgebra.antipode ℂ (h₁ k)) (M (ρ (h₂ k) (e j))) i) →
      (moduliAlgebra.action D g).act u (slTwoMatrix D l i j) =
        entriesOf (loopMatrix D g l (slTwoVector q)) η := fun u h₁ h₂ hs i j η hη =>
    action_entriesOf_loopMatrix D l (slTwoVector q) (ξ i j) η u Finset.univ h₁ h₂ hs hη
  refine ⟨fun h => ?_, ?_, ?_⟩
  · obtain ⟨χ, hχ⟩ := exists_functional_loopMatrix (D := D) hl
      (fun U => U.obj.ρ (RestrictedUq.F _ ℂ q 0 1)) fun U U' f => f.hom.2.1 _
    have h1 : ρ (RestrictedUq.F _ ℂ q 0 1) (e 0) 1 = 0 :=
      (hχ (slTwoVector q) (ξ 1 0)).symm.trans ((congrArg χ h).trans (map_zero χ))
    simp [hF, e] at h1
  · have hS : ∀ v : Fin 2 → ℂ, ρ (HopfAlgebra.antipode ℂ (RestrictedUq.E _ ℂ q 0 1)) v =
        -(((q : ℂ) * v 1) • e 0) := fun v => by
      rw [RestrictedUq.antipode_E_one, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
        hE, hk']
      simp [e]
    have h : ∀ i j (η : Module.Dual ℂ (Module.End ℂ (Fin 2 → ℂ))), (∀ M, η M =
        -(q * (q * e j 0 * M (e 0) 1 + (q : ℂ)⁻¹ * e j 1 * M (e 1) 1) * e 0 i) +
          e j 1 * M (e 0) i) → _ := fun i j η hη =>
      key (RestrictedUq.E _ ℂ q 0 1) ![RestrictedUq.E _ ℂ q 0 1, 1]
        ![RestrictedUq.K _ ℂ q (ReductiveDatum.sl2.latticeDatum.root 0), RestrictedUq.E _ ℂ q 0 1]
        (by rw [RestrictedUq.comul_E_one, Fin.sum_univ_two]; rfl) i j η fun M => by
          simp only [hη, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hS, hk, hE,
            HopfAlgebra.antipode_one, map_one, Module.End.one_apply]
          simp
    ext i j
    fin_cases i <;> fin_cases j
    · refine (h 0 0 (-(q : ℂ) ^ 2 • ξ 1 0) fun M => ?_).trans (map_smul _ _ _)
      simp [ξ, e, pow_two, mul_assoc]
    · refine (h 0 1 (ξ 0 0 - ξ 1 1) fun M => ?_).trans (map_sub _ _ _)
      simp [ξ, e, sub_eq_neg_add]
    · refine (h 1 0 0 fun M => ?_).trans (map_zero _)
      simp [e]
    · refine h 1 1 (ξ 1 0) fun M => ?_
      simp [ξ, e]
  · have hS : ∀ v : Fin 2 → ℂ, ρ (HopfAlgebra.antipode ℂ (RestrictedUq.F _ ℂ q 0 1)) v =
        -(((q : ℂ)⁻¹ * v 0) • e 1) := fun v => by
      rw [RestrictedUq.antipode_F_one, map_neg, map_mul, LinearMap.neg_apply, Module.End.mul_apply,
        hF, hk]
      simp [e]
    have h : ∀ i j (η : Module.Dual ℂ (Module.End ℂ (Fin 2 → ℂ))), (∀ M, η M =
        -((q : ℂ)⁻¹ * M (e j) 0 * e 1 i) + e j 0 * (q * M (e 1) 0 * e 0 i +
          (q : ℂ)⁻¹ * M (e 1) 1 * e 1 i)) → _ := fun i j η hη =>
      key (RestrictedUq.F _ ℂ q 0 1)
        ![RestrictedUq.F _ ℂ q 0 1, RestrictedUq.K _ ℂ q (-ReductiveDatum.sl2.latticeDatum.root 0)]
        ![1, RestrictedUq.F _ ℂ q 0 1]
        (by rw [RestrictedUq.comul_F_one, Fin.sum_univ_two]; rfl) i j η fun M => by
          simp only [hη, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hS, hF,
            RestrictedUq.antipode_K, neg_neg, hk, map_one, Module.End.one_apply]
          simp
          ring
    ext i j
    fin_cases i <;> fin_cases j
    · refine (h 0 0 ((q : ℂ) • ξ 0 1) fun M => ?_).trans (map_smul _ _ _)
      simp [ξ, e]
    · refine (h 0 1 0 fun M => ?_).trans (map_zero _)
      simp [e]
    · refine (h 1 0 ((q : ℂ)⁻¹ • (ξ 1 1 - ξ 0 0)) fun M => ?_).trans
        ((map_smul _ _ _).trans (congrArg _ (map_sub _ _ _)))
      simp [ξ, e]
      ring
    · refine (h 1 1 (-(q : ℂ)⁻¹ • ξ 0 1) fun M => ?_).trans (map_smul _ _ _)
      simp [ξ, e]

/-- The value at a point of a matrix on the vector representation of `SL₂`, in its basis. -/
abbrev slTwoValue {q : ℂˣ} {D : RibbonDatum ReductiveDatum.sl2 ℂ q} {g : ℕ}
    (χ : moduliAlgebra D g →ₐ[ℂ] ℂ)
    (X : Module.End ℂ (slTwoVector q).obj.V ⊗[ℂ] moduliAlgebra D g) : Matrix (Fin 2) (Fin 2) ℂ :=
  .of fun i j => χ (entriesOf X ((LinearMap.proj i : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ
    LinearMap.applyₗ (R := ℂ) (Pi.single j 1 : Fin 2 → ℂ)))

/-- **For `SL₂` at `q = 1` every tuple of matrices is a point**: the loops `a i` and `b i` have the
values `A i` and `B i` there, and the value of the boundary is the product of the
`B i * (A i)⁻¹ * (B i)⁻¹ * A i` in increasing order. -/
theorem exists_slTwoPoint {g : ℕ} (A B : Fin g → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    ∃ χ : moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ 1) g →ₐ[ℂ] ℂ,
      (∀ i, slTwoValue χ (loopMatrix _ g (.a i) _) = A i ∧
        slTwoValue χ (loopMatrix _ g (.b i) _) = B i) ∧
      slTwoValue χ (momentMatrix _ g _) =
        (List.ofFn fun i => B i * (A i)⁻¹ * (B i)⁻¹ * A i).prod := by
  obtain ⟨χ, hl, hm⟩ := FurtherTheory.exists_slTwoPoint A B
  have key : ∀ (X : Module.End ℂ (slTwoVector ((1 : ℂˣ) ^ 2)).obj.V ⊗[ℂ]
      moduliAlgebra (LusztigRep.sl2RibbonDatum ℂ 1) g) (M : Matrix.SpecialLinearGroup (Fin 2) ℂ),
      matrixValue χ X = FurtherTheory.slTwoAction FurtherTheory.slTwoVector M →
      slTwoValue χ X = M := by
    intro X M h
    have hM : matrixValue χ X = (Matrix.toLin' M.1 : Module.End ℂ (Fin 2 → ℂ)) :=
      h.trans (FurtherTheory.slTwoAction_slTwoVector M)
    ext i j
    refine (apply_entriesOf χ X _).trans ?_
    rw [hM]
    simp [Matrix.toLin'_apply]
  exact ⟨χ, fun i => ⟨key _ _ (hl _ _), key _ _ (hl _ _)⟩, key _ _ (hm _)⟩

end SLTwoAction

section Structure

open ShortProofs.CharacterVariety.Model FurtherTheory.CharacterVariety

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q) (g : ℕ)

/-- **As a vector space the moduli algebra is `O_q(G) ^ (⊗ 2 g)`**, for every group and every unit
`q`: the products of one element of the algebra of each loop, in the order `b 0, a 0, b 1, …`. -/
theorem exists_linearEquiv_piTensorProduct :
    ∃ e : (⨂[ℂ] p : Fin (2 * g), loopSubalgebra D g (orderedLoop p)) ≃ₗ[ℂ] moduliAlgebra D g,
      ∀ x : ∀ p, loopSubalgebra D g (orderedLoop p),
        e (⨂ₜ[ℂ] p, x p) = (List.ofFn fun p => (x p : moduliAlgebra D g)).prod := by
  let c := fun p : Fin (2 * g) => LinearEquiv.ofEq _ _
    (toSubmodule_loopSubalgebra (D := D) (orderedLoop_mem_positiveLoops p))
  refine ⟨(PiTensorProduct.congr c).trans
    (LinearEquiv.ofBijective _ (bijective_orderedProduct (D := D) (g := g))), fun x => ?_⟩
  refine (congrArg (orderedProduct D g) (PiTensorProduct.congr_tprod c x)).trans ?_
  exact orderedProduct_tprod _

/-- **The algebra of a loop is the reflection equation algebra `O_q(G)`**: matrices `X_V` with
entries in an algebra `B`, which are natural in `V`, are `1` on the unit object and have the
fusion `R X_(V ⊗ W) = X_V R X_W`, come from the matrices of the loop by exactly one
homomorphism. -/
theorem existsUnique_algHom_loop {l : SurfaceLoop g} (hl : l ∈ positiveLoops g) {B : Type*} [Ring B]
    [Algebra ℂ B] {X : ∀ V : FreeLusztigRep G ℂ q, Module.End ℂ V.obj.V ⊗[ℂ] B}
    (hX : IsLoopFamily (rFamily D) X) :
    ∃! φ : loopSubalgebra D g l →ₐ[ℂ] B, ∀ V ξ,
      φ ⟨entriesOf (loopMatrix D g l V) ξ, Algebra.subset_adjoin ⟨V, ξ, rfl⟩⟩ =
        entriesOf (X V) ξ := by
  obtain ⟨φ, hφ⟩ := exists_algHom_of_isLoopFamily hl hX
  refine ⟨φ, hφ, fun ψ hψ => AlgHom.adjoin_ext ?_⟩
  rintro _ ⟨V, ξ, rfl⟩
  exact (hψ V ξ).trans (hφ V ξ).symm

/-- The moduli algebra is not zero, for every group and every unit `q`. -/
theorem nontrivial_moduliAlgebra : Nontrivial (moduliAlgebra D g) := by
  obtain ⟨χ, hχ⟩ := exists_functional_moduliAlgebra D (g := g) (fun _ _ => 1) fun _ _ _ _ => rfl
  have h := hχ (fun _ => trivialFree G q) fun _ => unitFunctional G q
  refine ⟨⟨1, 0, fun h0 => ?_⟩⟩
  simp only [entriesOf_unitFunctional (loopMatrix_trivialFree _)] at h
  rw [List.ofFn_const, List.prod_replicate, one_pow, h0, map_zero] at h
  exact zero_ne_one (h.trans (Finset.prod_eq_one fun _ _ => rfl))

/-- **The quantum moment map** is a homomorphism from the algebra `O_q(G)` of a loop, with the
boundary matrices as values. -/
theorem existsUnique_momentMap {n : ℕ} {l : SurfaceLoop n} (hl : l ∈ positiveLoops n) :
    ∃! μ : loopSubalgebra D n l →ₐ[ℂ] moduliAlgebra D g, ∀ V ξ,
      μ ⟨entriesOf (loopMatrix D n l V) ξ, Algebra.subset_adjoin ⟨V, ξ, rfl⟩⟩ =
        entriesOf (momentMatrix D g V) ξ :=
  existsUnique_algHom_loop D n hl (isLoopFamily_momentMatrix D g)

/-- The degrees of the entries of the loops: the coefficient of `X_V` at a vector of weight `x` and
a functional that vanishes on the weights other than `y` has degree `x - y`, and the degrees add
up in products. -/
structure IsWeightGrading (weight : Λ → Submodule ℂ (moduliAlgebra D g)) : Prop where
  iSupIndep : iSupIndep weight
  one_mem : 1 ∈ weight 0
  mul_mem : ∀ x y, ∀ a ∈ weight x, ∀ b ∈ weight y, a * b ∈ weight (x + y)
  entries : ∀ (l : SurfaceLoop g) (V : FreeLusztigRep G ℂ q) (x y : Λ), ∀ v ∈ V.obj.weight x,
    ∀ φ : Module.Dual ℂ V.obj.V, (∀ z, z ≠ y → ∀ w ∈ V.obj.weight z, φ w = 0) →
      entriesOf (loopMatrix D g l V) (φ ∘ₗ LinearMap.applyₗ v) ∈ weight (x - y)

variable {D g}

/-- Two such gradings agree on a spanning set. -/
theorem IsWeightGrading.iSup_inf_eq_top {w w' : Λ → Submodule ℂ (moduliAlgebra D g)}
    (h : IsWeightGrading D g w) (h' : IsWeightGrading D g w') : ⨆ x, w x ⊓ w' x = ⊤ := by
  have hmul : ∀ a ∈ ⨆ x, w x ⊓ w' x, ∀ b ∈ ⨆ x, w x ⊓ w' x, a * b ∈ ⨆ x, w x ⊓ w' x := by
    intro a ha b hb
    induction ha using Submodule.iSup_induction' with
    | mem x a ha =>
      induction hb using Submodule.iSup_induction' with
      | mem y b hb =>
        exact Submodule.mem_iSup_of_mem (p := fun x => w x ⊓ w' x) (x + y)
          ⟨h.mul_mem x y a ha.1 b hb.1, h'.mul_mem x y a ha.2 b hb.2⟩
      | zero => rw [mul_zero]; exact zero_mem _
      | add b c _ _ hb hc => rw [mul_add]; exact add_mem hb hc
    | zero => rw [zero_mul]; exact zero_mem _
    | add a c _ _ ha hc => rw [add_mul]; exact add_mem ha hc
  let S : Subalgebra ℂ (moduliAlgebra D g) := (⨆ x, w x ⊓ w' x).toSubalgebra
    (Submodule.mem_iSup_of_mem (p := fun x => w x ⊓ w' x) 0 ⟨h.one_mem, h'.one_mem⟩)
    fun a b ha hb => hmul a ha b hb
  have hS : S = ⊤ := by
    refine top_le_iff.1 ((adjoin_entries_eq_top D (g := g)).ge.trans (Algebra.adjoin_le ?_))
    rintro _ ⟨l, V, ξ, rfl⟩
    have : Module.Finite ℂ V.obj.V := V.property.1
    refine entrySpan_le_of_coef (S := ⨆ x, w x ⊓ w' x) (fun v φ => ?_) ⟨ξ, rfl⟩
    let C : V.obj.V →ₗ[ℂ] Module.Dual ℂ V.obj.V →ₗ[ℂ] moduliAlgebra D g :=
      coefLin (loopMatrix D g l V)
    have h1 : ⨆ x, V.obj.weight x ≤ (⨆ x, w x ⊓ w' x).comap (C.flip φ) := iSup_le fun x v hv => by
      have h2 : ⨆ y, V.obj.dualWeight y ≤ (⨆ x, w x ⊓ w' x).comap (C v) := iSup_le fun y φ hφ =>
        Submodule.mem_iSup_of_mem (p := fun x => w x ⊓ w' x) (x - -y)
          ⟨h.entries l V x (-y) v hv φ hφ, h'.entries l V x (-y) v hv φ hφ⟩
      exact h2 (V.obj.iSup_dualWeight ▸ Submodule.mem_top)
    exact h1 (V.obj.iSup_weight ▸ Submodule.mem_top)
  exact congrArg Subalgebra.toSubmodule hS

/-- There is at most one such grading. -/
theorem IsWeightGrading.eq {w w' : Λ → Submodule ℂ (moduliAlgebra D g)}
    (h : IsWeightGrading D g w) (h' : IsWeightGrading D g w') : w = w' := by
  have key : ∀ {w w' : Λ → Submodule ℂ (moduliAlgebra D g)}, IsWeightGrading D g w →
      IsWeightGrading D g w' → ∀ x, w x ≤ w' x := fun {w w'} h h' x a ha => by
    have htop : a ∈ (w x ⊓ w' x) ⊔ ⨆ (y) (_ : y ≠ x), w y ⊓ w' y := by
      rw [← iSup_split_single (fun y => w y ⊓ w' y) x, h.iSup_inf_eq_top h']
      exact Submodule.mem_top
    obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 htop
    have hc' : c ∈ w x := (add_mem_cancel_left hb.1).1 ha
    have hle : (⨆ (y) (_ : y ≠ x), w y ⊓ w' y) ≤ ⨆ (y) (_ : y ≠ x), w y :=
      iSup₂_mono fun _ _ => inf_le_left
    have h0 := Submodule.disjoint_def.1 (h.iSupIndep x) c hc' (hle hc)
    rw [h0, add_zero]
    exact hb.2
  exact funext fun x => le_antisymm (key h h' x) (key h' h x)

variable (D g) in
/-- **The moduli algebra has exactly one grading by weights** with the degrees of the entries. -/
theorem existsUnique_weight : ∃! weight, IsWeightGrading D g weight := by
  obtain ⟨w, h1, -, h3, h4, -, -, -, -, -, -, h5, -⟩ := exists_weight_moduliAlgebra D g
  exact ⟨w, ⟨h1, h3, h4, h5⟩, fun w' hw' => hw'.eq ⟨h1, h3, h4, h5⟩⟩

/-- **The moduli algebra is an object of `Rep_q(G)`**: on the weights the quantum group acts as on
the objects of this category. -/
theorem IsWeightGrading.action {weight : Λ → Submodule ℂ (moduliAlgebra D g)}
    (h : IsWeightGrading D g weight) : ⨆ x, weight x = ⊤ ∧
      (∀ (μ : Λ →+ ℤ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.K G.latticeDatum ℂ q μ) a =
          ((q ^ μ x : ℂˣ) : ℂ) • a) ∧
      (∀ (i : I) (c : ℤ) (t : ℕ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.kBinomial G.latticeDatum ℂ q i c t) a =
          qBinomialInt (q ^ G.cartan.d i) (G.coroot i x + c) t • a) ∧
      ∀ (i : I) (r : ℕ) x, ∀ a ∈ weight x,
        (moduliAlgebra.action D g).act (RestrictedUq.E G.latticeDatum ℂ q i r) a ∈
            weight (x + r • G.root i) ∧
          (moduliAlgebra.action D g).act (RestrictedUq.F G.latticeDatum ℂ q i r) a ∈
            weight (x - r • G.root i) := by
  obtain ⟨w, h1, h2, h3, h4, hK, hB, hE, hF, -, -, h5, -⟩ := exists_weight_moduliAlgebra D g
  obtain rfl := h.eq ⟨h1, h3, h4, h5⟩
  exact ⟨h2, hK, hB, fun i r x a ha => ⟨hE i r x a ha, hF i r x a ha⟩⟩

/-- **The moduli algebra is locally finite**: every element lies in a subobject of finite
dimension. -/
theorem IsWeightGrading.exists_finite {weight : Λ → Submodule ℂ (moduliAlgebra D g)}
    (h : IsWeightGrading D g weight) (a : moduliAlgebra D g) :
    ∃ N : Submodule ℂ (moduliAlgebra D g), a ∈ N ∧ Module.Finite ℂ N ∧
      (∀ u, ∀ b ∈ N, (moduliAlgebra.action D g).act u b ∈ N) ∧ N ≤ ⨆ x, N ⊓ weight x := by
  obtain ⟨w, h1, -, h3, h4, -, -, -, -, -, -, h5, hN⟩ := exists_weight_moduliAlgebra D g
  obtain rfl := h.eq ⟨h1, h3, h4, h5⟩
  exact hN a

open FurtherNotions.ModuliAlgebra in
/-- **The moduli algebra is the graph algebra** of Alekseev, Grosse and Schomerus that is built from
the coend algebra `O_q(G)` of `Rep_q(G)`: an isomorphism of algebras commutes with the quantum group
and sends the matrix of each loop to that of the copy of `O_q(G)` at its place. -/
theorem exists_algEquiv_graphAlgebra :
    letI := braided D
    Nonempty (BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q)) ∧
      ∀ F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q),
        ∃ e : moduliAlgebra D g ≃ₐ[ℂ] Carrier (AGS.graphAlgebra F g).X,
          (∀ h a, e ((moduliAlgebra.action D g).act h a) =
            (AGS.graphAlgebra F g).X.obj.ρ h (e a)) ∧
          ∀ p V, onEntries e.toAlgHom V (loopMatrix D g (orderedLoop p) V) =
            loopMat (X := (AGS.graphAlgebra F g).X) (AGS.factorIncl F.one (2 * g) p) V :=
  let _ := braided D
  ⟨nonempty_coendAlgebra G q, fun F =>
    FurtherNotions.ModuliAlgebra.exists_algEquiv_graphAlgebra (isRBraiding_braided D) F g⟩

open FurtherNotions.ModuliAlgebra in
/-- **In genus `g + h` the moduli algebra is the braided tensor product** of those of genus `g` and
`h`: the maps that send the loops to those of the first `g` and of the last `h` handles have as
their product an isomorphism of algebras in `Rep_q(G)`. -/
theorem exists_iso_tensor (h : ℕ) :
    letI := braided D
    ∃ (φ : moduliAlgebra D g →ₐ[ℂ] moduliAlgebra D (g + h))
      (ψ : moduliAlgebra D h →ₐ[ℂ] moduliAlgebra D (g + h))
      (e : moduliObject D g ⊗ moduliObject D h ≅ moduliObject D (g + h)),
      (∀ l V, onEntries φ V (loopMatrix D g l V) =
        loopMatrix D (g + h) (mapLoop (Fin.castAdd h) l) V) ∧
      (∀ l V, onEntries ψ V (loopMatrix D h l V) =
        loopMatrix D (g + h) (mapLoop (Fin.natAdd g) l) V) ∧
      IsMonHom e.hom ∧ ∀ a b, lin e.hom (toRep D g a ⊗ₜ[ℂ] toRep D h b) =
        toRep D (g + h) (φ a * ψ b) :=
  FurtherNotions.ModuliAlgebra.exists_iso_tensor D g h

open FurtherNotions.ModuliAlgebra in
/-- **The boundary matrices are the values of a quantum moment map**: exactly one map from the coend
algebra `O_q(G)` of `Rep_q(G)` to the moduli algebra has as value at `f ⊗ v` in `V* ⊗ V` the
coefficient of the boundary matrix on `V` for `f` and `v`, and it is a quantum moment map. -/
theorem exists_isQuantumMomentMap_eq_iff :
    letI := braided D
    ∀ F : BraidedCategory.CoendAlgebra (LocallyFiniteLusztigRep G ℂ q),
      ∃ m : F.X ⟶ moduliObject D g, F.IsQuantumMomentMap m ∧
        ∀ m' : F.X ⟶ moduliObject D g, m' = m ↔
          ∀ (V : LocallyFiniteLusztigRep G ℂ q) [HasRightDual V]
            (f : (Vᘁ : LocallyFiniteLusztigRep G ℂ q).obj.V) (v : V.obj.V),
            lin (F.ι V ≫ m') (f ⊗ₜ[ℂ] v) =
              toRep D g (coef (momentMatrix D g (freeObj V)) v (toForm V f)) := by
  let _ := braided D
  intro F
  obtain ⟨m, h, hm⟩ := exists_isQuantumMomentMap g (isRBraiding_braided D) F
  refine ⟨m, h, fun m' => ⟨?_, fun h' => ?_⟩⟩
  · rintro rfl
    exact hm
  · refine F.hom_ext fun V _ => lin_ext (TensorProduct.ext' fun f v => ?_)
    exact (h' V f v).trans (hm V f v).symm

open FurtherNotions.ModuliAlgebra in
/-- **The mapping class group of the punctured torus acts**, for every group and every unit `q`:
with `L` and `M` the matrices of the loops `a 0` and `b 0` times the twist, its generators `X` and
`Y` have the values `X L = M`, `X M = M L⁻¹ M⁻¹` and `Y L = L`, `Y M = M L⁻¹`, and fix the
boundary matrices. -/
theorem exists_mappingClassGroup_action :
    ∃ X Y : moduliAlgebra D 1 ≃ₐ[ℂ] moduliAlgebra D 1,
      X ^ 4 = (X * Y) ^ 3 ∧ X ^ 2 * Y = Y * X ^ 2 ∧ ∀ V : FreeLusztigRep G ℂ q,
        let L := framed D (.a 0) V
        let M := framed D (.b 0) V
        onMatrices X.toAlgHom V L = M ∧ onMatrices X.toAlgHom V M = M * L⁻¹ * M⁻¹ ∧
          onMatrices Y.toAlgHom V L = L ∧ onMatrices Y.toAlgHom V M = M * L⁻¹ ∧
          Algebra.TensorProduct.map (AlgHom.id ℂ _) X.toAlgHom (momentMatrix D 1 V) =
            momentMatrix D 1 V ∧
          Algebra.TensorProduct.map (AlgHom.id ℂ _) Y.toAlgHom (momentMatrix D 1 V) =
            momentMatrix D 1 V := by
  obtain ⟨X, Y, hX, hY, hμ, h1, h2⟩ := exists_mappingClassAction D
  refine ⟨X, Y, h1, h2, fun V => ?_⟩
  have hx := hX V
  have hy := hY V
  simp only [map_mul, map_inv, value_wordA, value_wordB] at hx hy
  exact ⟨hx.1, hx.2, hy.1, hy.2, hμ V⟩

end Structure

section DifferentialOperators

open FurtherNotions.ModuliAlgebra ShortProofs SourceTargetQuiver

/-- **Quantum differential operators on `GL_N`** map to the moduli algebra of the punctured torus,
for every unit `q`: the matrices `A` and `D` that generate `D_q` go to those of the inverses of
`b 0` and `a 0` on the vector representation, in the basis `e_(N - 1), …, e_0`. -/
theorem exists_algHom_quantumQuiverAlgebra (N : ℕ) (q : ℂˣ) :
    ∃ φ : LocalizedQuantumQuiverAlgebra q oneLoop (fun _ => N) →ₐ[ℂ] moduliAlgebra (glData N q) 1,
      (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inl 0)).map φ =
          entryMatrix (revBasis N q) (loopMatrix (glData N q) 1 (.bInv 0) (glVector N q)) ∧
        (LocalizedQuantumQuiverAlgebra.gen q oneLoop (fun _ => N) (.inr 0)).map φ =
          entryMatrix (revBasis N q) (loopMatrix (glData N q) 1 (.aInv 0) (glVector N q)) :=
  exists_algHom_differentialOperators N q

end DifferentialOperators

end ChainFactorization.ModuliAlgebraTests

end
