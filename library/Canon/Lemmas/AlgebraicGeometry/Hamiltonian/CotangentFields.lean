/-
The cotangent bundle of an algebraic group without a trivialisation.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.ComplementaryLemmas.HbarOperators.InvariantFrame
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Covariants.CotangentBundle
import Canon.Lemmas.Poisson.PlaneBracket

/-!
# The cotangent bundle of a group with its canonical symplectic form

The functions on the cotangent bundle of a smooth affine variety are the polynomials in the vector
fields over the functions, where a vector field `v` is the function `α ↦ ⟨v, α⟩`.  In the canonical
symplectic form, up to its sign, `{f, f'} = 0`, `{v, f} = -v f` and `{v, w} = -[v, w]`.  A
Hamiltonian algebra of two copies of a group `G` is the cotangent bundle in its left-invariant
trivialisation if and only if it is `T*G` with the canonical form, on which the two copies act by
left and right translations with moment maps linear along the fibres.

## Main definitions

* `HamiltonianAlgebra.IsCanonicalBracket`: the bracket of the canonical symplectic form.

## Main results

* `HamiltonianAlgebra.isCotangent_iff_vectorFields`
-/

noncomputable section

open TensorProduct HopfAlgebra WithConv ComplexAlgebraicGroup
open ComplementaryLemmas.HbarOperators (frameEquiv frameEquiv_tmul)
open SymmetricAlgebra (ι)

namespace ComplexAlgebraicGroup

/-- The vector fields on the group. -/
abbrev VectorField (G : ComplexAlgebraicGroup) : Type := Derivation ℂ G.functions G.functions

variable {G : ComplexAlgebraicGroup}

/-- A left-invariant vector field in the left-invariant frame. -/
theorem frameEquiv_symm_invariantDerivation (η : G.LieAlg) :
    (frameEquiv ℂ G.functions).symm (Published3.invariantDerivation ℂ G.functions η) = 1 ⊗ₜ η := by
  rw [LinearEquiv.symm_apply_eq, frameEquiv_tmul, one_smul]

/-- Vector fields are sums of multiples of left-invariant ones. -/
theorem field_induction {p : G.VectorField → Prop}
    (h : ∀ (f : G.functions) η, p (f • Published3.invariantDerivation ℂ G.functions η))
    (add : ∀ v w, p v → p w → p (v + w)) (v) : p v := by
  obtain ⟨z, rfl⟩ := (frameEquiv ℂ G.functions).surjective v
  induction z using TensorProduct.induction_on with
  | zero => simpa using h 0 0
  | add z w hz hw => rw [map_add]; exact add _ _ hz hw
  | tmul f η => rw [frameEquiv_tmul]; exact h f η

variable (G) in
/-- The polynomials in vector fields are the functions on the trivialised cotangent bundle. -/
def polynomialEquiv : G.CotangentFunctions ≃ₐ[ℂ] SymmetricAlgebra G.functions G.VectorField :=
  .ofAlgHom
    (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom ℂ G.functions _)
      (SymmetricAlgebra.lift ((ι G.functions G.VectorField).restrictScalars ℂ ∘ₗ
        (Published3.invariantDerivation ℂ G.functions : G.LieAlg →ₗ[ℂ] G.VectorField))))
    ((SymmetricAlgebra.lift ((ι ℂ G.LieAlg).baseChange G.functions ∘ₗ
      (frameEquiv ℂ G.functions).symm.toLinearMap)).restrictScalars ℂ)
    (AlgHom.ext fun x ↦ by
      induction x using SymmetricAlgebra.induction with
      | algebraMap r => simp
      | ι v =>
        induction v using field_induction with
        | h f η => simp [frameEquiv_symm_invariantDerivation, Algebra.smul_def]
        | add v w hv hw => simp only [map_add, hv, hw]
      | mul a b ha hb => rw [map_mul, ha, hb, map_mul]
      | add a b ha hb => rw [map_add, ha, hb, map_add])
    (cotangentFunctions_algHom_ext (fun f ↦ by simp)
      fun η ↦ by simp [frameEquiv_symm_invariantDerivation])

/-- A function on the group as a polynomial in vector fields. -/
theorem polynomialEquiv_base (f : G.functions) :
    G.polynomialEquiv (baseFunction f) = algebraMap _ _ f := by
  simp [polynomialEquiv]

/-- A fibre coordinate as a polynomial in vector fields. -/
theorem polynomialEquiv_fibre (η : G.LieAlg) : G.polynomialEquiv (fibreFunction η) =
    ι _ _ (Published3.invariantDerivation ℂ G.functions η) := by
  simp [polynomialEquiv]

/-- The function of a vector field in the trivialisation. -/
theorem polynomialEquiv_symm_ι (z : G.functions ⊗[ℂ] G.LieAlg) :
    G.polynomialEquiv.symm (ι _ _ (frameEquiv ℂ G.functions z)) =
      (ι ℂ G.LieAlg).lTensor G.functions z := by
  rw [AlgEquiv.symm_apply_eq]
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul f η =>
    rw [frameEquiv_tmul, LinearMap.lTensor_tmul,
      show f ⊗ₜ[ℂ] ι ℂ G.LieAlg η = baseFunction f * fibreFunction η by simp, map_mul,
      polynomialEquiv_base, polynomialEquiv_fibre, map_smul, Algebra.smul_def]

/-- The value of a left-invariant vector field at a point. -/
theorem apply_invariantDerivation (g : G.Point) (η : G.LieAlg) (f : G.functions) :
    g (Published3.invariantDerivation ℂ G.functions η f) =
      PointDerivation.toForm ℂ G.functions η (leftShift g f) := by
  change g (TensorProduct.rid ℂ _ ((PointDerivation.toForm ℂ G.functions η).lTensor _
    (Coalgebra.comul f))) = PointDerivation.toForm ℂ G.functions η (Algebra.TensorProduct.lid ℂ _
      (Algebra.TensorProduct.map g (AlgHom.id ℂ _) (Coalgebra.comul f)))
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul u v => simp [mul_comm]

/-- The value of a right-invariant vector field at a point. -/
theorem apply_lid (g : G.Point) (ξ : G.LieAlg) (f : G.functions) :
    g (TensorProduct.lid ℂ G.functions ((PointDerivation.toForm ℂ G.functions ξ).rTensor _
      (Coalgebra.comul f))) = PointDerivation.toForm ℂ G.functions ξ (rightShift g f) := by
  change _ = PointDerivation.toForm ℂ G.functions ξ (Algebra.TensorProduct.rid ℂ ℂ _
    (Algebra.TensorProduct.map (AlgHom.id ℂ _) g (Coalgebra.comul f)))
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht']
  | tmul u v => simp [mul_comm]

/-- The tangent vector of a vector field at a point, moved to the unit. -/
theorem toForm_frameEquiv (g : G.Point) (z : G.functions ⊗[ℂ] G.LieAlg) (f : G.functions) :
    PointDerivation.toForm ℂ G.functions (TensorProduct.lid ℂ _ (g.toLinearMap.rTensor _ z)) f =
      g (frameEquiv ℂ G.functions z (leftShift (pointInv g) f)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add z w hz hw => simp only [map_add, LinearMap.add_apply, Derivation.add_apply, hz, hw]
  | tmul a η =>
    rw [frameEquiv_tmul, Derivation.smul_apply, smul_eq_mul, map_mul, apply_invariantDerivation,
      ← AlgHom.comp_apply, leftShift_comp_leftShift, toConv_pointInv, inv_mul_cancel, leftShift_one]
    simp

end ComplexAlgebraicGroup

namespace HamiltonianAlgebra

/-- The isomorphism `e` identifies the Poisson algebra with the functions on the cotangent bundle of
`Spec R`, the polynomials in vector fields, and its bracket with that of the canonical symplectic
form. -/
structure IsCanonicalBracket {R A : Type} [CommRing R] [Algebra ℂ R] [CommRing A] [Algebra ℂ A]
    (P : PoissonAlgebra ℂ A) (e : SymmetricAlgebra R (Derivation ℂ R R) ≃ₐ[ℂ] A) : Prop where
  /-- Functions on the base commute. -/
  base : ∀ f f', P.bracket (e (algebraMap R _ f)) (e (algebraMap R _ f')) = 0
  /-- A vector field differentiates functions on the base. -/
  field_base : ∀ v f, P.bracket (e (ι R _ v)) (e (algebraMap R _ f)) = -e (algebraMap R _ (v f))
  /-- The bracket of vector fields is minus their Lie bracket. -/
  field : ∀ v w, P.bracket (e (ι R _ v)) (e (ι R _ w)) = -e (ι R _ ⁅v, w⁆)

variable {G : ComplexAlgebraicGroup} {A : Type} [CommRing A] [Algebra ℂ A] {P : PoissonAlgebra ℂ A}

/-- On a group the left-invariant vector fields determine the bracket. -/
theorem isCanonicalBracket_of_invariant {e : SymmetricAlgebra G.functions G.VectorField ≃ₐ[ℂ] A}
    (hb : ∀ f f', P.bracket (e (algebraMap G.functions _ f)) (e (algebraMap G.functions _ f')) = 0)
    (hf : ∀ η f, P.bracket (e (ι _ _ (Published3.invariantDerivation ℂ _ η)))
      (e (algebraMap G.functions _ f)) =
        -e (algebraMap G.functions _ (Published3.invariantDerivation ℂ _ η f)))
    (hv : ∀ η η', P.bracket (e (ι _ _ (Published3.invariantDerivation ℂ _ η)))
      (e (ι _ _ (Published3.invariantDerivation ℂ _ η'))) =
        -e (ι _ _ (Published3.invariantDerivation ℂ _ ⁅η, η'⁆))) : IsCanonicalBracket P e := by
  have hs (f : G.functions) (v : G.VectorField) : e (ι _ _ (f • v)) =
      e (algebraMap G.functions _ f) * e (ι _ _ v) := by
    rw [map_smul, Algebra.smul_def, map_mul]
  refine ⟨hb, fun v f ↦ ?_, fun v w ↦ ?_⟩
  · induction v using field_induction with
    | h g η =>
      rw [hs, PoissonPlane.bracket_mul_left, hb, hf]
      simp
    | add v w hv hw =>
      simp only [map_add, LinearMap.add_apply, hv, hw, Derivation.add_apply, neg_add]
  · induction v using field_induction with
    | h g η =>
      induction w using field_induction with
      | h g' η' =>
        have e' : ⁅g • Published3.invariantDerivation ℂ G.functions η,
            g' • Published3.invariantDerivation ℂ G.functions η'⁆ =
            (g * Published3.invariantDerivation ℂ G.functions η g') •
                Published3.invariantDerivation ℂ G.functions η' -
              (g' * Published3.invariantDerivation ℂ G.functions η' g) •
                Published3.invariantDerivation ℂ G.functions η +
              (g * g') • Published3.invariantDerivation ℂ G.functions ⁅η, η'⁆ :=
          Derivation.ext fun a ↦ by
            rw [LieHom.map_lie]
            simp [Derivation.commutator_apply]
            ring
        rw [e', hs, hs, P.leibniz, PoissonPlane.bracket_mul_left, PoissonPlane.bracket_mul_left, hv,
          hf, hb, PoissonPlane.bracket_swap P (e (ι _ _ _)) (e (algebraMap G.functions _ g)), hf]
        simp only [map_add, map_sub, hs, map_mul]
        ring
      | add w w' hw hw' => simp only [map_add, hw, hw', lie_add, neg_add]
    | add v v' hv hv' => simp only [map_add, LinearMap.add_apply, hv, hv', add_lie, neg_add]

variable [Algebra.Smooth ℂ G.functions]

/-- When the points act on functions of the group by left translations, the Lie algebra acts by
right-invariant vector fields. -/
theorem formAction_of_act_eq_leftShift (a : HamiltonianAction P G) (j : G.functions →ₐ[ℂ] A)
    (hj : ∀ g f, a.act g (j f) = j (leftShift (pointInv g) f)) (ξ : G.LieAlg) (f : G.functions) :
    a.coaction.formAction (PointDerivation.toForm ℂ G.functions ξ) (j f) =
      -j (TensorProduct.lid ℂ G.functions ((PointDerivation.toForm ℂ G.functions ξ).rTensor _
        (Coalgebra.comul f))) := by
  have hcoact : a.coaction.coact (j f) = Algebra.TensorProduct.map j
      (antipodeAlgHom ℂ G.functions) (Algebra.TensorProduct.comm ℂ _ _ (Coalgebra.comul f)) :=
    evalPoint_ext fun g ↦ by
      rw [HamiltonianAction.evalPoint_coact, evalPoint_map, hj]
      refine congrArg j ?_
      change Algebra.TensorProduct.lid ℂ G.functions
        (Algebra.TensorProduct.map (pointInv g) (AlgHom.id ℂ _) (Coalgebra.comul f)) = _
      induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul u v => simp [pointInv]
  rw [RightComodule.formAction_apply, hcoact]
  induction Coalgebra.comul (R := ℂ) f using TensorProduct.induction_on with
  | zero => simp
  | add t t' ht ht' => simp only [map_add, ht, ht', neg_add]
  | tmul u v => simp [PointDerivation.toForm_antipode]

variable {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)}

/-- The canonical form, the translations and the linear moment maps in the trivialisation. -/
theorem isCotangentTrivialization_trans_iff
    {e : SymmetricAlgebra G.functions G.VectorField ≃ₐ[ℂ] T.carrier} :
    T.IsCotangentTrivialization (G.polynomialEquiv.trans e) ↔ IsCanonicalBracket T.poisson e ∧
      (∀ (g : G.Point) f, (T.action (.inl ())).act g (e (algebraMap G.functions _ f)) =
        e (algebraMap G.functions _ (leftShift (pointInv g) f))) ∧
      (∀ (g : G.Point) f, (T.action (.inr ())).act g (e (algebraMap G.functions _ f)) =
        e (algebraMap G.functions _ (rightShift g f))) ∧
      (∀ ξ : G.LieAlg, ∃ v, (T.action (.inl ())).comoment ξ = e (ι _ _ v)) ∧
      ∀ η : G.LieAlg, ∃ v, (T.action (.inr ())).comoment η = e (ι _ _ v) := by
  let e₀ := G.polynomialEquiv.trans e
  have eb (f : G.functions) : e₀ (baseFunction f) = e (algebraMap G.functions _ f) :=
    congrArg e (polynomialEquiv_base f)
  have ef (η : G.LieAlg) : e₀ (fibreFunction η) =
      e (ι _ _ (Published3.invariantDerivation ℂ G.functions η)) :=
    congrArg e (polynomialEquiv_fibre η)
  constructor
  · intro h
    refine ⟨isCanonicalBracket_of_invariant (fun f f' ↦ ?_) (fun η f ↦ ?_) fun η η' ↦ ?_,
      fun g f ↦ ?_, fun g f ↦ ?_, fun ξ ↦ ?_, fun η ↦
        ⟨-Published3.invariantDerivation ℂ G.functions η, (h.comoment_right η).trans ?_⟩⟩
    · rw [← eb, ← eb]
      exact h.bracket_base f f'
    · rw [← eb, ← eb, ← ef]
      exact h.bracket_fibre_base η f
    · rw [← ef, ← ef, ← ef]
      exact h.bracket_fibre η η'
    · rw [← eb, ← eb]
      exact h.act_left_base g f
    · rw [← eb, ← eb]
      exact h.act_right_base g f
    · obtain ⟨Φ, hΦ, -⟩ := PointDerivation.exists_adjointCoaction (k := ℂ) (H := G.functions)
      let z := (antipode ℂ (A := G.functions)).rTensor G.LieAlg (TensorProduct.comm ℂ _ _ (Φ ξ))
      refine ⟨frameEquiv ℂ G.functions z, (e₀.symm_apply_eq.1 (restrictFibre_ext fun g ↦
        (h.comoment_left g ξ).trans ?_)).trans (congrArg e (G.polynomialEquiv.symm_apply_eq.1
          (polynomialEquiv_symm_ι z)).symm)⟩
      rw [← hΦ]
      simp only [z]
      induction Φ ξ using TensorProduct.induction_on with
      | zero => simp
      | add t t' ht ht' => simp only [map_add, ht, ht']
      | tmul η f => simp [restrictFibre, pointInv]
    · rw [map_neg, map_neg, ← ef]
  · rintro ⟨⟨hb, hf, -⟩, hl, hr, hml, hmr⟩
    have inj {f f' : G.functions}
        (h : e (algebraMap G.functions _ f) = e (algebraMap G.functions _ f')) : f = f' :=
      (SymmetricAlgebra.algebraMap_inj _ _ _).1 (e.injective h)
    let j : G.functions →ₐ[ℂ] T.carrier := e.toAlgHom.comp (IsScalarTower.toAlgHom ℂ G.functions _)
    let aL : HamiltonianAction T.poisson G := T.action (.inl ())
    let aR : HamiltonianAction T.poisson G := T.action (.inr ())
    have right (η : G.LieAlg) : aR.comoment η = -e₀ (fibreFunction η) := by
      obtain ⟨v, h⟩ := hmr η
      have hv : v = -Published3.invariantDerivation ℂ G.functions η := Derivation.ext fun f ↦ by
        have h₁ := aR.bracket_comoment η (j f)
        rw [FurtherTheory.GinzburgKazhdan.formAction_of_act_eq_rightShift aR j hr] at h₁
        have h₂ := (hf v f).symm.trans
          ((congrArg (fun x ↦ T.poisson.bracket x (j f)) h).symm.trans h₁)
        rw [← map_neg, ← map_neg] at h₂
        exact neg_eq_iff_eq_neg.1 (inj h₂)
      rw [ef, ← map_neg, ← map_neg, ← hv]
      exact h
    refine FurtherTheory.GinzburgKazhdan.isCotangentTrivialization_of_comoment (fun f f' ↦ ?_)
      (fun g f ↦ ?_) (fun g η ↦ ?_) (fun g f ↦ ?_) (fun g η ↦ ?_) (fun g ξ ↦ ?_) right
    · rw [eb, eb]
      exact hb f f'
    · rw [eb, eb]
      exact hl g f
    · have h : (T.action (.inl ())).act g (-e₀ (fibreFunction η)) = -e₀ (fibreFunction η) := by
        rw [← right]
        exact T.act_comoment (.inl ()) (.inr ()) (by simp) g η
      rwa [map_neg, neg_inj] at h
    · rw [eb, eb]
      exact hr g f
    · have h := aR.comoment_adjoint g η
      rw [← HamiltonianAction.act_apply, right, right, map_neg, neg_inj] at h
      exact h
    · obtain ⟨v, h⟩ := hml ξ
      obtain ⟨z, rfl⟩ := (frameEquiv ℂ G.functions).surjective v
      have hz (f : G.functions) : frameEquiv ℂ G.functions z f = TensorProduct.lid ℂ G.functions
          ((PointDerivation.toForm ℂ G.functions ξ).rTensor _ (Coalgebra.comul f)) := by
        have h₁ := aL.bracket_comoment ξ (j f)
        rw [formAction_of_act_eq_leftShift aL j hl] at h₁
        exact inj (neg_injective ((hf _ f).symm.trans
          ((congrArg (fun x ↦ T.poisson.bracket x (j f)) h).symm.trans h₁)))
      have hg (t : G.functions ⊗[ℂ] G.LieAlg) : restrictFibre g ((ι ℂ G.LieAlg).lTensor _ t) =
          ι ℂ G.LieAlg (TensorProduct.lid ℂ _ (g.toLinearMap.rTensor _ t)) := by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | add t t' ht ht' => simp only [map_add, ht, ht']
        | tmul f η => simp [restrictFibre]
      have h' : e₀.symm ((T.action (.inl ())).comoment ξ) = (ι ℂ G.LieAlg).lTensor _ z :=
        (congrArg e₀.symm h).trans ((congrArg G.polynomialEquiv.symm (e.symm_apply_apply _)).trans
          (polynomialEquiv_symm_ι z))
      refine (congrArg (restrictFibre g) h').trans ((hg z).trans (congrArg _
        (PointDerivation.ext fun f ↦ ?_)))
      rw [toForm_frameEquiv, hz, PointDerivation.adjoint_apply, pointConjugation,
        ← rightShift_comp_leftShift, AlgHom.comp_apply,
        show pointInv (pointInv g) = g from congrArg ofConv (inv_inv (toConv g)), apply_lid]

omit [Algebra.Smooth ℂ G.functions] in
/-- **The cotangent bundle of a group is that with its canonical symplectic form**, on which the two
copies of the group act by left and right translations with moment maps linear along the fibres. -/
theorem isCotangent_iff_vectorFields
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ G)} : T.IsCotangent ↔
      ∃ e : SymmetricAlgebra G.functions (Derivation ℂ G.functions G.functions) ≃ₐ[ℂ] T.carrier,
        IsCanonicalBracket T.poisson e ∧
        (∀ (g : G.Point) f, (T.action (.inl ())).act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (leftShift (pointInv g) f))) ∧
        (∀ (g : G.Point) f, (T.action (.inr ())).act g (e (algebraMap G.functions _ f)) =
          e (algebraMap G.functions _ (rightShift g f))) ∧
        (∀ ξ : G.LieAlg, ∃ v, (T.action (.inl ())).comoment ξ = e (ι _ _ v)) ∧
        ∀ η : G.LieAlg, ∃ v, (T.action (.inr ())).comoment η = e (ι _ _ v) := by
  have := smooth_of_finiteType_of_charZero ℂ G.functions
  refine ⟨fun ⟨e, h⟩ ↦ ⟨G.polynomialEquiv.symm.trans e, isCotangentTrivialization_trans_iff.1 ?_⟩,
    fun ⟨e, h⟩ ↦ ⟨_, isCotangentTrivialization_trans_iff.2 h⟩⟩
  rwa [show G.polynomialEquiv.trans (G.polynomialEquiv.symm.trans e) = e from
    AlgEquiv.ext fun x ↦ by simp]

end HamiltonianAlgebra

end
