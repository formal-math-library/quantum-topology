/-
Tests of the cotangent bundle of a group.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Cotangent
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentExistence
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SlTwoLie
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.UnitRight
import Canon.Lemmas.Hamiltonian.Constructions
import Canon.Lemmas.Hamiltonian.Plane
import Canon.Lemmas.Hamiltonian.PlaneGroup
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Tests of the cotangent bundle

The cotangent bundle `T*𝔾_m = 𝔾_m × ℂ` exists; in it the fibre coordinate differentiates the
character `χ` by `{η, χ} = -η(χ) χ`, the left copy scales `χ` by `t⁻¹` and the right copy by `t`,
the two comoment maps are `ξ` and `-η`, and the Hamiltonian algebra of a point is not a cotangent
bundle.  The cotangent bundle exists for a finite group that is not commutative, and in that of
the plane `𝔾_a²` the two coordinates commute.  On every cotangent bundle both copies of the group
act freely.  The cotangent bundle is the identity of the composition by Hamiltonian reduction, on
both sides.
-/

noncomputable section

open Coalgebra TensorProduct HopfAlgebra ComplexAlgebraicGroup HamiltonianWitness

namespace HamiltonianAlgebra.CotangentSanity

/-- The functions on `𝔾_m` are smooth over `ℂ`. -/
theorem smooth_multiplicativeGroup : Algebra.Smooth ℂ multiplicativeGroup.functions := by
  have : IsLocalization.Away (Polynomial.X : Polynomial ℂ) (LaurentPolynomial ℂ) :=
    LaurentPolynomial.isLocalization
  have : Algebra.Smooth (Polynomial ℂ) (LaurentPolynomial ℂ) :=
    Algebra.Smooth.of_isLocalization_Away (Polynomial.X : Polynomial ℂ)
  have : IsScalarTower ℂ (Polynomial ℂ) (LaurentPolynomial ℂ) :=
    IsScalarTower.of_algebraMap_eq fun r ↦ by
      simp [LaurentPolynomial.algebraMap_eq_toLaurent]
  exact Algebra.Smooth.comp ℂ (Polynomial ℂ) (LaurentPolynomial ℂ)

/-- The cotangent bundle of a smooth group exists. -/
theorem exists_isCotangent_of_smooth (G : ComplexAlgebraicGroup) [Algebra.Smooth ℂ G.functions] :
    ∃ T, IsCotangent (G := G) T := by
  obtain ⟨P, hbb, hfb, hff⟩ := exists_cotangentPoisson G
  obtain ⟨r, hrb, hrf, hrμ⟩ := exists_rightAction hbb hfb hff
  obtain ⟨l, hlb, hlf, hlμ, hlinv⟩ := exists_leftAction hbb hfb hff r hrb hrf hrμ
  have hcomm : ∀ g g', (l.act g).comp (r.act g') = (r.act g').comp (l.act g) := fun g g' ↦ by
    refine AlgHom.ext_of_adjoin_eq_top adjoin_cotangentFunctions ?_
    rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
    · simp only [AlgHom.comp_apply, hrb, hlb]
      rw [← AlgHom.comp_apply (leftShift _), ← rightShift_comp_leftShift, AlgHom.comp_apply]
    · simp only [AlgHom.comp_apply, hrf, hlf]
  have hrinv : ∀ g η, l.act g (r.comoment η) = r.comoment η := fun g η ↦ by
    rw [hrμ, map_neg, hlf]
  let T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G)) :=
    { carrier := G.CotangentFunctions
      poisson := P
      action := fun i ↦ match i with
        | .inl _ => l
        | .inr _ => r
      act_comm := fun i j hij ↦ match i, j, hij with
        | .inl _, .inr _, _ => fun g g' x ↦ DFunLike.congr_fun (hcomm g g') x
        | .inr _, .inl _, _ => fun g g' x ↦ (DFunLike.congr_fun (hcomm g' g) x).symm
        | .inl _, .inl _, h => absurd rfl h
        | .inr _, .inr _, h => absurd rfl h
      act_comoment := fun i j hij ↦ match i, j, hij with
        | .inl _, .inr _, _ => hrinv
        | .inr _, .inl _, _ => hlinv
        | .inl _, .inl _, h => absurd rfl h
        | .inr _, .inr _, h => absurd rfl h }
  exact ⟨T, AlgEquiv.refl,
    { bracket_base := hbb
      bracket_fibre_base := hfb
      bracket_fibre := hff
      act_left_base := hlb
      act_left_fibre := hlf
      act_right_base := hrb
      act_right_fibre := hrf
      comoment_left := hlμ
      comoment_right := hrμ }⟩

/-- `T*𝔾_m` exists. -/
theorem exists_isCotangent_multiplicativeGroup :
    ∃ T, IsCotangent (G := multiplicativeGroup) T :=
  haveI := smooth_multiplicativeGroup
  exists_isCotangent_of_smooth _

open WithConv in
/-- Both copies of the group act freely: only the neutral point fixes every function. -/
theorem eq_unitPoint_of_act {G : ComplexAlgebraicGroup}
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier} (h : T.IsCotangentTrivialization e) (g : G.Point) :
    ((∀ x, (T.action (.inl ())).act g x = x) → g = unitPoint) ∧
      ((∀ x, (T.action (.inr ())).act g x = x) → g = unitPoint) := by
  have key : ∀ f f' : G.functions, e (baseFunction f) = e (baseFunction f') → f = f' :=
    fun f f' hf ↦ by
    have h1 := congrArg (fun x ↦ TensorProduct.rid ℂ G.functions
      (((SymmetricAlgebra.algebraMapInv (R := ℂ) (M := G.LieAlg)).toLinearMap).lTensor
        G.functions x)) (e.injective hf)
    simpa using h1
  constructor <;> intro hg
  · have h1 : pointInv g = unitPoint := AlgHom.ext fun f ↦ by
      have := congrArg unitPoint (key _ _ ((h.act_left_base g f).symm.trans (hg _)))
      rwa [apply_leftShift, toConv_unitPoint, mul_one] at this
    have h2 : (toConv g)⁻¹ = 1 := (toConv_pointInv g).symm.trans (congrArg toConv h1)
    exact congrArg ofConv (inv_eq_one.1 h2)
  · refine AlgHom.ext fun f ↦ ?_
    have := congrArg unitPoint (key _ _ ((h.act_right_base g f).symm.trans (hg _)))
    rwa [apply_rightShift, toConv_unitPoint, one_mul] at this

/-- The comoment map of the right copy determines the bracket of linear functions on the fibres and
both actions on them: these three conditions on a trivialisation follow from the others. -/
theorem isCotangentTrivialization_of_comoment {G : ComplexAlgebraicGroup}
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))}
    {e : G.CotangentFunctions ≃ₐ[ℂ] T.carrier}
    (hbb : ∀ f f', T.poisson.bracket (e (baseFunction f)) (e (baseFunction f')) = 0)
    (hfb : ∀ η f, T.poisson.bracket (e (fibreFunction η)) (e (baseFunction f)) =
      -e (baseFunction (TensorProduct.rid ℂ G.functions
        ((PointDerivation.toForm ℂ G.functions η).lTensor G.functions (comul f)))))
    (hl : ∀ (g : G.Point) f, (T.action (.inl ())).act g (e (baseFunction f)) =
      e (baseFunction (leftShift (pointInv g) f)))
    (hr : ∀ (g : G.Point) f, (T.action (.inr ())).act g (e (baseFunction f)) =
      e (baseFunction (rightShift g f)))
    (hμl : ∀ (g : G.Point) (ξ : G.LieAlg),
      restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ)) =
        SymmetricAlgebra.ι ℂ G.LieAlg (PointDerivation.adjoint (pointInv g) ξ))
    (hμr : ∀ η : G.LieAlg, (T.action (.inr ())).comoment η = -e (fibreFunction η)) :
    T.IsCotangentTrivialization e := by
  have hμ : ∀ η : G.LieAlg, e (fibreFunction η) = -(T.action (.inr ())).comoment η := fun η ↦ by
    rw [hμr, neg_neg]
  refine ⟨hbb, hfb, fun η η' ↦ ?_, hl, fun g η ↦ ?_, hr, fun g η ↦ ?_, hμl, hμr⟩
  · rw [hμ, hμ, hμ, neg_neg, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact ((T.action (.inr ())).comoment_lie η η').symm
  · rw [hμ, map_neg]
    exact congrArg _ (T.act_comoment (.inl ()) (.inr ()) Sum.inl_ne_inr g η)
  · rw [hμ, hμ, map_neg]
    exact congrArg _ (((T.action (.inr ())).act_apply g _).trans
      ((T.action (.inr ())).comoment_adjoint g η))

variable {T : HamiltonianAlgebra
    (Sum.elim (fun _ : Unit ↦ multiplicativeGroup) (fun _ : Unit ↦ multiplicativeGroup))}
  {e : multiplicativeGroup.CotangentFunctions ≃ₐ[ℂ] T.carrier}

/-- The bracket of `η` with the character `χ` is `-η(χ) χ`. -/
theorem bracket_fibre_character (h : T.IsCotangentTrivialization e)
    (η : multiplicativeGroup.LieAlg) :
    T.poisson.bracket (e (fibreFunction η)) (e (baseFunction (character 1))) =
      -(PointDerivation.toForm ℂ _ η (character 1) • e (baseFunction (character 1))) := by
  rw [h.bracket_fibre_base, comul_character, LinearMap.lTensor_tmul, TensorProduct.rid_tmul,
    baseFunction, ← smul_tmul', map_smul]

/-- The point `t` of the left copy scales `χ` by `t⁻¹`. -/
theorem act_left_character (h : T.IsCotangentTrivialization e) (t : ℂˣ) :
    (T.action (.inl ())).act (point t) (e (baseFunction (character 1))) =
      ((t⁻¹ : ℂˣ) : ℂ) • e (baseFunction (character 1)) := by
  have hi : pointInv (point t) (character 1) = ((t⁻¹ : ℂˣ) : ℂ) := by
    have h1 : pointInv (point t) (character 1) * point t (character 1) = 1 := by
      rw [pointInv, AlgHom.comp_apply, ← map_mul]
      have := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℂ) (character 1)
      rw [comul_character, LinearMap.rTensor_tmul, LinearMap.mul'_apply, counit_character,
        map_one] at this
      exact (congrArg _ this).trans (map_one _)
    rw [point_character, zpow_one] at h1
    rw [Units.val_inv_eq_inv_val]
    exact eq_inv_of_mul_eq_one_left h1
  rw [h.act_left_base, baseFunction, baseFunction, ← map_smul, smul_tmul', ← hi]
  congr 2
  simp [leftShift, comul_character]

/-- The point `t` of the right copy scales `χ` by `t`. -/
theorem act_right_character (h : T.IsCotangentTrivialization e) (t : ℂˣ) :
    (T.action (.inr ())).act (point t) (e (baseFunction (character 1))) =
      (t : ℂ) • e (baseFunction (character 1)) := by
  rw [h.act_right_base, baseFunction, baseFunction, ← map_smul, smul_tmul']
  congr 2
  simp [rightShift, comul_character, point_character]

/-- On every fibre the comoment map of the left copy is `ξ`, that of the right copy `-η`. -/
theorem comoment_multiplicativeGroup (h : T.IsCotangentTrivialization e)
    (g : multiplicativeGroup.Point) (ξ : multiplicativeGroup.LieAlg) :
    restrictFibre g (e.symm ((T.action (.inl ())).comoment ξ)) = SymmetricAlgebra.ι ℂ _ ξ ∧
      restrictFibre g (e.symm ((T.action (.inr ())).comoment ξ)) =
        -SymmetricAlgebra.ι ℂ _ ξ := by
  refine ⟨?_, ?_⟩
  · rw [h.comoment_left, HamiltonianWitness.adjoint_eq]
  · rw [h.comoment_right, map_neg, AlgEquiv.symm_apply_apply, map_neg]
    simp [restrictFibre]

/-- The Hamiltonian algebra of a point is not a cotangent bundle of `𝔾_m`. -/
theorem not_isCotangent_onePoint :
    ¬ (onePoint (Sum.elim (fun _ : Unit ↦ multiplicativeGroup)
      (fun _ : Unit ↦ multiplicativeGroup))).IsCotangent := by
  rintro ⟨e, h⟩
  have h1 := bracket_fibre_character h (tangent 1)
  rw [toForm_tangent, one_smul] at h1
  have h0 : e (baseFunction (character 1)) = 0 :=
    neg_eq_zero.1 (h1.symm.trans (by
      simp [onePoint, HamiltonianWitness.trivial, PoissonPlane.zeroBracket]
      rfl))
  have h2 := congrArg (fun x => restrictFibre (point 1) x)
    ((map_eq_zero_iff e e.injective).1 h0)
  simp [restrictFibre, point_character] at h2

/-- `𝔾_m × ℂ` with the zero bracket and trivial actions is not a cotangent bundle, although its
ring of functions is that of `T*𝔾_m`. -/
theorem not_isCotangent_zeroBracket :
    ¬ (trivial (Sum.elim (fun _ : Unit ↦ multiplicativeGroup) (fun _ : Unit ↦ multiplicativeGroup))
      (PoissonPlane.zeroBracket ℂ multiplicativeGroup.CotangentFunctions)).IsCotangent := by
  rintro ⟨e, h⟩
  have h1 := bracket_fibre_character h (tangent 1)
  rw [toForm_tangent, one_smul] at h1
  have h0 : e (baseFunction (character 1)) = 0 :=
    neg_eq_zero.1 (h1.symm.trans (by
      simp [HamiltonianWitness.trivial, PoissonPlane.zeroBracket]
      rfl))
  have h2 := congrArg (fun x => restrictFibre (point 1) x)
    ((map_eq_zero_iff e e.injective).1 h0)
  simp [restrictFibre, point_character] at h2

/-- The cotangent bundle of the symmetric group on three letters, a group that is not
commutative, exists. -/
theorem exists_isCotangent_symmetricGroup :
    ∃ T, IsCotangent (G := constantGroup (Equiv.Perm (Fin 3))) T :=
  haveI := smooth_constantGroup (Equiv.Perm (Fin 3))
  exists_isCotangent_of_smooth _

/-- The cotangent bundle of `SL₂` exists: the bracket of the fibre coordinates fits the comoment
maps of a group whose Lie algebra is not commutative. -/
theorem exists_isCotangent_specialLinearTwo :
    ∃ T, IsCotangent (G := specialLinear 2) T :=
  haveI : Algebra.Smooth ℂ (specialLinear 2).functions := SpecialLinearFunctions.smooth
  exists_isCotangent_of_smooth _

/-- `T*𝔾_a²` exists, and in every trivialisation its two coordinates on the group commute. -/
theorem vectorPlane_coordinates_commute :
    (∃ T, IsCotangent (G := vectorPlane) T) ∧
      ∀ (T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ vectorPlane) (fun _ : Unit ↦ vectorPlane)))
        (e : vectorPlane.CotangentFunctions ≃ₐ[ℂ] T.carrier), T.IsCotangentTrivialization e →
        T.poisson.bracket (e (baseFunction firstCoordinate))
          (e (baseFunction secondCoordinate)) = 0 :=
  haveI := smooth_vectorPlane
  ⟨exists_isCotangent_of_smooth _, fun _ _ h ↦ h.bracket_base _ _⟩

/-- The cotangent bundle `T*G` of a smooth group is the identity of composition: the Hamiltonian
reduction of `T*G × X` by the middle copy of `G` is `X`, and that of `Y × T*G` is `Y`. -/
theorem isComposite_cotangent {G H : ComplexAlgebraicGroup} [Algebra.Smooth ℂ G.functions]
    {T : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ G))} (hT : T.IsCotangent)
    (X : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) (fun _ : Unit ↦ H)))
    (Y : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ H) (fun _ : Unit ↦ G))) :
    IsComposite T X X ∧ IsComposite Y T Y :=
  ⟨isComposite_cotangent_left T hT X, isComposite_cotangent_right Y T hT⟩

end HamiltonianAlgebra.CotangentSanity

end
