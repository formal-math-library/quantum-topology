import Canon.Lemmas.ClassicalLanglands.CurveBridge.CohomologyMap
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Degree
import Canon.Lemmas.ClassicalLanglands.CurveBridge.DualFibre
import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Pairing

/-!
# Serre duality by cup products on a curve

Let `N` be a line bundle on a smooth projective connected curve whose generic fibre is identified
with the differentials of the function field, its lattices with the regular forms.  The sum of the
residues is an isomorphism of the first cohomology of `N` with the constants, and the cup products
followed by evaluation and this isomorphism are perfect pairings.

## Main definitions

* `CurveBridge.cohomologyTrace`.

## Main results

* `CurveBridge.exists_isPerfPair_cupLeft`, `CurveBridge.exists_isPerfPair_cupRight`.
-/

universe w w' u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Opposite AlgebraicSet
  KaehlerDifferential Module

noncomputable section

namespace ClassicalLanglands.CurveBridge

open Scheme.Modules (sectionRes tmul tensorObj dual dualEvalTwist cohomologyModule
  cohomologyFunctor cupLeft cupRight sectionTensor tensorSection zeroClassSection)

variable {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {E N : X.Modules}
  (hE : HasFrames E) (hN : HasFrames N) (hN1 : finrank X.functionField (GenericFibre N) = 1)

/-- The product with a global section on the left and the evaluation, on generic fibres. -/
theorem fibreMap_sectionTensor (s : Γ(E, ⊤)) (v : GenericFibre (tensorObj (dual E) N)) :
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    fibreMap (sectionTensor s (tensorObj (dual E) N) ≫ dualEvalTwist E N) v =
      fibrePairing hE hN hN1 v (toFibre E ⊤ s) := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  refine fibreMap_eq _ (g := ((fibrePairing hE hN hN1).flip (toFibre E ⊤ s)).toAddMonoidHom)
    (fun U _ t ↦ ?_) v
  change fibrePairing hE hN hN1 (toFibre _ U t) (toFibre E ⊤ s) = _
  rw [← toFibre_res (le_top : U ≤ ⊤) s, fibrePairing_toFibre]
  rfl

/-- The product with a global section on the right and the evaluation, on generic fibres. -/
theorem fibreMap_tensorSection (t : Γ(tensorObj (dual E) N, ⊤)) (v : GenericFibre E) :
    haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
    fibreMap (tensorSection E t ≫ dualEvalTwist E N) v =
      fibrePairing hE hN hN1 (toFibre _ ⊤ t) v := by
  have : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  refine fibreMap_eq _ (g := (fibrePairing hE hN hN1 (toFibre _ ⊤ t)).toAddMonoidHom)
    (fun U _ s ↦ ?_) v
  change fibrePairing hE hN hN1 (toFibre _ ⊤ t) (toFibre E U s) = _
  rw [← toFibre_res (le_top : U ≤ ⊤) t, fibrePairing_toFibre]
  rfl

variable [NoetherianSpace X] {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))]
  (φ : letI := functionFieldAlgebra f; GenericFibre N ≃ₗ[X.functionField] Ω[X.functionField⁄k])
  (hφ : letI := functionFieldAlgebra f; letI := fibreModule f N; haveI := isCurveField f
    ∀ P v, v ∈ lattice f N P ↔ φ v ∈ CurveField.regularForms P)

/-- The first cohomology of the line of differentials is the constants, by residues. -/
def cohomologyTrace : cohomologyModule f N 1 ≃ₗ[k] k :=
  letI := functionFieldAlgebra f
  letI := fibreModule f N
  haveI := fibreModule_isScalarTower f N
  haveI := isCurveField f
  haveI : Nontrivial (GenericFibre N) :=
    Module.nontrivial_of_finrank_pos (R := X.functionField) (by rw [hN1]; exact one_pos)
  (cohomologyOneEquiv f hN).symm.trans
    (CurveField.residueTrace (isLatticeFamily_lattice f hN) φ hφ)

omit [CharZero k] in
/-- The class of an adele under the comparison with lattice families. -/
theorem cohomologyOneEquiv_symm_adeleClass {M : X.Modules} (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    ∀ a : CurveField.adeles (lattice f M),
      (cohomologyOneEquiv f hM).symm (adeleClass f hM a) = Submodule.Quotient.mk a := by
  intro a
  rw [LinearEquiv.symm_apply_eq]
  rfl

/-- The trace of the class of an adele is the sum of the residues. -/
theorem cohomologyTrace_adeleClass :
    letI := functionFieldAlgebra f
    letI := fibreModule f N
    haveI := isCurveField f
    ∀ a : CurveField.adeles (lattice f N),
      cohomologyTrace hN hN1 f φ hφ (adeleClass f hN a) =
        ∑ᶠ P, CurveField.placeResidue P (φ (a.1 P)) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f N
  have := fibreModule_isScalarTower f N
  have := isCurveField f
  have : Nontrivial (GenericFibre N) :=
    Module.nontrivial_of_finrank_pos (R := X.functionField) (by rw [hN1]; exact one_pos)
  intro a
  rw [cohomologyTrace, LinearEquiv.trans_apply, cohomologyOneEquiv_symm_adeleClass f hN]
  exact CurveField.residueTrace_mk _ φ hφ a

omit [NoetherianSpace X] [CharZero k] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] in
include hE hφ in
/-- The stalks of the twisted dual are the dual lattices of those of the module. -/
theorem mem_lattice_dualTwist_iff :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f (tensorObj (dual E) N)
    haveI := isCurveField f
    ∀ P v, v ∈ lattice f (tensorObj (dual E) N) P ↔ ∀ u ∈ lattice f E P,
      φ (fibrePairing hE hN hN1 v u) ∈ CurveField.regularForms P := by
  intro P v
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  refine (mem_lattice_toPlace f).trans ((mem_stalkSubgroup_iff_fibrePairing hE hN hN1).trans ?_)
  refine forall_congr' fun u ↦ imp_congr (mem_lattice_toPlace f).symm ?_
  exact (mem_lattice_toPlace f).symm.trans (hφ _ _)

omit [NoetherianSpace X] [CharZero k] [HasDerivedCategory.{w} X.Modules]
  [HasDerivedCategory.{w'} (ModuleCat.{u} (CommRingCat.of k))] in
include hE hφ in
/-- The stalks of the module are the dual lattices of those of the twisted dual. -/
theorem mem_lattice_iff_dualTwist :
    letI := functionFieldAlgebra f
    letI := fibreModule f E
    letI := fibreModule f (tensorObj (dual E) N)
    haveI := isCurveField f
    ∀ P u, u ∈ lattice f E P ↔ ∀ v ∈ lattice f (tensorObj (dual E) N) P,
      φ (fibrePairing hE hN hN1 v u) ∈ CurveField.regularForms P := by
  intro P u
  obtain ⟨x, rfl⟩ := (placeEquiv f).surjective P
  refine (mem_lattice_toPlace f).trans
    ((mem_stalkSubgroup_iff_fibrePairing_flip hE hN hN1).trans ?_)
  refine forall_congr' fun v ↦ imp_congr (mem_lattice_toPlace f).symm ?_
  exact (mem_lattice_toPlace f).symm.trans (hφ _ _)

include hE in
/-- **Cup products from sections of a vector bundle are a perfect pairing.** -/
theorem exists_isPerfPair_cupLeft :
    ∃ B : cohomologyModule f E 0 →ₗ[k] cohomologyModule f (tensorObj (dual E) N) 1 →ₗ[k] k,
      B.IsPerfPair ∧ ∀ a b, B a b = cohomologyTrace hN hN1 f φ hφ
        ((cohomologyFunctor f 1).map (dualEvalTwist E N)
          (cupLeft f a (tensorObj (dual E) N) 1 b)) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  let _ := fibreModule f (tensorObj (dual E) N)
  have := fibreModule_isScalarTower f E
  have := fibreModule_isScalarTower f (tensorObj (dual E) N)
  have := isCurveField f
  have hW := hasFrames_dualTwist hE hN hN1
  let β := ((fibrePairing hE hN hN1).compr₂ φ.toLinearMap).flip
  have hβ : Function.Bijective β := by
    refine (?_ : Function.Bijective ((fun g ↦ φ.toLinearMap.comp g) ∘ (fibrePairing hE hN hN1).flip))
    exact (LinearEquiv.congrRight φ).bijective.comp (bijective_flip_fibrePairing hE hN hN1)
  let p := CurveField.sectionsPairing (isLatticeFamily_lattice f hW) β
    (mem_lattice_iff_dualTwist hE hN hN1 f φ hφ)
  have hp : p.IsPerfPair := CurveField.isPerfPair_sectionsPairing _ hβ _
  refine ⟨p.compl₁₂
      ((Scheme.Modules.cohomologyZeroEquiv f E).symm.trans (sectionsEquiv f hE)).toLinearMap
      (cohomologyOneEquiv f hW).symm.toLinearMap,
    LinearMap.IsPerfPair.compl₁₂ p _ _, fun a b ↦ ?_⟩
  obtain ⟨c, rfl⟩ := surjective_adeleClass f hW b
  change p _ ((cohomologyOneEquiv f hW).symm (adeleClass f hW c)) = _
  rw [cohomologyOneEquiv_symm_adeleClass f hW c]
  refine (CurveField.sectionsPairing_mk _ _ _ _ c).trans ?_
  refine Eq.trans ?_ (congrArg (cohomologyTrace hN hN1 f φ hφ)
    ((cohomologyFunctor_map_adeleClass (sectionTensor (zeroClassSection f a) _ ≫
      dualEvalTwist E N) f hW hN c).symm.trans
      (ConcreteCategory.congr_hom ((cohomologyFunctor f 1).map_comp _ _) _)))
  rw [cohomologyTrace_adeleClass]
  refine finsum_congr fun P ↦ congrArg (fun v ↦ CurveField.placeResidue P (φ v)) ?_
  exact (fibreMap_sectionTensor hE hN hN1 (zeroClassSection f a) (c.1 P)).symm

include hE in
/-- **Cup products with sections of the twisted dual are a perfect pairing.** -/
theorem exists_isPerfPair_cupRight :
    ∃ B : cohomologyModule f E 1 →ₗ[k] cohomologyModule f (tensorObj (dual E) N) 0 →ₗ[k] k,
      B.IsPerfPair ∧ ∀ a b, B a b = cohomologyTrace hN hN1 f φ hφ
        ((cohomologyFunctor f 1).map (dualEvalTwist E N) (cupRight f E b 1 a)) := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f E
  let _ := fibreModule f (tensorObj (dual E) N)
  have := fibreModule_isScalarTower f E
  have := fibreModule_isScalarTower f (tensorObj (dual E) N)
  have := isCurveField f
  have hW := hasFrames_dualTwist hE hN hN1
  let β := (fibrePairing hE hN hN1).compr₂ φ.toLinearMap
  have hβ : Function.Bijective β :=
    (LinearEquiv.congrRight φ).bijective.comp (bijective_fibrePairing hE hN hN1)
  let p := CurveField.sectionsPairing (isLatticeFamily_lattice f hE) β
    (mem_lattice_dualTwist_iff hE hN hN1 f φ hφ)
  have hp : p.IsPerfPair := CurveField.isPerfPair_sectionsPairing _ hβ _
  refine ⟨p.flip.compl₁₂ (cohomologyOneEquiv f hE).symm.toLinearMap
      ((Scheme.Modules.cohomologyZeroEquiv f (tensorObj (dual E) N)).symm.trans
        (sectionsEquiv f hW)).toLinearMap,
    LinearMap.IsPerfPair.compl₁₂ p.flip _ _, fun a b ↦ ?_⟩
  obtain ⟨c, rfl⟩ := surjective_adeleClass f hE a
  change p _ ((cohomologyOneEquiv f hE).symm (adeleClass f hE c)) = _
  rw [cohomologyOneEquiv_symm_adeleClass f hE c]
  refine (CurveField.sectionsPairing_mk _ _ _ _ c).trans ?_
  refine Eq.trans ?_ (congrArg (cohomologyTrace hN hN1 f φ hφ)
    ((cohomologyFunctor_map_adeleClass (tensorSection E (zeroClassSection f b) ≫
      dualEvalTwist E N) f hE hN c).symm.trans
      (ConcreteCategory.congr_hom ((cohomologyFunctor f 1).map_comp _ _) _)))
  rw [cohomologyTrace_adeleClass]
  refine finsum_congr fun P ↦ congrArg (fun v ↦ CurveField.placeResidue P (φ v)) ?_
  exact (fibreMap_tensorSection hE hN hN1 (zeroClassSection f b) (c.1 P)).symm

end ClassicalLanglands.CurveBridge

end
