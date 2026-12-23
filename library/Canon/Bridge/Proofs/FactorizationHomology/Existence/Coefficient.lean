/-
Factorization homology with coefficients in a balanced braided tensor category: existence.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Coherence
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Cocone
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesAlgebra
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesSelections
import Canon.Bridge.Proofs.FactorizationHomology.Existence.Module
import Canon.Bridge.Proofs.FactorizationHomology.Families.ExtensionAgreement
import Canon.Bridge.Proofs.FactorizationHomology.Families.Pieces.PlanesProjections
import Canon.Bridge.Proofs.FactorizationHomology.Families.PlanesFusing
import Canon.Bridge.Proofs.FactorizationHomology.GluingAlgebra.Hypotheses
import Canon.Bridge.Proofs.FactorizationHomology.IntervalModule.PlanesInput

/-!
# Existence for a balanced braided tensor category

A balanced braided tensor category gives coherent data on families of planes through the cocone
of the half plane.  Their extension to all families of surfaces has a module at every proper
collar and, beside a puncture, a monodromy and the distinguished object of the filled surface.

* `coefficientPlanes`: the data on families of planes of the category;
  `hasSelections_coefficientPlanes`, `isCocontinuousMultilinear_curriedTensor`.
* `PlanesPseudo.exists_punctureModule`: existence, from data on families of planes with standard
  readings.
-/

universe w

open CategoryTheory MonoidalCategory MonoidalRightAction InfinityCat OperadicNerve

noncomputable section

namespace FactorizationHomology.Bridge

open PrTensor PrTensor.PrOp.Fam

variable {k : Type w} [Field k] {A : Pr.{w, w, w + 1} k}
  [IsLocallyFinitelyPresentable.{w} A.carrier] [MonoidalCategory A.carrier]
  [BraidedCategory A.carrier] {θ : 𝟭 A.carrier ≅ 𝟭 A.carrier}

/-- The data on families of planes of a balanced braided tensor category. -/
def coefficientPlanes (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (hθ : TensorCat.IsTwist θ) : PlanesPseudo A :=
  letI := balancedBraided hθ
  haveI := monoidalPreadditive hA
  haveI := monoidalLinear hA
  haveI := fun X : A.carrier => (tensorLeft_props hA X).choose_spec.2
  (HalfPlane.valComparison (HalfPlane.cocone (A := A.carrier) k)
    (HalfPlane.coconeOneDiscIso k HalfPlane.whole)).planesPseudo

/-- The data on families of planes of a balanced braided tensor category read selections as
selections. -/
theorem hasSelections_coefficientPlanes
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k))
    (hθ : TensorCat.IsTwist θ) : (coefficientPlanes hA hθ).HasSelections :=
  letI := balancedBraided hθ
  haveI := monoidalPreadditive hA
  haveI := monoidalLinear hA
  haveI := fun X : A.carrier => (tensorLeft_props hA X).choose_spec.2
  HalfPlane.ValComparison.hasSelections_planesPseudo _

omit [BraidedCategory A.carrier] in
/-- The tensor product of a tensor category is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_curriedTensor
    (hA : LFPCat.IsTensorCategory (⟨⟨A.carrier⟩⟩ : LFPCat.{w, w, w+1} k)) :
    IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier)) :=
  isCocontinuousMultilinear_uncurry₂ _
    (fun b => ⟨(tensorRight_props hA b).choose, (tensorRight_props hA b).choose_spec⟩)
    fun a => ⟨(tensorLeft_props hA a).choose, (tensorLeft_props hA a).choose_spec⟩

namespace PlanesPseudo

variable (V : PlanesPseudo A) (hV : V.HasSelections)
  {hcoc : IsCocontinuousMultilinear k (uncurry₂ (curriedTensor A.carrier))}
  {pick : ∀ (n : ℕ) (j : Fin n),
    (V.val n 1).obj ⟨inertHom (Disk2Op.planes.{w + 1} n) j⟩ ⟶ Hom.proj (planesPower A n) j}
  (D : V.StandardReadings hcoc θ pick) (hθ : TensorCat.IsTwist θ)

omit [IsLocallyFinitelyPresentable.{w} A.carrier] in
include hV D hθ in
/-- Data on planes with standard readings give a functor with the module of a punctured surface,
its monodromy and the distinguished object of the filled surface. -/
theorem exists_punctureModule {S₀ S : Surface.{w + 1} false} [Small.{w} S]
    {e : Surface.plane.{w + 1} false ⟶ S₀} {j : S ⟶ S₀} {c : Surface.plane.{w + 1} false ⟶ S}
    (h : Surface.IsPlaneBesidePuncture e j c) :
    ∃ (𝔽 : (Mfld2Op.{w + 1} false).1 ⟶ PrOp.{w} k) (M : Pr.{w, w, w + 1} k)
      (_ : MonoidalRightAction A.carrier M.carrier) (O : M.carrier)
      (Γ : ∀ (m : M.carrier) (a : A.carrier), m ⊙ᵣ a ≅ m ⊙ᵣ a)
      (D₀ : Pr.{w, w, w + 1} k) (OS : D₀.carrier),
      IsDiskAlgebraOf ((Disk2Op.{w + 1} false false).ι ≫ 𝔽) A θ ∧
        IsIntervalModuleOf 𝔽 c A θ M ∧ IsDistinguishedObject 𝔽 S M O ∧
        IsPunctureMonodromyOf 𝔽 e j c A M Γ ∧ IsDistinguishedObject 𝔽 S₀ D₀ OS := by
  let hP := V.hasProjections_toDiskPseudo hV
  let K := (V.toDiskAgreement hV).extend hP
  obtain ⟨ι, hK⟩ := (V.toDiskAgreement hV).exists_isInert_extend (hV := hP) pick
  exact FamPseudo.exists_punctureModule_extension hP (toDiskPseudo_isFusing V) hθ (K.planeMul D) ι
    (FamPseudo.isAlgebra_planeMul D K hK) (FamPseudo.isBalanced_planeMul D K hK) h

end PlanesPseudo

end FactorizationHomology.Bridge

end
