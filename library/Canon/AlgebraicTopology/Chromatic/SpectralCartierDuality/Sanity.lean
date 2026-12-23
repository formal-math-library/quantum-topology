import Canon.AlgebraicTopology.Chromatic.SpectralCartierDuality
import Canon.Lemmas.ComplementaryLemmas.CartierDuality.Corepresented
import Canon.Lemmas.ComplementaryLemmas.CochainAlgebras.ForgetLimits
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesUniqueness

/-!
# Tests for chains and cochains with coefficients in an `E∞`-ring

Chains and cochains exist over every `E∞`-ring and are unique up to natural equivalence. The module
underlying the cochains of `X` is the limit over `X` of the constant diagram at `E`. Maps from an
algebra to the cochains of `X` are maps from `X` to a mapping space. A functor that lies over
`ESpec⁺(X)` is a finite flat group scheme only if the cochains of `X` are finite flat.
-/

namespace AlgebraicGeometry.Spectral.CochainAlgebras

universe w

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial
  SSet InfinityCat ComplementaryLemmas.CartierDuality ComplementaryLemmas.CochainAlgebras
  FurtherNotions.MappingSpectrum FoundationalLemmas.SigmaInfinity

/-- **There are chains and cochains with coefficients in every `E∞`-ring.** -/
theorem nonempty_cochainAlgebras (C : AlgebrasOver.{w}) : Nonempty (CochainAlgebras C) := by
  obtain ⟨⟨hU, hV⟩, -⟩ := C.isModuleCategory.1.1
  obtain ⟨c, η, hη⟩ := exists_isUnitTransformation_mapsInto (D := C.algebras)
    (hasSmallLimits_commutativeAlgebras C.modules.isSymmetricMonoidal hV.hasSmallLimits)
    C.isClassified_mapping C.base
  obtain ⟨F, -, hF, -⟩ := exists_isColimitExtensionOfPoint hV.1
    (hasSmallFillers_of_locallySmall hV.2.1)
    ((commutativeAlgebraForget C.modules.proj).app _ C.base)
  exact ⟨⟨c, η, hη, F, hF⟩⟩

variable {C : AlgebrasOver.{w}} (Ch Ch' : CochainAlgebras C)

/-- The functor `X ↦ C*(X;E)` from spaces to the opposite of `CAlg_E`. -/
noncomputable abbrev cochainsOp : C.spaces ⟶ C.algebras.op :=
  opFunctorCompOpFunctorIso.inv.app C.spaces ≫ opFunctor.map Ch.cochains

/-- The functor `X ↦ C*(X;E)` is left adjoint to `A ↦ Map(A, E)`. -/
theorem isLeftAdjoint_cochainsOp : InfinityCat.IsLeftAdjoint Ch.cochainsOp (mapsToBase C) :=
  ⟨_, Ch.isUnitTransformation⟩

/-- **The cochain functor is unique up to natural equivalence.** -/
theorem areNaturallyEquivalent_cochains : AreNaturallyEquivalent Ch.cochains Ch'.cochains := by
  have : Quasicategory C.algebras.op := JoyalHorn.quasicategory_op
  exact (areNaturallyEquivalent_of_isLeftAdjoint Ch'.isLeftAdjoint_cochainsOp
    Ch.isLeftAdjoint_cochainsOp).op.comp_right (opFunctorCompOpFunctorIso.hom.app C.algebras)

/-- **The chain functor is unique up to natural equivalence.** -/
theorem areNaturallyEquivalent_chains : AreNaturallyEquivalent Ch.chains Ch'.chains := by
  obtain ⟨⟨hU, hV⟩, -⟩ := C.isModuleCategory.1.1
  obtain ⟨F, R, hF, hR, -⟩ := exists_isColimitExtensionOfPoint hV.1
    (hasSmallFillers_of_locallySmall hV.2.1)
    ((commutativeAlgebraForget C.modules.proj).app _ C.base)
  have h (Ch : CochainAlgebras C) : AreNaturallyEquivalent F Ch.chains :=
    areNaturallyEquivalent_of_vertexIso_point hR Ch.isColimitExtension_chains.1
      ⟨Ch.isColimitExtension_chains.2.some ≪≫ hF.2.some.symm⟩
  exact (h Ch).symm.trans (h Ch')

/-- The cochains of a colimit of spaces are the limit of the cochains, and those of the point are
`E`. -/
theorem isColimitExtensionOfPoint_cochainsOp :
    IsColimitExtensionOfPoint Ch.cochainsOp (opObjEquiv.symm C.base) :=
  isColimitExtensionOfPoint_of_isLeftAdjoint C.isClassified_mapping Ch.isLeftAdjoint_cochainsOp

/-- **The module underlying the cochains of `X` is the limit over `X` of the constant diagram at
`E`.** -/
theorem isColimitExtensionOfPoint_underlying :
    IsColimitExtensionOfPoint
      (Ch.cochainsOp ≫ opFunctor.map (commutativeAlgebraForget C.modules.proj))
      (opObjEquiv.symm ((commutativeAlgebraForget C.modules.proj).app _ C.base)) :=
  isColimitExtensionOfPoint_forget C.modules.isSymmetricMonoidal
    C.isModuleCategory.1.1.1.2.hasSmallLimits C.isClassified_mapping Ch.isLeftAdjoint_cochainsOp

/-- The cochains of the point are `E`. -/
theorem vertexIso_cochainsObj_point :
    VertexIso C.algebras (Ch.cochainsObj kanComplexNerve.point.{w}) C.base :=
  vertexIso_op_iff.1 (Ch.isColimitExtensionOfPoint_cochainsOp.2.map Iso.symm)

/-- The chains of the empty space are zero. -/
theorem isZeroVertex_chains {X : C.spaces _⦋0⦌} (hX : IsHomInitial C.spaces X) :
    IsZeroVertex _ (Ch.chains.app _ X) := by
  have hS := C.isModuleCategory.1.2
  have := hS.quasicategory
  exact isZeroVertex_of_isStronglyInitial hS.exists_zero (isStronglyInitial_of_isHomInitial
    (isHomInitial_app_of_preservesSmallColimits Ch.isColimitExtension_chains.1 hX))

/-- Homotopy classes of maps `A → C*(X;E)` are homotopy classes of maps `X → Map(A, E)`. -/
theorem bijective_unit (X : C.spaces _⦋0⦌) (A : C.algebras _⦋0⦌) :
    Function.Bijective fun f : hoObj (opObjEquiv.symm (Ch.cochainsObj X)) ⟶
        hoObj (opObjEquiv.symm A) =>
      Ch.unit X ≫ (Truncated.mapHomotopyCategory ((truncation 2).map (mapsToBase C))).map f := by
  have : Quasicategory C.algebras.op := JoyalHorn.quasicategory_op
  obtain ⟨e, he, h⟩ := Ch.isUnitTransformation.2.2 X
  obtain rfl : e = MapEdge.component Ch.unitTransformation Ch.isUnitTransformation.1
    Ch.isUnitTransformation.2.1 X := Edge.ext he
  exact IsUniversalArrow.bijective_homMk (E := C.spaces) (G := mapsToBase C) h _

/-- If `C*(X;E)` is finite flat, a functor to connective spectra with underlying functor `ESpec⁺(X)`
is a finite flat group scheme. -/
theorem isFiniteFlatGroupScheme_iff_of_espec {X : C.spaces _⦋0⦌} {G : C.functors _⦋0⦌}
    (e : hoObj (C.omegaInfinityComp G) ≅ hoObj (Ch.espec X)) :
    C.IsFiniteFlatGroupScheme G ↔ C.IsFiniteFlat (Ch.cochainsObj X) :=
  ⟨fun ⟨_, hB, ⟨e'⟩⟩ => isFiniteFlat_of_vertexIso
    (vertexIso_corepresented_iff.1 ⟨e'.symm ≪≫ e⟩) hB, fun h => ⟨_, h, ⟨e⟩⟩⟩

/-- `ESpec⁺(pt)` is the functor corepresented by `E`. -/
theorem vertexIso_espec_point :
    VertexIso _ (Ch.espec kanComplexNerve.point.{w}) (C.corepresented C.base) :=
  vertexIso_corepresented_iff.2 Ch.vertexIso_cochainsObj_point

end AlgebraicGeometry.Spectral.CochainAlgebras
