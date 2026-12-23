# Material adapted from Mathlib

174 files of this library contain material adapted from 110 files of
[Mathlib](https://github.com/leanprover-community/mathlib4). They are listed below under the Mathlib file they draw on,
with its copyright line. Paths are inside `library/`.

Each Mathlib notice continues: "All rights reserved. Released under Apache 2.0 license as described in the file
LICENSE." That file is `third_party/mathlib/LICENSE`.

The files were found by comparing the library's code with Mathlib's, token by token. Pairs that share at least 48 tokens
in runs of 24 or more were kept. An AI reader then set aside overlaps that Mathlib's interface forces. Short or renamed
adaptations may have been missed.

### `Mathlib/Algebra/Azumaya/Matrix.lean`

Copyright (c) 2025 Yunzhou Xie. Authors: Yunzhou Xie, Jujian Zhang

- `Canon/RingTheory/Azumaya/Basic/Sanity.lean`: `psiInvQ`, `psiInvQ_comp`, `comp_psiInvQ`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Category/AlgCat/Basic.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/Algebra/Category/LieAlgCat/Basic.lean`: `hom_comp`, `hom_ofHom`, `ofHom_hom`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Category/BialgCat/Monoidal.lean`

Copyright (c) 2024 Amelia Livingston. Authors: Amelia Livingston

- `Canon/RingTheory/Bialgebra/RepresentationCategory.lean`: `forgetInducingData`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/HopfAlgebra/Reconstruction.lean`: `inducingFunctorData`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Category/ModuleCat/Adjunctions.lean`

Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison, Johan Commelin

- `Canon/Lemmas/RibbonGraph/Surface/FreeLift.lean`: `freeLift`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Category/ModuleCat/Basic.lean`

Copyright (c) 2019 Robert A. Spencer. Authors: Robert A. Spencer, Markus Himmel

- `Canon/QT/Witnesses/CategoryTheory/Monoidal/Fusion/Multi/Basic.lean`: Adapted from Mathlib, with changes.
- `Canon/RepresentationTheory/Categorification/KLR/BoxProd/Additive.lean`: Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Category/ModuleCat/Presheaf/Pullback.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/GeometricCanonicalBasis/ModulePullback.lean`: `pullbackObjIsDefined_free`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughInjectives.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/CategoryTheory/Abelian/ExtAdjunction.lean`: `subsingleton_ext_leftAdjoint`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/DerivedCategory/Ext/EnoughProjectives.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/FloerLinks/Webster/Moves/ExtOrthogonal.lean`: `isExtOrthogonal_iff_of_adjunction`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/HomotopyCategory/Pretriangulated.lean`

Copyright (c) 2023 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/Algebra/Homology/SquareRotation.lean`: `lift_shift_eq_rotate_map`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/HomotopyCofiber.lean`

Copyright (c) 2023 Joël Riou. Authors: Joël Riou

- `Canon/Algebra/Homology/MappingCylinder.lean`: `πCompιTargetHomotopy`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/SpectralObject/Basic.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/StatementNotions/WebsterWilliamson/FiltrationPages.lean`: `δ_naturality`, `δ_δ`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/SpectralObject/HasSpectralSequence.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou

- `Canon/StatementNotions/WebsterWilliamson/FiltrationSpectralSequence.lean`: `coreE₁`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/SpectralObject/Page.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/StatementNotions/WebsterWilliamson/SpectralMaps.lean`: Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Homology/SpectralObject/SpectralSequence.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/StatementNotions/WebsterWilliamson/SpectralMaps.lean`: `pageHom_eq`, `pageHom_d`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/Basis/Base.lean`

Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/Lie/BasisRootBase.lean`: `isRootBase`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Lie/Sp4Roots.lean`: `e_mem_rootSpace`, `f_mem_rootSpace`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/Basis/Basic.lean`

Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/FurtherTheory/DualPoissonGroup/FiniteType.lean`: `lie_cartan_mem`, `lie_simple_mem`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Lie/RationalForm/Triangular.lean`: `lie_mem_lieSpan_of_mem_span_h`, `lie_e_mem_span_h_sup_lieSpan_f`, `lie_mem_triangular`, `ratForm_le_triangular`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/Basis/Prod.lean`

Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/Lie/Split/Weight.lean`: `graphBasis`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/CartanExists.lean`

Copyright (c) 2024 Johan Commelin. Authors: Johan Commelin

- `Canon/Lemmas/FurtherTheory/GinzburgKazhdan/Normal/RegularElement.lean`: `isCartanSubalgebra_engel_of_isRegular`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/Sl2.lean`

Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/Algebra/Lie/Sl2Eigenvector.lean`: `lie_h_pow_toEnd_f_of_lie_h`, `lie_e_pow_succ_toEnd_f_of_lie_h`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Gauge/Su2Triple.lean`: `IsSl2Triple.exists_int_of_lie_eq_smul`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Lie/WeightDecomposition.lean`: `exists_int_of_lie_h_eq_smul`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Lie/Weights/Killing.lean`

Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/ClassicalLanglands/NilpotentCone/SemisimplePart.lean`: `exists_isSemisimple_lie_eq_smul`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/LieSuper/Kac/CartanExists.lean`: `isSemisimple_bracket_of_mem_cartan`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/Module/GradedModule.lean`

Copyright (c) 2022 Jujian Zhang. Authors: Jujian Zhang

- `Canon/Algebra/Module/GradedModule/Basic.lean`: `gsmulHom`, `smulAddMonoidHom`, `instSMulDirectSum`. Adapted from Mathlib, with changes.

### `Mathlib/Algebra/MvPolynomial/PDeriv.lean`

Copyright (c) 2017 Johannes Hölzl. Authors: Shing Tak Lam, Yury Kudryashov

- `Canon/Lemmas/Algebra/PolynomialDiffOperator.lean`: `pderiv_pderiv_swap`, `pderiv_rename_apply`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicGeometry/Group/Abelian.lean`

Copyright (c) 2026 Andrew Yang. Authors: Andrew Yang, Christian Merten

- `Canon/Lemmas/FurtherNotions/AbelianVariety/Rigidity.lean`: `eq_lift_comp_of_isAlgClosed`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicGeometry/Modules/Tilde.lean`

Copyright (c) 2024 Weihong Xu. Authors: Kevin Buzzard, Johan Commelin, Amelia Livingston, Sophie Morel, Jujian Zhang, Weihong Xu, Andrew Yang, Brian Nugent

- `Canon/Lemmas/ClassicalLanglands/Coherent/Approximation/FinitePresentation.lean`: Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicGeometry/Morphisms/FlatDescent.lean`

Copyright (c) 2025 Christian Merten. Authors: Christian Merten

- `Canon/Lemmas/MainEquivalence/Torsors/ClosedInduced.lean`: `descendsAlong_isClosedImmersion_surjective_inf_flat_inf_quasicompact`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicGeometry/Morphisms/FlatRank.lean`

Copyright (c) 2025 Christian Merten. Authors: Christian Merten

- `Canon/Lemmas/ComplementaryLemmas/EtalePush/ConstantRank.lean`: `locallyOfFinitePresentation_of_finrank_eq`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicGeometry/Restrict.lean`

Copyright (c) 2021 Andrew Yang. Authors: Andrew Yang

- `Canon/Lemmas/ClassicalLanglands/SquareRoot/PullbackSections.lean`: Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/AlternatingFaceMapComplex.lean`

Copyright (c) 2021 Joël Riou. Authors: Joël Riou, Adam Topaz, Johan Commelin

- `Canon/AlgebraicTopology/SimplicialSpace/SemiSegal.lean`: `alternatingFaceMapComplex`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/ChainFactorization/DerivedExtension/Totalisation.lean`: `sum_face_face`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/SphereFundamentalCycle.lean`: Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/SphereFundamentalCycle/Core.lean`: `singularChainBoundary_singularChainBoundary`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/StableMappingClass/Closing/Systems.lean`: `alternating_faces_sq`. Adapted from Mathlib, with changes.
- `Canon/RepresentationTheory/GeometricLanglands/Foundations/DGCategory.lean`: `sum_pairs_face`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/ExtraDegeneracy.lean`

Copyright (c) 2022 Joël Riou. Authors: Joël Riou

- `Canon/AlgebraicTopology/SimplicialObject/ExtraDegeneracy.lean`: `SinklikeContractingHomotopy`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Algebra/Homology/LastExtraDegeneracy.lean`: `LastExtraDegeneracy`, `homotopyEquiv`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/FundamentalGroupoid/InducedMaps.lean`

Copyright (c) 2022 Praneeth Kolichala. Authors: Praneeth Kolichala, Yury Kudryashov

- `Canon/Bridge/Proofs/FactorizationHomology/Endgame/JoiningIso.lean`: `homotopic_square`, `homotopic_pushedPath`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/Quasicategory/StrictSegal.lean`

Copyright (c) 2024 Nick Ward. Authors: Johan Commelin, Emily Riehl, Nick Ward

- `Canon/Lemmas/InfinityCat/NerveFibration.lean`: `spine_δ_arrow_hornZero`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Basic.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/DerivedGeometry/MappingPrestack/LeftLifting.lean`: `llp_leftFibrations_of_pairing`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/InfinityCat/RightAnodyne.lean`: `llp_of_pairing`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Pairing.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/InfinityCat/RightAnodyne.lean`: `IndexNeZero.ofIso`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/PushoutProduct.lean`

Copyright (c) 2026 Joël Riou. Authors: Joël Riou, Jack McKoen

- `Canon/Lemmas/DerivedGeometry/MappingPrestack/LeftLifting.lean`: `llp_leftFibrations_pushoutObjObjι`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/InfinityCat/LeftAnodyne.lean`: `leftFibrations_pullbackObjObjπ`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/InfinityCat/RightAnodyne.lean`: `llp_pushoutObjObj_ι`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/Finite.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/SSet/CountableTypeColimit.lean`: `countable_N_iSup`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou

- `Canon/AlgebraicTopology/Orbispace/Basic/Sanity.lean`: `edgeProdMk`, `compStructProdMk`. Adapted from Mathlib, with changes.
- `Canon/HT/Witnesses/AlgebraicGeometry/Spectral/CartierDuality.lean`: Adapted from Mathlib, with changes.
- `Canon/HT/Witnesses/AlgebraicTopology/Chromatic/OrientedDeformation.lean`: Adapted from Mathlib, with changes.
- `Canon/HT/Witnesses/AlgebraicTopology/Chromatic/SpectralCartierDuality.lean`: Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean`

Copyright (c) 2021 Kim Morrison. Authors: Johan Commelin, Kim Morrison, Adam Topaz, Joël Riou

- `Canon/Lemmas/InfinityCat/NerveFibration.lean`: `hornZeroTriangle`. Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/HornColimits.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou, Nick Ward

- `Canon/Lemmas/InfinityCat/UnderVertex/Spheres.lean`: Adapted from Mathlib, with changes.

### `Mathlib/AlgebraicTopology/SimplicialSet/KanComplex.lean`

Copyright (c) 2023 Johan Commelin. Authors: Johan Commelin, Joël Riou

- `Canon/AlgebraicTopology/Quasicategory/Shape/Singular/Sanity.lean`: `kanComplex_discSheaf`, `kanComplex_sierpinskiSheaf`. Adapted from Mathlib, with changes.
- `Canon/AlgebraicTopology/SimplicialSet/Smooth/Sanity.lean`: `kanComplex_tuples`, `kanComplex_point`, `kanComplex_of_injectiveFibrations_const`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/DerivedGeometry/ClosedSupport/CellFibration.lean`: `fibration_of_horn_lifting`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/HigherCat/NerveIsofibration.lean`: `fibration_of_forall_exists_lift`. Adapted from Mathlib, with changes.
- `Canon/Other/Proofs/Lemmas/HigherCategory/TensorMorita/Model/Classification/Levels.lean`: Adapted from Mathlib, with changes.

### `Mathlib/Analysis/Calculus/FDeriv/Equiv.lean`

Copyright (c) 2019 Jeremy Avigad. Authors: Jeremy Avigad, Sébastien Gouëzel, Yury Kudryashov

- `Canon/Lemmas/GordonLitherland/SurfaceTurn.lean`: `mapsTo_posTangentConeAt_image`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Lasagna/Transport/TangentCone.lean`: `HasFDerivWithinAt.mapsTo_posTangentConeAt`. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/Convex/GaugeRescale.lean`

Copyright (c) 2023 Yury Kudryashov. Authors: Yury Kudryashov

- `Canon/Lemmas/Surface/IdealTriangle.lean`: `exists_homeomorph_fixed_frontier`. Adapted from Mathlib, with changes.
- `Canon/Topology/Knot/Khovanov/BarNatan/Bracket/Sanity.lean`: `gRescale`, `gRescale_def`, `gRescale_smul`, `gauge_gRescale'`, `gRescale_self_apply`, `gauge_gRescale` and others. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/Convolution.lean`

Copyright (c) 2022 Floris van Doorn. Authors: Floris van Doorn

- `Canon/Analysis/MConvolution.lean`: `mconvolution`, `mconvolution_apply`. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/InnerProductSpace/Calculus.lean`

Copyright (c) 2020 Yury Kudryashov. Authors: Yury Kudryashov

- `Canon/Lemmas/Clasper/TubeShrink.lean`: `fderiv_discShrink_zero`. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/Normed/Module/Connected.lean`

Copyright (c) 2023 Sébastien Gouëzel. Authors: Sébastien Gouëzel

- `Canon/Lemmas/Topology/ClosedBallPairs.lean`: `joinedIn_closedBall_diff_countable`. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/Normed/Module/Convex.lean`

Copyright (c) 2020 Yury Kudryashov. Authors: Alexander Bentkamp, Yury Kudryashov

- `Canon/Lemmas/Clasper/DiskLeafNormal/Planar.lean`: `convex_planarDisc`. Adapted from Mathlib, with changes.

### `Mathlib/Analysis/SpecialFunctions/SmoothTransition.lean`

Copyright (c) 2020 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Yury Kudryashov

- `Canon/Topology/Knot/Khovanov/BarNatan/Bracket/Sanity.lean`: `E`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Abelian/GrothendieckCategory/EnoughInjectives.lean`

Copyright (c) 2025 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/Algebra/Homology/GrothendieckComplex/Generating.lean`: an instance, `iterateComposition`, `exists_transfiniteCompositionOfShape`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean`

Copyright (c) 2023 Yuma Mizuno. Authors: Yuma Mizuno, Fernando Chu

- `Canon/Lemmas/Bicategory/OneSidedZigzag.lean`: `rightZigzag_comp_of_left_triangle`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/CobordismGeneral/Values/AdjunctionReflect.lean`: `map₂_leftZigzag`, `map₂_rightZigzag`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean`

Copyright (c) 2025 Yuma Mizuno. Authors: Yuma Mizuno, Joël Riou

- `Canon/Lemmas/KacMoody/DividedPowerIdempotent.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/Basic.lean`

Copyright (c) 2021 Yuma Mizuno. Authors: Yuma Mizuno

- `Canon/CategoryTheory/Bicategory/Free/Quiver.lean`: `PreTwoCategory`, `toBicategory`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/BraidedDualizability/TwoCells/Constraints.lean`: `Constraints`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/EqToHom.lean`

Copyright (c) 2025 Robin Carlier. Authors: Robin Carlier

- `Canon/CategoryTheory/Bicategory/Pivotal/Sanity.lean`: Adapted from Mathlib, with changes.
- `Canon/Lemmas/DefectTQFT/Gray/Builder/Pasting.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/InducedBicategory.lean`

Copyright (c) 2025 Calle Sönne. Authors: Calle Sönne

- `Canon/CategoryTheory/Bicategory/TwoCategory/Basic.lean`: `homCategory`, `hom₂_ext`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Bicategory/NaturalTransformation/Pseudo.lean`

Copyright (c) 2024 Calle Sönne. Authors: Calle Sönne

- `Canon/Lemmas/FurtherTheory/Bicategory/ComparisonPasting.lean`: `NatId`, `NatComp`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/FiberedCategory/Fibered.lean`

Copyright (c) 2024 Paul Lezeau. Authors: Paul Lezeau, Calle Sönne

- `Canon/ClassicalLanglands/AlgebraicStack.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/FiberedCategory/Grothendieck.lean`

Copyright (c) 2025 Calle Sönne. Authors: Calle Sönne, Fernando Chu, Christian Merten

- `Canon/Lemmas/CategoryTheory/Bicategory/GrothendieckEquivalence.lean`: `fibreInclusion`, `isEquivalence_inducedFunctor_fibreInclusion`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/GradedObject/Monoidal.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou, Kim Morrison

- `Canon/CategoryTheory/Monoidal/TensorCategory/GrCategory.lean`: `pentagon_inv_twist`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Localization/LocalizerMorphism.lean`

Copyright (c) 2023 Joël Riou. Authors: Joël Riou

- `Canon/AlgebraicTopology/Spectrum/Symmetric/DerivedCategory/Sanity.lean`: `isLocalizedEquivalence_of_counit`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/ComplementaryLemmas/LocalizedEquivalence.lean`: `isLocalizedEquivalence_of_natTrans`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Bimod.lean`

Copyright (c) 2022 Kim Morrison. Authors: Kim Morrison, Oleksandr Manzyuk

- `Canon/Lemmas/Bimod/PairingCriterion.lean`: Adapted from Mathlib, with changes.
- `Canon/Models/DualPlaneBimod.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Braided/Basic.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/Lemmas/DrinfeldCenter/Dual.lean`: Adapted from Mathlib, with changes.
- `Canon/Lemmas/TensorCat/BraidedFunctorGenerators.lean`: Adapted from Mathlib, with changes.
- `Canon/Other/Proofs/Lemmas/Category/Center/TensorObject.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Category.lean`

Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta, Jakob von Raumer

- `Canon/CategoryTheory/Linear/DGSymmetricMonoidal.lean`: `DGSymmetricMonoidalCategory`. Adapted from Mathlib, with changes.
- `Canon/CategoryTheory/Monoidal/Fusion/Anyon/Basic.lean`: `QuadrilateralEquations`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Center.lean`

Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison

- `Canon/CategoryTheory/Monoidal/TwistedCenter.lean`: `TwistedHalfBraiding`. Adapted from Mathlib, with changes.
- `Canon/Other/Proofs/Category/Center/Basic.lean`: `tensor_β`, `tensorUnit_β`, `tensor_f`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Free/Basic.lean`

Copyright (c) 2021 Markus Himmel. Authors: Markus Himmel

- `Canon/CategoryTheory/Monoidal/Frobenius/FreeCategory.lean`: `Hom`, `HomEquiv`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/CategoryTheory/Monoidal/FreeSymmetric/Basic.lean`: `Hom`, `HomEquiv`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Functor.lean`

Copyright (c) 2018 Michael Jendrusch. Authors: Michael Jendrusch, Kim Morrison, Bhavik Mehta

- `Canon/Aliases/CategoryC.lean`: `nonempty_monoidal_iff`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/CategoryTheory/Monoidal/LaxLift.lean`: `Functor.LaxMonoidal.ofIso`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Internal/Types/Basic.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/AlgebraicTopology/Quasicategory/Operad/Unit/Sanity.lean`: `monObjOfMonoid`. Adapted from Mathlib, with changes.
- `Canon/CategoryTheory/Monoidal/Symmetric/LieObject/Widening/BimonType.lean`: `monG`. Adapted from Mathlib, with changes.
- `Canon/CategoryTheory/Monoidal/Symmetric/LieObject/Widening/HopfType.lean`: `monG`. Adapted from Mathlib, with changes.
- `Canon/HT/Witnesses/AlgebraicTopology/Spectrum/THH/CyclicBar.lean`: `monObj`. Adapted from Mathlib, with changes.
- `Canon/QT/Witnesses/AlgebraicTopology/Quasicategory/Operad/Unit.lean`: `monObjOfMonoid`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Mon.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/CategoryTheory/Monoidal/Functor/Strong.lean`: `Functor.LaxBraided.tensorObj`, `NatTrans.IsMonoidal.braiding`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Monoidal/Transport.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/Models/FinPair.lean`: Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Preadditive/Biproducts.lean`

Copyright (c) 2020 Kim Morrison. Authors: Kim Morrison

- `Canon/Lemmas/TensorCat/Equivalence/Basic.lean`: `nonempty_mapBicone_isBilimit`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Preadditive/Mat.lean`

Copyright (c) 2021 Kim Morrison. Authors: Kim Morrison

- `Canon/AlgebraicTopology/TQFT/ModularObject/ModularStructure/Sanity.lean`: `matLift`, `matLift_additive`. Adapted from Mathlib, with changes.
- `Canon/AlgebraicTopology/TQFT/ModularObject/ModularStructure/Vect.lean`: `matLift`, an instance. Adapted from Mathlib, with changes.
- `Canon/Lemmas/CategoryTheory/MatLift.lean`: `lift'`, `embeddingLift'Iso`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/FurtherTheory/RTDefect/MatFunctor.lean`: `matFunctor`, `completedFunctor`. Adapted from Mathlib, with changes.
- `Canon/QT/Witnesses/AlgebraicTopology/TQFT/ModularObject/ModularStructure.lean`: `matLift`, `matLift_additive`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Shift/Localization.lean`

Copyright (c) 2023 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/StatementNotions/WebsterWilliamson/BaseChange/ShiftExtension.lean`: `commShiftOfRetract`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Sites/LocallyBijective.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou

- `Canon/AlgebraicGeometry/HodgeStructure/Basic/Sanity.lean`: `isIso_of_locBij_types`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Triangulated/HomologicalFunctor.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou

- `Canon/CategoryTheory/Abelian/SerreSubcategory/Widening/RecoversSource.lean`: `additive_of_isLeftAndRightExact`. Adapted from Mathlib, with changes.

### `Mathlib/CategoryTheory/Triangulated/Subcategory.lean`

Copyright (c) 2024 Joël Riou. Authors: Joël Riou

- `Canon/Lemmas/Supplements/WebsterWilliamson/SummandExtensions.lean`: `nonempty_retract_obj₂`, `prop_power`. Adapted from Mathlib, with changes.

### `Mathlib/Computability/Primrec/List.lean`

Copyright (c) 2018 Mario Carneiro. Authors: Mario Carneiro

- `Canon/Lemmas/NormalSurfaces/Decide/Classes.lean`: `primrec_list_any`, `primrec_list_all`. Adapted from Mathlib, with changes.

### `Mathlib/Data/Fin/Parity.lean`

Copyright (c) 2023 Yury Kudryashov. Authors: Yury Kudryashov, Iván Renison

- `Canon/RepresentationTheory/Lie/Localization.lean`: `even_succAbove_add_predAbove`, `neg_one_pow_succAbove_add_predAbove`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/ChartedSpace.lean`

Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel

- `Canon/Lemmas/Covering/SimplyConnectedCover.lean`: `IsLocalHomeomorph.locallyPathConnectedSpace`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/ContMDiff/Constructions.lean`

Copyright (c) 2020 Sébastien Gouëzel. Authors: Sébastien Gouëzel, Floris van Doorn, Michael Rothgang

- `Canon/Lemmas/Manifold/DiscreteCopies.lean`: `contMDiff_copy`, `contMDiff_snd_copies`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/Diffeomorph.lean`

Copyright (c) 2020 Nicolò Cavalleri. Authors: Nicolò Cavalleri, Yury Kudryashov

- `Canon/Lemmas/Manifold/ProdHalfSpace.lean`: `prodCongrDiffeomorph`, `coe_prodCongrDiffeomorph`, `prodCongrDiffeomorph_symm`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/Sum.lean`: `sumCongrModel`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/GroupLieAlgebra.lean`

Copyright (c) 2024 Sébastien Gouëzel. Authors: Sébastien Gouëzel

- `Canon/Lemmas/Links2/LieGroup/InvariantField.lean`: `continuous_mulInvariantVectorField`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/CircleTangentTrivial.lean`: `mulInvariantVectorField_ne_zero`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/HasGroupoid.lean`

Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel

- `Canon/Geometry/Manifold/Jet/Transversality/Widening/FurtherChecks.lean`: `isManifold_of_isImmersion`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/Instances/Sphere.lean`

Copyright (c) 2021 Heather Macbeth. Authors: Heather Macbeth

- `Canon/Lemmas/ComplementaryLemmas/Automorphic/CircleFunctions.lean`: `circleFunction`. Adapted from Mathlib, with changes.
- `Canon/Models/UnitUnknotCharts.lean`: `contMDiffOn_codRestrict_sphere`, `c₁_add`. Adapted from Mathlib, with changes.
- `Canon/QT/Witnesses/AlgebraicTopology/HQFT/Skeleton.lean`: `finrank_real_complex_fact'`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/IntegralCurve/Basic.lean`

Copyright (c) 2023 Winston Yin. Authors: Winston Yin

- `Canon/Lemmas/FurtherTheorems/FibredClass/TangentFlow.lean`: `hasDerivAt_extChartAt_comp`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/IntegralCurve/ExistUnique.lean`

Copyright (c) 2023 Winston Yin. Authors: Winston Yin

- `Canon/Lemmas/Bordism/FlowLine.lean`: `exists_eqOn_Icc_of_isMIntegralCurveOn`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/IntegralCurve/Compact.lean`: `exists_nhds_isMIntegralCurveOn`, `contDiffAt_extChartAt_comp_of_isMIntegralCurveAt`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/SmoothFlow.lean`: `eqOn_of_isMIntegralCurveOn_Ioo_of_eq_zero`, `isMIntegralCurveOn_extChartAt_symm_comp`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/IntegralCurve/UniformTime.lean`

Copyright (c) 2023 Winston Yin. Authors: Winston Yin

- `Canon/Lemmas/Manifold/SmoothFlow.lean`: `exists_isMIntegralCurve_of_forall_exists_isMIntegralCurveOn_Ioo`, `isMIntegralCurveOn_piecewise_of_eqOn`, `exists_isMIntegralCurve_of_isMIntegralCurveOn_of_eqOn`, `exists_contMDiff_flow`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/IsManifold/Basic.lean`

Copyright (c) 2019 Sébastien Gouëzel. Authors: Sébastien Gouëzel

- `Canon/Other/Proofs/Manifold/PL/Basic.lean`: `plPregroupoid`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/IsManifold/InteriorBoundary.lean`

Copyright (c) 2023 Michael Rothgang. Authors: Michael Rothgang, Ben Eltschig

- `Canon/Geometry/Manifold/Bordism/NormalSide/Open.lean`: `mem_interior_of_mem_maximalAtlas`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/Manifold/CodimensionZero.lean`: `mem_interior_extend_target_of_mem_maximalAtlas`. Adapted from Mathlib, with changes.

### `Mathlib/Geometry/Manifold/PartitionOfUnity.lean`

Copyright (c) 2021 Yury Kudryashov. Authors: Yury Kudryashov

- `Canon/Lemmas/FurtherProofs/Orbifold/Partition.lean`: `exists_isSmoothFunction_zero_one_nhds`, `exists_isSmoothFunction_one_nhds`, `exists_smoothPartition`. Adapted from Mathlib, with changes.

### `Mathlib/GroupTheory/Coxeter/Matrix.lean`

Copyright (c) 2024 Newell Jensen. Authors: Newell Jensen, Mitchell Lee

- `Canon/GroupTheory/Coxeter/CartanKilling.lean`: `matrixD`. Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/Alternating/Uncurry/Fin.lean`

Copyright (c) 2025 Yury Kudryashov. Authors: Yury Kudryashov

- `Canon/RepresentationTheory/Lie/Localization.lean`: `map_insertNth`, `neg_one_pow_smul_map_insertNth`, `neg_one_pow_smul_map_removeNth_add_eq_zero_of_eq`, `altUncurry`, `altUncurry_apply`. Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/CliffordAlgebra/Grading.lean`

Copyright (c) 2021 Eric Wieser. Authors: Eric Wieser

- `Canon/Algebra/Superalgebra/SuperAlgebra/Sanity.lean`: `isCompl_grading`, `superAlgebra_isCompl_grading`. Adapted from Mathlib, with changes.
- `Canon/QT/Witnesses/RingTheory/Bialgebra/FilteredGraded.lean`: `symGradedAlgebra`. Adapted from Mathlib, with changes.
- `Canon/QT/Witnesses/RingTheory/HopfAlgebra/FiniteType.lean`: `gradedAlgebra`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/Bialgebra/FilteredGraded/Sanity.lean`: `symGradedAlgebra`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/HopfAlgebra/FiniteType/Widening/GradedDualInfiniteType.lean`: `gradedAlgebra`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/HopfAlgebra/FiniteType/Widening/NatGradedOverRings.lean`: `gradedAlgebra`. Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/Matrix/SpecialLinearGroup.lean`

Copyright (c) 2020 Anne Baanen. Authors: Anne Baanen, Wen Yang

- `Canon/NumberTheory/ModularForms/ModularSymbols/Algorithm/Sanity.lean`: Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/Semisimple.lean`

Copyright (c) 2024 Oliver Nash. Authors: Oliver Nash

- `Canon/Lemmas/ComplementaryLemmas/SplitReductive/CentralSemisimple.lean`: `isSemisimpleModule_of_isTorsionBy`. Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/TensorProduct/Associator.lean`

Copyright (c) 2018 Kenny Lau. Authors: Kenny Lau, Mario Carneiro

- `Canon/RingTheory/HopfAlgebra/Graded/Module.lean`: `TensorProduct.koszulTensorTensorTensorComm`. Adapted from Mathlib, with changes.

### `Mathlib/LinearAlgebra/TensorProduct/Submodule.lean`

Copyright (c) 2024 Jz Pan. Authors: Jz Pan

- `Canon/Lemmas/MatrixFactorization/ScalarForms.lean`: `range_tensorToMaps`, `range_tensorToForms`. Adapted from Mathlib, with changes.

### `Mathlib/MeasureTheory/Integral/CurveIntegral/Poincare.lean`

Copyright (c) 2025 Yury Kudryashov. Authors: Yury Kudryashov

- `Canon/Lemmas/Analysis/NilpotentPoincare.lean`: `curveIntegral_segment_add_eq_of_hasFDerivAt_interior`, `hasFDerivWithinAt_curveIntegral_segment_of_hasFDerivAt_interior`. Adapted from Mathlib, with changes.

### `Mathlib/NumberTheory/ModularForms/Discriminant.lean`

Copyright (c) 2026 Chris Birkbeck. Authors: Chris Birkbeck

- `Canon/NT/Witnesses/NumberTheory/ModularForms/CM/ClassPolynomial.lean`: `tendsto_tprod_one`. Adapted from Mathlib, with changes.

### `Mathlib/NumberTheory/ModularForms/EisensteinSeries/QExpansion.lean`

Copyright (c) 2025 Chris Birkbeck. Authors: Chris Birkbeck

- `Canon/NumberTheory/ModularForms/LevelOne/Miller/Sanity.lean`: `nonnormalizedG_eq`, `heckeNormalizedE_eq_mul_E`. Adapted from Mathlib, with changes.
- `Canon/NumberTheory/ModularForms/ModularFunction/Sanity.lean`: `normalizedE_eq_E`, `normalizedE_qExpansion`, `eisensteinSeries_one_eq_two_mul_normalizedE`. Adapted from Mathlib, with changes.

### `Mathlib/NumberTheory/Zsqrtd/Basic.lean`

Copyright (c) 2017 Mario Carneiro. Authors: Mario Carneiro

- `Canon/Models/Given_84de73a8.lean`: `re_add`, `im_add`, `im_mul`, `addCommGroup`, `commRing`. Adapted from Mathlib, with changes.

### `Mathlib/Order/Circular.lean`

Copyright (c) 2021 Yaël Dillies. Authors: Yaël Dillies

- `Canon/Lemmas/FareySet/PuncturedPolygon.lean`: Adapted from Mathlib, with changes.

### `Mathlib/RepresentationTheory/Homological/FiniteCyclic.lean`

Copyright (c) 2025 Amelia Livingston. Authors: Amelia Livingston

- `Canon/Lemmas/GroupHomology/InfiniteCyclic.lean`: `coinvariantsKer_leftRegular_eq_ker_linearCombination`, `range_applyAsHom_sub_eq_ker_linearCombination`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/StableMappingClass/GroupHomology/FoxHomology.lean`: `res_quasiIso`. Adapted from Mathlib, with changes.

### `Mathlib/RepresentationTheory/Homological/Resolution.lean`

Copyright (c) 2022 Amelia Livingston. Authors: Amelia Livingston

- `Canon/Lemmas/StableMappingClass/GroupHomology/InducedBar.lean`: `inducedBarD`, `inducedBarD_single`. Adapted from Mathlib, with changes.
- `Canon/RepresentationTheory/Homological/BarResolutionInt/Sanity.lean`: `diagonalSuccIsoFree_inv_single`. Adapted from Mathlib, with changes.

### `Mathlib/RingTheory/FormalGroup/Basic.lean`

Copyright (c) 2026 Wenrong Zou. Authors: Wenrong Zou

- `Canon/RingTheory/FormalGroup/Groupoid/Sanity.lean`: `axioms_of_identity`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/FormalGroup/PowerSeriesGroupLaw/Sanity.lean`: `scaledMul`. Adapted from Mathlib, with changes.

### `Mathlib/RingTheory/MvPowerSeries/Basic.lean`

Copyright (c) 2019 Johan Commelin. Authors: Johan Commelin, Kenny Lau

- `Canon/AlgebraicTopology/Spectrum/Thom/DifferenceClass/Sanity.lean`: Adapted from Mathlib, with changes.
- `Canon/Lemmas/Cluster/Scattering/TruncSeries.lean`: `sum_antidiagonal_assoc`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/ComplementaryLemmas/DividedPowerCoalgebra.lean`: `dividedPowerCoalgebra`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/NilHecke/SmallPlus/TwistedBialgebra.lean`: `coassoc_dividedPower`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/RingTheory/GradedCompletionAction.lean`: `extend_extend_assoc`. Adapted from Mathlib, with changes.
- `Canon/Lemmas/TensorCat/CauchyProduct.lean`: `assoc`. Adapted from Mathlib, with changes.
- `Canon/Other/Proofs/Category/FormalSeries/Category.lean`: an instance. Adapted from Mathlib, with changes.
- `Canon/Other/Proofs/Lemmas/QuantumGroup/Theta/SeriesAlgebra.lean`: `seriesMul_assoc`. Adapted from Mathlib, with changes.
- `Canon/Published2/JacobiDiagram/ConnSumSeries.lean`: `sum_connSum_mul`. Adapted from Mathlib, with changes.
- `Canon/Published3/QuantumCluster/FormalSeries.lean`: `coeff_mul'`, `mul_assoc'`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/GradedAlgebra/Completion.lean`: `instSemiring`. Adapted from Mathlib, with changes.
- `Canon/RingTheory/WittVector/Big/Lambda.lean`: an instance. Adapted from Mathlib, with changes.
- `Canon/Skein/LinkSpaceSeries.lean`: `cauchy_mul`. Adapted from Mathlib, with changes.

### `Mathlib/RingTheory/Unramified/Field.lean`

Copyright (c) 2024 Andrew Yang. Authors: Andrew Yang

- `Canon/FieldTheory/Separable/Perfect/Sanity.lean`: `range_eq_top_of_isSeparableExtension_of_isPurelyInseparable`. Adapted from Mathlib, with changes.

### `Mathlib/RingTheory/WittVector/Basic.lean`

Copyright (c) 2020 Johan Commelin. Authors: Johan Commelin, Robert Y. Lewis

- `Canon/NumberTheory/PAdicHodge/AInfCohomology/ProEtale/Sanity.lean`: `pow_dvd_ghostComponent_of_sq_dvd`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/CWComplex/Classical/Basic.lean`

Copyright (c) 2024 Floris van Doorn and Hannah Scholz. Authors: Floris van Doorn, Hannah Scholz

- `Canon/Lemmas/Topology/CWComplex/Points.lean`: `cwComplexOfPoints`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/Covering/Basic.lean`

Copyright (c) 2022 Thomas Browning. Authors: Thomas Browning

- `Canon/Lemmas/StatementNotions/AxelrodSinger/Counterexample/SheetIntegral.lean`: `exists_sheets`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/Covering/Quotient.lean`

Copyright (c) 2025 Junyan Xu. Authors: Junyan Xu

- `Canon/Topology/Covering/Classification.lean`: `IsAddCoveringSpaceAction`, `IsCoveringSpaceAction`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/FiberBundle/Constructions.lean`

Copyright (c) 2022 Nicolò Cavalleri. Authors: Nicolò Cavalleri, Sébastien Gouëzel, Heather Macbeth, Floris van Doorn

- `Canon/Topology/VectorBundle/GComplex/Sum.lean`: `sumTrivialization`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/Homotopy/Basic.lean`

Copyright (c) 2021 Shing Tak Lam. Authors: Shing Tak Lam

- `Canon/Other/Proofs/Lemmas/StableHomotopy/MapHomotopy.lean`: `AreHomotopicMaps.comp_left`. Adapted from Mathlib, with changes.

### `Mathlib/Topology/Order/IntermediateValue.lean`

Copyright (c) 2021 Yury Kudryashov. Authors: Yury Kudryashov, Alistair Tucker, Wen Yang

- `Canon/DefectTQFT/Proofs/SurgeryHQFT/Local/PillowAxis.lean`: Adapted from Mathlib, with changes.
