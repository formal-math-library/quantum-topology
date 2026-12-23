import Canon.Lemmas.Algebra.Homology.DerivedCategory.CompactDimension
import Canon.Lemmas.Algebra.Homology.DerivedCategory.FreeNotCompact
import Canon.Lemmas.RingTheory.DualNumberSquare
import Canon.Lemmas.RingTheory.PolynomialSquare
import Canon.Lemmas.RingTheory.UnramifiedSquare
import Canon.FurtherTheorems.PerfectStacks.SmoothProper
import Canon.Models.FurtherTheorems.PerfectStacks.AffineDiagonal
import Mathlib.Algebra.Polynomial.Basis

/-!
# Tests for smooth and proper stacks

* `isSmoothProper_point`, `isSmoothProper_point_and_exists`: `Spec k` is smooth and proper, though
  not all sheaves on it are perfect.
* `isDualisable_of_isSmoothProper`: it does not matter which direct images are taken.
* `isSmoothProper_spec_iff_isCompact`: the spectrum of a flat algebra `S` is smooth and proper if
  and only if `S` is perfect as a bimodule over itself and as a module over `k`.
* `isSmoothProper_finiteEtale`: finite étale schemes are smooth and proper.
* `dualNumbers`: the dual numbers are proper, but not smooth.
* `affineLine`: the affine line is smooth, but not proper.
-/

namespace FurtherTheorems.PerfectStacks.SmoothProperSanity

universe w w' u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.FurtherTheory FurtherTheory Triangulated.CompactThick
open scoped Polynomial DualNumber TensorProduct

variable {k : Type u} [CommRing k]

/-- **`Spec k` is smooth and proper over `k`.** -/
theorem isSmoothProper_point : IsSmoothProper (point k) := by
  let Δ := diagonalOverGround (point k)
  have hW : IsIso (fibreProduct (toPoint (point k)) (toPoint (point k))).proj := by
    have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 _))
    have : IsIso (Hom.points (toPoint (point k))) := ‹IsIso (point k).proj›
    have := (fibreProduct.isPullback_of_discrete isDiscreteLeftFibration_point (toPoint (point k))
      (toPoint (point k))).isIso_fst_of_isIso
    rw [← Hom.points_proj (fibreProduct.fst _ _)]
    infer_instance
  obtain ⟨x, hx, hi⟩ := SimplicialQCohInitial.exists_initial_point k
  have := point.isIso_algebra k
  have := isIso_algebra_of_isIso_proj hW
  have : IsIso (simplicialPointsMap Δ ≫ simplicialPointsOf.algebra _) :=
    simplicialPointsMap_algebra Δ ▸ inferInstance
  have : IsIso (simplicialPointsMap Δ) := IsIso.of_isIso_comp_right _ (simplicialPointsOf.algebra _)
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (CommAlgCat.of k k))
  refine (isSmoothProper_iff (S := CommAlgCat.of k k) (D := CommAlgCat.of k k) (μ := 𝟙 _)
    (SimplicialQCohInitial.isEquivalence_qcEvaluation _ x hi) hx
    (SimplicialQCohInitial.isEquivalence_qcEvaluation _ ((simplicialPointsMap Δ).app _ x)
      ((isStronglyInitial_app_iff_of_isIso (simplicialPointsMap Δ) x).2 hi)) ?_ (SSet.Edge.id _)
      ?_).2 ⟨factorsFiniteSums_restricted_of_bijective _ Function.bijective_id,
        factorsFiniteSums_restricted_of_bijective _ Function.bijective_id⟩
  · rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hx]
  · refine (σ_naturality_apply (simplicialPointsOf.algebra _) 0 _).trans ?_
    have h : (simplicialPointsOf.algebra _).app _ ((simplicialPointsMap Δ).app _ x) =
        nerveEquiv.symm ((constAlgebras k).obj (CommAlgCat.of k k)) := by
      rw [← NatTrans.comp_app_apply, simplicialPointsMap_algebra, hx]
    refine (congrArg ((nerve (SimplicialObject (CommAlgCat.{u} k))).σ 0) h).trans ?_
    exact (congrArg SSet.Edge.edge (nerve.edgeMk_id _)).symm.trans
      (congrArg (fun f => (nerve.edgeMk f).edge) ((constAlgebras k).map_id _).symm)

/-- Properness is about perfect complexes alone: not all sheaves on `Spec k` are perfect. -/
theorem isSmoothProper_point_and_exists [Nontrivial k] :
    IsSmoothProper (point k) ∧ ∃ M, ¬ IsDualisable (qcProj (point k)) M :=
  ⟨isSmoothProper_point, (exists_not_isDualisable_point k).imp fun _ h => h.2⟩

/-- **The choice of direct images does not matter**: on a smooth and proper stack every direct image
in question is perfect. -/
theorem isDualisable_of_isSmoothProper {X : Prestack k} (h : IsSmoothProper X) :
    (∀ P, IsUnitAdjointValue (qcPullback (diagonalOverGround X)) (qcPullback_proj _) P →
      IsDualisable (qcProj (fibreProduct (toPoint X) (toPoint X))) P) ∧
    ∀ M N, IsDualisable (qcProj X) M → IsRightAdjointValueAt
      (fibreMap (qcPullback (toPoint X)) (qcPullback_proj _) (NFin.pt 1)) M N →
        IsDualisable (qcProj (point k)) N := by
  have hq := fun Y : Prestack k =>
    isSymmetricMonoidal_qcProj (isCoCartesianFamily_simplicialModuleFamilyProj k) Y
  have := fun Y : Prestack k => (hq Y).isCoCartesianFibration.1
  have := fun Y : Prestack k => quasicategory_fibre (qcProj Y) (NFin.pt.{u + 1} 1)
  obtain ⟨⟨P', ⟨O', hO', hP'⟩, hd⟩, hp⟩ := h
  refine ⟨fun P ⟨O, hO, hP⟩ => ?_, fun M N hM hN => ?_⟩
  · obtain ⟨i⟩ := IsUnitVertex.nonempty_iso (hq X) hO hO'
    obtain ⟨e⟩ := hP.nonempty_representableBy
    obtain ⟨e'⟩ := hP'.nonempty_representableBy
    exact Operators.isDualisable_of_iso (C := ⟨_, qcProj _, hq _⟩)
      (e.uniqueUpToIso (e'.ofIso (Functor.isoWhiskerLeft _ (yoneda.mapIso i.symm)))) hd
  · obtain ⟨N', hN', h'⟩ := hp M hM
    obtain ⟨e⟩ := hN.nonempty_representableBy
    obtain ⟨e'⟩ := h'.nonempty_representableBy
    exact Operators.isDualisable_of_iso (C := ⟨_, qcProj _, hq _⟩) (e.uniqueUpToIso e') hN'

/-- **Smooth and proper algebras.**  The spectrum of a flat algebra `S` is smooth and proper exactly
when `S` is compact in the derived category of `S ⊗ S`, that is, perfect as a bimodule, and in that
of `k`. -/
theorem isSmoothProper_spec_iff_isCompact [Algebra ℚ k] (S : Type u) [CommRing S] [Algebra k S]
    [Module.Flat k S] [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    [HasDerivedCategory.{w'} (ModuleCat.{u} (S ⊗[k] S))] :
    IsSmoothProper (Spec (animatedAlgebras.ofAlgebra (k := k) S)) ↔
      factorsFiniteSums.{u} _ ((DerivedCategory.singleFunctor _ 0).obj ((ModuleCat.restrictScalars
        (Algebra.TensorProduct.lmul' k (S := S)).toRingHom).obj (ModuleCat.of S S))) ∧
      factorsFiniteSums.{u} _ ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of k S)) :=
  isSmoothProper_spec_iff (CommAlgCat.isPushout_tensor k S)
    (μ := CommAlgCat.ofHom (Algebra.TensorProduct.lmul' k))
    (CommAlgCat.hom_ext (AlgHom.ext fun s => by simp))
    (CommAlgCat.hom_ext (AlgHom.ext fun s => by simp))

/-- **Finite étale schemes are smooth and proper.** -/
theorem isSmoothProper_finiteEtale [Algebra ℚ k] (S : Type u) [CommRing S] [Algebra k S]
    [Module.Finite k S] [Module.Projective k S] [Algebra.FormallyUnramified k S] :
    IsSmoothProper (Spec (animatedAlgebras.ofAlgebra (k := k) S)) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let _ := HasDerivedCategory.standard (ModuleCat.{u} (S ⊗[k] S))
  exact (isSmoothProper_spec_iff_isCompact S).2
    ⟨Algebra.FormallyUnramified.factorsFiniteSums_square k S,
      DerivedCategory.factorsFiniteSums_single_of_projective S⟩

/-- **The dual numbers are proper, but not smooth**: the sections of perfect complexes on their
spectrum are perfect, but it is not smooth and proper. -/
theorem dualNumbers [Algebra ℚ k] [Nontrivial k] :
    PerfectDirectImages (toPoint (Spec (animatedAlgebras.ofAlgebra (k := k) k[ε]))) ∧
      ¬ IsSmoothProper (Spec (animatedAlgebras.ofAlgebra (k := k) k[ε])) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k[ε][ε])
  have : Module.Finite k k[ε] := inferInstanceAs (Module.Finite k (k × k))
  have : Module.Projective k k[ε] := inferInstanceAs (Module.Projective k (k × k))
  refine ⟨(perfectDirectImages_toPoint_spec_iff _).2
    (DerivedCategory.factorsFiniteSums_single_of_projective _), fun h => ?_⟩
  obtain ⟨n, hn⟩ := DerivedCategory.exists_hasProjectiveDimensionLT
    ((isSmoothProper_spec_iff (S := k[ε]) DualNumber.isPushout_square
      (congrArg CommAlgCat.ofHom DualNumber.squareMul_comp_squareInl)
      (congrArg CommAlgCat.ofHom DualNumber.squareMul_comp_squareInr)).1 h).1
  exact DualNumber.not_hasProjectiveDimensionLT_square n hn

/-- **The affine line is smooth, but not proper**: the direct images of perfect complexes under its
diagonal are perfect, but it is not smooth and proper. -/
theorem affineLine [Algebra ℚ k] [Nontrivial k] :
    PerfectDirectImages (diagonalOverGround (Spec (animatedAlgebras.ofAlgebra (k := k) k[X]))) ∧
      ¬ IsSmoothProper (Spec (animatedAlgebras.ofAlgebra (k := k) k[X])) := by
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k)
  let _ := HasDerivedCategory.standard (ModuleCat.{u} k[X][X])
  exact ⟨(perfectDirectImages_diagonal_spec_iff (S := k[X]) (Polynomial.isPushout_square k)
    (congrArg CommAlgCat.ofHom Polynomial.squareMul_comp_C)
    (congrArg CommAlgCat.ofHom Polynomial.squareMul_comp_aeval)).2
      Polynomial.factorsFiniteSums_square, fun h =>
    DerivedCategory.not_factorsFiniteSums_single_of_basis
      ((Polynomial.basisMonomials k).reindex Equiv.ulift.{u}.symm)
      ((perfectDirectImages_toPoint_spec_iff _).1 h.2)⟩

end FurtherTheorems.PerfectStacks.SmoothProperSanity
