import Canon.Bridge.Proofs.DerivedGeometry.FibreProductArtin
import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.Lemmas.DerivedGeometry.AffineMorphism.Proofs.IntersectionCoverDiagonal
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalSectionLoci
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.ClassicalTruncation
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Diagonal
import Canon.Lemmas.DerivedGeometry.PrincipalOpens.Transfer
import Canon.Lemmas.DerivedGeometry.QCohSymmetricMonoidal
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Lifting
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.PointRing
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers

/-!
# A scheme with an ample line bundle has affine diagonal

On a quasi-compact derived scheme let a line bundle be ample on the classical points: finitely
many sections of its powers have affine loci covering the points with values in fields.  Near
each prime a locus is cut out by one function, as the line bundle is trivial there, and every
point has an edge, invertible on `π₀`, to a classical one.  So the loci give an affine loci
cover of the scheme, and descent makes the diagonal affine.

See more: Stacks Project, Tag 01PS; Ben-Zvi–Francis–Nadler, Corollary 3.22.

## Main results

* `DerivedGeometry.PerfectStacks.isDiagonalAffine_of_ample`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
  InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry.PerfectStacks

open Prestack

attribute [local instance] DivisionRing.toRatAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Prestack k}
  (hY : IsSymmetricMonoidal (qcohProj X)) {L : (QCoh X : SSet.{u + 1}) _⦋0⦌}

/-- The loci of sections of powers are stable along edges. -/
theorem isIso_classicalEvaluation_of_edge {P Q : HomotopyClassical X} (σ : P ⟶ Q)
    {w w' : (classicalDGPoints X : SSet.{u + 1}) _⦋0⦌} (e : SSet.Edge w w')
    (h : IsIso ((classicalEvaluation w).map σ)) : IsIso ((classicalEvaluation w').map σ) := by
  have hw : ∀ v, (classicalDGPoints.algebra X).app _ v =
      algebraVertex (algebraOf ((dgPoints.algebra X).app _ v.1)) :=
    fun v => (algebraVertex_algebraOf _).symm
  obtain ⟨φ, hφ, -⟩ := exists_algebraMap_of_classicalDGEdge e
  obtain ⟨j⟩ := nonempty_classicalPointFunctor_edgeIso (hw w) (hw w') φ e hφ
  refine ((classicalPointFunctor_spec (hw w')).1 σ).2 ((NatIso.isIso_map_iff j σ).2 ?_)
  have := ((classicalPointFunctor_spec (hw w)).1 σ).1 h
  exact inferInstanceAs (IsIso (((hoFunctor.map (moduleCategoryBaseChange φ)).toFunctor).map
    ((classicalPointFunctor (hw w)).map σ)))

include hY in
/-- **Ample sections give an affine loci cover.** -/
theorem exists_isAffineLociCover_of_ample (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hA : IsAmpleOnClassicalPoints X L) :
    ∃ (m : ℕ) (Q : Fin m → Set (X.points _⦋0⦌)) (z : Fin m → X.points _⦋0⦌)
      (φ : ∀ i x, x ∈ Q i → (pointRing (animatedAlgebras.piZero k) X.proj (z i) ⟶
        pointRing (animatedAlgebras.piZero k) X.proj x)),
      IsAffineLociCover (animatedAlgebras.piZero k) X.proj Q z φ := by
  obtain ⟨m, n, σ, -, haff, hfield⟩ := exists_classicalSections_of_isAmple hY
    ((mem_fibre_iff (qcohTensorCategory X hY) L.1).1 L.2) hA
  have hprime : ∀ {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
      (θ : A ≃ₐ[k] B) (P : PrimeSpectrum B),
      ∃ 𝔮 : Ideal A, 𝔮.IsPrime ∧ ∀ t, θ t ∈ P.asIdeal → t ∈ 𝔮 := fun θ P =>
    ⟨Ideal.comap θ.toAlgHom.toRingHom P.asIdeal, P.isPrime.comap _, fun _ h => h⟩
  choose d a' ha using exists_classicalDGPoint (X := X) hT
  let a : ∀ x, SSet.Edge x ((classicalUnderlying X).app _ (d x)) := a'
  have : ∀ x, IsIso (pointMap (animatedAlgebras.piZero k) X.proj (a x)) := ha
  have hw : ∀ v, (classicalDGPoints.algebra X).app _ v =
      algebraVertex (algebraOf ((dgPoints.algebra X).app _ v.1)) :=
    fun v => (algebraVertex_algebraOf _).symm
  have hsquare : ∀ {x y : X.points _⦋0⦌} (e : SSet.Edge x y), ∃ e' : SSet.Edge (d x) (d y),
      pointMap (animatedAlgebras.piZero k) X.proj e ≫
          pointMap (animatedAlgebras.piZero k) X.proj (a y) =
        pointMap (animatedAlgebras.piZero k) X.proj (a x) ≫
          pointMap (animatedAlgebras.piZero k) X.proj (e'.map (classicalUnderlying X)) := by
    intro x y e
    obtain ⟨c, hc⟩ := exists_edge_pointMap_eq_comp e (a y)
    obtain ⟨e', he'⟩ := exists_classicalDGEdge hT (a x) (ha x) c
    exact ⟨e', (he'.trans hc).symm⟩
  have hself : ∀ w, ∃ e : SSet.Edge w (d ((classicalUnderlying X).app _ w)),
      pointMap (animatedAlgebras.piZero k) X.proj (e.map (classicalUnderlying X)) =
        pointMap (animatedAlgebras.piZero k) X.proj (a ((classicalUnderlying X).app _ w)) := by
    intro w
    obtain ⟨e, he⟩ := exists_classicalDGEdge hT (SSet.Edge.id _)
      (by rw [pointMap_id]; infer_instance) (a ((classicalUnderlying X).app _ w))
    rw [pointMap_id, Category.id_comp] at he
    exact ⟨e, he⟩
  refine ⟨m, exists_isAffineLociCover_of_map (classicalUnderlying X) d a hsquare hself
    (fun j => {w | IsIso ((classicalEvaluation w).map (σ j))})
    (fun j _ _ e => isIso_classicalEvaluation_of_edge (σ j) e) haff (fun w hw => ?_)
    (fun w j 𝔭 => ?_)⟩
  · exact hfield w ((dgPoints.piZeroEquiv w.1).toMulEquiv.isField hw)
  · let θ := dgPoints.piZeroEquiv w.1
    obtain ⟨𝔮, h𝔮, hmem⟩ : ∃ 𝔮 : Ideal _, 𝔮.IsPrime ∧ ∀ t, θ t ∈ 𝔭.asIdeal → t ∈ 𝔮 :=
      hprime θ 𝔭
    obtain ⟨c, r, hc, hcr⟩ := exists_forall_isIso_classicalEvaluation_iff (hw w) hY hA.1 (σ j) 𝔮
    refine ⟨θ c, θ r, fun h => hc (hmem c h), fun w' e hu => ?_⟩
    obtain ⟨φ, hφ, hφ'⟩ := exists_algebraMap_of_classicalDGEdge e
    have key : ∀ t, IsUnit ((pointMap (animatedAlgebras.piZero k) X.proj
        (e.map (classicalUnderlying X))).hom (θ t)) ↔
          IsUnit (CommDGAlgCat.zeroHomologyMap φ t) := fun t =>
      (Iff.of_eq (congrArg IsUnit (hφ' t))).trans
        (MulEquiv.isUnit_map (dgPoints.piZeroEquiv w'.1))
    exact (hcr (hw w') φ e hφ ((key c).1 hu)).trans (key r).symm

/-- **A scheme with an ample line bundle has affine diagonal.** -/
theorem isDiagonalAffine_of_ample (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hX : IsQuasiCompactScheme X) (hA : IsAmpleOnClassicalPoints X L) : IsDiagonalAffine X := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  obtain ⟨m, Q, z, φ, hQ⟩ := exists_isAffineLociCover_of_ample
    (isSymmetricMonoidal_qcohProj (isCoCartesianFamily_moduleFamilyProj k) X) hT hA
  exact hQ.hasAffineDiagonal (hasLocalisations_piZero hT) X.property
    (fun y p => exists_edge_field_point exists_edge_field X.property y p) hX.2
    (fun s n f hf => restricts_unitArrows_of_isDerivedStack hT hX.1 s n f hf)
    (fun t s n f hf => restricts_unitArrows_slice hT t s n f hf) (hasGluedAlgebras_piZero hT)
    (animatedAlgebras.hasPushouts k) (animatedAlgebras.exists_isStronglyInitial k)

end DerivedGeometry.PerfectStacks

end
