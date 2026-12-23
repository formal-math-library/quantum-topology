import Canon.DerivedGeometry.SupportCompatibility
import Canon.Lemmas.DerivedGeometry.ArtinStack.QuasiSmooth
import Canon.Lemmas.DerivedGeometry.SmoothDescent.ProductModulesExtension
import Canon.Lemmas.DerivedGeometry.SmoothPoints.FiniteType
import Canon.Lemmas.DerivedGeometry.SmoothPoints.SingularityFibre
import Canon.Lemmas.DerivedGeometry.SmoothPointsInitial
import Canon.Lemmas.DerivedGeometry.SupportConditions.NaturalConditions
import Canon.Lemmas.DerivedGeometry.SupportConditions.NilpotentCone
import Canon.Lemmas.DerivedGeometry.SupportConditions.QuasiSmoothPoints
import Canon.Lemmas.FurtherNotions.SingularityStack

/-!
# Tests of the closed conical subsets of the singularities of a stack

* They are the closed subsets of the space glued from the singularities of the affines smooth over
  `Y` that are stable under the action of the multiplicative group.
* They are the families of closed conical subsets of the singularities of these affines that are
  pulled back to each other along all maps between them.
* On a quasi-smooth affine of finite type they are the closed conical subsets of its singularities.
  At the origin of `sl₂`, intersected with itself, one of them is the nilpotent cone.
* The empty and the whole condition, the points over a closed subset of the spectrum of the
  ground ring, and the zeros of the class of a derivation of the ground ring are closed and conical;
  over `ℚ[t]`, at the origin of the line, the last one is neither empty nor whole.
* On a quasi-smooth stack the zero section is.
* With every point a closed conical subset contains the point of the zero section below it, so the
  points where that class is `-1`, a closed subset, are not conical.
* The points over the generic point of `Spec ℚ[t]` are not closed.
-/

namespace DerivedGeometry.SupportCompatibilitySanity

universe u

open CategoryTheory Simplicial Opposite CommDGAlgCat Prestack

noncomputable section

variable {k : Type u} [CommRing k] (Y : Prestack k)

variable {Y} in
/-- **The notion of the source**: the closed subsets of the space of the singularities of `Y` that
are stable under the action of the multiplicative group. -/
theorem isConicalSupportCondition_iff_isClosed {N : SupportCondition Y} :
    IsConicalSupportCondition Y N ↔ IsClosed N.points ∧ ∀ y, FurtherNotions.IsScalingStable (N y) :=
  FurtherNotions.isConicalSupportCondition_iff

/-- **Pullback along smooth maps.**  A closed conical subset of the singularities of `Y` amounts to
closed conical subsets of those of the affines smooth over `Y` that are pulled back to each other:
each map `e` of these affines over `Y` is exactly one map `φ` of their algebras, and the subsets
correspond along it. -/
theorem existsUnique_isConicalSupportCondition_iff (S : ∀ y, Set (ChartSingularities Y y)) :
    (∃! N : SupportCondition Y, IsConicalSupportCondition Y N ∧ ∀ y, N y = S y) ↔
      (∀ y, DG.IsConicClosed (S y)) ∧ ∀ ⦃y y'⦄ (e : SSet.Edge y y'),
        ∃! φ : (algebraOf ((smoothPoints.algebra Y).app _ y)).1 ⟶
            (algebraOf ((smoothPoints.algebra Y).app _ y')).1,
          (algebraEdge φ).edge = (smoothPoints.algebra Y).app _ e.edge ∧
            ∀ (q : ChartSingularities Y y') (p : ChartSingularities Y y),
              DG.LiesOver φ q p → (q ∈ S y' ↔ p ∈ S y) := by
  constructor
  · rintro ⟨N, ⟨hN, hS⟩, -⟩
    obtain rfl : (fun y => N y) = S := funext hS
    refine ⟨hN, fun y y' e => ?_⟩
    obtain ⟨φ, hφ⟩ := exists_algebraMap_of_edge (chartEdge e)
    exact ⟨φ, ⟨hφ, fun q p h => N.mem_iff_of_liesOver e hφ h⟩,
      fun ψ hψ => eq_of_algebraEdge_eq (hψ.1.trans hφ.symm)⟩
  · rintro ⟨hS, he⟩
    have h := SupportCondition.ofCharts_apply (S := S) fun y y' e φ hφ => by
      obtain ⟨ψ, hψ, -⟩ := he e
      exact eq_of_algebraEdge_eq (hφ.trans hψ.1.symm) ▸ hψ.2
    refine ⟨_, ⟨fun y => (h y).symm ▸ hS y, h⟩,
      fun N hN => SupportCondition.ext (Set.ext fun x => ?_)⟩
    obtain ⟨⟨y, p⟩, rfl⟩ := Quot.exists_rep x
    exact Set.ext_iff.1 ((hN.2 y).trans (h y).symm) p

/-- On a quasi-smooth affine of finite type over a field they are the closed conical subsets of the
singularities of this affine: each of these is cut out by exactly one of them. -/
theorem existsUnique_spec {F : Type u} [Field F] [CharZero F]
    {R : {R : CommDGAlgCat.{u} F // IsSemifree R}}
    (hR : Algebra.FiniteType F R.1.zeroHomology ∧ DG.IsQuasiSmoothAlgebra R)
    {C : Set (PrimeSpectrum (DG.SingularityRing R.1))} (hC : DG.IsConicClosed C) :
    ∃! N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex R))),
      IsConicalSupportCondition _ N ∧
        N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints (algebraVertex R)⟩ = C := by
  obtain ⟨N, hN⟩ := (SupportCondition.bijective_apply_spec hR).2 C
  exact ⟨N, ⟨(isConicalSupportCondition_spec_iff hR).2 ((congrArg DG.IsConicClosed hN).mpr hC), hN⟩,
    fun N' h => (SupportCondition.bijective_apply_spec hR).1 (h.2.trans hN.symm)⟩

/-- The origin of `sl₂` intersected with itself: the point, cut out of itself by three equations
that are zero. -/
abbrev originIntersection (F : Type u) [Field F] [CharZero F] :
    {R : CommDGAlgCat.{u} F // IsSemifree R} :=
  ⟨Koszul.algebra (0 : Fin 3 → MvPolynomial (Fin 0) F), DG.isSemifree_koszul _⟩

/-- Example: **the nilpotent cone**.  The points of the singularities of the origin of `sl₂`,
intersected with itself, are the elements of the dual of `sl₂`; the nilpotent ones form a closed
conical subset. -/
theorem exists_nilpotentCone (F : Type u) [Field F] [CharZero F] :
    ∃ (c : Fin 3 → DG.DegreeTwoClass (originIntersection F).1)
      (N : SupportCondition (Spec ((toAnimated F).app _ (algebraVertex (originIntersection F))))),
      IsConicalSupportCondition _ N ∧
        ∀ {K : Type u} [Field K] (ev : (originIntersection F).1.zeroHomology →+* K),
          (∀ x : Fin 3 → K, ∃! A : DG.singularityFunctionals ev, ∀ i, A.1 (c i) = x i) ∧
            ∀ A : DG.singularityFunctionals ev, DG.functionalPoint ev A ∈
                N ⟨_, Spec.dgIdentityPoint_mem_smoothPoints _⟩ ↔
              IsNilpotent !![A.1 (c 0), A.1 (c 1); A.1 (c 2), -A.1 (c 0)] :=
  exists_isConicalSupportCondition_nilpotentCone rfl

/-- Example: the zero section of the singularities of a quasi-smooth stack. -/
theorem isConicalSupportCondition_zeroSectionCondition {F : Type u} [Field F] [CharZero F]
    {Z : Prestack F} (hZ : IsQuasiSmoothStack Z) :
    IsConicalSupportCondition Z (zeroSectionCondition Z) :=
  isConicalSupportCondition_zeroSection Z (finiteType_zeroHomology_smoothPoints hZ.2.1)
    hZ.isQuasiSmoothAlgebra

/-- Example: the empty condition. -/
theorem isConicalSupportCondition_empty : IsConicalSupportCondition Y ⟨∅⟩ :=
  fun _ => DG.isConicClosed_empty_locus

/-- Example: the whole singularities. -/
theorem isConicalSupportCondition_univ : IsConicalSupportCondition Y ⊤ :=
  fun _ => DG.isConicClosed_univ_locus

/-- Example: the points over a closed subset of the spectrum of the ground ring. -/
theorem isConicalSupportCondition_contractionSupport {Z : Set (PrimeSpectrum k)}
    (hZ : IsClosed Z) : IsConicalSupportCondition Y (contractionSupport Y Z) := fun y =>
  contractionSupport_apply Y Z y ▸ DG.isConicClosed_contractionLocus hZ

/-- Example: the zeros of the class of a derivation of the ground ring. -/
theorem isConicalSupportCondition_parameterSupport [Algebra ℚ k] (D : Derivation ℤ k k) :
    IsConicalSupportCondition Y (parameterSupport Y D 0) := fun y =>
  parameterSupport_apply Y D 0 y ▸ DG.isConicClosed_classLocus_zero _ D

/-- With each point the condition contains the point of the zero section below it. -/
theorem zeroSection_mem {N : SupportCondition Y} (hN : IsConicalSupportCondition Y N)
    (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
    (q : PrimeSpectrum (DG.SingularityRing (algebraOf ((smoothPoints.algebra Y).app _ y)).1))
    (hq : q ∈ N y) :
    PrimeSpectrum.comap ((algebraMap _ _).comp (SymmetricAlgebra.algebraMapInv :
      DG.SingularityRing _ →ₐ[_] zeroHomology _).toRingHom) q ∈ N y :=
  DG.zeroSection_mem_of_isConicClosed (hN y) hq

/-- The affine of the origin of the line, smooth over itself. -/
abbrev originVertex :
    (smoothPoints (Spec ((toAnimated (Polynomial ℚ)).app _ (algebraVertex DG.originAlgebra))) :
      SSet.{1}) _⦋0⦌ :=
  have := animatedAlgebras.quasicategory (Polynomial ℚ)
  have : SSet.Quasicategory (Spec ((toAnimated (Polynomial ℚ)).app (op ⦋0⦌)
      (algebraVertex DG.originAlgebra))).points :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.altSlice _))
  ⟨Spec.dgIdentityPoint (algebraVertex DG.originAlgebra), mem_smoothPoints_of_isSmoothPoint
    (isSmoothPoint_of_isHomInitial _
      (InfinityCat.HomInitial.isStronglyInitial_identity _).isHomInitial)⟩

/-- At the origin of the line the zeros of the class of `d/dt` are neither empty nor the whole
singularities: they contain the zero section and miss some point. -/
theorem parameterSupport_origin :
    (parameterSupport _ DG.parameterDerivative 0 originVertex).Nonempty ∧
      parameterSupport _ DG.parameterDerivative 0 originVertex ≠ Set.univ :=
  parameterSupport_apply _ DG.parameterDerivative 0 originVertex ▸ DG.classLocus_zero_originAlgebra

/-- Non-example: the points where the class of `d/dt` is `-1` are closed and not conical. -/
theorem not_isConicalSupportCondition_parameterSupport :
    ¬ IsConicalSupportCondition
      (Spec ((toAnimated (Polynomial ℚ)).app _ (algebraVertex DG.originAlgebra)))
      (parameterSupport _ DG.parameterDerivative (-1)) :=
  fun hN => DG.not_isConicClosed_classLocus_originAlgebra.2
    (parameterSupport_apply _ DG.parameterDerivative (-1) originVertex ▸ hN originVertex)

/-- The ground algebra of `ℚ[t]`, smooth over itself. -/
abbrev lineVertex :
    (smoothPoints (Spec ((toAnimated (Polynomial ℚ)).app _
      (algebraVertex ⟨groundAlgebra (Polynomial ℚ), isSemifree_groundAlgebra _⟩))) :
      SSet.{1}) _⦋0⦌ :=
  have := animatedAlgebras.quasicategory (Polynomial ℚ)
  have : SSet.Quasicategory (Spec ((toAnimated (Polynomial ℚ)).app (op ⦋0⦌)
      (algebraVertex ⟨groundAlgebra (Polynomial ℚ), isSemifree_groundAlgebra _⟩))).points :=
    inferInstanceAs (SSet.Quasicategory (InfinityCat.altSlice _))
  ⟨Spec.dgIdentityPoint (algebraVertex ⟨groundAlgebra (Polynomial ℚ), isSemifree_groundAlgebra _⟩),
    mem_smoothPoints_of_isSmoothPoint (isSmoothPoint_of_isHomInitial _
      (InfinityCat.HomInitial.isStronglyInitial_identity _).isHomInitial)⟩

/-- Non-example: the points over the generic point of `Spec ℚ[t]` are not closed. -/
theorem not_isConicalSupportCondition_genericPoint :
    ¬ IsConicalSupportCondition
      (Spec ((toAnimated (Polynomial ℚ)).app _
        (algebraVertex ⟨groundAlgebra (Polynomial ℚ), isSemifree_groundAlgebra _⟩)))
      (contractionSupport _ {⟨⊥, Ideal.isPrime_bot⟩}) :=
  fun hN => DG.not_isClosed_contractionLocus_genericPoint
    (contractionSupport_apply _ _ lineVertex ▸ (hN lineVertex).1)

end

end DerivedGeometry.SupportCompatibilitySanity
