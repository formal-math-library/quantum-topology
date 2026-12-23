import Canon.AlgebraicGeometry.Prestack.DGScheme.Finiteness
import Canon.AlgebraicGeometry.Prestack.SeparatedScheme.Sanity
import Canon.DerivedGeometry.CoherentSheaves.Sanity
import Canon.Lemmas.ComplementaryLemmas.DerivedScheme.Coconnective

/-!
# Tests for finiteness conditions on derived schemes

* One atlas decides whether a scheme is `n`-coconnective; `Spec A` is so exactly when `A` is
  `n`-truncated, and the `0`-coconnective schemes are the classical ones.
* The spectrum of a closed generator of degree one is `1`-coconnective and not classical, that of a
  closed generator of degree two is not eventually coconnective.
* A prestack is schematic and quasi-compact over the point exactly when it is a quasi-compact
  scheme: the plane without its origin is so, the space of infinite dimension without its origin is
  only schematic.
-/

namespace ComplementaryLemmas.FinitenessSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras InfinityCat
open ComplementaryLemmas.DerivedScheme ComplementaryLemmas.SeparatedSchemeSanity

variable {k : Type u} [CommRing k] {Y Z : Prestack k} {n : ℕ}

/-! ### Coconnective schemes -/

/-- Property: an `n`-coconnective scheme is `m`-coconnective for `m ≥ n`. -/
theorem isCoconnective_of_le {m : ℕ} (h : n ≤ m) (hZ : IsCoconnective n Z) : IsCoconnective m Z :=
  ⟨hZ.1, fun y hy i hi => hZ.2 y hy i (h.trans_lt hi)⟩

/-- Non-example: two points over every algebra are no scheme, although there is no affine open in
them, and so none with homotopy. -/
theorem not_isCoconnective_twoPoint {k : Type u} [Field k] (n : ℕ) :
    ¬ IsCoconnective n (twoPointPrestack k) := by
  rintro ⟨⟨-, -, ι, y, hy⟩, -⟩
  obtain ⟨i, -⟩ := hy.2 _ (AffineOpenPoints.isField_twoPoint (Field.toIsField k) true)
  exact AffineOpenPoints.not_isAffineOpenPoint_twoPoint _ (hy.1 i)

section Rational

variable [Algebra ℚ k]

/-- Characterisation: a scheme is `n`-coconnective as soon as the algebras of one Zariski atlas are
`n`-truncated. -/
theorem isCoconnective_iff_of_isZariskiAtlas (hZ : IsScheme Z) {ι : Type*} {y : ι → Z.points _⦋0⦌}
    (hy : IsZariskiAtlas Z y) : IsCoconnective n Z ↔ ∀ i, IsTruncated n (Z.proj.app _ (y i)) :=
  ⟨fun h i => h.2 _ (hy.1 i), fun h => ⟨hZ, fun _ => isTruncated_of_cover hy.1 hy.2 h⟩⟩

/-- Characterisation: an affine scheme is `n`-coconnective exactly when its algebra is
`n`-truncated. -/
theorem isCoconnective_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    IsCoconnective n (Spec A) ↔ IsTruncated n A :=
  (and_iff_right (isScheme_spec A)).trans (isTruncated_spec_iff A)

/-- Agreement: the `0`-coconnective schemes are the classical ones. -/
theorem isCoconnective_zero_iff : IsCoconnective 0 Z ↔ IsScheme Z ∧ IsClassical Z := by
  refine and_congr_right fun ⟨hZ, _, ι, y, hy⟩ =>
    (CoherentSheavesSanity.isClassical_iff_of_hasAffineOpenCover hZ fun x hx => ?_).symm
  obtain ⟨i, e⟩ := hy.2 x hx
  exact ⟨y i, hy.1 i, e⟩

end Rational

/-- Example: the spectrum of one closed generator of degree one is `1`-coconnective. -/
theorem isCoconnective_closedOdd : IsCoconnective 1 (Spec DGExamples.closedOddVertex) :=
  (isCoconnective_spec_iff _).2 isTruncated_one_closedOddVertex

/-- Non-example: it is not `0`-coconnective. -/
theorem not_isCoconnective_closedOdd : ¬ IsCoconnective 0 (Spec DGExamples.closedOddVertex) :=
  fun h => not_isTruncated_zero_closedOddVertex ((isCoconnective_spec_iff _).1 h)

/-- Example: but it is eventually coconnective. -/
theorem isEventuallyCoconnective_closedOdd :
    IsEventuallyCoconnective (Spec DGExamples.closedOddVertex) :=
  ⟨1, isCoconnective_closedOdd⟩

/-- Non-example: the spectrum of a closed generator of degree two is not eventually coconnective. -/
theorem exists_not_isEventuallyCoconnective :
    ∃ A : (animatedAlgebras ℚ) _⦋0⦌, ¬ IsEventuallyCoconnective (Spec A) :=
  exists_forall_not_isTruncated.imp fun _ h ⟨n, hn⟩ => h n ((isCoconnective_spec_iff _).1 hn)

/-! ### Schematic and quasi-compact maps -/

/-- Property: a schematic and quasi-compact map is schematic. -/
theorem isSchematic_of_isSchematicQuasiCompact {f : Y ⟶ Z} (hf : IsSchematicQuasiCompact f) :
    IsSchematic f := fun x => (hf x).1

/-- Finitely many affine opens that form a Zariski atlas. -/
theorem hasFiniteAffineOpenCover_of_isZariskiAtlas {m : ℕ} {y : Fin m → Z.points _⦋0⦌}
    (hy : IsZariskiAtlas Z y) : HasFiniteAffineOpenCover (piZero k) Z.proj := by
  obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hy
  exact ⟨m, P, fun i => ⟨(hP i).1, _, (hP i).2.2⟩, hcov⟩

/-- Example: affine maps are schematic and quasi-compact. -/
theorem isSchematicQuasiCompact_of_isAffineMorphism [Algebra ℚ k] {f : Y ⟶ Z}
    (hf : IsAffineMorphism (Hom.points f)) : IsSchematicQuasiCompact f := fun x => by
  obtain ⟨c, hc⟩ := hf x
  have h := isScheme_of_isStronglyInitial (Z := baseChange f x) hc
  exact ⟨h, h.1, hasFiniteAffineOpenCover_of_isZariskiAtlas (y := fun _ : Fin 1 => c)
    ⟨fun _ => AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hc,
      fun v _ => ⟨0, hc.nonempty_edge v⟩⟩⟩

/-- Example: the identity of every prestack is schematic and quasi-compact. -/
theorem isSchematicQuasiCompact_id [Algebra ℚ k] (Z : Prestack k) :
    IsSchematicQuasiCompact (𝟙 Z) := by
  have := animatedAlgebras.quasicategory k
  have : IsIso (Hom.points (𝟙 Z)) := inferInstanceAs (IsIso (𝟙 Z.points))
  refine isSchematicQuasiCompact_of_isAffineMorphism fun x => ?_
  exact ((FurtherNotions.isAffineMorphismWith_of_isIso FurtherNotions.surjections_comp
    FurtherNotions.edge_mem_surjections_of_isInvertibleEdge Z.property
      (Hom.points (𝟙 Z))).exists_initial x).imp fun _ => And.left

/-- **A prestack is schematic and quasi-compact over the point exactly when it is a quasi-compact
scheme.** -/
theorem isSchematicQuasiCompact_toPoint_iff [Algebra ℚ k] :
    IsSchematicQuasiCompact (toPoint Z) ↔ IsQuasiCompact Z := by
  have := animatedAlgebras.quasicategory k
  constructor
  · intro h
    have hZ := isSchematic_toPoint_iff.1 (isSchematic_of_isSchematicQuasiCompact h)
    obtain ⟨m, P, hP, hcov⟩ := (h (ofAlgebra (k := k) k)).2.2
    choose c hc using fun i => (hP i).2
    exact ⟨hZ, hZ.1, hasFiniteAffineOpenCover_of_isZariskiAtlas
      (isAffineOpenPoint_of_pointFibreProduct (V := Z) isStronglyInitial_ofAlgebra
        (fun i => (hP i).1) c hc hcov)⟩
  · rintro ⟨hZ, -, m, P, hP, hcov⟩ x
    have hx := isSchematic_toPoint_iff.2 hZ x
    refine ⟨hx, hx.1, m, fun i => {v | v.1.1 ∈ P i}, fun i => ⟨(hP i).1.preimage (piZero k)
      ((pointFibreProduct (Hom.points (toPoint Z)) x).ι ≫ fst _ _), ?_⟩, fun v hv => hcov v.1.1 hv⟩
    obtain ⟨c, hc⟩ := isAffineMorphism_of_isStronglyInitial FurtherNotions.hasPushouts_animatedAlgebras
      ((InfinityCat.fullSubcomplex Z.points (P i)).ι ≫ Hom.points (toPoint Z)) (point k).property
      (by
        rw [Category.assoc, Hom.points_proj]
        exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
          (leftFibrations_fullSubcomplex_ι _ fun _ _ => (hP i).1.mem_of_edge) Z.property)
      (hP i).2 ⟨_, isStronglyInitial_ofAlgebra⟩ x
    exact (exists_isStronglyInitial_preimage (S := Set.univ) ⟨c, hc, trivial⟩).imp fun _ => And.left

/-- Example: the plane without its origin is schematic and quasi-compact over the point. -/
theorem isSchematicQuasiCompact_puncturedPlane :
    IsSchematicQuasiCompact (toPoint (FurtherNotions.puncturedPlane ℚ)) :=
  isSchematicQuasiCompact_toPoint_iff.2 isQuasiAffine_puncturedPlane.1.1

/-- Non-example: the space of infinite dimension without its origin is schematic over the point, and
not quasi-compact. -/
theorem not_isSchematicQuasiCompact_puncturedSpace : ¬ IsSchematicQuasiCompact (toPoint
    (FurtherNotions.openLocus
      (⨆ n, PrimeSpectrum.basicOpen (MvPolynomial.X n : MvPolynomial ℕ ℚ)))) := fun h =>
  not_isQuasiCompact_puncturedSpace (isSchematicQuasiCompact_toPoint_iff.1 h)

end ComplementaryLemmas.FinitenessSanity
