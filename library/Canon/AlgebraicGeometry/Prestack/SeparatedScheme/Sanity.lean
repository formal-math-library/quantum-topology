import Canon.AlgebraicGeometry.Prestack.SeparatedScheme
import Canon.DerivedGeometry.PointPrestack
import Canon.Lemmas.DerivedGeometry.AffineOpenBaseChange
import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.OpenLocus.Loops
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.DiscreteEdges
import Canon.Lemmas.DerivedGeometry.LeftFibrationInitial
import Canon.Lemmas.DerivedGeometry.OpensOfOpens
import Canon.Lemmas.DerivedGeometry.SmoothPoints.AffineOpens
import Canon.Lemmas.DerivedGeometry.ZariskiOpenEdges
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UpwardClosed
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineStack
import Canon.Lemmas.FurtherNotions.DerivedSchemes.ClosedAgreement
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLine
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedPlane
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedSpace
import Canon.Lemmas.FurtherNotions.DerivedSchemes.SmoothCharts
import Canon.Lemmas.FurtherNotions.DerivedSchemes.UngluedCover
import Mathlib.NumberTheory.Real.Irrational

/-!
# Tests for separated derived schemes

* **Official notions.**  The quasi-compact schemes are the separated ones among the official
quasi-compact derived schemes (`isQuasiCompact_iff`), the smooth schematic maps are the official
ones (`isSchematicWith_isSmooth_iff`), and a prestack is separated exactly when its map to the point
is (`isSeparatedMap_toPoint_iff`).
* **Affine schemes**, of all animated algebras, are quasi-affine schemes (`isSeparated_spec`,
`isScheme_spec`, `isQuasiAffine_spec`).
* **Open subschemes** of affine schemes are schemes (`isScheme_openLocus`), quasi-affine when they
are quasi-compact (`isQuasiAffine_openLocus`): the plane without its origin is quasi-affine and not
affine (`isQuasiAffine_puncturedPlane`), and the space of infinite dimension without its origin is
not quasi-compact (`not_isQuasiCompact_puncturedSpace`).
* **Open embeddings** of affine schemes are the affine opens
(`isOpenEmbedding_iff_isAffineOpenPoint`); the inclusion of a part of the point is one exactly when
the part is open (`isOpenEmbedding_toPoint_algebraLocus_iff`, `not_isOpenEmbedding_sqrtTwo`).
* **No schemes**: the line with doubled origin is not separated (`not_isSeparated_doubledLine`), two
opens that cover the line without being glued have no descent (`not_isScheme_unglued`), and the
formal line has no atlas (`not_isZariskiAtlas_formalLine`).
* **Schematic maps**: affine maps are schematic (`isSchematic_of_isAffineMorphism`), a prestack is a
scheme exactly when its map to the point is schematic (`isSchematic_toPoint_iff`), and prestacks
that are schematic over a scheme are schemes (`isScheme_of_isSchematic`).  The origin of the line is
no flat map (`not_isSchematicWith_isFlat_origin`).
-/

namespace ComplementaryLemmas.SeparatedSchemeSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.animatedAlgebras InfinityCat
open ComplementaryLemmas.DerivedScheme

noncomputable section

variable {k : Type u} [CommRing k]

/-! ### The official notions -/

/-- A Zariski atlas gives affine Zariski opens that cover. -/
theorem exists_isZariskiOpen_of_isZariskiAtlas {Z : Prestack k} {ι : Type*}
    {y : ι → Z.points _⦋0⦌} (h : IsZariskiAtlas Z y) :
    ∃ P : ι → Set (Z.points _⦋0⦌), (∀ i, IsZariskiOpen (piZero k) Z.proj (P i) ∧
        ∃ hy : y i ∈ (InfinityCat.fullSubcomplex Z.points (P i)).obj (op ⦋0⦌), IsStronglyInitial
          (X := (InfinityCat.fullSubcomplex Z.points (P i) : SSet.{u + 1})) ⟨y i, hy⟩) ∧
      ∀ x, IsField (pointRing (piZero k) Z.proj x) → ∃ i, x ∈ P i := by
  choose P hP using h.1
  refine ⟨P, hP, fun x hx => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := h.2 x hx
  exact ⟨i, (hP i).1.mem_of_edge e ((vertex_mem_fullSubcomplex_iff _).1 (hP i).2.1)⟩

/-- Affine Zariski opens that cover give a Zariski atlas. -/
theorem isZariskiAtlas_of_isZariskiOpen {Z : Prestack k} {ι : Type*}
    {P : ι → Set (Z.points _⦋0⦌)} (hP : ∀ i, IsZariskiOpen (piZero k) Z.proj (P i))
    (c : ∀ i, (InfinityCat.fullSubcomplex Z.points (P i) : SSet.{u + 1}) _⦋0⦌)
    (hc : ∀ i, IsStronglyInitial (c i))
    (h : ∀ x, IsField (pointRing (piZero k) Z.proj x) → ∃ i, x ∈ P i) :
    IsZariskiAtlas Z fun i => (c i).1 := by
  refine ⟨fun i => ⟨P i, hP i, (c i).2, hc i⟩, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := h x hx
  exact ⟨i, ((hc i).nonempty_edge ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩).map fun e =>
    e.map (InfinityCat.fullSubcomplex Z.points (P i)).ι⟩

/-- Agreement: the quasi-compact schemes of the source are the separated ones among the official
quasi-compact derived schemes. -/
theorem isQuasiCompact_iff {Z : Prestack k} :
    IsQuasiCompact Z ↔ Z.IsQuasiCompactScheme ∧ IsSeparated Z := by
  refine ⟨fun h => ⟨h.2, h.1.2.1⟩, fun h => ⟨⟨h.1.1, h.2, ?_⟩, h.1⟩⟩
  obtain ⟨n, P, hP, hcov⟩ := h.1.2
  choose hP c hc using hP
  exact ⟨ULift (Fin n), _, isZariskiAtlas_of_isZariskiOpen (fun i => hP i.down)
    (fun i => c i.down) (fun i => hc i.down) fun x hx => (hcov x hx).imp' ULift.up fun _ h => h⟩

/-- Agreement: the smooth schematic maps are the official ones. -/
theorem isSchematicWith_isSmooth_iff {Y Z : Prestack k} {f : Y ⟶ Z} :
    IsSchematicWith {e | IsSmooth e} f ↔ IsSmoothSchematic f := by
  refine ⟨fun h => ⟨fun x => (h.1 x).2.1, fun x => ⟨(h.1 x).1, ?_⟩⟩, fun h => ?_⟩
  · obtain ⟨ι, y, hy, hs⟩ := h.2 x
    obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hy
    exact ⟨ι, P, fun i => ⟨(hP i).1, ⟨y i, (hP i).2.1⟩, (hP i).2.2, hs i⟩, hcov⟩
  · have key : ∀ x : Z.points _⦋0⦌, ∃ (ι : Type u) (y : ι → (baseChange f x).points _⦋0⦌),
        IsZariskiAtlas (baseChange f x) y ∧
          ∀ i, Z.proj.app _ (pointFibreProduct.edge (y i)) ∈ {e | IsSmooth e} := fun x => by
      obtain ⟨-, ι, P, hP, hcov⟩ := h.2 x
      choose hP c hc hs using hP
      exact ⟨ι, _, isZariskiAtlas_of_isZariskiOpen (Z := baseChange f x) hP c hc hcov, hs⟩
    exact ⟨fun x => ⟨(h.2 x).1, h.1 x, (key x).imp fun _ => Exists.imp fun _ => And.left⟩, key⟩

/-! ### Affine schemes -/

/-- Affine schemes are separated: where two functions agree is an affine scheme, with its derived
structure. -/
theorem isSeparated_of_isStronglyInitial {Z : Prestack k} {z : Z.points _⦋0⦌}
    (hz : IsStronglyInitial z) : IsSeparated Z :=
  isAffineMorphismWith_diagonal FurtherNotions.hasPushouts_animatedAlgebras
    ⟨_, isStronglyInitial_ofAlgebra⟩ Z.property hz

/-- Example: affine schemes are separated, those of derived algebras too: two maps of algebras agree
on a derived scheme, for example a map and itself on a loop space. -/
theorem isSeparated_spec (A : (animatedAlgebras k) _⦋0⦌) : IsSeparated (Spec A) :=
  isSeparated_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

/-- The initial point of an affine scheme is a Zariski atlas. -/
theorem isZariskiAtlas_of_isStronglyInitial {Z : Prestack k} {z : Z.points _⦋0⦌}
    (hz : IsStronglyInitial z) : IsZariskiAtlas Z fun _ : PUnit.{u + 1} => z :=
  ⟨fun _ => AffineOpenPoints.isAffineOpenPoint_of_isStronglyInitial hz,
    fun x _ => ⟨⟨⟩, hz.nonempty_edge x⟩⟩

section Rational

variable [Algebra ℚ k]

/-- Prestacks with an initial point are affine schemes, and so schemes. -/
theorem isScheme_of_isStronglyInitial {Z : Prestack k} {z : Z.points _⦋0⦌}
    (hz : IsStronglyInitial z) : IsScheme Z :=
  ⟨FurtherNotions.isDerivedStack_of_isStronglyInitial Z.property hz,
    isSeparated_of_isStronglyInitial hz, _, _, isZariskiAtlas_of_isStronglyInitial hz⟩

/-- Example: affine schemes are schemes. -/
theorem isScheme_spec (A : (animatedAlgebras k) _⦋0⦌) : IsScheme (Spec A) :=
  isScheme_of_isStronglyInitial (HomInitial.isStronglyInitial_identity A)

end Rational

/-! ### Full parts -/

/-- A trivial fibration restricts to one over every full part of its target. -/
theorem isEquivalence_fullSubcomplex {X Y : SSet.{u}} [SSet.Quasicategory X] [SSet.Quasicategory Y]
    {t : X ⟶ Y} (ht : SSet.trivialFibrations t) (P : Set (Y _⦋0⦌))
    {g : (InfinityCat.fullSubcomplex X (t.app _ ⁻¹' P) : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex Y P : SSet.{u})}
    (hg : g ≫ (InfinityCat.fullSubcomplex Y P).ι = (InfinityCat.fullSubcomplex X _).ι ≫ t) :
    IsEquivalence g := by
  refine isEquivalence_of_trivialFibration g fun n => ⟨fun {f b} sq => ?_⟩
  have sq' : CommSq (f ≫ (InfinityCat.fullSubcomplex X _).ι) (SSet.boundary n).ι t
      (b ≫ (InfinityCat.fullSubcomplex Y P).ι) :=
    ⟨by rw [Category.assoc, ← hg, ← Category.assoc, sq.w, Category.assoc]⟩
  have := ht _ (MorphismProperty.monomorphisms.infer_property (SSet.boundary n).ι)
  refine ⟨⟨SSet.Subcomplex.lift sq'.lift (range_le_fullSubcomplex _ fun y => ?_), ?_, ?_⟩⟩
  · have h := congrArg (fun φ => φ.app _ y) sq'.fac_right
    exact (congrArg (· ∈ P) h).mpr ((vertex_mem_fullSubcomplex_iff _).1 (b.app _ y).2)
  · rw [← cancel_mono (InfinityCat.fullSubcomplex X _).ι, Category.assoc, SSet.Subcomplex.lift_ι,
      sq'.fac_left]
  · rw [← cancel_mono (InfinityCat.fullSubcomplex Y P).ι, Category.assoc, hg,
      SSet.Subcomplex.lift_ι_assoc, sq'.fac_right]

/-- A Zariski open set of algebras embeds as an open part of the spectrum of the ground ring. -/
theorem exists_isOpenEmbedding_spec {Z : Prestack k} {P : Set ((animatedAlgebras k) _⦋0⦌)}
    (hP : IsZariskiOpen (piZero k) (𝟙 _) P)
    {e : Z.points ⟶ (InfinityCat.fullSubcomplex (animatedAlgebras k) P : SSet.{u + 1})}
    (he : IsEquivalence e) (hej : e ≫ (InfinityCat.fullSubcomplex _ P).ι = Z.proj) :
    ∃ j : Z ⟶ Spec (ofAlgebra k), IsOpenEmbedding j := by
  have := animatedAlgebras.quasicategory k
  let t : (Spec (ofAlgebra k)).points ⟶ animatedAlgebras k := (Spec (ofAlgebra k)).proj
  have ht : SSet.trivialFibrations t :=
    HomInitial.trivialFibrations_forget isStronglyInitial_ofAlgebra.isHomInitial
  have : SSet.Quasicategory (Spec (ofAlgebra (k := k) k)).points :=
    quasicategory_of_leftFibrations (Spec (ofAlgebra k)).property
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations ht
  let j : Z ⟶ Spec (ofAlgebra k) := ObjectProperty.homMk (Over.homMk (Z.proj ≫ s)
    ((Category.assoc _ _ _).trans ((congrArg (Z.proj ≫ ·) hs).trans (Category.comp_id _))))
  have hjt : Hom.points j ≫ t = Z.proj := Hom.points_proj j
  let P' : Set ((Spec (ofAlgebra (k := k) k)).points _⦋0⦌) := t.app _ ⁻¹' P
  let e' : Z.points ⟶ (InfinityCat.fullSubcomplex (Spec (ofAlgebra k)).points P' : SSet.{u + 1}) :=
    SSet.Subcomplex.lift (Hom.points j) (range_le_fullSubcomplex _ fun z => by
      have h := congrArg (fun φ => φ.app _ z) (hjt.trans hej.symm)
      exact (congrArg (· ∈ P) h).mpr ((vertex_mem_fullSubcomplex_iff _).1 (e.app _ z).2))
  let g : (InfinityCat.fullSubcomplex (Spec (ofAlgebra k)).points P' : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex (animatedAlgebras k) P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift ((InfinityCat.fullSubcomplex _ P').ι ≫ t)
      (range_le_fullSubcomplex _ fun z => (vertex_mem_fullSubcomplex_iff (P := P') _).1 z.2)
  have hg : g ≫ (InfinityCat.fullSubcomplex _ P).ι = (InfinityCat.fullSubcomplex _ P').ι ≫ t :=
    SSet.Subcomplex.lift_ι _ _
  have heg : e' ≫ g = e := by
    rw [← cancel_mono (InfinityCat.fullSubcomplex _ P).ι, Category.assoc, hg,
      ← Category.assoc, SSet.Subcomplex.lift_ι, hjt, hej]
  exact ⟨j, P', e', hP.preimage (piZero k) t, IsEquivalence.of_comp_right
    (isEquivalence_fullSubcomplex ht P hg) (heg ▸ he), SSet.Subcomplex.lift_ι _ _⟩

section OpenLocus

variable (U : TopologicalSpace.Opens (PrimeSpectrum k))

/-- The algebras whose spectrum lies over an open set form a Zariski open. -/
theorem isZariskiOpen_setOf_range_subset : IsZariskiOpen (piZero k) (𝟙 (animatedAlgebras k))
    {A | Set.range (PrimeSpectrum.comap (algebraMap k (piZeroObj A))) ⊆ U} := fun A => by
  refine ⟨⟨PrimeSpectrum.comap (algebraMap k (piZeroObj A)) ⁻¹' U,
    U.isOpen.preimage (PrimeSpectrum.continuous_comap _)⟩, fun B e => ?_⟩
  exact Set.range_subset_iff.trans (Iff.trans (forall_congr' fun q => Iff.of_eq (congrArg
    (· ∈ (U : Set _)) (FurtherNotions.comap_algebraMap_comap (pointMap (piZero k) (𝟙 _) e) q)).symm)
      Set.range_subset_iff.symm)

/-- Open subschemes of an affine scheme are separated. -/
theorem isSeparated_openLocus : IsSeparated (FurtherNotions.openLocus U) :=
  have : Mono (FurtherNotions.openLocus U).proj :=
    inferInstanceAs (Mono (InfinityCat.fullSubcomplex (animatedAlgebras k) _).ι)
  FurtherNotions.isAffineMorphismWith_diagonal_of_mono _

/-- Example: the open subschemes of an affine scheme are schemes, with the localisations of its
ring as atlas. -/
theorem isScheme_openLocus [Algebra ℚ k] : IsScheme (FurtherNotions.openLocus U) := by
  refine ⟨FurtherNotions.isDerivedStack_openLocus U, isSeparated_openLocus U, ?_⟩
  obtain ⟨t, ht⟩ := (PrimeSpectrum.isOpen_iff _).1 U.isOpen
  have hU : (U : Set (PrimeSpectrum k)) = (PrimeSpectrum.zeroLocus t)ᶜ := (compl_eq_comm.1 ht).symm
  choose y hy hs hcov using fun f : t => FurtherNotions.exists_smooth_chart
    (hP := FurtherNotions.range_comap_algebraMap_subset (U := U)) (f := f.1) fun R hR =>
      (FurtherNotions.range_comap_algebraMap_subset_basicOpen_iff.2 hR).trans fun q hq =>
        hU ▸ fun h => hq (h f.2)
  refine ⟨t, y, hy, fun x hx => ?_⟩
  obtain ⟨f, hf, hu⟩ := FurtherNotions.exists_isUnit_algebraMap_of_isField hx (t := t)
    (((vertex_mem_fullSubcomplex_iff _).1 x.2).trans hU.subset)
  exact ⟨⟨f, hf⟩, hcov ⟨f, hf⟩ x hu⟩

variable {U}

/-- Example: the quasi-compact open subschemes of an affine scheme are quasi-affine. -/
theorem isQuasiAffine_openLocus [Algebra ℚ k] (hU : IsCompact (U : Set (PrimeSpectrum k))) :
    IsQuasiAffine (FurtherNotions.openLocus U) := by
  refine ⟨⟨isScheme_openLocus U, FurtherNotions.isQuasiCompactScheme_openLocus U hU⟩,
    ofAlgebra k, ?_⟩
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (FurtherNotions.openLocus U).property
  exact exists_isOpenEmbedding_spec (isZariskiOpen_setOf_range_subset U)
    (isEquivalence_of_isIso (𝟙 _)) (Category.id_comp _)

end OpenLocus

/-- Example: the plane without its origin is quasi-affine, and not affine. -/
theorem isQuasiAffine_puncturedPlane : IsQuasiAffine (FurtherNotions.puncturedPlane ℚ) ∧
    ∀ v : (FurtherNotions.puncturedPlane ℚ).points _⦋0⦌, ¬ IsStronglyInitial v :=
  ⟨isQuasiAffine_openLocus
      ((PrimeSpectrum.isCompact_basicOpen _).union (PrimeSpectrum.isCompact_basicOpen _)),
    FurtherNotions.not_isStronglyInitial_puncturedPlane ℚ⟩

/-- Non-example: the affine space of infinite dimension without its origin is a scheme, and not a
quasi-compact one. -/
theorem not_isQuasiCompact_puncturedSpace : ¬ IsQuasiCompact (FurtherNotions.openLocus
    (⨆ n, PrimeSpectrum.basicOpen (MvPolynomial.X n : MvPolynomial ℕ ℚ))) := fun h =>
  FurtherNotions.not_hasFiniteAffineOpenCover_puncturedSpace h.2.2

/-- Non-example: the line with doubled origin is not separated: the locus where its two embeddings
of the line agree is the line without its origin, which is not closed. -/
theorem not_isSeparated_doubledLine : ¬ IsSeparated (FurtherNotions.doubledPrestack
    (k := Polynomial ℚ) (PrimeSpectrum.basicOpen Polynomial.X)) :=
  FurtherNotions.not_isAffineMorphismWith_diagonal_doubledPrestack Polynomial.X_ne_zero le_rfl
    fun h : PrimeSpectrum.basicOpen (Polynomial.X : Polynomial ℚ) = ⊤ =>
      ((h ▸ trivial : (⟨_, RingHom.ker_isPrime (Polynomial.constantCoeff (R := ℚ))⟩ :
        PrimeSpectrum (Polynomial ℚ)) ∈ PrimeSpectrum.basicOpen Polynomial.X) :)
          Polynomial.coeff_X_zero

/-- Non-example: two opens that cover the line, not glued to each other, are no scheme. -/
theorem not_isScheme_unglued : ¬ IsScheme (FurtherNotions.unglued (Polynomial.X : Polynomial ℚ)) :=
  fun h => FurtherNotions.not_isDerivedStack_unglued Polynomial.not_isUnit_X
    (fun hu => by simpa using hu.map (Polynomial.evalRingHom (1 : ℚ))) h.1

/-- Non-example: the formal line over a field has no Zariski atlas: its affine opens are empty. -/
theorem not_isZariskiAtlas_formalLine {k : Type u} [Field k] {ι : Type*}
    (y : ι → (FurtherNotions.formalLine k).points _⦋0⦌) :
    ¬ IsZariskiAtlas (FurtherNotions.formalLine k) y := by
  rintro ⟨hy, hcov⟩
  obtain ⟨x, hx⟩ := FurtherNotions.exists_isField_pointRing_formalLine k
  obtain ⟨i, ⟨e⟩⟩ := hcov x hx
  obtain ⟨P, hP, hyP, hc⟩ := hy i
  have := FurtherNotions.subsingleton_pointRing_formalLine hP ⟨_, hc⟩
    ((vertex_mem_fullSubcomplex_iff _).1 hyP)
  have : Subsingleton (pointRing (piZero k) (FurtherNotions.formalLine k).proj x) :=
    (pointMap (piZero k) _ e).hom.toRingHom.codomain_trivial
  exact not_subsingleton_iff_nontrivial.2 hx.nontrivial this

/-- Characterisation: the open embeddings of affine schemes are the affine opens. -/
theorem isOpenEmbedding_iff_isAffineOpenPoint {Z : Prestack k} {A : (animatedAlgebras k) _⦋0⦌}
    (j : Spec A ⟶ Z) : IsOpenEmbedding j ↔
      IsAffineOpenPoint Z ((Hom.points j).app _ (Spec.identityPoint A)) := by
  have := animatedAlgebras.quasicategory k
  have hA : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  constructor
  · rintro ⟨P, e, hP, he, hej⟩
    have h : ((e.app _ (Spec.identityPoint A)).1 : Z.points _⦋0⦌) =
        (Hom.points j).app _ (Spec.identityPoint A) :=
      congrArg (fun f : (Spec A).points ⟶ Z.points => f.app _ (Spec.identityPoint A)) hej
    rw [← h]
    exact ⟨P, hP, (e.app _ (Spec.identityPoint A)).2, he.isStronglyInitial_app hA⟩
  · rintro ⟨P, hP, hy, hi⟩
    let e : (Spec A).points ⟶ (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}) :=
      SSet.Subcomplex.lift (Hom.points j) (range_le_fullSubcomplex _ fun v => by
        obtain ⟨a⟩ := hA.nonempty_edge v
        exact hP.mem_of_edge (a.map (Hom.points j)) ((vertex_mem_fullSubcomplex_iff _).1 hy))
    refine ⟨P, e, hP, SSet.leftFibrations.isEquivalence_of_isStronglyInitial (Spec A).property
      (q := (InfinityCat.fullSubcomplex Z.points P).ι ≫ Z.proj) ?_ e (Hom.points_proj j) hA hi, rfl⟩
    exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
      (leftFibrations_fullSubcomplex_ι P fun _ _ a h => hP.mem_of_edge a h) Z.property

/-- Example: affine schemes are quasi-affine. -/
theorem isQuasiAffine_spec [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌) :
    IsQuasiAffine (Spec A) := by
  have h := AffineOpenPoints.isAffineOpenPoint_identityPoint A
  have hA := HomInitial.isStronglyInitial_identity A
  refine ⟨⟨isScheme_spec A, (isScheme_spec A).1, 1, fun _ => Set.univ, fun _ =>
    ⟨isZariskiOpen_univ _ _, _, hA.fullSubcomplex (P := Set.univ) fun _ => trivial⟩,
      fun _ _ => ⟨0, trivial⟩⟩, A, 𝟙 _, (isOpenEmbedding_iff_isAffineOpenPoint _).2 h⟩

/-- The inclusion of a part of the point is an open embedding exactly when the part is a Zariski
open. -/
theorem isOpenEmbedding_toPoint_algebraLocus_iff {P : CommAlgCat.{u} k → Prop}
    {hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S} :
    IsOpenEmbedding (toPoint (algebraLocus P hP)) ↔
      IsZariskiOpen (piZero k) (𝟙 _) (algebraLocusSet P) := by
  have := animatedAlgebras.quasicategory k
  constructor
  · rintro ⟨Q, e, hQ, ⟨-, -, G, -, H, h₀, h₁, -⟩, hej⟩
    have hePQ (v : (algebraLocus P hP).points _⦋0⦌) : (e.app _ v).1 = v.1 :=
      congrArg (fun φ => φ.app _ v) hej
    refine (Set.ext fun A => ⟨fun hA => ?_, fun hA => ?_⟩ : algebraLocusSet P = Q) ▸ hQ
    · exact (congrArg (· ∈ Q) (hePQ ⟨A, (vertex_mem_fullSubcomplex_iff _).2 hA⟩)).mp
        ((vertex_mem_fullSubcomplex_iff _).1 (e.app _ _).2)
    · let B : (InfinityCat.fullSubcomplex (animatedAlgebras k) Q : SSet.{u + 1}) _⦋0⦌ :=
        ⟨A, (vertex_mem_fullSubcomplex_iff _).2 hA⟩
      let a := (MapEdge.component H h₀ h₁ B).map (InfinityCat.fullSubcomplex _ Q).ι
      exact (nonempty_hom_piZero a).elim fun g => hP g
        ((congrArg (· ∈ algebraLocusSet P) (hePQ (G.app _ B))).mpr
          ((vertex_mem_fullSubcomplex_iff _).1 (G.app _ B).2))
  · intro h
    have := quasicategory_of_leftFibrations (algebraLocus P hP).property
    exact ⟨algebraLocusSet P, 𝟙 _, h, isEquivalence_of_isIso (𝟙 _), Category.id_comp _⟩

/-- Non-example: the rational algebras with a square root of two form a part of the spectrum of the
rationals that is not open. -/
theorem not_isOpenEmbedding_sqrtTwo : ¬ IsOpenEmbedding (toPoint (algebraLocus
    (fun R : CommAlgCat.{0} ℚ => ∃ r : R, r * r = 2) fun _ _ g ⟨r, hr⟩ => ⟨g.hom r, by
      rw [← map_mul, hr, map_ofNat]⟩)) := by
  rw [isOpenEmbedding_toPoint_algebraLocus_iff]
  intro h
  obtain ⟨W, hW⟩ := h (ofAlgebra ℚ)
  obtain ⟨i⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := ℚ) ℚ
  obtain ⟨j⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := ℚ) ℝ
  obtain ⟨e⟩ := isStronglyInitial_ofAlgebra.nonempty_edge (ofAlgebra (k := ℚ) ℝ)
  have hR := (hW _ e).1 ⟨j.inv.hom (√2), by
    rw [← map_mul, Real.mul_self_sqrt zero_le_two, map_ofNat]⟩
  have : Nontrivial (piZeroObj (ofAlgebra (k := ℚ) ℝ)) :=
    (CommAlgCat.algEquivOfIso j).toEquiv.nontrivial
  have hQ : IsField (piZeroObj (ofAlgebra (k := ℚ) ℚ)) :=
    (CommAlgCat.algEquivOfIso i).toMulEquiv.isField (Field.toIsField ℚ)
  obtain ⟨r, hr⟩ := (hW _ (SSet.Edge.id _)).2 fun q _ => by
    let := hQ.toField
    have hq := hR ⟨Classical.arbitrary (PrimeSpectrum (piZeroObj (ofAlgebra (k := ℚ) ℝ))), rfl⟩
    exact (Subsingleton.elim (α := PrimeSpectrum (piZeroObj (ofAlgebra (k := ℚ) ℚ))) _ q) ▸ hq
  have h2 : i.hom.hom r * i.hom.hom r = (2 : ℚ) := by rw [← map_mul, hr, map_ofNat]
  refine irrational_sqrt_two ⟨|i.hom.hom r|, ?_⟩
  rw [← abs_mul_abs_self] at h2
  rw [← Real.sqrt_mul_self (Rat.cast_nonneg.2 (abs_nonneg _)), ← Rat.cast_mul, h2, Rat.cast_ofNat]

/-! ### Schematic maps -/

/-- Every schematic map has the trivial property. -/
theorem isSchematicWith_univ_iff {Y Z : Prestack k} {f : Y ⟶ Z} :
    IsSchematicWith Set.univ f ↔ IsSchematic f :=
  ⟨And.left, fun h => ⟨h, fun x => (h x).2.2.imp fun _ => Exists.imp fun _ hy =>
    ⟨hy, fun _ => trivial⟩⟩⟩

/-- A prestack that is schematic over the point with a property has a Zariski atlas of algebras to
which the ground ring maps with that property. -/
theorem exists_isZariskiAtlas_of_isSchematicWith {S : Set ((animatedAlgebras k) _⦋1⦌)}
    {Z : Prestack k} (h : IsSchematicWith S (toPoint Z)) :
    ∃ (ι : Type u) (y : ι → Z.points _⦋0⦌), IsZariskiAtlas Z y ∧
      ∀ i, ∃ e : SSet.Edge (ofAlgebra k) (Z.proj.app _ (y i)), e.edge ∈ S := by
  obtain ⟨ι, y, hy, hS⟩ := h.2 (ofAlgebra (k := k) k)
  obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hy
  refine ⟨ι, fun i => (y i).1.1, isAffineOpenPoint_of_pointFibreProduct (V := Z)
    isStronglyInitial_ofAlgebra (fun i => (hP i).1) (fun i => ⟨y i, (hP i).2.1⟩)
      (fun i => (hP i).2.2) hcov, fun i => ?_⟩
  exact ⟨(slicePointEdge (y i).1.2).ofEq rfl (y i).2.symm, hS i⟩

/-- Non-example: the origin of the line is no flat map to the line. -/
theorem not_isSchematicWith_isFlat_origin : ¬ IsSchematicWith {e | IsFlat e} (toPoint (Spec
    (ofAlgebra (k := Polynomial ℚ)
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})))) := by
  intro h
  let K := Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}
  let A : (animatedAlgebras (Polynomial ℚ)) _⦋0⦌ := ofAlgebra K
  obtain ⟨ι, y, hy, hS⟩ := exists_isZariskiAtlas_of_isSchematicWith h
  have hA : IsStronglyInitial (Spec.identityPoint A) := HomInitial.isStronglyInitial_identity A
  obtain ⟨j⟩ := DiscreteValues.nonempty_piZero_ofAlgebra (k := Polynomial ℚ) K
  have hK : IsField K := (Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1
    (PrincipalIdealRing.isMaximal_of_irreducible Polynomial.irreducible_X)
  have hx : IsField (piZeroObj ((Spec A).proj.app _ (Spec.identityPoint A))) ∧
      algebraMap (Polynomial ℚ) (piZeroObj ((Spec A).proj.app _ (Spec.identityPoint A)))
        Polynomial.X = 0 := by
    rw [Spec.proj_identityPoint]
    refine ⟨(CommAlgCat.algEquivOfIso j).toMulEquiv.isField hK,
      (CommAlgCat.algEquivOfIso j).injective ?_⟩
    rw [AlgEquiv.commutes, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨i, ⟨a⟩⟩ := hy.2 _ hx.1
  obtain ⟨b⟩ := hA.nonempty_edge (y i)
  obtain ⟨d, hd⟩ := hS i
  have hf := RingHom.flat_algebraMap_iff.1
    (DiscreteValues.algebraMap_piZero_of_piZeroMap RingHom.Flat.respectsIso d hd.1)
  have hX : algebraMap (Polynomial ℚ) (piZeroObj ((Spec A).proj.app _ (y i))) Polynomial.X = 0 := by
    have h := (pointMap (piZero _) (Spec A).proj b).hom.commutes Polynomial.X
    exact h.symm.trans ((congrArg _ hx.2).trans (map_zero _))
  have hreg : IsSMulRegular (piZeroObj ((Spec A).proj.app _ (y i)))
      (algebraMap (Polynomial ℚ) (piZeroObj ((Spec A).proj.app _ (y i))) Polynomial.X) :=
    IsSMulRegular.of_flat fun a b hab => mul_left_cancel₀ Polynomial.X_ne_zero hab
  rw [hX] at hreg
  have : Nontrivial (pointRing (piZero _) (Spec A).proj (Spec.identityPoint A)) :=
    hx.1.nontrivial
  have : Nontrivial (piZeroObj ((Spec A).proj.app _ (y i))) :=
    (pointMap (piZero _) (Spec A).proj a).hom.toRingHom.domain_nontrivial
  exact one_ne_zero (hreg ((zero_smul _ _).trans (zero_smul _ (0 : piZeroObj _)).symm))

section Rational

variable [Algebra ℚ k] {Y Z : Prestack k} {f : Y ⟶ Z}

/-- Affine maps are schematic. -/
theorem isSchematic_of_isAffineMorphism (hf : IsAffineMorphism (Hom.points f)) : IsSchematic f :=
  fun x => (hf x).elim fun _ hc => isScheme_of_isStronglyInitial (Z := baseChange f x) hc

/-- Affine maps whose maps of algebras have a property are schematic with that property. -/
theorem isSchematicWith_of_isAffineMorphismWith {S : Set ((animatedAlgebras k) _⦋1⦌)}
    (hf : IsAffineMorphismWith Z.proj S (Hom.points f)) : IsSchematicWith S f :=
  ⟨isSchematic_of_isAffineMorphism fun x => (hf.exists_initial x).imp fun _ => And.left,
    fun x => (hf.exists_initial x).elim fun c hc => ⟨PUnit, fun _ => c,
      isZariskiAtlas_of_isStronglyInitial (Z := baseChange f x) hc.1, fun _ => hc.2⟩⟩

/-- The identity of every prestack is schematic. -/
theorem isSchematic_id (Z : Prestack k) : IsSchematic (𝟙 Z) := by
  have := animatedAlgebras.quasicategory k
  have : IsIso (Hom.points (𝟙 Z)) := inferInstanceAs (IsIso (𝟙 Z.points))
  exact isSchematic_of_isAffineMorphism fun x => ((FurtherNotions.isAffineMorphismWith_of_isIso
    FurtherNotions.surjections_comp FurtherNotions.edge_mem_surjections_of_isInvertibleEdge Z.property
      (Hom.points (𝟙 Z))).exists_initial x).imp fun _ => And.left

omit [Algebra ℚ k] in
/-- Agreement: a prestack is separated exactly when its map to the point is. -/
theorem isSeparatedMap_toPoint_iff : IsSeparatedMap (toPoint Z) ↔ IsSeparated Z := by
  have h := FurtherNotions.isAffineMorphismWith_diagonal_iff_forall (g := Hom.points (toPoint Z))
    Z.property (point k).property
  rw [Hom.points_proj] at h
  exact ⟨fun H => h.2 fun x b hb => hb ▸ H x, fun H x => h.1 H x _ rfl⟩

/-- **A prestack is a scheme exactly when its map to the point is schematic**: the products of a
scheme with affine schemes are schemes. -/
theorem isSchematic_toPoint_iff : IsSchematic (toPoint Z) ↔ IsScheme Z := by
  have := animatedAlgebras.quasicategory k
  constructor
  · intro h
    obtain ⟨ι, y, hy, -⟩ := exists_isZariskiAtlas_of_isSchematicWith (isSchematicWith_univ_iff.2 h)
    exact ⟨FurtherNotions.isDerivedStack_of_baseChange isStronglyInitial_ofAlgebra
      (h (ofAlgebra (k := k) k)).1, isSeparatedMap_toPoint_iff.1 fun x => (h x).2.1, ι, y, hy⟩
  · rintro ⟨hZ, hs, ι, y, hy⟩ x
    refine ⟨FurtherNotions.isDerivedStack_baseChange hZ (FurtherNotions.isDerivedStack_of_isStronglyInitial
      (point k).property isStronglyInitial_ofAlgebra) _ x, isSeparatedMap_toPoint_iff.2 hs x, ι, ?_⟩
    obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hy
    have key (i : ι) : ∃ c : (InfinityCat.fullSubcomplex
        (pointFibreProduct (Hom.points (toPoint Z)) x : SSet.{u + 1}) {v | v.1.1 ∈ P i} :
          SSet.{u + 1}) _⦋0⦌, IsStronglyInitial c := by
      obtain ⟨c, hc⟩ := isAffineMorphism_of_isStronglyInitial
        FurtherNotions.hasPushouts_animatedAlgebras
        ((InfinityCat.fullSubcomplex Z.points (P i)).ι ≫ Hom.points (toPoint Z)) (point k).property
        (by
          rw [Category.assoc, Hom.points_proj]
          exact MorphismProperty.comp_mem SSet.leftHornInclusions.{u + 1}.rlp _ _
            (leftFibrations_fullSubcomplex_ι _ fun _ _ => (hP i).1.mem_of_edge) Z.property)
        ⟨_, (hP i).2.2⟩ ⟨_, isStronglyInitial_ofAlgebra⟩ x
      exact (exists_isStronglyInitial_preimage (S := Set.univ) ⟨c, hc, trivial⟩).imp
        fun _ => And.left
    choose c hc using key
    refine ⟨_, isZariskiAtlas_of_isZariskiOpen (Z := baseChange (toPoint Z) x) (fun i => ?_) c hc
      fun v hv => hcov v.1.1 hv⟩
    exact (hP i).1.preimage (piZero k) ((pointFibreProduct (Hom.points (toPoint Z)) x).ι ≫ fst _ _)

end Rational

/-! ### Schemes over a scheme -/

/-- Zariski atlases go along maps of prestacks that are trivial fibrations. -/
theorem isZariskiAtlas_of_trivialFibration {W V : Prestack k} {φ : W ⟶ V}
    (h : SSet.trivialFibrations (Hom.points φ)) {ι : Type*} {w : ι → W.points _⦋0⦌}
    (hw : IsZariskiAtlas W w) : IsZariskiAtlas V fun i => (Hom.points φ).app _ (w i) := by
  let t := Hom.points φ
  obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hw
  obtain ⟨s, hs⟩ := SSet.exists_section_of_trivialFibrations h
  have hts (x : V.points _⦋0⦌) : t.app _ (s.app _ x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) x
  have hsV : s ≫ W.proj = V.proj := by
    rw [← Hom.points_proj φ, ← Category.assoc, hs, Category.id_comp]
  have hPQ (i : ι) (z : W.points _⦋0⦌) : t.app _ z ∈ s.app (op ⦋0⦌) ⁻¹' P i ↔ z ∈ P i := by
    obtain ⟨e₁⟩ := nonempty_edge_of_trivialFibration h
      ((SSet.Edge.id (t.app _ z)).ofEq (hts (t.app _ z)).symm rfl)
    obtain ⟨e₂⟩ := nonempty_edge_of_trivialFibration h
      ((SSet.Edge.id (t.app _ z)).ofEq rfl (hts (t.app _ z)).symm)
    exact ⟨(hP i).1.mem_of_edge e₁, (hP i).1.mem_of_edge e₂⟩
  have hcP (i : ι) : w i ∈ P i := (vertex_mem_fullSubcomplex_iff _).1 (hP i).2.1
  refine ⟨fun i => ⟨s.app _ ⁻¹' P i, hsV ▸ (hP i).1.preimage (piZero k) s,
    (vertex_mem_fullSubcomplex_iff _).2 ((hPQ i _).2 (hcP i)),
      (LeftLocalization.isStronglyInitial_preimage_iff h (hPQ i) (hcP i)).2 (hP i).2.2⟩,
    fun x hx => ?_⟩
  obtain ⟨i, ⟨e⟩⟩ := hw.2 (s.app _ x) (by rw [← hsV] at hx; exact hx)
  exact ⟨i, ⟨(e.map t).ofEq rfl (hts x)⟩⟩

/-- Prestacks separated over a separated one are separated. -/
theorem isSeparated_of_isSeparatedMap {Y Z : Prestack k} {f : Y ⟶ Z}
    (hf : SSet.leftFibrations (Hom.points f)) (h : IsSeparatedMap f) (hZ : IsSeparated Z) :
    IsSeparated Y := by
  have h₁ := FurtherNotions.isAffineMorphismWith_diagonal_iff_forall hf Z.property
  rw [FurtherNotions.isAffineMorphismWith_diagonal_iff hf Z.property, Hom.points_proj] at h₁
  have h₂ := FurtherNotions.isAffineMorphismWith_surjections_diagonal_comp hf Z.property
    (p := 𝟙 (animatedAlgebras k)) (SSet.leftHornInclusions.rlp.id_mem _)
    (by rw [Category.comp_id, Hom.points_proj]; exact h₁.2 fun x b hb => hb ▸ h x)
    (by rw [Category.comp_id]
        exact (FurtherNotions.isAffineMorphismWith_absoluteDiagonal_iff Z.property).1 hZ)
  refine (FurtherNotions.isAffineMorphismWith_absoluteDiagonal_iff Y.property).2 ?_
  rw [Category.comp_id] at h₂
  have e : Y.obj.hom = Hom.points f ≫ Z.proj := (Hom.points_proj f).symm
  rw [e]
  exact h₂

/-- The base change of a map to an affine open is the part of the source over it. -/
theorem exists_trivialFibration_baseChange {Y Z : Prestack k} (f : Y ⟶ Z) {z : Z.points _⦋0⦌}
    {P : Set (Z.points _⦋0⦌)} (hP : ∀ x y, SSet.Edge x y → x ∈ P → y ∈ P)
    (hz : z ∈ (InfinityCat.fullSubcomplex Z.points P).obj (op ⦋0⦌))
    (h : IsStronglyInitial (X := (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1})) ⟨z, hz⟩) :
    ∃ φ : baseChange f z ⟶ subprestack Y (P := (Hom.points f).app _ ⁻¹' P)
        fun _ _ e => hP _ _ (e.map (Hom.points f)),
      SSet.trivialFibrations (Hom.points φ) ∧ ∀ v, ((Hom.points φ).app (op ⦋0⦌) v).1 = v.1.1 := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations Z.property
  let σ := altSlice.forget (SSet.const z : Δ[0] ⟶ Z.points)
  have hzP : z ∈ P := (vertex_mem_fullSubcomplex_iff _).1 hz
  have hid := HomInitial.isStronglyInitial_identity z
  let p : altSlice (SSet.const z : Δ[0] ⟶ Z.points) ⟶
      (InfinityCat.fullSubcomplex Z.points P : SSet.{u + 1}) :=
    SSet.Subcomplex.lift σ (range_le_fullSubcomplex _ fun v => hP _ _ (slicePointEdge v) hzP)
  have hp : SSet.trivialFibrations p := by
    refine trivialFibrations_of_isStronglyInitial (LeftLocalization.leftFibrations_of_comp_mono
      (InfinityCat.fullSubcomplex Z.points P).ι (altSlice.leftFibrations_forget _)) hid ?_
    have hpz : p.app _ (sliceIdentity z) = ⟨z, hz⟩ := Subtype.ext (SSet.yonedaEquiv_const z)
    exact hpz.symm ▸ h
  let q : (pointFibreProduct (Hom.points f) z : SSet.{u + 1}) ⟶
      (InfinityCat.fullSubcomplex Y.points ((Hom.points f).app _ ⁻¹' P) : SSet.{u + 1}) :=
    SSet.Subcomplex.lift ((pointFibreProduct (Hom.points f) z).ι ≫ fst _ _)
      (range_le_fullSubcomplex _ fun v => by
        have h := hP _ _ (slicePointEdge v.1.2) hzP
        exact (congrArg (· ∈ P) v.2).mpr h)
  obtain ⟨f', sq⟩ : ∃ f', IsPullback
      (InfinityCat.fullSubcomplex Y.points ((Hom.points f).app _ ⁻¹' P)).ι f' (Hom.points f)
        (InfinityCat.fullSubcomplex Z.points P).ι := by
    have e : (InfinityCat.fullSubcomplex Z.points P).preimage (Hom.points f) =
        InfinityCat.fullSubcomplex Y.points ((Hom.points f).app _ ⁻¹' P) :=
      (preimage_fullSubcomplex_eq (Hom.points f) (𝟙 _) fun _ => Iff.rfl).trans
        (Subfunctor.ext rfl)
    exact e ▸ ⟨_, LeftLocalization.isPullback_fromPreimage _ _⟩
  have sq' : IsPullback q ((pointFibreProduct (Hom.points f) z).ι ≫ snd _ _) f' p := by
    refine IsPullback.of_right ?_ ?_ sq
    · rw [SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι]
      exact isPullback_fibreProduct _ _
    · rw [← cancel_mono (InfinityCat.fullSubcomplex Z.points P).ι, Category.assoc, ← sq.w,
        Category.assoc, SSet.Subcomplex.lift_ι, SSet.Subcomplex.lift_ι_assoc]
      exact (isPullback_fibreProduct _ _).w
  exact ⟨ObjectProperty.homMk (Over.homMk q rfl), SSet.trivialFibrations_of_isPullback sq'.flip hp,
    fun _ => rfl⟩

/-- **A prestack that is schematic over a scheme is a scheme.** -/
theorem isScheme_of_isSchematic [Algebra ℚ k] {Y Z : Prestack k} {f : Y ⟶ Z}
    (hf : SSet.leftFibrations (Hom.points f)) (h : IsSchematic f) (hZ : IsScheme Z) :
    IsScheme Y := by
  obtain ⟨hd, hs, ι, z, hz⟩ := hZ
  refine ⟨FurtherNotions.isDerivedStack_of_forall_baseChange hf hd fun x => (h x).1,
    isSeparated_of_isSeparatedMap hf (fun x => (h x).2.1) hs, ?_⟩
  obtain ⟨P, hP, hcov⟩ := exists_isZariskiOpen_of_isZariskiAtlas hz
  choose κ y hy using fun i => (h (z i)).2.2
  choose φ hφ hv using fun i => exists_trivialFibration_baseChange f
    (fun _ _ => (hP i).1.mem_of_edge) (hP i).2.1 (hP i).2.2
  have key (i : ι) := isZariskiAtlas_of_trivialFibration (hφ i) (hy i)
  have hPf (i : ι) : IsZariskiOpen (piZero k) Y.proj ((Hom.points f).app _ ⁻¹' P i) :=
    Hom.points_proj f ▸ (hP i).1.preimage (piZero k) (Hom.points f)
  refine ⟨Σ i, κ i, fun a => (y a.1 a.2).1.1, fun a => ?_, fun x hx => ?_⟩
  · have h := IsAffineOpenPoint.of_subprestack (hPf a.1) ((key a.1).1 a.2)
    rwa [hv] at h
  · obtain ⟨i, hi⟩ := hcov ((Hom.points f).app _ x) (by
      rw [← Hom.points_proj f] at hx
      exact hx)
    obtain ⟨j, ⟨e⟩⟩ := (key i).2 ⟨x, (vertex_mem_fullSubcomplex_iff _).2 hi⟩ hx
    exact ⟨⟨i, j⟩, ⟨(e.map (InfinityCat.fullSubcomplex Y.points _).ι).ofEq (hv i _) rfl⟩⟩

end

end ComplementaryLemmas.SeparatedSchemeSanity
