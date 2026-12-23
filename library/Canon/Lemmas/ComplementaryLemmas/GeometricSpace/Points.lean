import Canon.AlgebraicGeometry.FunctorOfPoints
import Canon.Lemmas.ComplementaryLemmas.GeometricSpace.Colimit

/-!
# The points of the colimit of the spectra over a functor

## Main definitions

* `ComplementaryLemmas.GeometricSpace.homeomorph`: the geometric points of a functor `X`, with the topology
  given by the open subfunctors, form the underlying space of the colimit of the spectra over `X`.
-/

universe t v u

open CategoryTheory Limits Opposite TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FunctorOfPoints

noncomputable section

namespace ComplementaryLemmas.GeometricSpace

variable {R : Type u} [CommRing R] (X : CommAlgCat.{v} R ⥤ Type t)

instance : EssentiallySmall.{max u (v + 1) t} X.Elementsᵒᵖ := by
  have : Small.{max u (v + 1) t} X.Elementsᵒᵖ := small_self _
  have : LocallySmall.{max u (v + 1) t} X.Elementsᵒᵖ := locallySmall_max.{max u (v + 1) t, v}
  exact essentiallySmall_of_small_of_locallySmall _

variable {X} {A B : CommAlgCat.{v} R}

/-- The point of the colimit that belongs to an element of `X(B)` and a prime ideal of `B`. -/
def point (x : X.obj B) (p : PrimeSpectrum B) : (colimit (spectraOver X)).toTopCat :=
  (colimit.ι (spectraOver X) (op ⟨B, x⟩)).base (PrimeSpectrum.comap ULift.ringEquiv.toRingHom p)

theorem point_map (f : B ⟶ A) (x : X.obj B) (p : PrimeSpectrum A) :
    point (X.map f x) p = point x (PrimeSpectrum.comap f.hom.toRingHom p) := by
  let φ : X.elementsMk B x ⟶ X.elementsMk A (X.map f x) := CategoryOfElements.homMk _ _ f rfl
  exact congrArg (fun g => g.base (PrimeSpectrum.comap ULift.ringEquiv.toRingHom p))
    (colimit.w (spectraOver X) φ.op).symm

theorem exists_point_eq (P : (colimit (spectraOver X)).toTopCat) :
    ∃ (B : CommAlgCat.{v} R) (x : X.obj B) (p : PrimeSpectrum B), point x p = P := by
  obtain ⟨⟨B, x⟩, p, rfl⟩ := exists_ι_eq P
  exact ⟨B, x, PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom p, rfl⟩

theorem isOpen_iff (S : Set (colimit (spectraOver X)).toTopCat) :
    IsOpen S ↔ ∀ (B : CommAlgCat.{v} R) (x : X.obj B), IsOpen {p | point x p ∈ S} := by
  rw [isOpen_colimit_iff]
  refine ⟨fun h B x => (h (op ⟨B, x⟩)).preimage (PrimeSpectrum.continuous_comap _), fun h => ?_⟩
  rintro ⟨B, x⟩
  exact (h B x).preimage (PrimeSpectrum.continuous_comap ULift.ringEquiv.symm.toRingHom)

/-- Compatible functions on the spectra over `X` give a function on the points of the colimit. -/
theorem exists_desc {T : Type (max u (v + 1) t)}
    (g : ∀ ⦃B : CommAlgCat.{v} R⦄, X.obj B → PrimeSpectrum B → T)
    (hg : ∀ ⦃A B : CommAlgCat.{v} R⦄ (f : B ⟶ A) (x : X.obj B) (p : PrimeSpectrum A),
      g (X.map f x) p = g x (PrimeSpectrum.comap f.hom.toRingHom p)) :
    ∃ h : (colimit (spectraOver X)).toTopCat → T,
      ∀ ⦃B : CommAlgCat.{v} R⦄ (x : X.obj B) (p : PrimeSpectrum B), h (point x p) = g x p := by
  let c : Cocone (spectraOver X ⋙ LocallyRingedSpace.forgetToTop ⋙ forget TopCat) :=
    { pt := T
      ι := { app := fun j => TypeCat.ofHom fun p =>
              g j.unop.2 (PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom p)
             naturality := fun i j f => by
              ext p
              have h := hg f.unop.1 j.unop.2
                (PrimeSpectrum.comap ULift.ringEquiv.symm.toRingHom p)
              rw [f.unop.2] at h
              exact h.symm } }
  refine ⟨(isColimitPoints (spectraOver X)).desc c, fun B x p => ?_⟩
  exact congrArg (fun φ => φ (PrimeSpectrum.comap ULift.ringEquiv.toRingHom p))
    ((isColimitPoints (spectraOver X)).fac c (op ⟨B, x⟩))

theorem subsingleton_primeSpectrum {F : Type*} [CommRing F] (hF : IsField F) :
    Subsingleton (PrimeSpectrum F) := by
  let := hF.toField
  exact inferInstanceAs (Subsingleton (PrimeSpectrum F))

/-- The kernel of a homomorphism to a field, a prime ideal. -/
def kernel {F : CommAlgCat.{v} R} (hF : IsField F) (f : B ⟶ F) : PrimeSpectrum B :=
  have := hF.isDomain
  ⟨RingHom.ker f.hom.toRingHom, RingHom.ker_isPrime _⟩

/-- The element of `X` at the residue field of a prime ideal of `B`. -/
def fieldPoint (x : X.obj B) (p : PrimeSpectrum B) : FieldPoint X :=
  ⟨⟨CommAlgCat.of R p.asIdeal.ResidueField, Field.toIsField _⟩,
    X.map (CommAlgCat.ofHom (IsScalarTower.toAlgHom R B p.asIdeal.ResidueField)) x⟩

/-- The geometric point of a field-valued point. -/
def toGeometric (q : FieldPoint X) : GeometricPoint X := Quot.mk _ q

theorem exists_toGeometric (P : GeometricPoint X) : ∃ q, toGeometric q = P := Quot.exists_rep P

theorem mk_fieldPoint_eq {F : CommAlgCat.{v} R} (hF : IsField F) (f : B ⟶ F) (x : X.obj B) :
    toGeometric (fieldPoint x (kernel hF f)) = toGeometric ⟨⟨F, hF⟩, X.map f x⟩ := by
  let p := kernel hF f
  have hunit : p.asIdeal.primeCompl ≤ (IsUnit.submonoid F).comap f.hom := by
    intro a ha
    obtain ⟨b, hb⟩ := hF.mul_inv_cancel fun h => ha (RingHom.mem_ker.2 h)
    exact IsUnit.of_mul_eq_one _ hb
  let l := CommAlgCat.ofHom (Ideal.ResidueField.liftₐ p.asIdeal f.hom le_rfl hunit)
  have h : CommAlgCat.ofHom (IsScalarTower.toAlgHom R B p.asIdeal.ResidueField) ≫ l = f :=
    CommAlgCat.hom_ext (AlgHom.ext fun b =>
      Ideal.ResidueField.liftₐ_algebraMap p.asIdeal f.hom le_rfl hunit b)
  refine Quot.sound ⟨F, hF, l, 𝟙 F, ?_⟩
  change X.map l (X.map _ x) = X.map (𝟙 F) (X.map f x)
  rw [← Functor.map_comp_apply, h, Functor.map_id_apply]

/-- The map from the geometric points of `X` to the colimit of the spectra over `X`. -/
def toSpace : GeometricPoint X → (colimit (spectraOver X)).toTopCat :=
  Quot.lift (fun q => point q.2 (kernel q.1.2 (𝟙 _))) (by
    rintro ⟨⟨F, hF⟩, x⟩ ⟨⟨F', hF'⟩, x'⟩ ⟨L, hL, i, j, h⟩
    have := subsingleton_primeSpectrum hF
    have := subsingleton_primeSpectrum hF'
    have h1 := point_map i x (kernel hL (𝟙 L))
    have h2 := point_map j x' (kernel hL (𝟙 L))
    rw [Subsingleton.elim (PrimeSpectrum.comap _ _) (kernel hF (𝟙 F))] at h1
    rw [Subsingleton.elim (PrimeSpectrum.comap _ _) (kernel hF' (𝟙 F'))] at h2
    exact h1.symm.trans ((congrArg (fun y => point y _) h).trans h2))

theorem toSpace_mk {F : CommAlgCat.{v} R} (hF : IsField F) (x : X.obj F) (p : PrimeSpectrum F) :
    toSpace (toGeometric ⟨⟨F, hF⟩, x⟩) = point x p := by
  have := subsingleton_primeSpectrum hF
  exact congrArg (point x) (Subsingleton.elim _ _)

theorem toSpace_fieldPoint (x : X.obj B) (p : PrimeSpectrum B) :
    toSpace (toGeometric (fieldPoint x p)) = point x p := by
  refine (toSpace_mk _ _ ⊥).trans ((point_map _ x ⊥).trans (congrArg (point x) ?_))
  exact PrimeSpectrum.ext (Ideal.ext fun b => Ideal.algebraMap_residueField_eq_zero)

theorem bijective_toSpace : Function.Bijective (toSpace (X := X)) := by
  obtain ⟨h, hh⟩ := exists_desc (X := X) (fun B x p => toGeometric (fieldPoint x p))
    (fun A B f x p => by
      have h := mk_fieldPoint_eq (X := X) (Field.toIsField p.asIdeal.ResidueField)
        (f ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom R A p.asIdeal.ResidueField)) x
      rw [Functor.map_comp_apply] at h
      refine h.symm.trans (congrArg (fun q => toGeometric (fieldPoint x q)) ?_)
      exact PrimeSpectrum.ext (Ideal.ext fun b => Ideal.algebraMap_residueField_eq_zero))
  refine Function.bijective_iff_has_inverse.2 ⟨h, ?_, ?_⟩
  · intro P
    obtain ⟨⟨⟨F, hF⟩, x⟩, rfl⟩ := exists_toGeometric P
    refine (hh _ _).trans ((mk_fieldPoint_eq hF (𝟙 F) x).trans ?_)
    rw [Functor.map_id_apply]
  · intro P
    obtain ⟨B, x, p, rfl⟩ := exists_point_eq P
    rw [hh, toSpace_fieldPoint]

/-- A subfunctor is open if its pullback to every spectrum is the complement of a closed set. -/
def IsOpenSub (U : Subfunctor X) : Prop :=
  ∀ (B : CommAlgCat.{v} R) (x : X.obj B), ∃ I : Ideal B,
    ∀ (A : CommAlgCat.{v} R) (f : B ⟶ A), X.map f x ∈ U.obj A ↔ Ideal.map f.hom I = ⊤

theorem map_eq_top_iff {F : CommAlgCat.{v} R} (hF : IsField F) (f : B ⟶ F) (I : Ideal B) :
    Ideal.map f.hom I = ⊤ ↔ ¬ I ≤ (kernel hF f).asIdeal := by
  let := hF.toField
  have h : I ≤ (kernel hF f).asIdeal ↔ Ideal.map f.hom I = ⊥ :=
    (Ideal.map_eq_bot_iff_le_ker f.hom).symm
  rw [h]
  exact ⟨fun h h' => bot_ne_top (h'.symm.trans h), (Ideal.eq_bot_or_top _).resolve_left⟩

/-- Whether a field-valued point lies in an open subfunctor does not change in a field extension. -/
theorem map_mem_iff {U : Subfunctor X} (hU : IsOpenSub U) {F L : CommAlgCat.{v} R} (hF : IsField F)
    (hL : IsField L) (i : F ⟶ L) (x : X.obj F) : X.map i x ∈ U.obj L ↔ x ∈ U.obj F := by
  obtain ⟨I, hI⟩ := hU F x
  have h := hI F (𝟙 F)
  rw [Functor.map_id_apply] at h
  have := subsingleton_primeSpectrum hF
  rw [hI, h, map_eq_top_iff hL, map_eq_top_iff hF,
    Subsingleton.elim (kernel hL i) (kernel hF (𝟙 F))]

theorem mk_mem_geometricSet_iff {U : Subfunctor X} (hU : IsOpenSub U) (q : FieldPoint X) :
    toGeometric q ∈ geometricSet U ↔ q.2 ∈ U.obj q.1.1 := by
  let f : GeometricPoint X → Prop := Quot.lift (fun q => q.2 ∈ U.obj q.1.1) (by
    rintro ⟨⟨F, hF⟩, x⟩ ⟨⟨F', hF'⟩, x'⟩ ⟨L, hL, i, j, h⟩
    exact propext ((map_mem_iff hU hF hL i x).symm.trans
      ((iff_of_eq (congrArg (· ∈ U.obj L) h)).trans (map_mem_iff hU hF' hL j x'))))
  exact ⟨fun ⟨q', h, hq'⟩ => (congrArg f h).mp hq', fun h => ⟨q, rfl, h⟩⟩

/-- The subfunctor of the elements whose points all lie in a given set. -/
def subOf (S : Set (colimit (spectraOver X)).toTopCat) : Subfunctor X where
  obj A := {x | ∀ p, point x p ∈ S}
  map f x hx p := by
    rw [point_map]
    exact hx _

theorem isOpenSub_subOf {S : Set (colimit (spectraOver X)).toTopCat} (hS : IsOpen S) :
    IsOpenSub (subOf S) := by
  intro B x
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1
    ((isOpen_iff S).1 hS B x).isClosed_compl
  refine ⟨I, fun A f => ?_⟩
  have h (p : PrimeSpectrum A) : point (X.map f x) p ∈ S ↔ ¬ Ideal.map f.hom I ≤ p.asIdeal := by
    rw [point_map, Ideal.map_le_iff_le_comap]
    have := Set.ext_iff.1 hI (PrimeSpectrum.comap f.hom.toRingHom p)
    exact (not_iff_comm.1 this).symm
  refine (forall_congr' h).trans ⟨fun h' => ?_, fun h' p hp => p.2.ne_top (top_le_iff.1 (h' ▸ hp))⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  exact h' ⟨m, hm.isPrime⟩ hle

theorem geometricSet_subOf (S : Set (colimit (spectraOver X)).toTopCat) :
    geometricSet (subOf S) = toSpace ⁻¹' S := by
  ext P
  constructor
  · rintro ⟨⟨⟨F, hF⟩, x⟩, rfl, hq⟩
    exact hq _
  · intro h
    obtain ⟨⟨⟨F, hF⟩, x⟩, rfl⟩ := exists_toGeometric P
    refine ⟨_, rfl, fun p => ?_⟩
    rw [← toSpace_mk hF]
    exact h

/-- The points of an open subfunctor form an open set. -/
theorem isOpen_image {U : Subfunctor X} (hU : IsOpenSub U) :
    IsOpen (toSpace '' geometricSet U) := by
  refine (isOpen_iff _).2 fun B x => ?_
  obtain ⟨I, hI⟩ := hU B x
  convert (PrimeSpectrum.isClosed_zeroLocus (I : Set B)).isOpen_compl using 1
  ext p
  have h : point x p ∈ toSpace '' geometricSet U ↔ (fieldPoint x p).2 ∈ U.obj _ := by
    rw [← mk_mem_geometricSet_iff hU, ← bijective_toSpace.1.mem_set_image (s := geometricSet U)]
    exact iff_of_eq (congrArg (· ∈ toSpace '' geometricSet U) (toSpace_fieldPoint x p).symm)
  refine h.trans ((hI _ _).trans ((map_eq_top_iff (fieldPoint x p).1.2 _ _).trans (not_congr ?_)))
  refine forall₂_congr fun b _ => ?_
  exact Ideal.algebraMap_residueField_eq_zero

theorem isInducing_toSpace : Topology.IsInducing (toSpace (X := X)) := by
  refine ⟨le_antisymm ?_ (le_generateFrom ?_)⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact isOpen_generateFrom_of_mem ⟨subOf S, isOpenSub_subOf hS, (geometricSet_subOf S).symm⟩
  · rintro _ ⟨U, hU, rfl⟩
    exact ⟨_, isOpen_image hU, bijective_toSpace.1.preimage_image _⟩

variable (X) in
/-- The geometric points of `X` are the points of the colimit of the spectra over `X`. -/
def homeomorph : GeometricPoint X ≃ₜ (colimit (spectraOver X)).toTopCat :=
  IsHomeomorph.homeomorph toSpace (isHomeomorph_iff_isEmbedding_surjective.2
    ⟨⟨isInducing_toSpace, bijective_toSpace.1⟩, bijective_toSpace.2⟩)

/-- A point of `X` with values in a field `F` goes to the image of the point of `Spec F`. -/
theorem homeomorph_mk {F : CommAlgCat.{v} R} (hF : IsField F) (x : X.obj F) (p : PrimeSpectrum F) :
    homeomorph X (Quot.mk _ ⟨⟨F, hF⟩, x⟩) = point x p :=
  toSpace_mk hF x p

end ComplementaryLemmas.GeometricSpace
