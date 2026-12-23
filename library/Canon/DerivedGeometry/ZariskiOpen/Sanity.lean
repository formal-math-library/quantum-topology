import Canon.DerivedGeometry.ZariskiOpen
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.Lemmas.DerivedGeometry.AffineMorphism.LeftFibration
import Canon.Lemmas.DerivedGeometry.AffineOpenCopies
import Canon.Lemmas.DerivedGeometry.AffineZariskiOpens
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldHull
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FieldPoints
import Canon.Lemmas.InfinityCat.UnderNerve
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FiniteSubcover
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLine
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Field.IsField
import Mathlib.RingTheory.DualNumber

/-!
# Tests for Zariski open subprestacks

The prestack corepresented by an algebra `R` is the nerve of the algebras under `R`.  The points
that invert an element form an open; those that kill the variable of `ℚ[t]` do not; the prestack
of points has a finite affine open cover and a disjoint union of infinitely many copies of it
has none.

For prestacks over animated algebras the Zariski opens of `Spec A` are the open subsets of the
spectrum of `π₀ A`, and the algebra of a basic open is étale over `A`.  Opens pull back along maps
of prestacks, are tested on the affine prestacks over a prestack, and are local.  The plane with
doubled origin, a scheme that is not affine, has a finite affine open cover; the formal line has
none, nor have infinitely many copies of a rational point.  A finite affine open cover is the
source's condition: some Zariski opens that are affine derived schemes cover, and every Zariski open
cover has a finite refinement.
-/

namespace DerivedGeometry.ZariskiOpenTests

universe u

open CategoryTheory Simplicial

variable {k : Type u} [CommRing k] (R : CommAlgCat.{u} k)

/-- The prestack corepresented by an algebra. -/
def spec : nerve (Under R) ⟶ nerve (CommAlgCat.{u} k) :=
  nerveMap (Under.forget R)

/-- The structure map of a point. -/
def structureMap (x : (nerve (Under R)) _⦋0⦌) : R ⟶ pointRing (𝟙 _) (spec R) x :=
  (nerveEquiv x : Under R).hom

theorem structureMap_comp {x y : (nerve (Under R)) _⦋0⦌} (e : SSet.Edge x y) :
    structureMap R x ≫ pointMap (𝟙 _) (spec R) e = structureMap R y := by
  obtain ⟨x, rfl⟩ := (nerveEquiv (C := Under R)).symm.surjective x
  obtain ⟨y, rfl⟩ := (nerveEquiv (C := Under R)).symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.homEquiv.symm.surjective e
  have h : pointMap (𝟙 _) (spec R) (nerve.homEquiv.symm f) = (Under.forget R).map f :=
    nerve.homEquiv_edgeMk_map_nerveMap (C := Under R) f (Under.forget R)
  rw [h]
  exact Under.w f

/-- The points that invert `r`. -/
def invertible (r : R) : Set ((nerve (Under R)) _⦋0⦌) :=
  {x | IsUnit ((structureMap R x).hom r)}

theorem isUnit_iff_range_subset {A A' : Type u} [CommRing A] [CommRing A'] (f : A →+* A') (a : A) :
    IsUnit (f a) ↔ Set.range (PrimeSpectrum.comap f) ⊆ (PrimeSpectrum.basicOpen a : Set _) := by
  constructor
  · rintro h _ ⟨q, rfl⟩ hq
    exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hq h)
  · intro h
    by_contra hu
    obtain ⟨m, hm, hle⟩ := exists_max_ideal_of_mem_nonunits hu
    exact h ⟨⟨m, hm.isPrime⟩, rfl⟩ hle

/-- The points that invert an element form a Zariski open. -/
theorem isZariskiOpen_invertible (r : R) :
    IsZariskiOpen (𝟙 _) (spec R) (invertible R r) := fun x => by
  refine ⟨PrimeSpectrum.basicOpen ((structureMap R x).hom r), fun y e => ?_⟩
  rw [← isUnit_iff_range_subset]
  change IsUnit ((structureMap R y).hom r) ↔ _
  rw [← structureMap_comp R e]
  rfl

/-- All points form a Zariski open. -/
theorem isZariskiOpen_univ : IsZariskiOpen (𝟙 _) (spec R) Set.univ :=
  fun _ => ⟨⊤, fun _ _ => ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩

/-- The points of the prestack corepresented by an algebra form a left fibration. -/
theorem leftFibrations_spec : SSet.leftFibrations (spec R) :=
  InfinityCat.leftFibrations_nerveMap_under R

/-- Example: the prestack corepresented by an algebra is covered by itself. -/
theorem hasFiniteAffineOpenCover_spec :
    HasFiniteAffineOpenCover (𝟙 _) (spec R) (leftFibrations_spec R) := by
  refine ⟨1, fun _ => Set.univ, fun _ => ⟨isZariskiOpen_univ R, ?_⟩, fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨nerveEquiv.symm (Under.mk (𝟙 R)), fun _ => trivial⟩, fun n σ hσ => ?_⟩
  have h := (InfinityCat.StronglyInitialSanity.isStronglyInitial_nerve_iff
    (Under.mk (𝟙 R))).2 ⟨Under.mkIdInitial⟩
  obtain ⟨τ, hτ⟩ := h n (σ ≫ (InfinityCat.fullSubcomplex _ Set.univ).ι)
    (congrArg Subtype.val hσ)
  refine ⟨SSet.Subcomplex.lift τ (fun _ x _ _ => trivial), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex (nerve (Under R)) Set.univ).ι, Category.assoc]
  exact hτ

section Closed

open Polynomial

/-- The polynomial line over `ℚ`. -/
noncomputable abbrev line : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ ℚ[X]

/-- The points that kill `t`. -/
def killed : Set ((nerve (Under line)) _⦋0⦌) :=
  {x | (structureMap line x).hom X = 0}

/-- The origin of the line is not open: it contains its reduced point and not the thickened
one. -/
theorem not_isZariskiOpen_killed : ¬ IsZariskiOpen (𝟙 _) (spec line) killed := by
  intro h
  obtain ⟨W, hW⟩ := h (nerveEquiv.symm (Under.mk (𝟙 line)))
  let red : line ⟶ CommAlgCat.of ℚ ℚ := CommAlgCat.ofHom (Polynomial.aeval (0 : ℚ))
  let thick : line ⟶ CommAlgCat.of ℚ (DualNumber ℚ) :=
    CommAlgCat.ofHom (Polynomial.aeval (DualNumber.eps : DualNumber ℚ))
  let e₁ := nerve.edgeMk (Under.homMk red (Category.id_comp _) : Under.mk (𝟙 line) ⟶ Under.mk red)
  let e₂ := nerve.edgeMk
    (Under.homMk thick (Category.id_comp _) : Under.mk (𝟙 line) ⟶ Under.mk thick)
  have m : ∀ {S : CommAlgCat.{0} ℚ} (f : line ⟶ S), pointMap (𝟙 _) (spec line)
      (nerve.edgeMk (Under.homMk f (Category.id_comp _) : Under.mk (𝟙 line) ⟶ Under.mk f)) = f :=
    fun f => nerve.homEquiv_edgeMk_map_nerveMap (C := Under line) _ (Under.forget line)
  have h₁ := (hW _ e₁).1 (show Polynomial.aeval (0 : ℚ) X = 0 from Polynomial.aeval_X _)
  rw [m red] at h₁
  have h₂ : Set.range (PrimeSpectrum.comap thick.hom.toRingHom) ⊆ SetLike.coe W := by
    rintro _ ⟨q, rfl⟩
    have hq : (DualNumber.eps : DualNumber ℚ) ∈ q.asIdeal :=
      q.isPrime.mem_of_pow_mem 2 (by rw [pow_two, DualNumber.eps_mul_eps]; exact q.asIdeal.zero_mem)
    have : PrimeSpectrum.comap thick.hom.toRingHom q = PrimeSpectrum.comap red.hom.toRingHom ⊥ := by
      have hmax : (PrimeSpectrum.comap red.hom.toRingHom ⊥).asIdeal.IsMaximal :=
        RingHom.ker_isMaximal_of_surjective red.hom.toRingHom
          (fun a => ⟨Polynomial.C a, Polynomial.aeval_C _ a⟩)
      refine (PrimeSpectrum.ext (hmax.eq_of_le
        (PrimeSpectrum.comap thick.hom.toRingHom q).isPrime.ne_top ?_)).symm
      intro f hf
      obtain ⟨g, rfl⟩ := Polynomial.X_dvd_iff.2 (show f.coeff 0 = 0 by
        rw [coeff_zero_eq_eval_zero, ← Polynomial.coe_aeval_eq_eval]
        exact hf)
      change Polynomial.aeval (DualNumber.eps : DualNumber ℚ) (X * g) ∈ q.asIdeal
      rw [map_mul, Polynomial.aeval_X]
      exact q.asIdeal.mul_mem_right _ hq
    rw [this]
    exact h₁ ⟨(⊥ : PrimeSpectrum ℚ), rfl⟩
  rw [← m thick] at h₂
  have h₃ : Polynomial.aeval (DualNumber.eps : DualNumber ℚ) X = 0 := (hW _ e₂).2 h₂
  rw [Polynomial.aeval_X] at h₃
  exact one_ne_zero (α := ℚ)
    ((DualNumber.snd_eps).symm.trans ((congrArg TrivSqZeroExt.snd h₃).trans TrivSqZeroExt.snd_zero))

end Closed

/-- Infinitely many copies of the point over `ℚ`. -/
def copies : nerve (Discrete ℕ × Under (CommAlgCat.of ℚ ℚ)) ⟶ nerve (CommAlgCat.{0} ℚ) :=
  nerveMap (CategoryTheory.Prod.snd _ _ ⋙ Under.forget _)

/-- The points of these copies form a left fibration. -/
theorem leftFibrations_copies : SSet.leftFibrations copies := by
  refine InfinityCat.leftFibrations_nerveMap_of_existsUnique _ (fun a S f => ?_)
    fun {a b} φ c g (w : b.2.right ⟶ c.2.right) (h : φ.2.right ≫ w = g.2.right) => ?_
  · let φ : a ⟶ (a.1, Under.mk (a.2.hom ≫ f)) := (𝟙 _, Under.homMk f rfl)
    exact ⟨_, φ, IsHomLift.map _ φ⟩
  · refine ⟨(Discrete.eqToHom ((Discrete.eq_of_hom φ.1).symm.trans (Discrete.eq_of_hom g.1)),
      Under.homMk w ?_), ⟨rfl, Prod.ext (Subsingleton.elim _ _) (Under.UnderMorphism.ext h)⟩,
      fun χ hχ => Prod.ext (Subsingleton.elim _ _) (Under.UnderMorphism.ext hχ.1)⟩
    rw [← Under.w φ.2, Category.assoc, h, Under.w]

/-- Non-example: infinitely many copies of the point have no finite affine open cover, as an
affine part stays in one copy. -/
theorem not_hasFiniteAffineOpenCover_copies :
    ¬ HasFiniteAffineOpenCover (𝟙 (nerve (CommAlgCat.{0} ℚ))) copies leftFibrations_copies := by
  rintro ⟨n, P, hP, hcov⟩
  choose v hv using fun i => (hP i).2
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun i => (nerveEquiv (v i).1).1.as)
  let x : (nerve (Discrete ℕ × Under (CommAlgCat.of ℚ ℚ))) _⦋0⦌ :=
    nerveEquiv.symm (⟨N⟩, Under.mk (𝟙 _))
  obtain ⟨i, hi⟩ := hcov x (Field.toIsField ℚ)
  obtain ⟨e⟩ := InfinityCat.StronglyInitialSanity.nonempty_edge_of_isStronglyInitial (hv i)
    ⟨x, fun w => by rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]; exact hi⟩
  have h := (nerve.homEquiv (e.map (InfinityCat.fullSubcomplex _ (P i)).ι)).1
  exact hN (Finset.mem_image.2 ⟨i, Finset.mem_univ i, Discrete.eq_of_hom h⟩)

/-! ### Prestacks over animated algebras -/

section Animated

open Opposite InfinityCat TopologicalSpace

variable {Y Z : Prestack k}

/-- Zariski opens pull back along maps of prestacks. -/
theorem isZariskiOpen_preimage {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) (f : Z ⟶ Y) :
    IsZariskiOpen (animatedAlgebras.piZero k) Z.proj
      ((Prestack.Hom.points f).app (op ⦋0⦌) ⁻¹' P) := by
  have h := hP.preimage (animatedAlgebras.piZero k) (Prestack.Hom.points f)
  rwa [Prestack.Hom.points_proj] at h

/-- A set of points is a Zariski open exactly when its preimages in the affine prestacks over `Y`,
those with an initial point, are. -/
theorem isZariskiOpen_iff_forall_affine {P : Set (Y.points _⦋0⦌)} :
    IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ↔
      ∀ (Z : Prestack k) (z : Z.points _⦋0⦌) (f : Z ⟶ Y), IsStronglyInitial z →
        IsZariskiOpen (animatedAlgebras.piZero k) Z.proj
          ((Prestack.Hom.points f).app (op ⦋0⦌) ⁻¹' P) := by
  refine ⟨fun h Z z f _ => isZariskiOpen_preimage h f, fun h x => ?_⟩
  have := animatedAlgebras.quasicategory k
  have : SSet.Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
  obtain ⟨L, σ, hσ, z, hz, rfl⟩ : ∃ (L : SSet.{u + 1}) (σ : L ⟶ Y.points),
      SSet.leftFibrations σ ∧ ∃ z : L _⦋0⦌, IsStronglyInitial z ∧ σ.app _ z = x :=
    ⟨_, _, altSlice.leftFibrations_forget _, exists_slice_vertex x⟩
  let f : (⟨Over.mk (σ ≫ Y.proj), SSet.leftHornInclusions.rlp.comp_mem _ _ hσ Y.property⟩ :
    Prestack k) ⟶ Y := ObjectProperty.homMk (Over.homMk σ rfl)
  obtain ⟨W, hW⟩ := h _ z f hz z
  refine ⟨W, fun y e => ?_⟩
  obtain ⟨e₁, hx₁, he₁⟩ := hσ.exists_lift_edge z e.edge e.src_eq
  let d : SSet.Edge z (L.δ 0 e₁) := SSet.Edge.mk e₁ hx₁ rfl
  obtain rfl : σ.app _ (L.δ 0 e₁) = y := by
    rw [SSet.δ_naturality_apply σ 0 e₁, he₁, e.tgt_eq]
  obtain rfl : d.map σ = e := SSet.Edge.ext he₁
  exact hW _ d

/-- Every prime of `π₀` of the algebra of a point is the one seen by a point over a field. -/
theorem exists_edge_isField (x : Y.points _⦋0⦌)
    (q : PrimeSpectrum (pointRing (animatedAlgebras.piZero k) Y.proj x)) :
    ∃ (y : Y.points _⦋0⦌) (e : SSet.Edge x y),
      IsField (pointRing (animatedAlgebras.piZero k) Y.proj y) ∧ Set.range (PrimeSpectrum.comap
        (pointMap (animatedAlgebras.piZero k) Y.proj e).hom.toRingHom) = {q} := by
  obtain ⟨t, e, ht, he⟩ := exists_edge_field (Y.proj.app _ x) q
  obtain ⟨e₁, hx₁, hpe⟩ := Y.property.exists_lift_edge x e.edge e.src_eq
  let d : SSet.Edge x (Y.points.δ 0 e₁) := SSet.Edge.mk e₁ hx₁ rfl
  obtain rfl : Y.proj.app _ (Y.points.δ 0 e₁) = t := by
    rw [SSet.δ_naturality_apply Y.proj 0 e₁]
    exact (congrArg _ hpe).trans e.tgt_eq
  obtain rfl : d.map Y.proj = e := SSet.Edge.ext hpe
  refine ⟨_, d, ht, (Set.Nonempty.subset_singleton_iff ?_).1 he⟩
  have : Nontrivial (pointRing (animatedAlgebras.piZero k) Y.proj (Y.points.δ 0 e₁)) :=
    ht.nontrivial
  exact Set.range_nonempty _

/-- The Zariski opens of the affine prestack `Spec A` of an animated algebra `A` are the open
subsets of the spectrum of `π₀ A`. -/
theorem exists_orderIso_opens_spec (A : (animatedAlgebras k) _⦋0⦌) :
    ∃ φ : Opens (PrimeSpectrum (pointRing (animatedAlgebras.piZero k) (Prestack.Spec A).proj
        (Prestack.Spec.identityPoint A))) ≃o
      {P // IsZariskiOpen (animatedAlgebras.piZero k) (Prestack.Spec A).proj P},
      ∀ (W : Opens _) (y : (Prestack.Spec A).points _⦋0⦌)
        (e : SSet.Edge (Prestack.Spec.identityPoint A) y), y ∈ (φ W).1 ↔
          Set.range (PrimeSpectrum.comap (pointMap (animatedAlgebras.piZero k)
            (Prestack.Spec A).proj e).hom.toRingHom) ⊆ (W : Set _) :=
  have := animatedAlgebras.quasicategory k
  exists_orderIso_isZariskiOpen (HomInitial.isStronglyInitial_identity A)
    fun q => (exists_edge_isField _ q).imp fun _ => Exists.imp fun _ => And.right

/-- Being a Zariski open is local: a set of points is one exactly when it is determined by its
points over fields and its intersection with each member of a cover by Zariski opens is one. -/
theorem isZariskiOpen_iff_forall_inter {ι : Type*} {Q : ι → Set (Y.points _⦋0⦌)}
    (hQ : ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (Q i))
    (hcov : ∀ x : Y.points _⦋0⦌, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) →
      ∃ i, x ∈ Q i) {P : Set (Y.points _⦋0⦌)} :
    IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ↔
      (∀ x, x ∈ P ↔ ∀ (y : Y.points _⦋0⦌) (_ : SSet.Edge x y),
        IsField (pointRing (animatedAlgebras.piZero k) Y.proj y) → y ∈ P) ∧
      ∀ i, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj (P ∩ Q i) := by
  refine ⟨fun h => ⟨fun x => ⟨fun hx y e _ => h.mem_of_edge e hx, fun hx => ?_⟩,
    fun i => h.inter (hQ i)⟩, fun ⟨h, hi⟩ => ?_⟩
  · obtain ⟨W, hW⟩ := h x
    refine (hW x (SSet.Edge.id x)).2 ((Set.subset_univ _).trans fun q _ => ?_)
    obtain ⟨y, e, hy, he⟩ := exists_edge_isField x q
    exact (hW y e).1 (hx y e hy) (he ▸ rfl)
  · have := animatedAlgebras.quasicategory k
    have : SSet.Quasicategory Y.points := quasicategory_of_leftFibrations Y.property
    refine (Set.ext fun x => (forall₃_congr fun y _ hy => ?_).trans (h x).symm :
      fieldHull _ _ (⋃ i, P ∩ Q i) = P) ▸
        isZariskiOpen_fieldHull_iUnion Y.property exists_edge_field _ hi
    rw [Set.mem_iUnion]
    exact ⟨fun ⟨_, h⟩ => h.1, fun hP => (hcov y hy).imp fun i hi => ⟨hP, hi⟩⟩

/-- The higher homotopy of the structure sheaf is unchanged on a Zariski open: over the rationals
the points of an affine prestack at which an element `r` of `π₀` is invertible form a Zariski open,
which is affine, and the map of animated algebras to its algebra is étale, so a base change on all
homotopy groups. -/
theorem exists_isZariskiOpen_isEtale [Algebra ℚ k] {x₀ : Y.points _⦋0⦌} (h₀ : IsStronglyInitial x₀)
    (r : pointRing (animatedAlgebras.piZero k) Y.proj x₀) :
    ∃ P : Set (Y.points _⦋0⦌), IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P ∧
      (∀ (y : Y.points _⦋0⦌) (d : SSet.Edge x₀ y), y ∈ P ↔
        IsUnit ((pointMap (animatedAlgebras.piZero k) Y.proj d).hom r)) ∧
      ∃ (x : (fullSubcomplex Y.points P : SSet.{u + 1}) _⦋0⦌) (e : SSet.Edge x₀ x.1),
        IsStronglyInitial x ∧ animatedAlgebras.IsEtale (Y.proj.app _ e.edge) :=
  exists_isEtale_basicOpen h₀ r

/-! ### Schemes that are not affine, and the formal line -/

open AlgebraicGeometry in
/-- Example: a scheme `Z` that is not affine, the plane with doubled origin, as the prestack `Y`
whose points over an animated algebra `A` are the maps from `Spec π₀ A` to `Z`.  It has a finite
affine open cover, although no affine opens contain all of its points. -/
theorem exists_scheme_hasFiniteAffineOpenCover :
    ∃ (Z : Over (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℚ))))
      (Y : Prestack (MvPolynomial (Fin 2) ℚ)),
      Y.obj = nerveElements (animatedAlgebras.piZero _)
        ((Scheme.schemePoints _).obj Z ⋙ uliftFunctor.{1}) ∧
      HasFiniteAffineOpenCover (animatedAlgebras.piZero _) Y.proj ∧
      ∀ (n : ℕ) (P : Fin n → Set (Y.points _⦋0⦌)),
        (∀ i, IsZariskiOpen (animatedAlgebras.piZero _) Y.proj (P i) ∧
          IsAffineSubprestack (P i)) → ∃ x, ∀ i, x ∉ P i :=
  ⟨FurtherNotions.doubledScheme FurtherNotions.awayFromOrigin, FurtherNotions.doubledPrestack _, rfl,
    FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack _,
    fun _ _ hP => FurtherNotions.exists_forall_notMem_doubledPlane
      (fun i _ _ e => (hP i).1.mem_of_edge e) fun i => (hP i).2⟩

/-- Non-example: the formal line over a field, whose points over an animated algebra `A` are the
nilpotent elements of `π₀ A`.  Its points over fields all lie in one affine part, the origin, which
is not open. -/
theorem not_hasFiniteAffineOpenCover_formalLine (K : Type u) [Field K] :
    ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero K)
      (nerveElements (animatedAlgebras.piZero K)
        { obj R := ULift.{u + 1} {r : R // IsNilpotent r}
          map φ := ↾fun r => ⟨⟨φ.hom r.down.1, r.down.2.map φ.hom⟩⟩ }).hom
      (FurtherNotions.formalLine K).property :=
  FurtherNotions.not_hasFiniteAffineOpenCover_formalLine

/-! ### Quasi-compact derived schemes -/

/-- Parts of a prestack cover it if every point with values in a field lies in one of them. -/
def Covers (𝒰 : Set (Set (Y.points _⦋0⦌))) : Prop :=
  ∀ x, IsField (pointRing (animatedAlgebras.piZero k) Y.proj x) → ∃ U ∈ 𝒰, x ∈ U

/-- A part of a prestack is an affine derived scheme if it is equivalent, over animated algebras, to
`Spec A` for an animated algebra `A`. -/
def IsAffineScheme (P : Set (Y.points _⦋0⦌)) : Prop :=
  ∃ (A : (animatedAlgebras k) _⦋0⦌)
    (f : (Prestack.Spec A).points ⟶ (fullSubcomplex Y.points P : SSet.{u + 1})),
    IsEquivalence f ∧ f ≫ (fullSubcomplex Y.points P).ι ≫ Y.proj = (Prestack.Spec A).proj

/-- A Zariski open of a prestack has an initial point exactly when it is an affine derived
scheme. -/
theorem isAffineSubprestack_iff_isAffineScheme {P : Set (Y.points _⦋0⦌)}
    (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P) :
    IsAffineSubprestack P ↔ IsAffineScheme P := by
  have := animatedAlgebras.quasicategory k
  have hq : SSet.leftFibrations ((fullSubcomplex Y.points P).ι ≫ Y.proj) :=
    SSet.leftHornInclusions.rlp.comp_mem _ _
      (leftFibrations_fullSubcomplex_ι P fun _ _ e => hP.mem_of_edge e) Y.property
  refine ⟨fun ⟨x, hx⟩ => ?_, fun ⟨A, f, hf, _⟩ =>
    (exists_isStronglyInitial_iff_of_isEquivalence hf).1
      ⟨_, HomInitial.isStronglyInitial_identity A⟩⟩
  let A := ((fullSubcomplex Y.points P).ι ≫ Y.proj).app _ x
  have hA : IsStronglyInitial (Prestack.Spec.identityPoint A) :=
    HomInitial.isStronglyInitial_identity A
  obtain ⟨f, hf, hfx⟩ := hq.exists_map_of_isStronglyInitial (Prestack.Spec A).proj hA x
    (Prestack.Spec.proj_identityPoint A).symm
  exact ⟨A, f, SSet.leftFibrations.isEquivalence_of_isStronglyInitial
    (Prestack.Spec A).property hq f hf hA (hfx.symm ▸ hx), hf⟩

/-- The notion of the source: finitely many affine Zariski opens cover a prestack exactly when some
Zariski opens that are affine derived schemes cover it and every cover by Zariski opens has a finite
refinement. -/
theorem hasFiniteAffineOpenCover_iff :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) Y.proj ↔
      (∃ 𝒰 : Set (Set (Y.points _⦋0⦌)), Covers 𝒰 ∧
        ∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj U ∧ IsAffineScheme U) ∧
      ∀ 𝒰 : Set (Set (Y.points _⦋0⦌)), Covers 𝒰 →
        (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj U) →
        ∃ 𝒱 : Set (Set (Y.points _⦋0⦌)), Covers 𝒱 ∧ 𝒱.Finite ∧
          ∀ V ∈ 𝒱, IsZariskiOpen (animatedAlgebras.piZero k) Y.proj V ∧ ∃ U ∈ 𝒰, V ⊆ U := by
  rw [FurtherNotions.hasFiniteAffineOpenCover_iff]
  refine and_congr (exists_congr fun 𝒰 => and_comm.trans (and_congr_right fun _ =>
    forall₂_congr fun U _ => and_congr_right fun h => isAffineSubprestack_iff_isAffineScheme h))
    (forall_congr' fun 𝒰 => ⟨fun h hc hU => ?_, fun h hU hc => ?_⟩)
  · obtain ⟨𝒱, hV, hfin, hVc⟩ := h hU hc
    exact ⟨𝒱, hVc, hfin, fun V h => ⟨hU V (hV h), V, hV h, subset_rfl⟩⟩
  · obtain ⟨𝒱, hVc, hfin, hV⟩ := h hc hU
    choose! s hs using fun V h => (hV V h).2
    refine ⟨s '' 𝒱, Set.image_subset_iff.2 fun V h => (hs V h).1, hfin.image s, fun x hx => ?_⟩
    obtain ⟨V, h, hx⟩ := hVc x hx
    exact ⟨s V, ⟨V, h, rfl⟩, (hs V h).2 hx⟩

/-- Non-example: infinitely many copies of a rational point, which agree over zero algebras, are
covered by the copies, affine Zariski opens, and not by finitely many affine Zariski opens. -/
theorem exists_covers_not_hasFiniteAffineOpenCover :
    ∃ (Y : Prestack ℚ) (𝒰 : Set (Set (Y.points _⦋0⦌))), Covers 𝒰 ∧
      (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero ℚ) Y.proj U ∧ IsAffineSubprestack U) ∧
      ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero ℚ) Y.proj := by
  let A := AffineOpenPoints.discrete (CommAlgCat.of ℚ ℚ)
  refine ⟨AffineOpenCopies.copiesPrestack A, Set.range (AffineOpenCopies.copySet A),
    fun x hx => ?_, ?_, AffineOpenCopies.not_hasFiniteAffineOpenCover_copiesPrestack A ?_⟩
  · have hx' : Nontrivial (AffineOpenCopies.element A x).1 :=
      (AffineOpenCopies.element_fst A x).symm ▸ hx.nontrivial
    exact ⟨_, ⟨((AffineOpenCopies.element A x).2 ⟨hx'⟩).down, rfl⟩, fun _ => rfl⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨AffineOpenCopies.isZariskiOpen_copySet A n, _,
      AffineOpenCopies.isStronglyInitial_copyPoint A n⟩
  · obtain ⟨E⟩ := AffineOpenPoints.nonempty_algEquiv_of_proj_eq (Prestack.Spec A) _
      (CommAlgCat.of ℚ ℚ) (Prestack.Spec.proj_identityPoint A)
    exact E.toRingEquiv.toMulEquiv.isField (Field.toIsField ℚ)

/-- The points of the formal line with values in fields lie in one affine part, the origin, which is
not open. -/
theorem exists_covers_formalLine (K : Type u) [Field K] :
    ∃ (Y : Prestack K) (P : Set (Y.points _⦋0⦌)),
      Y.obj = nerveElements (animatedAlgebras.piZero K)
        { obj R := ULift.{u + 1} {r : R // IsNilpotent r}
          map φ := ↾fun r => ⟨⟨φ.hom r.down.1, r.down.2.map φ.hom⟩⟩ } ∧
      Covers {P} ∧ IsAffineSubprestack P ∧
      ¬ HasFiniteAffineOpenCover (animatedAlgebras.piZero K) Y.proj :=
  ⟨FurtherNotions.formalLine K, _, rfl, fun x hx => ⟨_, rfl, FurtherNotions.mem_origin x hx⟩,
    FurtherNotions.isAffineSubprestack_origin, FurtherNotions.not_hasFiniteAffineOpenCover_formalLine⟩

end Animated

end DerivedGeometry.ZariskiOpenTests
