import Canon.DerivedGeometry.AffineMorphism.Sanity
import Canon.DerivedGeometry.HomotopyAlgebra.Sanity
import Canon.DerivedGeometry.PointPrestack
import Canon.DerivedGeometry.Prestack.Sanity
import Canon.DerivedGeometry.PrestackProductDefs
import Canon.DerivedGeometry.QuasiCompactScheme
import Canon.InfinityCat.StronglyInitial.Sanity
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.DerivedGeometry.AffineOpens
import Canon.Lemmas.DerivedGeometry.AnimatedInitial
import Canon.Lemmas.DerivedGeometry.ZeroAlgebra
import Canon.Lemmas.FurtherTheorems.PerfectStacks.Equivalence
import Canon.Lemmas.FurtherNotions.DerivedSchemes.AffineIntersections
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledLine
import Canon.Lemmas.FurtherNotions.DerivedSchemes.DoubledPlane
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FiniteSubcover
import Canon.Lemmas.FurtherNotions.DerivedSchemes.FormalLine
import Canon.Lemmas.FurtherNotions.DerivedSchemes.PuncturedPlane
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves

/-!
# Tests for quasi-compact derived schemes

* `isDerivedStack_point`: the point is a derived stack.
* `isQuasiCompactScheme_point`: the point is a quasi-compact scheme, covered by itself, the
  ground ring being the initial animated algebra.
* `hasFiniteAffineOpenCover_spec`: an affine prestack is covered by itself, so it is a
  quasi-compact scheme exactly when it is a derived stack (`isQuasiCompactScheme_spec_iff`).
* `not_isQuasiCompactScheme_copies`: infinitely many copies of the point are no quasi-compact
  scheme, as an affine part stays in one copy.
* `not_isQuasiCompactScheme_empty`: the prestack without points has a cover by no affines and
  affine diagonal, but is no derived stack: over the zero algebra, which is final, a derived
  stack has a point.
* `isDiagonalAffine_point`, `not_isDiagonalAffine_copies`: the point has affine diagonal and the
  copies do not, two points over one algebra having no common specialisation.
* `isQuasiCompactScheme_iff`: the definition as printed, a derived stack that some affine Zariski
  opens cover and on which every Zariski open cover has a finite subcover.
* `isQuasiCompactScheme_affine`: over a `ℚ`-algebra affine derived schemes are examples.
* `isQuasiCompactScheme_doubled`: so are two copies of `Spec k` glued along any open.  The plane
  with doubled origin is not affine (`isQuasiCompactScheme_doubledPlane`), and no affine opens
  contain all of its points (`exists_forall_notMem_doubledPlane`), so the cover is one of
  field-valued points.
* `not_isQuasiCompactScheme_formalLine`: the formal line is a derived stack and no quasi-compact
  scheme.
* `isDiagonalAffine_affine`, `isDiagonalAffine_prod`: affine derived schemes have affine diagonal,
  and products inherit it.
* `isAffineSubprestack_inter`, `isAffineMorphism_of_isDiagonalAffine`: with an affine diagonal
  affines meet in affines and are affine over the prestack.
* `isDiagonalAffine_puncturedPlane`, `not_isDiagonalAffine_doubledPlane`: neither the plane without
  its origin nor the plane with doubled origin is affine; the first has affine diagonal, the second
  has not.
* `isDiagonalAffine_doubledLine`: the line with doubled origin has affine diagonal and is not
  separated.
-/

namespace DerivedGeometry.QuasiCompactSchemeSanity

universe u

open CategoryTheory Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite Limits
  AlgebraicGeometry

noncomputable section

variable {k : Type u} [CommRing k]

/-- Restriction of maps into the base over the base is an equivalence along every map. -/
theorem isLocalAlong_terminal {B : SSet.{u}} {T T' : Over B} (g : T ⟶ T') :
    IsLocalAlong g (Over.mk (𝟙 B)) := by
  have hs : ∀ (S : Over B) (n : SimplexCategoryᵒᵖ),
      Subsingleton ((overSHom S (Over.mk (𝟙 B))).obj n) := fun S n => ⟨fun a b => by
    refine Subtype.ext (Functor.HomObj.ext (funext fun m => funext fun f => ?_))
    exact ((Category.comp_id _).symm.trans (a.2 m f)).trans
      (((Category.comp_id _).symm.trans (b.2 m f)).symm)⟩
  have : ∀ n, IsIso ((overSHomPrecomp g (Over.mk (𝟙 B))).app n) := fun n => by
    have := hs T n
    have := hs T' n
    rw [isIso_iff_bijective]
    exact ⟨fun a b _ => Subsingleton.elim a b,
      fun _ => ⟨⟨{ app := fun m _ => T'.hom.app m
                   naturality := fun {m m'} θ f => T'.hom.naturality θ },
        fun m f => Category.comp_id _⟩, Subsingleton.elim _ _⟩⟩
  have := NatIso.isIso_of_isIso_app (overSHomPrecomp g (Over.mk (𝟙 B)))
  have : Quasicategory (overSHom T' (Over.mk (𝟙 B))) := by
    constructor
    intro n i σ h0 hn
    refine ⟨⟨fun m => ↾fun _ => ⟨{ app := fun d _ => T'.hom.app d
                                   naturality := fun {d d'} θ f => T'.hom.naturality θ },
        fun d f => Category.comp_id _⟩, fun {a b} θ => ?_⟩, ?_⟩
    · have := hs T' b
      exact ConcreteCategory.hom_ext _ _ fun _ => Subsingleton.elim _ _
    · ext m y
      have := hs T' m
      exact Subsingleton.elim _ _
  exact InfinityCat.isEquivalence_of_isIso _

/-- Example: the point is a derived stack. -/
theorem isDerivedStack_point : IsDerivedStack (Prestack.point k).obj :=
  ⟨(Prestack.point k).property, fun _ _ _ => isLocalAlong_terminal _,
    fun _ _ _ _ _ _ _ => isLocalAlong_terminal _⟩

/-- A strongly initial animated algebra makes the point one affine open. -/
theorem hasFiniteAffineOpenCover_point {A : (animatedAlgebras k) _⦋0⦌}
    (hA : InfinityCat.IsStronglyInitial A) :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (Prestack.point k).proj := by
  refine ⟨1, fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ =>
    ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩, fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨A, fun _ => trivial⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := hA n
    (σ ≫ (InfinityCat.fullSubcomplex (Prestack.point k).points Set.univ).ι)
    (congrArg Subtype.val hσ)
  exact AffineOpens.exists_extension_of_mem σ τ hτ

/-- Example: the point `Spec k` is a quasi-compact scheme. -/
theorem isQuasiCompactScheme_point : Prestack.IsQuasiCompactScheme (Prestack.point k) :=
  ⟨isDerivedStack_point,
    hasFiniteAffineOpenCover_point (animatedAlgebras.isStronglyInitial_ofAlgebra)⟩

/-- An affine prestack is covered by itself. -/
theorem hasFiniteAffineOpenCover_spec (A : (animatedAlgebras k) _⦋0⦌) :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (Prestack.Spec A).proj := by
  refine ⟨1, fun _ => Set.univ, fun _ => ⟨fun _ => ⟨⊤, fun _ _ =>
    ⟨fun _ _ _ => trivial, fun _ => trivial⟩⟩, ?_⟩, fun x _ => ⟨0, trivial⟩⟩
  refine ⟨⟨Prestack.Spec.identityPoint A, fun _ => trivial⟩, fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := PrestackSanity.isStronglyInitial_identityPoint A n
    (σ ≫ (InfinityCat.fullSubcomplex (Prestack.Spec A).points Set.univ).ι)
    (congrArg Subtype.val hσ)
  refine ⟨Subcomplex.lift τ (fun _ x _ _ => trivial), ?_⟩
  rw [← cancel_mono (InfinityCat.fullSubcomplex (Prestack.Spec A).points Set.univ).ι,
    Category.assoc]
  exact hτ

/-- An affine prestack is a quasi-compact scheme exactly when it is a derived stack. -/
theorem isQuasiCompactScheme_spec_iff (A : (animatedAlgebras k) _⦋0⦌) :
    Prestack.IsQuasiCompactScheme (Prestack.Spec A) ↔ IsDerivedStack (Prestack.Spec A).obj :=
  ⟨fun h => h.1, fun h => ⟨h, hasFiniteAffineOpenCover_spec A⟩⟩

/-- The point has affine diagonal. -/
theorem isDiagonalAffine_point : Prestack.IsDiagonalAffine (Prestack.point k) :=
  AffineMorphismSanity.hasAffineDiagonal_terminal k

variable (k)

/-- Discretely many copies of the base. -/
abbrev copiesSpace : SSet.{u + 1} := nerve (Discrete (ULift.{u + 1} ℕ)) ⊗ animatedAlgebras k

/-- Infinitely many copies of the point. -/
def copies : Prestack k :=
  ⟨Over.mk (snd (nerve (Discrete (ULift.{u + 1} ℕ))) (animatedAlgebras k) :
    copiesSpace k ⟶ _), by
    let : Groupoid (Discrete (ULift.{u + 1} ℕ)) := Groupoid.ofIsGroupoid
    have := HigherCat.kanComplex_nerve_of_groupoid (Discrete (ULift.{u + 1} ℕ))
    intro _ _ _ ⟨i, hi⟩
    refine ⟨fun {f g} sq => ?_⟩
    obtain ⟨τ, hτ⟩ := KanComplex.hornFilling (f ≫ fst _ _)
    exact ⟨⟨{ l := lift τ g
              fac_left := CartesianMonoidalCategory.hom_ext _ _
                (by rw [Category.assoc, lift_fst]; exact hτ.symm)
                (by rw [Category.assoc, lift_snd]; exact sq.w.symm)
              fac_right := lift_snd _ _ }⟩⟩⟩

/-- The copy in which a point lies. -/
def copyOf (x : (copiesSpace k) _⦋0⦌) : ℕ :=
  (nerveEquiv x.1).as.down

variable {k}

/-- An edge of copies stays in one copy. -/
theorem copyOf_eq {x y : (copiesSpace k) _⦋0⦌} (e : Edge x y) : copyOf k x = copyOf k y :=
  congrArg ULift.down (Discrete.eq_of_hom (nerve.homEquiv
    (e.map (fst (nerve (Discrete (ULift.{u + 1} ℕ))) (animatedAlgebras k)))))

/-- The point of a copy over an animated algebra. -/
def copyPoint (N : ℕ) (A : (animatedAlgebras k) _⦋0⦌) : (copies k).points _⦋0⦌ :=
  show (copiesSpace k) _⦋0⦌ from (nerveEquiv.symm (Discrete.mk (ULift.up N)), A)

/-- The copy of the point of a copy. -/
theorem copyOf_copyPoint (N : ℕ) (A : (animatedAlgebras k) _⦋0⦌) :
    copyOf k (copyPoint N A) = N :=
  congrArg (fun a : Discrete (ULift.{u + 1} ℕ) => a.as.down) (nerveEquiv.apply_symm_apply _)

/-- The discrete animated algebra of the ground ring. -/
abbrev ground : (animatedAlgebras k) _⦋0⦌ :=
  HomotopyAlgebraSanity.discreteSimplex
    (show (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋0⦌) from
      nerveEquiv.symm (CommAlgCat.of k k))

/-- The discrete animated algebra of the ground ring has a field as `π₀` when it is one. -/
theorem isField_pointRing_ground (hk : IsField k) (N : ℕ) :
    IsField (pointRing (animatedAlgebras.piZero k) (copies k).proj
      (copyPoint N ground)) :=
  MulEquiv.isField hk (CommAlgCat.algEquivOfIso ((HomotopyAlgebraSanity.piZeroDiscreteIso
    (show (nerve (CommAlgCat.{u} k) : SSet.{u + 1}).obj (op ⦋0⦌) from
      nerveEquiv.symm (CommAlgCat.of k k))).app (0 : Fin 1))).toRingEquiv.toMulEquiv

/-- Non-example: over a field infinitely many copies of the point are no quasi-compact scheme. -/
theorem not_isQuasiCompactScheme_copies (hk : IsField k) :
    ¬ Prestack.IsQuasiCompactScheme (copies k) := by
  rintro ⟨-, n, P, hP, hcov⟩
  choose v hv using fun i => (hP i).2
  obtain ⟨N, hN⟩ := Infinite.exists_notMem_finset
    (Finset.univ.image fun i => copyOf k (v i).1)
  obtain ⟨i, hi⟩ := hcov _ (isField_pointRing_ground hk N)
  obtain ⟨e⟩ := InfinityCat.StronglyInitialSanity.nonempty_edge_of_isStronglyInitial (hv i)
    ⟨copyPoint N _, fun w => by
      rw [Subsingleton.elim w (𝟙 _), op_id, Functor.map_id_apply]; exact hi⟩
  exact hN (Finset.mem_image.2 ⟨i, Finset.mem_univ i,
    (copyOf_eq (e.map (InfinityCat.fullSubcomplex _ (P i)).ι)).trans (copyOf_copyPoint N _)⟩)

/-- Non-example: two copies of the point over one algebra are not joined, so the diagonal of
the copies is not affine. -/
theorem not_isDiagonalAffine_copies (A : (animatedAlgebras k) _⦋0⦌) :
    ¬ Prestack.IsDiagonalAffine (copies k) := by
  intro h
  obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := AffineMorphismSanity.exists_upperBound_of_hasAffineDiagonal h
    (copyPoint 0 A) (copyPoint 1 A) rfl
  exact zero_ne_one ((copyOf_copyPoint 0 A).symm.trans
    (((copyOf_eq e).trans (copyOf_eq e').symm).trans (copyOf_copyPoint 1 A)))

/-- A derived stack has a point, one over the final algebra. -/
theorem nonempty_points_of_isDerivedStack {Y : Over (animatedAlgebras k)} (hY : IsDerivedStack Y) :
    Nonempty (Y.left _⦋0⦌) := by
  obtain ⟨Z, hZ⟩ := exists_isStronglyFinal_animatedAlgebras k
  obtain ⟨y, -⟩ := hY.exists_point_over hZ
  exact ⟨y⟩

variable (k)

/-- The prestack without points. -/
def emptyPrestack : Prestack k :=
  ⟨Over.mk ((⊥ : (animatedAlgebras k).Subcomplex).ι), by
    intro A B f hf
    cases hf with
    | @intro n i hn =>
      refine ⟨fun {g h} _ => ?_⟩
      exfalso
      refine (g.app (op ⦋0⦌) ⟨SSet.stdSimplex.obj₀Equiv.symm i, ?_⟩).2
      rw [SSet.mem_horn_iff_notMem_range]
      obtain ⟨j, hj⟩ := exists_ne i
      refine ⟨j, hj, fun hr => ?_⟩
      obtain ⟨x, hx⟩ := hr
      fin_cases x
      exact hj hx.symm⟩

/-- The prestack without points has a cover by no affine opens. -/
theorem hasFiniteAffineOpenCover_empty :
    HasFiniteAffineOpenCover (animatedAlgebras.piZero k) (emptyPrestack k).proj :=
  ⟨0, Fin.elim0, fun i => i.elim0, fun x => x.2.elim⟩

/-- Non-example: the prestack without points is no quasi-compact scheme, not being a derived
stack. -/
theorem not_isQuasiCompactScheme_empty : ¬ Prestack.IsQuasiCompactScheme (emptyPrestack k) :=
  fun h => (nonempty_points_of_isDerivedStack h.1).elim fun x => x.2

/-- The diagonal of the prestack without points is affine, having no points to test on. -/
theorem isDiagonalAffine_empty : Prestack.IsDiagonalAffine (emptyPrestack k) :=
  fun y => y.1.1.2.elim

/-! ### The definition as printed -/

variable {k}

/-- **Quasi-compact derived schemes are the derived stacks that some affine Zariski opens cover and
on which every cover by Zariski opens has a finite subcover.** -/
theorem isQuasiCompactScheme_iff (X : Prestack k) : X.IsQuasiCompactScheme ↔
    IsDerivedStack X.obj ∧
      (∃ 𝒰 : Set (Set (X.points _⦋0⦌)),
        (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) X.proj U ∧ IsAffineSubprestack U) ∧
          ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒰, x ∈ U) ∧
      ∀ 𝒰 : Set (Set (X.points _⦋0⦌)),
        (∀ U ∈ 𝒰, IsZariskiOpen (animatedAlgebras.piZero k) X.proj U) →
        (∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒰, x ∈ U) →
        ∃ 𝒱 ⊆ 𝒰, 𝒱.Finite ∧
          ∀ x, IsField (pointRing (animatedAlgebras.piZero k) X.proj x) → ∃ U ∈ 𝒱, x ∈ U :=
  and_congr_right fun _ => FurtherNotions.hasFiniteAffineOpenCover_iff

/-! ### Affine derived schemes -/

/-- Example: over a `ℚ`-algebra every affine derived scheme is a quasi-compact scheme. -/
theorem isQuasiCompactScheme_affine [Algebra ℚ k] (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).IsQuasiCompactScheme :=
  (isQuasiCompactScheme_spec_iff A).2 (SatakeTheory.AnimatedEquivalence.isDerivedStack_spec A)

/-- Example: every affine derived scheme has affine diagonal. -/
theorem isDiagonalAffine_affine (A : (animatedAlgebras k) _⦋0⦌) :
    (Prestack.Spec A).IsDiagonalAffine :=
  FurtherTheorems.PerfectStacks.hasAffineDiagonal_of_isStronglyInitial
    (PrestackSanity.isStronglyInitial_identityPoint A)

/-! ### Laws of affine diagonals -/

/-- With an affine diagonal two affine Zariski opens meet in an affine one. -/
theorem isAffineSubprestack_inter {X : Prestack k} (hX : X.IsDiagonalAffine)
    {U V : Set (X.points _⦋0⦌)} (hU : IsZariskiOpen (animatedAlgebras.piZero k) X.proj U)
    (hV : IsZariskiOpen (animatedAlgebras.piZero k) X.proj V) (hUa : IsAffineSubprestack U)
    (hVa : IsAffineSubprestack V) : IsAffineSubprestack (U ∩ V) :=
  FurtherNotions.isAffineSubprestack_inter hX (fun _ _ => hU.mem_of_edge)
    (fun _ _ => hV.mem_of_edge) hUa hVa

/-- With an affine diagonal every affine over a prestack, that of a point `x`, is affine over
it. -/
theorem isAffineMorphism_of_isDiagonalAffine {X : Prestack k} (hX : X.IsDiagonalAffine)
    (x : X.points _⦋0⦌) :
    IsAffineMorphism (InfinityCat.altSlice.forget (SSet.const x : Δ[0] ⟶ X.points)) :=
  FurtherNotions.isAffineMorphism_forget hX x

/-- Products of prestacks with affine diagonal have affine diagonal. -/
theorem isDiagonalAffine_prod {X Y : Prestack k} (hX : X.IsDiagonalAffine)
    (hY : Y.IsDiagonalAffine) : (Prestack.prod X Y).IsDiagonalAffine := by
  have := animatedAlgebras.quasicategory k
  have h := HasAffineDiagonal.pullback X.property Y.property hX hY
  rwa [pullback.condition] at h

/-! ### Two copies of an affine scheme, glued along an open -/

/-- Two copies of `Spec k` glued along an open `U`, as a derived prestack: the points over an
animated algebra `A` are the maps of `k`-schemes from `Spec π₀ A` to the glued scheme. -/
def doubled (U : (Spec (CommRingCat.of k)).Opens) : Prestack k :=
  ⟨InfinityCat.nerveElements (animatedAlgebras.piZero k)
    ((Scheme.schemePoints (CommRingCat.of k)).obj (Over.mk
      (pushout.desc (𝟙 _) (𝟙 _) rfl : pushout U.ι U.ι ⟶ Spec (CommRingCat.of k))) ⋙
        uliftFunctor.{u + 1}), InfinityCat.leftFibrations_elementsOver _ _⟩

/-- Example: two copies of `Spec k` glued along an open form a quasi-compact scheme. -/
theorem isQuasiCompactScheme_doubled (U : (Spec (CommRingCat.of k)).Opens) :
    (doubled U).IsQuasiCompactScheme :=
  ⟨isDerivedStack_nerveElements_schemePoints _ (InfinityCat.areNaturallyEquivalent_refl _),
    FurtherNotions.hasFiniteAffineOpenCover_doubledPrestack U⟩

/-- The affine plane without its origin: one of the two coordinates is invertible. -/
def awayFromOrigin : (Spec (CommRingCat.of (MvPolynomial (Fin 2) ℚ))).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0) ⊔ PrimeSpectrum.basicOpen (MvPolynomial.X 1)

/-- Example: the plane with doubled origin is a quasi-compact scheme that is not affine, as it has
no initial point. -/
theorem isQuasiCompactScheme_doubledPlane : (doubled awayFromOrigin).IsQuasiCompactScheme ∧
    ¬ ∃ x : (doubled awayFromOrigin).points _⦋0⦌, InfinityCat.IsStronglyInitial x :=
  ⟨isQuasiCompactScheme_doubled _, FurtherNotions.not_exists_isStronglyInitial_doubledPlane⟩

/-- Whichever affine opens cover this scheme, some point, not with values in a field, lies in none
of them. -/
theorem exists_forall_notMem_doubledPlane : (doubled awayFromOrigin).IsQuasiCompactScheme ∧
    ∀ (n : ℕ) (P : Fin n → Set ((doubled awayFromOrigin).points _⦋0⦌)),
      (∀ i, IsZariskiOpen (animatedAlgebras.piZero _) (doubled awayFromOrigin).proj (P i) ∧
        IsAffineSubprestack (P i)) → ∃ x, ∀ i, x ∉ P i :=
  ⟨isQuasiCompactScheme_doubled _, fun _ _ hP => FurtherNotions.exists_forall_notMem_doubledPlane
    (fun i _ _ e => (hP i).1.mem_of_edge e) fun i => (hP i).2⟩

/-- An open part `U` of `Spec k`, as a derived prestack: the animated algebras `A` such that
`Spec π₀ A` lies over `U`. -/
def openPart (U : TopologicalSpace.Opens (PrimeSpectrum k)) : Prestack k :=
  ⟨Over.mk (InfinityCat.fullSubcomplex (animatedAlgebras k) {A | Set.range (PrimeSpectrum.comap
    (algebraMap k (pointRing (animatedAlgebras.piZero k) (𝟙 _) A))) ⊆ U}).ι,
    (FurtherNotions.openLocus U).property⟩

/-- Example: the plane without its origin is a quasi-compact scheme with affine diagonal, and it is
not affine. -/
theorem isDiagonalAffine_puncturedPlane : (openPart awayFromOrigin).IsQuasiCompactScheme ∧
    (openPart awayFromOrigin).IsDiagonalAffine ∧
      ¬ ∃ x : (openPart awayFromOrigin).points _⦋0⦌, InfinityCat.IsStronglyInitial x :=
  ⟨FurtherNotions.isQuasiCompactScheme_puncturedPlane ℚ,
    FurtherTheory.hasAffineDiagonal_of_mono (FurtherNotions.openLocus awayFromOrigin),
    fun ⟨_, h⟩ => FurtherNotions.not_isStronglyInitial_puncturedPlane ℚ _ h⟩

/-- Non-example: the plane with doubled origin has no affine diagonal. -/
theorem not_isDiagonalAffine_doubledPlane : ¬ (doubled awayFromOrigin).IsDiagonalAffine :=
  FurtherNotions.not_hasAffineDiagonal_doubledPlane

/-- The affine line without its origin. -/
def lineAwayFromOrigin : (Spec (CommRingCat.of (Polynomial ℚ))).Opens :=
  PrimeSpectrum.basicOpen Polynomial.X

/-- Example: the line with doubled origin is a quasi-compact scheme with affine diagonal, and it is
not separated. -/
theorem isDiagonalAffine_doubledLine : (doubled lineAwayFromOrigin).IsQuasiCompactScheme ∧
    (doubled lineAwayFromOrigin).IsDiagonalAffine ∧
      ¬ IsSeparated (pushout.desc (𝟙 _) (𝟙 _) rfl :
        pushout lineAwayFromOrigin.ι lineAwayFromOrigin.ι ⟶ _) := by
  refine ⟨isQuasiCompactScheme_doubled _, FurtherNotions.hasAffineDiagonal_doubledPrestack rfl,
    fun _ => ?_⟩
  have hd : Dense (lineAwayFromOrigin : Set (Spec (CommRingCat.of (Polynomial ℚ)))) :=
    lineAwayFromOrigin.isOpen.dense
      ⟨(⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (Polynomial ℚ)), Polynomial.X_ne_zero⟩
  have : IsDominant lineAwayFromOrigin.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  have h := ext_of_isDominant_of_isSeparated (pushout.desc (𝟙 _) (𝟙 _) rfl)
    ((pushout.inl_desc _ _ _).trans (pushout.inr_desc _ _ _).symm) lineAwayFromOrigin.ι
      pushout.condition
  let o : PrimeSpectrum (Polynomial ℚ) :=
    ⟨_, RingHom.ker_isPrime (Polynomial.constantCoeff (R := ℚ))⟩
  have ho : o ∈ lineAwayFromOrigin := (FurtherNotions.firstCopy_eq_secondCopy_iff _ o).1
    (congrArg (fun f : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ _ => f o) h)
  exact ho Polynomial.coeff_X_zero

/-! ### The formal line -/

/-- The formal line: its points over an animated algebra `A` are the nilpotent elements of
`π₀ A`. -/
def formalLine (k : Type u) [CommRing k] : Prestack k :=
  ⟨InfinityCat.nerveElements (animatedAlgebras.piZero k)
    { obj R := ULift.{u + 1} {r : R // IsNilpotent r}
      map φ := ↾fun r => ⟨⟨φ.hom r.down.1, r.down.2.map φ.hom⟩⟩ },
    InfinityCat.leftFibrations_elementsOver _ _⟩

/-- Non-example: over a field the formal line is a derived stack but no quasi-compact scheme. -/
theorem not_isQuasiCompactScheme_formalLine (k : Type u) [Field k] :
    IsDerivedStack (formalLine k).obj ∧ ¬ (formalLine k).IsQuasiCompactScheme :=
  ⟨FurtherNotions.isDerivedStack_formalLine, fun h =>
    FurtherNotions.not_hasFiniteAffineOpenCover_formalLine h.2⟩

end

end DerivedGeometry.QuasiCompactSchemeSanity
