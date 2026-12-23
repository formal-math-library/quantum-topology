import Canon.DerivedGeometry.ClassifyingStack.Sanity
import Canon.LanglandsStatement.LanglandsFunctor
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject.Sanity
import Canon.LanglandsStatement.SatakeFunctor.SatakeMap.Sanity
import Canon.LanglandsStatement.TwistedCohomology.Sanity
import Canon.Lemmas.Checks.Cases.HyperellipticGenus
import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalRoot
import Canon.Lemmas.ClassicalLanglands.GLTwoBorelTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.MaximalTorus
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.NoRoots
import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.RootDatum.Basic
import Canon.Lemmas.ClassicalLanglands.Representation.Classification
import Canon.Lemmas.Comodule.Dimension
import Canon.Lemmas.DerivedGeometry.SmoothPoints.Equivalence
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.InitialValues
import Canon.Lemmas.InfinityCat.Stable.FunctorStable
import Canon.Lemmas.InfinityCat.Stable.ShiftObjects
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.LanglandsTheory.Family.CasesObjectsDiffer
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitWeight
import Canon.Lemmas.LanglandsTheory.HeckeMapExamples
import Canon.Lemmas.LanglandsTheory.HeckeValueExamples
import Canon.Lemmas.LanglandsTheory.LanglandsFunctorColimits
import Canon.Lemmas.LanglandsTheory.LanglandsFunctorDetermines
import Canon.Lemmas.LanglandsTheory.RepresentationObject.ConstantPoints
import Canon.Lemmas.LanglandsTheory.RepresentationTests.ConstantFrame
import Canon.Lemmas.LanglandsTheory.Sections.FromComplexes
import Canon.Lemmas.LanglandsTheory.SpectralFibre.FromSheaves
import Canon.Lemmas.LanglandsTheory.ZeroColourExamples
import Canon.Lemmas.LanglandsSpectral.CF.GlobalSections
import Canon.Lemmas.LanglandsSpectral.CF.SectionsPullback
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsSpectral.TORI.Collapse.TrivialGroupData
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.LanglandsStatement.DetLine.GLTwoCurve
import Canon.Lemmas.LanglandsStatement.LanglandsFunctorLaws
import Canon.Lemmas.LanglandsStatement.LanglandsLaws
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.PointSimple
import Canon.Lemmas.LanglandsStatement.RepresentationFamilyFixtures
import Canon.Lemmas.LanglandsStatement.ScalarArrowFamilies
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.LanglandsStatement.Whittaker.TorusPullbackClause
import Canon.Lemmas.SSet.CoconeSpaceMap
import Canon.Lemmas.SatakeCategory.DualGroup.TorusAutomorphism

/-!
# Tests for Langlands functors

* Global sections after a Langlands functor are the coefficient, so the twisted cohomology of the
  stack of bundles for the unipotent radical; one functor has one coefficient, whatever the Satake
  functor.
* A Langlands functor underlies a map that carries the functors given by operations, so every Hecke
  functor, to those given by the same operations on local systems, where the trivial representation
  acts by pullback too.
* It preserves small colimits, so none is constant at a sheaf that is not zero; a functor naturally
  equivalent to one is one.
* The dual of a commutative group is commutative, so for a torus no functor to sheaves on the local
  systems of `GL₂` is a Langlands functor.  For a torus the coefficient is the fibre at one bundle.
* No functor is a Langlands functor for the zero map in place of a Satake functor.  That of a
  Langlands functor sends the trivial representation, and no other irreducible one, to the delta
  crystal at the unit.
* Nor is one a Langlands functor if the target has two separate points, so is no classifying stack,
  or for half of the trivial line of `GL₂`, on a curve of any genus.
* There are curves of every genus with a square root of the canonical bundle.

The other tests are on small families.

* Global sections: for two points in order the identity has the identity as sections, and it has
  not the constant at the larger point, nor when the functor is constant at the larger point, nor
  when the scalars change.
* Linearity: sections that send the action of a scalar to an edge that is not its value are none.
* Values of actions: a family with one object over a colour, or over a scalar and the module without
  labels, and no edge has none, so intertwines nothing; nor has a family with two unrelated ends.
  One tuple with a colour and the modules alone, with all operations between them, have all.
* A module with a label, or an object with a colour, is not without points.
* Trivial colours: the structure sheaf is one and the zero sheaf is none.  At one point they are
  given by trivial lines alone, so the object of a character that is not trivial is none.
* The unit: where the Hecke map is the only operation on the colour, or ends elsewhere than the
  projection, its values are no pullback along the projection.
* Intertwining: a map of points intertwines, and does not when it changes the representation, its
  tuple or only the degree of its sheaf over the same tuple, or the scalar, nor when the functor is
  not the map over the module.
* Hecke maps: one of two operations over the Hecke map is not its value, so a map onto it is no
  Hecke map; nor is the constant map of the truth values at truth, which loses the empty colimit.
* Transports: truth is no transport of falsity along an identity.
-/

noncomputable section

namespace LanglandsStatement.IsLanglandsFunctor

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

universe u

/-- Maps that are naturally equivalent over a base have one image in it. -/
theorem comp_base_eq {C D S : SSet.{u}} {q : D ⟶ S} {F G : C ⟶ D}
    (h : AreNaturallyEquivalentOver q F G) : F ≫ q = G ≫ q := by
  obtain ⟨-, h, -, h₁, hq, -⟩ := h
  rw [← h₁, Category.assoc, hq, SSet.ι₁_fst_assoc]

/-- Over an inner fibration every map is naturally equivalent to itself. -/
theorem areNaturallyEquivalentOver_refl {C D S : SSet.{u}} (q : D ⟶ S) [SSet.InnerFibration q]
    (F : C ⟶ D) : AreNaturallyEquivalentOver q F F :=
  areNaturallyEquivalentOver_of_transformation (fst C Δ[1] ≫ F) (by rw [SSet.ι₀_fst_assoc])
    (by rw [SSet.ι₁_fst_assoc]) (Category.assoc _ _ _) fun x =>
      isInvertibleEdge_of_edge_eq (f := SSet.Edge.id (F.app _ x)) (component_fst_comp F x).symm
        (isInvertibleEdge_id _)

/-- A map of families carries a transport along an edge to a transport along the same edge. -/
theorem isTransportAlong_comp {A B D : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {Φ : A ⟶ B} (hΦ : IsHeckeMap q qB Φ) {i : D ⟶ A}
    {t : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌} {f : (nerve HeckeActionOperad.{u + 1}) _⦋1⦌}
    {F : D ⟶ fibre q t} (hF : IsTransportAlong q i f F) :
    IsTransportAlong qB (i ≫ Φ) f (F ≫ fibreMap Φ hΦ.proj t) := by
  obtain ⟨hq, hpres, -⟩ := hΦ
  obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hF
  refine ⟨h ≫ Φ, by rw [Category.assoc, hq, h₁], fun x => ?_, by rw [← Category.assoc, h₃], ?_⟩
  · rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact hpres _ (h₂ x)
  · rw [← Category.assoc, h₄, fibreMap, Category.assoc, Category.assoc, SSet.Subcomplex.lift_ι]

/-- At the images under `Φ` of objects with a colour in `U` the functors given by the Hecke map and
by the projection are naturally equivalent. -/
def IsUnitalOn {A B R : SSet.{u + 1}} (q : A ⟶ nerve HeckeActionOperad.{u + 1})
    (qB : B ⟶ nerve HeckeActionOperad.{u + 1}) (colours : A ⟶ R) (U : ℕ → R _⦋0⦌ → Prop)
    (Φ : A ⟶ B) : Prop :=
  ∀ (n : ℕ) (v : R _⦋0⦌), U n v →
    let s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
      ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n)
    let i := (fibre ((fibre q s).ι ≫ colours) v).ι ≫ (fibre q s).ι ≫ Φ
    ∃ F F' : (fibre ((fibre q s).ι ≫ colours) v : SSet.{u + 1}) ⟶
        fibre qB (ComposableArrows.mk₀ (HeckeActionOperad.moduleObject (n + 1))),
      IsTransportAlong qB i (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap n)) F ∧
      IsTransportAlong qB i (ComposableArrows.mk₁ (HeckeActionOperad.projectionMap n)) F' ∧
      AreNaturallyEquivalent F F'

/-- A map of families carries units to units. -/
theorem isUnitalOn_of_isUnitalAt {A B R : SSet.{u + 1}} {q : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {colours : A ⟶ R} {U : ℕ → R _⦋0⦌ → Prop}
    {Φ : A ⟶ B} (hΦ : IsHeckeMap q qB Φ) (h : IsUnitalAt q colours U) :
    IsUnitalOn q qB colours U Φ := fun n v hv => by
  obtain ⟨F, F', hF, hF', hFF'⟩ := h n v hv
  exact ⟨_, _, isTransportAlong_comp hΦ hF, isTransportAlong_comp hΦ hF', hFF'.comp_right _⟩

section Group

open HopfAlgebra WithConv

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A commutative group has no roots. -/
theorem roots_of_isCocomm [CharZero k] [Coalgebra.IsCocomm k H] (P : BorelTorus k H Λ) :
    P.roots = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun α ⟨hα, hw⟩ => hw ((Submodule.eq_bot_iff _).2 ?_)
  intro ξ hξ
  by_contra hne
  refine hα (BorelTorus.eq_of_forall_character (k := k) fun s => ?_)
  have h := P.mem_weightSpace.mp hξ s
  have hid : PointDerivation.adjoint (P.torusPoint s) ξ = ξ := PointDerivation.ext fun f => by
    rw [PointDerivation.adjoint_apply]
    have hc : pointConjugation (P.torusPoint s) f - f = 0 :=
      (Module.forall_dual_apply_eq_zero_iff k _).1 fun χ => by
        rw [map_sub, sub_eq_zero]
        refine (apply_pointConjugation _ (toConv χ) _).trans ?_
        rw [mul_right_comm, mul_comm (toConv (P.torusPoint s).toLinearMap),
          toConv_pointInv_mul_toLinearMap, one_mul]
    rw [sub_eq_zero.1 hc]
  rw [hid, eq_comm] at h
  have h1 : s (Multiplicative.ofAdd α) = 1 :=
    smul_left_injective k hne (h.trans (one_smul k ξ).symm)
  rw [h1, ofAdd_zero, map_one]

/-- A group equal to its maximal torus is commutative. -/
theorem isCocomm_of_injective (P : BorelTorus k H Λ) (hP : Function.Injective P.torus) :
    Coalgebra.IsCocomm k H where
  comm_comp_comul := by
    refine LinearMap.ext fun x => TensorProduct.map_injective_of_flat_flat
      (P.torus : H →ₗc[k] AddMonoidAlgebra k Λ).toLinearMap
      (P.torus : H →ₗc[k] AddMonoidAlgebra k Λ).toLinearMap hP hP ?_
    have e := CoalgHomClass.map_comp_comul_apply P.torus x
    exact (TensorProduct.map_comm _ _ _).trans ((congrArg _ e).trans
      ((Coalgebra.comm_comul k _).trans e.symm))

end Group

section Functor

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
  {S S' : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {coeff coeff' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c c' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}

/-- `Γ` is the functor of global sections on the stack of local systems: it is right adjoint to
pullback from the point. -/
abbrev IsGlobalSections (Γ : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
    Prestack.QCoh (Prestack.point k)) : Prop :=
  IsRightAdjointOn (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG))) (𝟙 _) Γ

/-- `d` is the vacuum coefficient for a pinning of `G` and a square root of the canonical bundle:
the twisted cohomology of the stack `Bun_N`. -/
def IsVacuumFunctor
    (d : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ (Λ : Type u) (_ : AddCommGroup Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ)
    (P : HopfAlgebra.Pinning k H Λ) (θ : SatakeTheory.CanonicalSquareRoot X.hom),
    SatakeTheory.CoarseFunctor.IsVacuumCoefficient P θ.lineBundle.obj d

omit [Algebra.FiniteType k H] in
/-- Being a vacuum coefficient is invariant under natural equivalence. -/
theorem IsVacuumFunctor.congr
    {d d' : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (h : IsVacuumFunctor d) (hd : AreNaturallyEquivalent d d') : IsVacuumFunctor d' := by
  obtain ⟨Λ, i₁, i₂, i₃, P, θ, F, χ, e, n, V, hV, i, h₁, h₂, h₃, h₄, T, c₀, h₅, h₆, h₇⟩ := h
  have hC := StableSheaves.isStableCategory_qcoh (Prestack.point k)
  have := hC.quasicategory
  obtain ⟨φ⟩ := areNaturallyEquivalent_iff_vertexIso.1 hd
  exact ⟨Λ, i₁, i₂, i₃, P, θ, F, χ, e, n, V, hV, i, h₁, h₂, h₃, h₄, T, c₀, h₅, h₆,
    h₇.of_iso (isStableCategory_ihom _ hC) (Iso.refl _) φ⟩

/-- **Global sections after a Langlands functor are the coefficient.** -/
theorem areNaturallyEquivalent_sections
    {Γ : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : IsGlobalSections Γ) (h : IsLanglandsFunctor η S coeff c) :
    AreNaturallyEquivalent coeff (c ≫ Γ) := by
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, -, -, -, -, -, hc⟩, hs⟩ := h.hasLanglandsLaws
  have heB := LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG
  have heP := LanglandsTheory.Sections.isEquivalence_fromComplexes k
  have := heB.2.1
  let B : SSet.QCat.{u + 1} := ⟨Prestack.QCoh (localSystems X BG), heB.1⟩
  let A : SSet.QCat.{u + 1} := ⟨Prestack.QCoh (Prestack.point k), heP.1⟩
  let p : A ⟶ B := ObjectProperty.homMk
    (Prestack.underlyingPullback (Prestack.toPoint (localSystems X BG)))
  let r : B ⟶ A := ObjectProperty.homMk Γ
  obtain ⟨adj⟩ := (isRightAdjointOn_id_iff p r).1 hΓ
  refine LanglandsSpectral.areNaturallyEquivalent_of_hasSections hΦ.proj
    (pointFamily.toLocalSystems_proj X BG) hs hc heP heB adj ?_
  exact (congrArg (AreNaturallyEquivalent · _)
    (LanglandsSpectral.fromComplexes_toLocalSystems X BG).symm).mpr (areNaturallyEquivalent_refl _)

/-- **Global sections after a Langlands functor are the vacuum coefficient**, the second property
that characterises the functor in the source. -/
theorem isVacuumFunctor_sections
    {Γ : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    (hΓ : IsGlobalSections Γ) (h : IsLanglandsFunctor η S coeff c) :
    IsVacuumFunctor (L := L) (c ≫ Γ) := by
  have hc := h.areNaturallyEquivalent_sections hΓ
  obtain ⟨-, -, -, -, ⟨Λ, i₁, i₂, i₃, P, _, θ, -, -, hv⟩, -⟩ := h
  exact IsVacuumFunctor.congr ⟨Λ, i₁, i₂, i₃, P, θ, hv⟩ hc

/-- **A functor has one coefficient**, whatever the Satake functor. -/
theorem coefficient_unique (h : IsLanglandsFunctor η S coeff c)
    (h' : IsLanglandsFunctor η S' coeff' c) : AreNaturallyEquivalent coeff coeff' :=
  LanglandsTheory.HasLanglandsLaws.areNaturallyEquivalent_coefficient h.hasLanglandsLaws
    h'.hasLanglandsLaws

/-- The map `Φ` of families underlies the functor `c`: it lies over the operators, keeps the
representations up to natural equivalence and is `c` over the module alone. -/
def Underlies {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
    (Φ : satakeFamily hχ S ⟶ spectralFamily X BG)
    (c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)) : Prop :=
  ∃ (h : Φ ≫ spectralFamily.proj X BG = satakeFamily.proj hχ S)
    (e : (halfTwisted L : SSet.{u + 1}) ⟶ fibre (satakeFamily.proj hχ S) moduleVertex),
    AreNaturallyEquivalentOver (representationFamily.proj X BG)
        (Φ ≫ spectralFamily.keepColours X BG) (pullback.snd _ S) ∧
      AreNaturallyEquivalent (e ≫ fibreMap Φ h moduleVertex) (c ≫ spectralFamily.fromSheaves X BG)

/-- `Φ` carries the functors given by operations, so every Hecke functor, to those given by the
same operations. -/
def CarriesOperations {χ : RatioFamily.{u, u + 1} L} (hχ : IsDetRatio χ)
    (Φ : satakeFamily hχ S ⟶ spectralFamily X BG) : Prop :=
  ∀ (D : SSet.{u + 1}) (i : D ⟶ satakeFamily hχ S) (t f)
    (F : D ⟶ fibre (satakeFamily.proj hχ S) t), IsTransportAlong (satakeFamily.proj hχ S) i f F →
      ∃ F' : D ⟶ fibre (spectralFamily.proj X BG) t,
        IsTransportAlong (spectralFamily.proj X BG) (i ≫ Φ) f F' ∧
          F' ≫ (fibre _ t).ι = F ≫ (fibre _ t).ι ≫ Φ

/-- **A Langlands functor carries Hecke functors to tensor products with evaluations**: it
underlies a map of families that carries the functors given by operations to such functors on the
stack of local systems. -/
theorem exists_carriesOperations (h : IsLanglandsFunctor η S coeff c) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (Φ : satakeFamily hχ S ⟶ spectralFamily X BG), Underlies hχ Φ c ∧ CarriesOperations hχ Φ := by
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, hcol, -, -, -, -, hc⟩, -⟩ := h.hasLanglandsLaws
  exact ⟨χ, hχ, Φ, ⟨hΦ.proj, e, hcol, hc⟩, fun D i t f F hF => ⟨F ≫ fibreMap Φ hΦ.proj t,
    isTransportAlong_comp hΦ hF, (Category.assoc _ _ _).trans
      (congrArg (F ≫ ·) (SSet.Subcomplex.lift_ι _ _))⟩⟩

/-- **The trivial representation acts on the images by pullback**, as it acts on the crystals. -/
theorem exists_isUnitalOn (h : IsLanglandsFunctor η S coeff c) :
    ∃ (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)
      (Φ : satakeFamily hχ S ⟶ spectralFamily X BG), Underlies hχ Φ c ∧
        IsUnitalOn (satakeFamily.proj hχ S) (spectralFamily.proj X BG) (pullback.snd _ S)
          (IsTrivialColour X η) Φ := by
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, hcol, -, -, hu, -, hc⟩, -⟩ := h.hasLanglandsLaws
  exact ⟨χ, hχ, Φ, ⟨hΦ.proj, e, hcol, hc⟩, isUnitalOn_of_isUnitalAt hΦ hu⟩

/-- **Langlands functors are continuous.** -/
theorem preservesSmallColimits (h : IsLanglandsFunctor η S coeff c) :
    SSet.PreservesSmallColimits.{u} c := by
  obtain ⟨⟨hH, _⟩, -, -, -, ⟨_, _, _, _, _, _, _, -, ⟨⟨hS, -⟩, -⟩, -⟩, h⟩ := h
  exact LanglandsTheory.HasLanglandsLaws.preservesSmallColimits hH hS h

/-- **A functor constant at a sheaf that is not zero is no Langlands functor**, whatever the
coefficient. -/
theorem not_constant {x : (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (hx : ¬ SSet.IsHomInitial (Prestack.QCoh (localSystems X BG) : SSet.{u + 1}) x) :
    ¬ IsLanglandsFunctor η S coeff (SSet.const x) := fun h => by
  have := (LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG).1
  obtain ⟨z, hz⟩ := (isStableCategory_halfTwisted L).exists_zero
  have hx' := InfinityCat.isHomInitial_app_of_preservesSmallColimits h.preservesSmallColimits hz.1
  rw [InfinityCat.const_app_zero] at hx'
  exact hx hx'

/-- **A functor naturally equivalent to a Langlands functor is one.** -/
theorem congr (h : IsLanglandsFunctor η S coeff c) (hc : AreNaturallyEquivalent c c') :
    IsLanglandsFunctor η S coeff c' := by
  have : SSet.Quasicategory (fibre (spectralFamily.proj X BG) moduleVertex : SSet.{u + 1}) :=
    (LanglandsTheory.SpectralFibre.isEquivalence_fromSheaves X BG).2.1
  obtain ⟨χ, hχ, Φ, e, ⟨hΦ, h₁, h₂, h₃, h₄, h₅, h₆⟩, hs⟩ := h.hasLanglandsLaws
  have h' : HasLanglandsLaws η S coeff c' :=
    ⟨χ, hχ, Φ, e, ⟨hΦ, h₁, h₂, h₃, h₄, h₅, h₆.trans (hc.comp_right _)⟩, hs⟩
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h'⟩

/-- **The dual of a commutative group is commutative**: for commutative `G` and any other `Ǧ` no
functor is a Langlands functor. -/
theorem isCocomm_dual [Coalgebra.IsCocomm k H] (h : IsLanglandsFunctor η S coeff c) :
    Coalgebra.IsCocomm k Hd := by
  obtain ⟨-, ⟨hHd, _⟩, -, -, ⟨_, _, _, _, P, Pd, _, hdual, -⟩, -⟩ := h
  exact isCocomm_of_injective Pd.toBorelTorus
    (hdual.injective_torus (roots_of_isCocomm P.toBorelTorus) hHd)

/-- `d` reads a half-twisted crystal at one bundle: for a torus `P` the stack `Bun_N` is a point of
`Bun_T`, and `d` is pullback to it. -/
def IsFibreFunctor (d : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)) : Prop :=
  ∃ (Λ : Type u) (_ : AddCommGroup Λ) (_ : Module.Free ℤ Λ) (_ : Module.Finite ℤ Λ)
    (P : HopfAlgebra.BorelTorus k H Λ) (F : SchemeTorsor P.torusGroup X) (V : ModuleCat.{u} k)
    (_ : Module.Invertible k V) (i : StackLine.Iso ((StackLine.constant (bunUnipotentStack P X F)
      V).tensor (StackLine.constant (bunUnipotentStack P X F) V))
        (L.pullback (bunUnipotentToBunGroup P X F))),
    Function.Injective P.torus ∧
      IsPullbackToPoint ((halfTwisted L).ι ≫ Prestack.underlyingPullback
        (ClassicalPrestack.deRhamMap (rootSection (bunUnipotentToBunGroup P X F) i))) d

/-- **For a torus the coefficient is the fibre at one bundle.** -/
theorem isFibreFunctor_coefficient [Coalgebra.IsCocomm k H] (h : IsLanglandsFunctor η S coeff c) :
    IsFibreFunctor coeff := by
  obtain ⟨⟨hH, _⟩, -, -, -, ⟨Λ, i₁, i₂, i₃, P, -, θ, -, -, F, χ, e, d, V, hV, i, -, -, he, hd, hc⟩,
    -⟩ := h
  have hP := P.injective_torus_of_roots_eq_empty hH (roots_of_isCocomm P.toBorelTorus)
  exact ⟨Λ, i₁, i₂, i₃, P.toBorelTorus, F, V, hV, i, hP,
    isPullbackToPoint_of_injective_torus hP he hd hc⟩

/-- The zero map is no Satake functor, so no functor is a Langlands functor for it. -/
theorem not_zeroSatakeMap :
    ¬ IsLanglandsFunctor η (ZeroSatakeFixtures.zeroSatakeMap H X BG) coeff c := by
  rintro ⟨-, -, -, -, ⟨Λ, _, _, _, P, Pd, -, -, hS, -⟩, -⟩
  obtain ⟨x⟩ := LanglandsSpectral.nonempty_curvePoint X
  exact SatakeMapSanity.not_isSatakeMap_zero P.toBorelTorus Pd.toBorelTorus η
    (Over.mkIdTerminal.from _ ≫ x) hS

end Functor

section Weights

open HopfAlgebra LanglandsTheory.Grassmannian GrassmannianValueFixtures

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (P : BorelTorus k H Λ) {x : testScheme (CommAlgCat.of k k) ⟶ X}

/-- A delta crystal at the unit is the simple crystal of no cocharacter but zero. -/
theorem eq_zero_of_isDeltaAtUnit [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {M : (localHeckeSheaves k H X) _⦋0⦌}
    {hM : M.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour 0))} {l : Λ →+ ℤ}
    (h : IsSimpleOfWeightAt P M hM x l) (hd : IsDeltaAtUnit P M hM x) : l = 0 := by
  by_cases hl : P.DominanceLE 0 l
  · by_contra hne
    exact not_isSimpleOfWeightAt_of_dominanceLE P x hH h hl
      (fun h' => hne (eq_zero_of_dominanceLE_zero P hH h.1 h'))
      ((isSimpleOfWeightAt_zero_iff P hH hd).2 ⟨h.2.2.2.2, h.2.1⟩)
  · obtain ⟨b, hb, hd⟩ := hd
    obtain ⟨y, hy, ⟨i⟩⟩ := exists_point_over _ b (nonempty_iso_of_mem_pointsOver hb)
    refine ((hd.2.2 y (isChart_ground _ hy) ⟨i⟩).not_valueVanishes
      (h.2.2.1 0 y (isChart_ground _ hy) (fun c hc hk => ⟨fun f => hl ?_⟩) 0)).elim
    obtain ⟨-, μ, hμ, hcμ⟩ := mem_pointsOver_orbitClosurePoints.1 hc
    have hb' := mem_pointsOver_orbitPoints.1 hb
    have hc₀ : c ∈ pointsOver x (orbitPoints P x 0) := mem_pointsOver_orbitPoints.2
      ⟨hb'.1, LanglandsTheory.hasPosition_of_hom P 0 (i.inv ≫ f).hom.hom hk hb'.2⟩
    exact LanglandsTheory.eq_of_mem_orbitPoints P hH hc₀ hcμ ▸ hμ

/-- **The trivial representation, and no other irreducible one, goes to the delta crystal at the
unit** under the Satake functor of a Langlands functor. -/
theorem isDeltaAtUnit_iff {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (h : IsLanglandsFunctor η S coeff c) {V : FDComod.{u, u} k Hd} [Simple V]
    {F : (representationFamily X BG) _⦋0⦌}
    (hF : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) F) (hM) :
    IsDeltaAtUnit P ((S ≫ (automorphicFamily k H X).ι).app _ F) hM x ↔
      Nonempty (V ≅ FDComod.trivialRep Hd k) := by
  obtain ⟨⟨hH, _⟩, ⟨hHd, _⟩, -, -, ⟨Λ', _, _, _, P', Pd, -, -, hS, -⟩, -⟩ := h
  rw [IsDeltaAtUnit, orbitPoints_zero_eq P P'.toBorelTorus x]
  refine ⟨fun hd => ?_, fun ⟨e⟩ => ?_⟩
  · have : Algebra.Smooth k Hd := hHd.1
    obtain ⟨ι, _, R, -, _, ⟨D⟩⟩ := hHd.exists_rootDecomposition Pd.torus_surjective fun _ hξ =>
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero Pd.torus_surjective Pd.isMaximalTorus
        hHd hξ
    have hr := BorelTorus.representations_of_rootDecomposition D hHd
    obtain ⟨μ, hμ, -⟩ := (hr.2.1 V inferInstance).2.1
    have h₀ := eq_zero_of_isDeltaAtUnit P'.toBorelTorus hH
      (hS.2.2.2.1 V μ F inferInstance hμ hF hM x) hd
    exact (hr.2.2.1 V _ inferInstance SatakeMapSanity.simple_trivialLine μ 0 hμ
      (SatakeMapSanity.isHighestWeight_trivialLine _)).2
        (LinearMap.ext fun v => DFunLike.congr_fun h₀ v)
  · refine hS.2.2.2.2.1 V F ((FDComod.finrank_eq_of_iso e).trans (Module.finrank_self k))
      (fun v => ?_) hF hM x
    obtain ⟨w, rfl⟩ := (FDComod.linearEquivOfIso e).symm.surjective v
    exact FDComod.Hom.comm_apply e.inv w

end Weights

/-- **`GL₂` is dual to no torus**: for a torus, or any commutative group, no functor is a Langlands
functor to sheaves on the local systems of `GL₂`. -/
theorem not_GLTwo {k : Type} [Field k] [IsAlgClosed k] [CharZero k] {H : Type} [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [Coalgebra.IsCocomm k H]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k (HopfAlgebra.GLTwoBorelTorus.G k) ⟶ BG.obj}
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{1})}
    {coeff : (halfTwisted L : SSet.{1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{1}) ⟶ Prestack.QCoh (localSystems X BG)} :
    ¬ IsLanglandsFunctor η S coeff c := fun h => by
  have := h.isCocomm_dual
  have h' := roots_of_isCocomm (HopfAlgebra.GLTwoBorelTorus.glTwo k)
  rw [HopfAlgebra.GLTwoBorelTorus.roots_eq] at h'
  exact (Set.insert_nonempty _ _).ne_empty h'

/-- Non-example: the prestack with two separate points is the classifying stack of no group, so no
functor to sheaves on the maps to it is a Langlands functor. -/
theorem not_twoPoints {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H Hd : Type u}
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd] [HopfAlgebra k Hd]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {L : StackLine (bunStack X (hopfGroup k H))}
    {S : representationFamily X (twoPointPrestack k) ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X (twoPointPrestack k))} :
    ¬ IsLanglandsFunctor (twoPointPrestack.ofClassifying k Hd false) S coeff c := fun h =>
  ClassifyingStackSanity.not_isClassifyingStack_twoPoints k Hd h.2.2.1

/-- Non-example: for `GL₂` the trivial line is the determinant line on no curve, of whatever genus,
so no functor on crystals twisted by half of it is a Langlands functor. -/
theorem not_trivialLine {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom] {Hd : Type} [CommRing Hd]
    [HopfAlgebra k Hd] {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
    {S : representationFamily X BG ⟶
      (automorphicFamily k (HopfAlgebra.GLTwoBorelTorus.G k) X : SSet.{1})}
    {coeff : (halfTwisted (StackLine.trivial (bunStack X
      (hopfGroup k (HopfAlgebra.GLTwoBorelTorus.G k)))) : SSet.{1}) ⟶
        Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted (StackLine.trivial (bunStack X
      (hopfGroup k (HopfAlgebra.GLTwoBorelTorus.G k)))) : SSet.{1}) ⟶
        Prestack.QCoh (localSystems X BG)} :
    ¬ IsLanglandsFunctor η S coeff c := fun h =>
  not_isDetLine_trivial_glTwo_curve X h.2.2.2.1

/-- **Curves of every genus** are smooth projective curves whose canonical bundle has a square root,
as the definition asks: there is one of genus `g` over the complex numbers. -/
theorem exists_curve (g : ℕ) : ∃ (X : Over (Spec (CommRingCat.of ℂ)))
    (_ : IsSmoothProjectiveCurve X.hom), SatakeTheory.MainEquivalence.curveGenus X = g ∧
      Nonempty (SatakeTheory.CanonicalSquareRoot X.hom) := by
  obtain ⟨X, hX, hg⟩ := Checks.HyperellipticCurve.exists_curveGenus_eq g
  have := CurveBridge.isIntegral X.hom
  obtain ⟨L, h, ⟨e⟩⟩ := CurveBridge.exists_canonicalRoot X.hom
  exact ⟨X, hX, hg, ⟨⟨⟨_, StatementNotions.isInvertible_of_rank_one h⟩, e⟩⟩⟩

section Sections

/-- Two points in order. -/
abbrev Two : Type (u + 1) := ULift.{u + 1} (Fin 2)

/-- The nerve of two points in order. -/
abbrev two : SSet.{u + 1} := nerve Two.{u}

/-- The vertex of a point. -/
abbrev pt (a : Fin 2) : two.{u} _⦋0⦌ := nerveEquiv.symm (ULift.up a)

/-- Everything over the module without labels. -/
abbrev overModule : two.{u} ⟶ nerve HeckeActionOperad.{u + 1} := SSet.const moduleVertex

/-- Nothing is kept of the scalars. -/
abbrev noScalars (Y : SSet.{u + 1}) : Y ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from Y

/-- Precomposition of values of a right adjoint. -/
theorem isRightAdjointOn_comp {Y Z C D : SSet.{u}} {π : C ⟶ D} {T : Z ⟶ D} {R : Z ⟶ C}
    (h : IsRightAdjointOn π T R) (g : Y ⟶ Z) : IsRightAdjointOn π (g ≫ T) (g ≫ R) := by
  obtain ⟨ε, h₀, h₁, hv⟩ := h
  refine ⟨g ▷ Δ[1] ≫ ε, ?_, ?_, fun y => ?_⟩
  · rw [SSet.ι₀_comp_assoc, h₀, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, h₁]
  · obtain ⟨v, hv₁, hv₂, hv₃⟩ := hv (g.app _ y)
    refine ⟨v, hv₁, hv₂, hv₃.trans ?_⟩
    change (SSet.const (g.app _ y) ▷ Δ[1]) ≫ ε = (SSet.const y ▷ Δ[1]) ≫ g ▷ Δ[1] ≫ ε
    rw [← SSet.const_comp, MonoidalCategory.comp_whiskerRight, Category.assoc]

/-- The identity of two points has itself as values of a right adjoint. -/
theorem isRightAdjointOn_id : IsRightAdjointOn (𝟙 two.{u}) (𝟙 two.{u}) (𝟙 two.{u}) :=
  TwistedCohomologySanity.isRightAdjointOn_galois (P := Two.{u}) (Q := Two.{u})
    GaloisConnection.id

/-- An edge that is locally coCartesian after an inclusion of everything is locally coCartesian. -/
theorem isLocallyCoCartesianEdge_app {A B S : SSet.{u}} (i : A ⟶ B) [IsIso i] (q : B ⟶ S)
    (x : A _⦋1⦌) (h : IsLocallyCoCartesianEdge (i ≫ q) x) :
    IsLocallyCoCartesianEdge q (i.app _ x) := by
  intro n σ₀ τ hτ hσ
  let f : Δ[1] ⟶ S := SSet.yonedaEquiv.symm (q.app _ (i.app _ x))
  let j : pullback q f ⟶ pullback (i ≫ q) f :=
    pullback.lift (pullback.fst _ _ ≫ inv i) (pullback.snd _ _)
      (by rw [Category.assoc, IsIso.inv_hom_id_assoc, pullback.condition])
  let j' : pullback (i ≫ q) f ⟶ pullback q f :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hj : j ≫ j' = 𝟙 _ := by
    refine pullback.hom_ext ?_ ?_
    · refine (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
      refine ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ i) (pullback.lift_fst _ _ _))).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (pullback.fst _ _ ≫ ·)
        (IsIso.inv_hom_id i)).trans ((Category.comp_id _).trans (Category.id_comp _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) (pullback.lift_snd _ _ _)).trans
        ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm))
  obtain ⟨σ, h₁, h₂⟩ := h n (σ₀ ≫ j) τ
    ((Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) (pullback.lift_snd _ _ _)).trans hτ))
    ((congrArg (j.app (op ⦋1⦌)) hσ).trans ((SSet.yonedaEquiv_comp _ j).symm.trans (congrArg _ (by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ inv i) (pullback.lift_fst _ _ _))).trans ?_
        refine Eq.trans ?_ (pullback.lift_fst _ _ _).symm
        rw [IsIso.comp_inv_eq, SSet.yonedaEquiv_symm_comp]
      · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          ((pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm))))))
  exact ⟨σ ≫ j', (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ j') h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) hj).trans (Category.comp_id _)))),
    (Category.assoc _ _ _).trans ((congrArg (σ ≫ ·) (pullback.lift_snd _ _ _)).trans h₂)⟩

/-- All of two points are without points. -/
theorem withoutPoints_overModule : withoutPoints overModule.{u} = ⊤ := by
  refine top_le_iff.1 fun d x _ f => ?_
  change IsWithoutPoints (overModule.app _ _)
  rw [InfinityCat.const_app_zero]
  exact ⟨rfl, rfl⟩

instance : IsIso (withoutPoints overModule.{u}).ι := by
  rw [withoutPoints_overModule]
  infer_instance

/-- A point in the fibre over the module. -/
def fibrePoint (a : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶ fibre overModule.{u} moduleVertex :=
  SSet.const ⟨pt a, (vertex_mem_fibre_iff _ _ _).2 (InfinityCat.const_app_zero _ _)⟩

/-- The fibre over the module as the target of everything. -/
def twoToFibre : two.{u} ⟶ fibre overModule.{u} moduleVertex :=
  SSet.Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (Category.id_comp _))

/-- The point in the fibre over the module. -/
def modulePoint : (Δ[0] : SSet.{u + 1}) ⟶
    fibre (SSet.const moduleVertex : (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1})
      moduleVertex :=
  SSet.Subcomplex.lift (𝟙 _) (range_le_fibre _ _ _ (Category.id_comp _))

/-- The first point, among the points without colours. -/
def firstPoint (a : Fin 2) : (Δ[0] : SSet.{u + 1}) ⟶
    fibre ((withoutPoints overModule.{u}).ι ≫ overModule) moduleVertex :=
  SSet.const ⟨(inv (withoutPoints overModule.{u}).ι).app _ (pt a), (vertex_mem_fibre_iff _ _ _).2
    (InfinityCat.const_app_zero _ _)⟩

/-- It is the point. -/
theorem firstPoint_ι (a : Fin 2) :
    firstPoint.{u} a ≫ (fibre _ moduleVertex).ι ≫ (withoutPoints overModule.{u}).ι =
      SSet.const (pt a) := by
  refine (SSet.const_comp _ _).trans (congrArg SSet.const ?_)
  exact ConcreteCategory.congr_hom (NatTrans.congr_app
    (IsIso.inv_hom_id (withoutPoints overModule.{u}).ι) _) _

/-- **The identity has itself as global sections.** -/
theorem hasSections_id :
    HasSections overModule.{u} (𝟙 two.{u}) (𝟙 two.{u}) overModule (𝟙 two.{u}) (𝟙 _) (fibrePoint 0)
      twoToFibre (SSet.const (pt 0)) := by
  refine ⟨(withoutPoints overModule.{u}).ι, rfl, firstPoint 0, fun x hx =>
    isLocallyCoCartesianEdge_app _ _ x hx, by simp, ?_, ?_, ?_⟩
  · simpa using isRightAdjointOn_comp isRightAdjointOn_id.{u} (withoutPoints overModule.{u}).ι
  · exact (firstPoint_ι 0).trans
      (SSet.const_comp (X := Δ[0]) (⟨pt 0, (vertex_mem_fibre_iff _ _ _).2
        (InfinityCat.const_app_zero _ _)⟩ : (fibre overModule.{u} moduleVertex : SSet.{u + 1}) _⦋0⦌)
        (fibre overModule.{u} moduleVertex).ι).symm
  · convert areNaturallyEquivalent_refl (firstPoint.{u} 0 ≫ fibreMap _ _ moduleVertex) using 1
    refine (cancel_mono (fibre overModule.{u} moduleVertex).ι).1 ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (SSet.const (pt 0) ≫ ·)
      (SSet.Subcomplex.lift_ι _ _)).trans (Category.comp_id _))).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (firstPoint.{u} 0 ≫ ·)
      (SSet.Subcomplex.lift_ι _ _)).trans (firstPoint_ι 0))).symm

/-- The ends of a transformation at an object. -/
theorem app_ends {Y Z : SSet.{u + 1}} (H : Y ⊗ Δ[1] ⟶ Z) (y : Y _⦋0⦌) :
    Z.δ 1 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)) = (SSet.ι₀ ≫ H).app _ y ∧
      Z.δ 0 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)) = (SSet.ι₁ ≫ H).app _ y := by
  constructor
  · rw [← InfinityCat.yonedaEquiv_symm_app_zero, Equiv.symm_apply_apply]
    change H.app _ ((SSet.const y : (Δ[1] : SSet.{u + 1}) ⟶ Y).app _ _, _) =
      H.app _ (y, (SSet.const _ : Y ⟶ Δ[1]).app _ y)
    rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero]
    rfl
  · rw [← InfinityCat.yonedaEquiv_symm_app_one, Equiv.symm_apply_apply]
    change H.app _ ((SSet.const y : (Δ[1] : SSet.{u + 1}) ⟶ Y).app _ _, _) =
      H.app _ (y, (SSet.const _ : Y ⟶ Δ[1]).app _ y)
    rw [InfinityCat.const_app_zero, InfinityCat.const_app_zero]
    rfl

/-- The ends of a transformation into a fibre at an object. -/
theorem app_ends_fibre {Y Z S : SSet.{u + 1}} {q : Z ⟶ S} {s : S _⦋0⦌}
    (H : Y ⊗ Δ[1] ⟶ fibre q s) (y : Y _⦋0⦌) :
    (fibre q s : SSet.{u + 1}).δ 1 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)) =
        (SSet.ι₀ ≫ H).app _ y ∧
      (fibre q s : SSet.{u + 1}).δ 0 (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ H)) =
        (SSet.ι₁ ≫ H).app _ y :=
  app_ends H y

/-- An edge of two points goes up. -/
theorem le_of_edge (e : two.{u} _⦋1⦌) :
    (two.{u}.δ 1 e).obj 0 ≤ (two.{u}.δ 0 e).obj 0 :=
  leOfHom (e.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

/-- A value is not beyond the value of which it is a value of a right adjoint. -/
theorem app_le_of_isRightAdjointOn {Y : SSet.{u + 1}} {T G : Y ⟶ two.{u}}
    (h : IsRightAdjointOn (𝟙 two.{u}) T G) (y : Y _⦋0⦌) :
    (G.app _ y).obj 0 ≤ (T.app _ y).obj 0 := by
  obtain ⟨ε, hε₀, hε₁, -⟩ := h
  have := le_of_edge (SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ ε))
  rwa [(app_ends ε y).1, (app_ends ε y).2, hε₀, hε₁, Category.comp_id] at this

/-- An equivalence into a nerve of a poset does not go down. -/
theorem le_of_areNaturallyEquivalent_poset {P : Type (u + 1)} [Preorder P] {Y S : SSet.{u + 1}}
    {q : nerve P ⟶ S} {s : S _⦋0⦌} {f g : Y ⟶ fibre q s} (h : AreNaturallyEquivalent f g)
    (y : Y _⦋0⦌) : (g.app _ y).1.obj 0 ≤ (f.app _ y).1.obj 0 := by
  obtain ⟨H, rfl, rfl, hH⟩ := h
  obtain ⟨l, -⟩ := hH y
  have := leOfHom (l.edge.1.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  rw [show ((SSet.ι₁ ≫ H).app _ y).1 = (nerve P).δ 1 l.edge.1 from
      (congrArg Subtype.val ((app_ends_fibre H y).2.symm.trans l.src_eq.symm)),
    show ((SSet.ι₀ ≫ H).app _ y).1 = (nerve P).δ 0 l.edge.1 from
      (congrArg Subtype.val ((app_ends_fibre H y).1.symm.trans l.tgt_eq.symm))]
  exact this

/-- Sections below the first point are not the second point. -/
theorem not_hasSections_of_app_zero {Φ : two.{u} ⟶ two.{u}} (a : Fin 2)
    (h0 : (Φ.app _ (pt a)).obj 0 = ULift.up 0) {C : SSet.{u + 1}} (sB sM : two.{u} ⟶ C) :
    ¬ HasSections overModule.{u} (𝟙 two.{u}) sB overModule sM Φ (fibrePoint a) twoToFibre
      (SSet.const (pt 1)) := by
  rintro ⟨G, hG, e', -, -, hadj, he, hd⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have hx : (withoutPoints overModule.{u}).ι.app _ (e'.app _ o).1 = pt a :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) o).trans
      (congrArg Subtype.val (InfinityCat.const_app_zero _ o))
  have h1 := app_le_of_isRightAdjointOn hadj (e'.app _ o).1
  rw [NatTrans.comp_app_apply, hx, h0] at h1
  have h2 : (ULift.up 1 : Two.{u}) ≤ (G.app _ (e'.app _ o).1).obj 0 := by
    refine le_of_eq_of_le ?_ (le_of_areNaturallyEquivalent_poset hd o)
    exact (congrArg (fun w : two.{u} _⦋0⦌ => w.obj 0)
      (InfinityCat.const_app_zero (pt 1) o)).symm
  exact absurd (h2.trans h1) (by decide)

/-- The larger point is not the global sections of the smaller one. -/
theorem not_hasSections_const_one :
    ¬ HasSections overModule.{u} (𝟙 two.{u}) (𝟙 two.{u}) overModule (𝟙 two.{u}) (𝟙 _)
      (fibrePoint 0) twoToFibre (SSet.const (pt 1)) :=
  not_hasSections_of_app_zero 0 rfl _ _

/-- A functor constant at the smaller point has not the larger one as sections. -/
theorem not_hasSections_const :
    ¬ HasSections overModule.{u} (𝟙 two.{u}) (SSet.const (pt 0) : two.{u} ⟶ two.{u}) overModule
      (SSet.const (pt 0) : two.{u} ⟶ two.{u}) (SSet.const (pt 0))
      (fibrePoint 1) twoToFibre (SSet.const (pt 1)) :=
  not_hasSections_of_app_zero 1
    (congrArg (fun w : two.{u} _⦋0⦌ => w.obj 0) (InfinityCat.const_app_zero _ _)) _ _

/-- All of the point is without points, over the module. -/
instance : IsIso (withoutPoints (SSet.const moduleVertex :
    (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1})).ι := by
  have h : withoutPoints (SSet.const moduleVertex :
      (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1}) = ⊤ := by
    refine top_le_iff.1 fun d x _ f => ?_
    change IsWithoutPoints ((SSet.const moduleVertex : (Δ[0] : SSet.{u + 1}) ⟶ _).app _ _)
    rw [InfinityCat.const_app_zero]
    exact ⟨rfl, rfl⟩
  rw [h]
  infer_instance

/-- Sections keep the scalars: on a point they do not send one to the other. -/
theorem not_hasSections_scalars :
    ¬ HasSections (SSet.const moduleVertex : (Δ[0] : SSet.{u + 1}) ⟶ _) (𝟙 _)
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u})
      (SSet.const moduleVertex : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (SSet.const (pt 1) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (𝟙 _) modulePoint modulePoint
      (𝟙 _) := by
  rintro ⟨G, hG, e', -, hs, -, -, -⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app hs (op ⦋0⦌)) (e'.app _ o).1
  simp only [Category.id_comp, NatTrans.comp_app_apply, InfinityCat.const_app_zero] at h2
  exact absurd (congrArg (fun w : two.{u} _⦋0⦌ => (w.obj 0).down) h2) (by decide)

/-- All of the two points over the scalar are without points. -/
instance : IsIso (withoutPoints scalarArrow.{u}).ι := by
  have h : withoutPoints scalarArrow.{u} = ⊤ := by
    refine top_le_iff.1 fun d x _ f => ?_
    change IsWithoutPoints (scalarArrow.app _ _)
    generalize (nerve (ULift.{u + 1} (Fin 2))).map _ _ = y
    obtain ⟨a, rfl⟩ := nerveEquiv.symm.surjective y
    obtain ⟨a⟩ := a
    fin_cases a <;> exact ⟨rfl, rfl⟩
  rw [h]
  infer_instance

/-- **Sections are linear**: they cannot send the action of a scalar to the long edge. -/
theorem not_hasSections_scalarArrow :
    ¬ HasSections scalarArrowThree.{u} (𝟙 _) (noScalars _) scalarArrow (noScalars _)
      (nerveMap twoToThree) scalarArrowEnd scalarArrowThreeEnd (𝟙 _) := by
  rintro ⟨G, hG, e', hl, -, -, he, hd⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let i := (withoutPoints scalarArrow.{u}).ι
  let a : (nerve (ULift.{u + 1} (Fin 2))) _⦋1⦌ :=
    ComposableArrows.mk₁
      (homOfLE (Fin.zero_le _ : (ULift.up 0 : ULift.{u + 1} (Fin 2)) ≤ ULift.up 1))
  let x : (withoutPoints scalarArrow.{u} : SSet.{u + 1}) _⦋1⦌ := (inv i).app _ a
  have hx : i.app _ x = a :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id i) _) _
  refine not_isLocallyCoCartesianEdge_long (G.app _ x) ?_ ?_
    (hl x (isLocallyCoCartesianEdge_of_mono _ x))
  · have h1 : scalarArrow.{u}.app _ ((nerveMap threeToTwo).app _ (G.app _ x)) =
        scalarArrow.app _ a :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hG _) x).trans
        (congrArg (fun y => scalarArrow.{u}.app (op ⦋1⦌) y) hx)
    have h2 := congrArg (fun w : ComposableArrows (ULift.{u + 1} (Fin 2)) 1 => w.obj 0)
      ((CategoryTheory.mono_iff_injective _).1
        ((NatTrans.mono_iff_mono_app scalarArrow.{u}).1 inferInstance _) h1)
    change ULift.up (![0, 1, 1] ((G.app _ x).obj 0).down) = ULift.up 0 at h2
    generalize (G.app _ x).obj 0 = w at h2
    obtain ⟨w⟩ := w
    fin_cases w <;> first | rfl | exact absurd (congrArg ULift.down h2) (by decide)
  · have hp : (e'.app _ o).1 = (withoutPoints scalarArrow.{u} : SSet.{u + 1}).δ 0 x := by
      refine (((CategoryTheory.mono_iff_injective (i.app _)).1 inferInstance) ?_)
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app he (op ⦋0⦌)) o).trans ?_
      refine Eq.trans ?_ (SSet.δ_naturality_apply i 0 x).symm
      rw [hx]
      exact (congrArg Subtype.val (InfinityCat.const_app_zero _ o)).trans
        (ComposableArrows.ext₀ rfl)
    have h2 : (ULift.up 2 : ULift.{u + 1} (Fin 3)) ≤ (G.app _ (e'.app _ o).1).obj 0 := by
      refine le_of_eq_of_le ?_ (le_of_areNaturallyEquivalent_poset hd o)
      simp only [Category.id_comp, scalarArrowThreeEnd]
      rfl
    rw [hp] at h2
    exact le_antisymm (Fin.le_last _)
      (h2.trans_eq (congrArg (fun w : (nerve (ULift.{u + 1} (Fin 3))) _⦋0⦌ => w.obj 0)
        (SSet.δ_naturality_apply G 0 x)))

end Sections

section Unit

/-- A colour and the module without labels. -/
abbrev coloured : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0)

/-- The module with one label. -/
abbrev labelled : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌ :=
  ComposableArrows.mk₀ (HeckeActionOperad.moduleObject 1)

/-- A point over a scalar and the module without labels. -/
abbrev scalarPoint : (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1} :=
  SSet.const (ComposableArrows.mk₀ scalarObject.{u})

/-- The truth values, all over one tuple. -/
abbrev truthsOver (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    nerve (ULift.{u + 1} Prop) ⟶ nerve HeckeActionOperad.{u + 1} := SSet.const s

/-- A truth value. -/
abbrev truth (p : Prop) : (nerve (ULift.{u + 1} Prop)) _⦋0⦌ := nerveEquiv.symm (ULift.up p)

/-- A family with two unrelated edges over every action. -/
abbrev unrelatedEnds : (LanglandsTheory.HeckeValueExamples.twoEnds.{u} : SSet.{u + 1}) ⟶
    nerve HeckeActionOperad.{u + 1} :=
  LanglandsTheory.HeckeValueExamples.twoEnds.proj

/-- The only colour counts as the unit, for one point. -/
abbrev IsUnitColour (n : ℕ) (_ : (Δ[0] : SSet.{u + 1}) _⦋0⦌) : Prop := n = 0

/-- The family with one object on each side of the Hecke map and nothing else. -/
def heckeArrow : two.{u} ⟶ nerve HeckeActionOperad.{u + 1} where
  app _ := ↾fun c => (c ⋙ (Monotone.functor (f := ULift.down) fun (_ _ : Two.{u}) h => h) ⋙
    (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap.{u + 1} 0) :
      ComposableArrows HeckeActionOperad.{u + 1} 1) : _)
  naturality _ _ _ := rfl

/-- The colours carry no information. -/
def noColours : two.{u} ⟶ (Δ[0] : SSet.{u + 1}) := SSet.stdSimplex.isTerminalObj₀.from _

/-- The colour of the unit. -/
abbrev noColour : (Δ[0] : SSet.{u + 1}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0

/-- **The Hecke map alone is not the projection**, so its values are no pullback along it. -/
theorem not_isUnitalAt_heckeArrow :
    ¬ IsUnitalAt heckeArrow.{u} noColours IsUnitColour := by
  intro h
  obtain ⟨-, F, -, ⟨g, hg, -, hg₀, hg₁⟩, -⟩ := h 0 noColour rfl
  let x : (fibre ((fibre heckeArrow.{u}
      (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject 0))).ι ≫ noColours) noColour :
        SSet.{u + 1}) _⦋0⦌ :=
    ⟨⟨pt 0, (vertex_mem_fibre_iff _ _ _).2 (ComposableArrows.ext₀ (by rfl))⟩,
      (vertex_mem_fibre_iff _ _ _).2
        (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _))⟩
  let e := SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ g)
  have he : heckeArrow.{u}.app _ e =
      ComposableArrows.mk₁ (HeckeActionOperad.projectionMap.{u + 1} 0) := by
    refine (SSet.yonedaEquiv_comp _ _).symm.trans ?_
    rw [Category.assoc, hg, lift_snd_assoc, Category.id_comp]
    exact Equiv.apply_symm_apply _ _
  have h₀ := Functor.congr_obj he 0
  have h₁ := Functor.congr_obj he 1
  have h₂ := Functor.congr_hom he (homOfLE (by decide : (0 : Fin 2) ≤ 1))
  obtain ⟨a, b, hab, hc⟩ : ∃ (a b : Two.{u}) (hab : a ≤ b),
      e = ComposableArrows.mk₁ (homOfLE hab) :=
    ⟨_, _, leOfHom (e.map' 0 1), ComposableArrows.ext₁ rfl rfl rfl⟩
  clear_value e
  subst hc
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  have hp := congrArg HeckeActionOperad.positions h₀
  have hq := congrArg HeckeActionOperad.positions h₁
  fin_cases a <;> fin_cases b
  · exact absurd (show (2 : ℕ) = 1 from hq) (by decide)
  · have h₃ : HeckeActionOperad.heckeMap.{u + 1} 0 = HeckeActionOperad.projectionMap 0 :=
      h₂.trans ((Category.id_comp _).trans (Category.comp_id _))
    exact Option.some_ne_none (0 : Fin 1) (congrFun
      (congrArg (fun f => HeckeActionOperad.toFinPtd.map f) h₃) (0 : Fin 2))
  · exact absurd (show (1 : ℕ) = 2 from hp) (by decide)
  · exact absurd (show (1 : ℕ) = 2 from hp) (by decide)

/-- **An object with no edge out of it has no value along the Hecke map.** -/
theorem not_hasActionValues_point :
    ¬ HasActionValues (SSet.const coloured : (Δ[0] : SSet.{u + 1}) ⟶ _) := by
  intro h
  obtain ⟨e, -, he, -⟩ := h (SSet.stdSimplex.obj₀Equiv.symm 0)
    (ComposableArrows.mk₁ (HeckeActionOperad.heckeMap 0)) 1
    (fun j hj => Nat.one_ne_zero (congrArg
      (fun o : ComposableArrows HeckeActionOperad.{u + 1} 0 => (o.obj 0).points.index.card)
      ((InfinityCat.const_app_zero _ _).symm.trans hj)))
    ((ComposableArrows.ext₀ rfl).trans (InfinityCat.const_app_zero _ _).symm)
    (ComposableArrows.ext₀ rfl)
  have h1 := congrArg (fun c : ComposableArrows HeckeActionOperad.{u + 1} 1 =>
    ((c.obj 1).points.index.card)) he
  change (HeckeActionOperad.heckeObject.{u + 1} 0).points.index.card = 0 at h1
  exact Nat.one_ne_zero h1

/-- A module with a label is not without points. -/
theorem not_isWithoutPoints_labelled : ¬ IsWithoutPoints labelled.{u} :=
  fun h => Nat.one_ne_zero h.2

/-- **Transports have values as components**: truth is no transport of falsity along an
identity. -/
theorem not_isTransportAlong_true (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    ¬ IsTransportAlong (truthsOver s) (SSet.const (truth False) : (Δ[0] : SSet.{u + 1}) ⟶ _)
      ((nerve HeckeActionOperad.{u + 1}).σ 0 s) (SSet.const ⟨truth True,
        (vertex_mem_fibre_iff _ _ _).2 (InfinityCat.const_app_zero _ _)⟩) :=
  LanglandsTheory.HeckeMapExamples.not_isTransportAlong_true s

/-- An object with a colour is not without points. -/
theorem not_isWithoutPoints_coloured : ¬ IsWithoutPoints coloured.{u} :=
  LanglandsTheory.HeckeValueExamples.not_isWithoutPoints_heckeObject

/-- **Edges along actions are not values of actions**: two unrelated ends give none. -/
theorem not_hasActionValues_twoEnds :
    ¬ HasActionValues unrelatedEnds.{u} :=
  LanglandsTheory.HeckeValueExamples.not_hasActionValues_twoEnds

/-- **A colour with different values along the Hecke map and the projection is no unit.** -/
theorem not_isUnitalAt_span :
    ¬ IsUnitalAt LanglandsTheory.HeckeValueExamples.spanArrows.{u}
      LanglandsTheory.HeckeValueExamples.spanColours IsUnitColour :=
  LanglandsTheory.HeckeValueExamples.not_isUnitalAt_span

/-- It may have them where no colour counts as the unit. -/
theorem isUnitalAt_span :
    IsUnitalAt LanglandsTheory.HeckeValueExamples.spanArrows.{u}
      LanglandsTheory.HeckeValueExamples.spanColours fun _ _ => False := fun _ _ h => h.elim

/-- **An action of a scalar has values too**, also into the module without labels. -/
theorem not_hasActionValues_scalar :
    ¬ HasActionValues scalarPoint.{u} := by
  intro h
  obtain ⟨e, -, he, -⟩ := h (SSet.stdSimplex.obj₀Equiv.symm 0)
    (ComposableArrows.mk₁ scalarActs) 0
    (fun j hj => Nat.one_ne_zero (congrArg
      (fun o : ComposableArrows HeckeActionOperad.{u + 1} 0 => (o.obj 0).scalars.card)
      ((InfinityCat.const_app_zero _ _).symm.trans hj)))
    ((ComposableArrows.ext₀ rfl).trans (InfinityCat.const_app_zero _ _).symm)
    (ComposableArrows.ext₀ rfl)
  have h1 := congrArg (fun c : ComposableArrows HeckeActionOperad.{u + 1} 1 =>
    ((c.obj 1).scalars.card)) he
  change scalarObject.{u}.scalars.card = 0 at h1
  exact Nat.one_ne_zero h1

/-- One tuple with a colour and the modules alone, with all operations between them. -/
abbrev colouredAndModules : (nerve HeckeActionOperad.{u + 1}).Subcomplex :=
  InfinityCat.fullSubcomplex _
    (insert coloured (Set.range fun j => ComposableArrows.mk₀ (HeckeActionOperad.moduleObject j)))

/-- **Values are needed along operations into a module alone**, from the tuple where they start. -/
theorem hasActionValues_colouredAndModules : HasActionValues colouredAndModules.{u}.ι := by
  intro x f m _ h₁ h₀
  refine ⟨⟨f, fun v => ?_⟩, Subtype.ext h₁, rfl, isLocallyCoCartesianEdge_of_mono _ _⟩
  have hv {a : Fin 2} {w : ⦋0⦌ ⟶ ⦋1⦌} (h : v.toOrderHom 0 = a) (hw : w.toOrderHom 0 = a) : v = w :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by
      rw [Subsingleton.elim (α := Fin 1) i 0]; exact h.trans hw.symm))
  rcases Fin.exists_fin_two.1 ⟨v.toOrderHom 0, rfl⟩ with h | h
  · rw [hv h (w := SimplexCategory.δ 1) rfl]
    exact h₁ ▸ (vertex_mem_fullSubcomplex_iff _).1 x.2
  · rw [hv h (w := SimplexCategory.δ 0) rfl]
    exact .inr ⟨m, h₀.symm⟩

end Unit

section Intertwining

/-- A map into a simplicial set in which any two maps agree preserves colimits. -/
theorem preservesSmallColimits_of_subterminal {Y Z : SSet.{u + 1}}
    (hY : ∀ (W : SSet.{u + 1}) (a b : W ⟶ Y), a = b) (F : Z ⟶ Y) :
    SSet.PreservesSmallColimits.{u} F := by
  intro K hK p c hc
  let y : Y _⦋0⦌ := F.app _ (SSet.coconeApex c)
  have hT : IsTerminal Y := IsTerminal.ofUniqueHom (fun _ => SSet.const y) fun W _ => hY W _ _
  have : SSet.Quasicategory Y := ⟨fun _ _ _ _ _ => ⟨hT.from _, hT.hom_ext _ _⟩⟩
  have h : SSet.PreservesSmallColimits.{u} F := (hY Z F (SSet.const y)).symm ▸
    InfinityCat.preservesSmallColimits_const_of_isHomInitial
      (InfinityCat.isZeroVertex_of_isTerminal hT y).1
  exact h K hK p c hc

/-- No objects. -/
abbrev noObjects : SSet.{u + 1} := (⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex)

/-- No objects, in the fibre over the module. -/
def emptyLift (A : SSet.{u + 1}) (q : A ⟶ nerve HeckeActionOperad.{u + 1}) :
    noObjects.{u} ⟶ fibre q moduleVertex where
  app _ := ↾fun x => absurd x.2 id
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun x => absurd x.2 id

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj)

/-- A point over the module. -/
abbrev onePoint : (Δ[0] : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1} := SSet.const moduleVertex

/-- An object of representations over the colour with one label, for `n = 0`, or over none. -/
def colour : Fin 2 → (representationFamily X BG) _⦋0⦌ :=
  ![RepresentationFamilyFixtures.casesObject _ _ (wholeVertex.{u} 0) (SSet.const ⟨true⟩),
    RepresentationFamilyFixtures.casesObject _ _
      (ComposableArrows.mk₀ (HeckeActionOperad.algebraPart.obj
        (HeckeActionOperad.moduleObject.{u + 1} 0))) (SSet.const ⟨true⟩)]

/-- The representations form an inner fibration over the operators, so natural equivalence over
the operators is reflexive there. -/
theorem innerFibration_representationFamily_proj :
    SSet.InnerFibration (representationFamily.proj X BG) :=
  (LanglandsSpectral.isCoCartesianFibration_representationFamily X BG).1

/-- The structure sheaf, as a colour for `n + 1` points. -/
abbrev unitColour (n : ℕ) : (representationFamily X BG) _⦋0⦌ :=
  RepresentationObjectSanity.unitObject X n

/-- **The unit is a trivial colour**: the structure sheaf is given by the trivial line. -/
theorem isTrivialColour_unitColour (n : ℕ) : IsTrivialColour X η n (unitColour X n) :=
  ⟨RepresentationSheafSanity.characterRepresentation (fun _ => 1) fun _ => .one,
    Module.finrank_self k, fun _ _ => rfl,
    RepresentationObjectSanity.isGivenByRepresentation_unitObject X η n⟩

open RepresentationFamilyFixtures CentralTwistFixtures in
/-- The zero sheaf, as a colour for one point. -/
abbrev zeroColour (k : Type u) [Field k] [CharZero k] :
    (representationFamily (spectrum k) (twoPoints k)) _⦋0⦌ :=
  LanglandsTheory.ZeroColourExamples.zeroObject (spectrum k) 0

open RepresentationFamilyFixtures CentralTwistFixtures in
/-- **The zero colour is not trivial**: no line gives it. -/
theorem not_isTrivialColour_zeroColour (k : Type u) [Field k] [CharZero k] (H : Type u)
    [CommRing H] [HopfAlgebra k H] :
    ¬ IsTrivialColour (spectrum k) (LanglandsTheory.constantClassifying k H false) 0
      (zeroColour k) :=
  LanglandsTheory.ZeroColourExamples.not_isTrivialColour_zeroObject _ _ 0
    (SSet.yonedaEquiv (partVertex k false)) (algebra_partVertex k)
    (LanglandsTheory.nonempty_torsorFrame_partVertex H false)

/-- The source of intertwining: the point with a colour and a scalar. -/
abbrev pointDomain : SSet.{u + 1} :=
  satakeDomain (SSet.const (colour X (BG := BG) 0) : (Δ[0] : SSet.{u + 1}) ⟶ _) (𝟙 _)

/-- The point of the source, in its fibre over the module. -/
def domainPoint : (Δ[0] : SSet.{u + 1}) ⟶
    fibre ((pullback.fst _ _ : pointDomain X (BG := BG) ⟶ _) ≫ onePoint.{u}) moduleVertex :=
  SSet.Subcomplex.lift (pullback.lift (𝟙 _) (SSet.const (colour X 0))
    ((Category.id_comp _).trans (Category.comp_id _).symm))
    (range_le_fibre _ _ _ (by rw [pullback.lift_fst_assoc, Category.id_comp]))

/-- **A map of points that keeps the colour and the scalar intertwines.** -/
theorem intertwinesHecke_point :
    IntertwinesHecke onePoint.{u} X η (coloursA := SSet.const (colour X 0)) onePoint
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (SSet.const (colour X 0))
      (SSet.const (pt 0)) (S := 𝟙 _) modulePoint modulePoint (pullback.fst _ _)
      (domainPoint X) (𝟙 _) := by
  refine ⟨⟨rfl, fun x hx => isLocallyCoCartesianEdge_app _ _ x hx, fun s =>
    preservesSmallColimits_of_subterminal (fun _ a b => ?_) _⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (cancel_mono (fibre onePoint.{u} s).ι).1 (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  · rw [pullback.condition.trans (Category.comp_id _)]
    have := innerFibration_representationFamily_proj X (BG := BG)
    exact areNaturallyEquivalentOver_refl _ _
  · rfl
  · intro x f m hx _ _
    exact (hx 0 (by rw [NatTrans.comp_app_apply, InfinityCat.const_app_zero])).elim
  · intro n v _
    have hE : ∀ d, IsEmpty ((fibre ((pullback.fst _ _ : pointDomain X (BG := BG) ⟶ _) ≫
        onePoint.{u}) (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n)) :
          SSet.{u + 1}).obj d) := fun d => ⟨fun z => by
      have h := (vertex_mem_fibre_iff _ _ _).1
        ((fibre ((pullback.fst _ _ : pointDomain X (BG := BG) ⟶ _) ≫ onePoint.{u})
          (ComposableArrows.mk₀ (HeckeActionOperad.heckeObject n)) : SSet.{u + 1}).map
            (SimplexCategory.const ⦋0⦌ d.unop 0).op z).2
      rw [NatTrans.comp_app_apply, InfinityCat.const_app_zero] at h
      have h' := congrArg (fun o : ComposableArrows HeckeActionOperad.{u + 1} 0 =>
        (o.obj 0).points.index.card) h
      exact Nat.zero_ne_one h'⟩
    intro s i
    let D : SSet.{u + 1} := fibre ((fibre ((pullback.fst _ _ : pointDomain X (BG := BG) ⟶ _) ≫
      onePoint.{u}) s).ι ≫ pullback.snd _ _) v
    have hD : ∀ d, IsEmpty (D.obj d) := fun d => ⟨fun z => (hE d).false z.1⟩
    let none (Z : SSet.{u + 1}) : D ⟶ Z :=
      { app := fun d => ↾fun z => (hD d).false z |>.elim
        naturality := fun {d _} _ => ConcreteCategory.hom_ext _ _ fun z => (hD d).false z |>.elim }
    have hu : ∀ {Z : SSet.{u + 1}} (f g : D ⊗ Δ[1] ⟶ Z), f = g := fun f g =>
      NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => (hD d).false z.1 |>.elim)
    have hu' : ∀ {Z : SSet.{u + 1}} (f g : D ⟶ Z), f = g := fun f g =>
      NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun z => (hD d).false z |>.elim)
    refine ⟨none _, none _, ?_, ?_, ?_⟩
    · exact ⟨fst _ _ ≫ none _, hu _ _, fun x => (hD _).false x |>.elim, hu' _ _, hu' _ _⟩
    · exact ⟨fst _ _ ≫ none _, hu _ _, fun x => (hD _).false x |>.elim, hu' _ _, hu' _ _⟩
    · exact ⟨fst _ _ ≫ none _, hu' _ _, hu' _ _, fun x => (hD _).false x |>.elim⟩
  · exact (SSet.Subcomplex.lift_ι_assoc _ _ _).trans
      ((pullback.lift_fst _ _ _).trans (SSet.Subcomplex.lift_ι _ _).symm)
  · convert areNaturallyEquivalent_refl _ using 1
    exact (cancel_mono (fibre onePoint.{u} moduleVertex).ι).1
      (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- It does not intertwine when the representation changes. -/
theorem not_intertwinesHecke_colour :
    ¬ IntertwinesHecke onePoint.{u} X η (coloursA := SSet.const (colour X 0)) onePoint
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (SSet.const (colour X 1))
      (SSet.const (pt 0)) (S := 𝟙 _) modulePoint modulePoint (pullback.fst _ _)
      (domainPoint X) (𝟙 _) := by
  rintro ⟨_, h, -⟩
  have h1 := congrArg ((domainPoint X (BG := BG) ≫ (fibre _ moduleVertex).ι) ≫ ·) (comp_base_eq h)
  simp only [domainPoint, SSet.Subcomplex.lift_ι, pullback.lift_fst_assoc,
    pullback.lift_snd_assoc, Category.id_comp, Category.assoc, SSet.const_comp] at h1
  have h2 := congrArg (fun f => f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h1
  simp only [InfinityCat.const_app_zero] at h2
  exact Nat.one_ne_zero (congrArg
    (fun o : ComposableArrows FactorisationOperad.{u + 1} 0 => (o.obj 0).index.card) h2.symm)

open RepresentationFamilyFixtures CentralTwistFixtures in
/-- **It does not intertwine when only the sheaf changes**: over one tuple the free sheaf of
degree one is not equivalent to the free sheaf of degree zero. -/
theorem not_intertwinesHecke_degree {k : Type u} [Field k] [CharZero k] {Hd : Type u}
    [CommRing Hd] [HopfAlgebra k Hd] (η : classifyingPoints k Hd ⟶ (twoPoints k).obj) :
    ¬ IntertwinesHecke onePoint.{u} (spectrum k) η
      (coloursA := SSet.const (colour (spectrum k) (BG := twoPoints k) 0)) onePoint
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (SSet.const (degreeObject k false))
      (SSet.const (pt 0)) (S := 𝟙 _) modulePoint modulePoint (pullback.fst _ _)
      (domainPoint (spectrum k)) (𝟙 _) := by
  rintro ⟨_, h, -⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have := innerFibration_representationFamily_proj (spectrum k) (BG := twoPoints k)
  have : SSet.Quasicategory (representationFamily (spectrum k) (twoPoints k)) :=
    SSet.quasicategory_of_innerFibration (representationFamily.proj (spectrum k) (twoPoints k))
  let z := (domainPoint (spectrum k) (BG := twoPoints k) ≫ (fibre _ moduleVertex).ι).app _ o
  refine not_areNaturallyEquivalentOver_degree k z ?_ ?_
    (LanglandsSpectral.areNaturallyEquivalentOver_symm h)
  · change ((domainPoint (spectrum k) (BG := twoPoints k) ≫ (fibre _ moduleVertex).ι) ≫
      pullback.snd _ _).app _ o = _
    rw [Category.assoc, domainPoint, SSet.Subcomplex.lift_ι_assoc, pullback.lift_snd]
    exact InfinityCat.const_app_zero _ _
  · rw [NatTrans.comp_app_apply]
    exact InfinityCat.const_app_zero _ _

/-- **Actions must have values**: nothing over a scalar and the module without labels, with no
edge, intertwines. -/
theorem not_intertwinesHecke_scalarPoint :
    ¬ ∃ e, IntertwinesHecke scalarPoint.{u} X η (coloursA := SSet.const (colour X 1)) scalarPoint
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (SSet.const (colour X 1))
      (SSet.const (pt 0)) (S := 𝟙 _) (emptyLift _ scalarPoint) (emptyLift _ scalarPoint)
      (pullback.fst _ _) e (𝟙 _) := by
  rintro ⟨e, _, -, -, h, -⟩
  let x := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let z : (Δ[0] : SSet.{u + 1}) ⟶
      satakeDomain (SSet.const (colour X (BG := BG) 1) : (Δ[0] : SSet.{u + 1}) ⟶ _) (𝟙 _) :=
    pullback.lift (𝟙 _) (SSet.const (colour X 1)) (by rw [Category.id_comp, Category.comp_id])
  have hz : ((pullback.fst _ _ : satakeDomain (SSet.const (colour X (BG := BG) 1) :
      (Δ[0] : SSet.{u + 1}) ⟶ _) (𝟙 _) ⟶ _) ≫
        scalarPoint.{u}).app _
          (z.app _ x) = ComposableArrows.mk₀ scalarObject.{u} := by
    rw [NatTrans.comp_app_apply]
    exact InfinityCat.const_app_zero _ _
  obtain ⟨e', -, he, -⟩ := h (z.app _ x) (ComposableArrows.mk₁ scalarActs) 0
    (fun j hj => Nat.one_ne_zero (congrArg
      (fun o : ComposableArrows HeckeActionOperad.{u + 1} 0 => (o.obj 0).scalars.card)
      (hz.symm.trans hj)))
    ((ComposableArrows.ext₀ rfl :
      (nerve HeckeActionOperad.{u + 1}).δ 1 (ComposableArrows.mk₁ scalarActs) =
        ComposableArrows.mk₀ scalarObject.{u}).trans hz.symm) (ComposableArrows.ext₀ rfl)
  have h1 := congrArg (fun c : ComposableArrows HeckeActionOperad.{u + 1} 1 =>
    ((c.obj 1).scalars.card)) he
  change scalarObject.{u}.scalars.card = 0 at h1
  exact Nat.one_ne_zero h1

/-- It does not intertwine when the scalar changes. -/
theorem not_intertwinesHecke_scalar :
    ¬ IntertwinesHecke onePoint.{u} X η (coloursA := SSet.const (colour X 0)) onePoint
      (SSet.const (pt 0) : (Δ[0] : SSet.{u + 1}) ⟶ two.{u}) (SSet.const (colour X 0))
      (SSet.const (pt 1)) (S := 𝟙 _) modulePoint modulePoint (pullback.fst _ _)
      (domainPoint X) (𝟙 _) := by
  rintro ⟨_, -, h, -⟩
  have h1 := congrArg ((domainPoint X (BG := BG) ≫ (fibre _ moduleVertex).ι) ≫ ·) h
  simp only [domainPoint, SSet.Subcomplex.lift_ι, pullback.lift_fst_assoc,
    Category.id_comp] at h1
  have h2 := congrArg (fun f => f.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h1
  simp only [InfinityCat.const_app_zero] at h2
  exact absurd (congrArg (fun w : two.{u} _⦋0⦌ => (w.obj 0).down) h2) (by decide)

/-- **The colours count up to natural equivalence over the operators**: replacing the restriction
to colours by an equivalent one changes no intertwining. -/
theorem intertwinesHecke_of_colours_equivalent {A B P L C Q : SSet.{u + 1}}
    {coloursA : A ⟶ Q} {qA : A ⟶ nerve HeckeActionOperad.{u + 1}}
    {qB : B ⟶ nerve HeckeActionOperad.{u + 1}} {scalarsA : A ⟶ C}
    {coloursB coloursB' : B ⟶ representationFamily X BG} {scalarsB : B ⟶ C}
    {S : representationFamily X BG ⟶ Q} {includeA : P ⟶ fibre qA moduleVertex}
    {includeB : L ⟶ fibre qB moduleVertex} {Φ : satakeDomain coloursA S ⟶ B}
    {e : P ⟶ fibre (pullback.fst coloursA S ≫ qA) moduleVertex} {c : P ⟶ L}
    (hc : AreNaturallyEquivalentOver (representationFamily.proj X BG) coloursB' coloursB)
    (h : IntertwinesHecke qB X η qA scalarsA coloursB scalarsB includeA includeB Φ e c) :
    IntertwinesHecke qB X η qA scalarsA coloursB' scalarsB includeA includeB Φ e c := by
  obtain ⟨hΦ, hcol, hrest⟩ := h
  have := innerFibration_representationFamily_proj X (BG := BG)
  have : SSet.Quasicategory (representationFamily X BG) :=
    SSet.quasicategory_of_innerFibration (representationFamily.proj X BG)
  refine ⟨hΦ, LanglandsSpectral.areNaturallyEquivalentOver_trans ?_ hcol, hrest⟩
  obtain ⟨t, t₀, t₁, tq, ht⟩ := hc.exists_invertibleTransformation
  refine areNaturallyEquivalentOver_of_transformation (Φ ▷ Δ[1] ≫ t)
    (by rw [SSet.ι₀_comp_assoc, t₀]) (by rw [SSet.ι₁_comp_assoc, t₁])
    (by rw [Category.assoc, tq, whiskerRight_fst_assoc, Category.assoc]) fun x => ?_
  exact isInvertibleEdge_of_edge_eq (congrArg SSet.yonedaEquiv (by
    rw [← Category.assoc (lift (SSet.const x) (𝟙 Δ[1])), lift_whiskerRight, SSet.const_comp]))
    (ht (Φ.app _ x))

end Intertwining

section Colours

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {X : Over (Spec (CommRingCat.of k))} (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj} {V V' : PowerRepresentation k Hd (0 + 1)}
  {v : (representationFamily X BG) _⦋0⦌}

include x

open RepresentationObjectSanity in
/-- **An object at one point determines its representation**, if the curve has a rational point: the
values at this point of the constant maps are all points of the prestack. -/
theorem exists_equiv_of_isGivenByRepresentation (h : IsGivenByRepresentation X η 0 V v)
    (h' : IsGivenByRepresentation X η 0 V' v) :
    ∃ θ : V.carrier ≃ₗ[k] V'.carrier,
      ∀ i w, V'.coact i (θ w) = θ.toLinearMap.rTensor Hd (V.coact i w) := by
  obtain ⟨_, E, hE, hv⟩ := h
  obtain ⟨_, E', hE', hv'⟩ := h'
  obtain ⟨s, hs, hs'⟩ := LanglandsTheory.RepresentationObject.exists_constantPoints x 0 BG
  let π := Prestack.dgPointsMap (powerFactor BG (0 : Fin (0 + 1)))
  have hπ : (π ≫ s) ≫ markedEvaluation X BG 0 = 𝟙 _ := by
    refine dgPower_hom_ext ?_ fun i => ?_
    · rw [Category.assoc, markedEvaluation_algebra, Category.assoc, hs,
        Prestack.dgPointsMap_algebra, Category.id_comp]
    · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rw [Category.assoc, markedEvaluation_eval, Category.assoc, hs', Category.id_comp]
      exact (Prestack.dgPointsMap_point _).trans (Category.assoc _ _ _)
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have e := CatTransfer.areNaturallyEquivalentOver_comp_left (π ≫ s)
    (CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_symm hq hv) hv')
  rw [← Category.assoc (π ≫ s), ← Category.assoc (π ≫ s), hπ, Category.id_comp,
    Category.id_comp] at e
  obtain ⟨S, P, q, hS, hP, hE'⟩ := hE'
  exact LanglandsTheory.exists_equiv_of_isRepresentationSheaf hE ⟨S, P, q, hS, hP,
    CatTransfer.areNaturallyEquivalentOver_trans hq
      (CatTransfer.areNaturallyEquivalentOver_comp_left S e) hE'⟩

/-- **A trivial colour at one point is given by trivial lines alone.** -/
theorem trivial_of_isTrivialColour (h : IsTrivialColour X η 0 v)
    (hV : IsGivenByRepresentation X η 0 V v) :
    Module.finrank k V.carrier = 1 ∧ ∀ i w, V.coact i w = w ⊗ₜ[k] 1 := by
  obtain ⟨V', h₁, h₂, h₃⟩ := h
  obtain ⟨θ, hθ⟩ := exists_equiv_of_isGivenByRepresentation x h₃ hV
  refine ⟨θ.finrank_eq.symm.trans h₁, fun i w => ?_⟩
  obtain ⟨w, rfl⟩ := θ.surjective w
  rw [hθ, h₂]
  rfl

/-- **A character that is not trivial gives no trivial colour**: it has an object, and this is not
the unit.  So for the multiplicative group the standard character differs from the unit. -/
theorem exists_not_isTrivialColour {g : Hd} (hg : IsGroupLikeElem k g) (h₁ : g ≠ 1) :
    ∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj)
      (V : PowerRepresentation k Hd (0 + 1)) (v : (representationFamily X BG) _⦋0⦌),
      Module.finrank k V.carrier = 1 ∧ (∀ i w, V.coact i w = w ⊗ₜ[k] g) ∧
        IsGivenByRepresentation X η 0 V v ∧ ¬ IsTrivialColour X η 0 v := by
  let V := RepresentationSheafSanity.characterRepresentation (k := k) (n := 0 + 1) (fun _ => g)
    fun _ => hg
  obtain ⟨BG, η, v, hv⟩ := RepresentationObjectSanity.exists_isGivenByRepresentation_one X V
  refine ⟨BG, η, V, v, Module.finrank_self k, fun _ _ => rfl, hv, fun h => h₁ ?_⟩
  have e : (1 : k) ⊗ₜ[k] g = (1 : k) ⊗ₜ[k] (1 : Hd) :=
    (trivial_of_isTrivialColour x h hv).2 0 (1 : k)
  simpa using congrArg (TensorProduct.lid k Hd) e

/-- The group acts on the line `V` by the character `g`. -/
abbrev IsLineOf (V : PowerRepresentation k Hd (0 + 1)) (g : Hd) : Prop :=
  Module.finrank k V.carrier = 1 ∧ ∀ i w, V.coact i w = w ⊗ₜ[k] g

/-- **The colour of a character is trivial exactly if the character is**, and each has one. -/
theorem exists_isTrivialColour_iff {g : Hd} (hg : IsGroupLikeElem k g) :
    ∃ (BG : Prestack k) (η : classifyingPoints k Hd ⟶ BG.obj)
      (V : PowerRepresentation k Hd (0 + 1)) (v : (representationFamily X BG) _⦋0⦌),
      IsLineOf V g ∧ IsGivenByRepresentation X η 0 V v ∧ (IsTrivialColour X η 0 v ↔ g = 1) := by
  by_cases h₁ : g = 1
  · obtain ⟨BG, η, v, hv⟩ := RepresentationObjectSanity.exists_isGivenByRepresentation_one X
      (RepresentationSheafSanity.characterRepresentation (k := k) (n := 0 + 1) (fun _ => g)
        fun _ => hg)
    refine ⟨BG, η, _, v, ⟨Module.finrank_self k, fun _ _ => rfl⟩, hv, fun _ => h₁, fun _ => ?_⟩
    exact ⟨_, Module.finrank_self k, fun _ _ => h₁ ▸ rfl, hv⟩
  · obtain ⟨BG, η, V, v, h, h', hv, hn⟩ := exists_not_isTrivialColour x hg h₁
    exact ⟨BG, η, V, v, ⟨h, h'⟩, hv, fun e => (hn e).elim, fun e => (h₁ e).elim⟩

end Colours

section HeckeMaps

/-- An isomorphism preserves small colimits. -/
theorem preservesSmallColimits_of_isIso {Y Z : SSet.{u + 1}} (F : Y ⟶ Z) [IsIso F] :
    SSet.PreservesSmallColimits.{u} F :=
  fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso F hc

/-- An isomorphism over the base is one on each fibre. -/
theorem isIso_fibreMap {Y Z S : SSet.{u}} {p : Y ⟶ S} {q : Z ⟶ S} (F : Y ⟶ Z) [IsIso F]
    (h : F ≫ q = p) (s : S _⦋0⦌) : IsIso (fibreMap F h s) := by
  have h' : inv F ≫ p = q := by rw [← h, IsIso.inv_hom_id_assoc]
  refine ⟨fibreMap (inv F) h' s, ?_, ?_⟩ <;>
    simp [← cancel_mono (fibre _ s).ι, fibreMap]

/-- Two objects and two parallel morphisms. -/
abbrev Par : Type (u + 1) := AsSmall.{u + 1} WalkingParallelPair

/-- An object of the parallel pair. -/
abbrev par (j : WalkingParallelPair) : Par.{u} := AsSmall.up.obj j

/-- A morphism of the parallel pair, lifted. -/
abbrev parHom {j j' : WalkingParallelPair} (f : j ⟶ j') : par.{u} j ⟶ par.{u} j' :=
  AsSmall.up.map f

/-- Both morphisms go from the first point to the second. -/
def toTwo : Par.{u} ⥤ Two.{u} :=
  AsSmall.down ⋙ parallelPair
    (homOfLE (show (ULift.up 0 : Two.{u}) ≤ ULift.up 1 from Fin.zero_le (1 : Fin 2)))
    (homOfLE (show (ULift.up 0 : Two.{u}) ≤ ULift.up 1 from Fin.zero_le (1 : Fin 2)))

/-- The family with two operations over the Hecke map. -/
def parArrow : nerve Par.{u} ⟶ nerve HeckeActionOperad.{u + 1} :=
  nerveMap toTwo ≫ heckeArrow

/-- One of the two operations. -/
def leftArrow : two.{u} ⟶ nerve Par.{u} :=
  nerveMap ((Monotone.functor (f := ULift.down) fun (_ _ : Two.{u}) h => h) ⋙
    (ComposableArrows.mk₁ (parHom.{u} WalkingParallelPairHom.left) :
      ComposableArrows Par.{u} 1))

/-- The points of two are told apart over the Hecke map. -/
theorem mono_heckeArrow : Mono heckeArrow.{u} := by
  have : ∀ d, Mono (heckeArrow.{u}.app d) := fun d => (mono_iff_injective _).2 fun c c' h => by
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    have h' := congrArg HeckeActionOperad.positions (Functor.congr_obj h i)
    change HeckeActionOperad.positions ((ComposableArrows.mk₁
      (HeckeActionOperad.heckeMap.{u + 1} 0) :
      ComposableArrows HeckeActionOperad.{u + 1} 1).obj (c.obj i).down) =
        HeckeActionOperad.positions ((ComposableArrows.mk₁
      (HeckeActionOperad.heckeMap.{u + 1} 0) :
      ComposableArrows HeckeActionOperad.{u + 1} 1).obj (c'.obj i).down) at h'
    refine ULift.ext _ _ ?_
    generalize (c.obj i).down = a at h' ⊢
    generalize (c'.obj i).down = b at h' ⊢
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (show (2 : ℕ) = 1 from h') (by decide)
    · exact absurd (show (1 : ℕ) = 2 from h') (by decide)
    · rfl
  exact NatTrans.mono_of_mono_app _

/-- The one operation lies over the Hecke map. -/
theorem leftArrow_parArrow : leftArrow.{u} ≫ parArrow = heckeArrow := by
  have h : leftArrow.{u} ≫ nerveMap toTwo = 𝟙 _ := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun c => ?_)
    change (c ⋙ (Monotone.functor (f := ULift.down) fun (_ _ : Two.{u}) h => h) ⋙
      (ComposableArrows.mk₁ (parHom.{u} WalkingParallelPairHom.left) :
        ComposableArrows Par.{u} 1)) ⋙ toTwo = c
    refine CategoryTheory.Functor.ext (fun i => ?_) fun _ _ _ => Subsingleton.elim _ _
    obtain ⟨a, ha⟩ : ∃ a, c.obj i = ULift.up a := ⟨_, rfl⟩
    change toTwo.obj ((ComposableArrows.mk₁ (parHom.{u} WalkingParallelPairHom.left) :
      ComposableArrows Par.{u} 1).obj (c.obj i).down) = c.obj i
    rw [ha]
    fin_cases a <;> rfl
  rw [parArrow, ← Category.assoc, h, Category.id_comp]

/-- Whether a morphism of the walking parallel pair is the second one. -/
def isRightHom {j j' : WalkingParallelPair} (f : WalkingParallelPairHom j j') : Bool :=
  WalkingParallelPairHom.casesOn (motive := fun _ _ _ => Bool) f false true fun _ => false

/-- Whether a morphism is the second of the parallel pair. -/
def isRight {a b : Par.{u}} (f : a ⟶ b) : Bool :=
  isRightHom f.down

/-- Composing with an endomorphism of the second object does not change which one it is. -/
theorem isRight_comp {a b c : Par.{u}} (f : a ⟶ b) (g : b ⟶ c) (hb : b = par .one) :
    isRight (f ≫ g) = isRight f := by
  obtain ⟨a⟩ := a
  obtain ⟨b⟩ := b
  obtain ⟨c⟩ := c
  obtain ⟨f⟩ := f
  obtain ⟨g⟩ := g
  cases hb
  change WalkingParallelPairHom _ _ at f g
  cases g
  cases f <;> rfl

/-- **A map of families that does not keep the values of the operations is no Hecke map**: one of
two operations over the Hecke map is not its value. -/
theorem not_isHeckeMap_leftArrow : ¬ IsHeckeMap heckeArrow.{u} parArrow leftArrow := by
  rintro ⟨h, hl, -⟩
  have := mono_heckeArrow.{u}
  let e : two.{u} _⦋1⦌ :=
    ComposableArrows.mk₁
      (homOfLE (show (ULift.up 0 : Two.{u}) ≤ ULift.up 1 from Fin.zero_le (1 : Fin 2)))
  have he := hl e (isLocallyCoCartesianEdge_of_mono _ e)
  let r : (nerve Par.{u}) _⦋1⦌ := ComposableArrows.mk₁ (parHom.{u} WalkingParallelPairHom.right)
  have hr : parArrow.app _ r = parArrow.app _ (leftArrow.app _ e) :=
    congrArg (heckeArrow.{u}.app _) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  let f : Δ[1] ⟶ nerve HeckeActionOperad.{u + 1} :=
    SSet.yonedaEquiv.symm (parArrow.app _ (leftArrow.app _ e))
  let r' : (pullback parArrow.{u} f) _⦋1⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm r) (𝟙 _)
      (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, hr]))
  have hfst : ∀ (x : Δ[1] ⟶ pullback parArrow.{u} f) {z},
      x ≫ pullback.fst _ _ = SSet.yonedaEquiv.symm z →
      (pullback.fst parArrow.{u} f).app _ (SSet.yonedaEquiv x) = z := fun x z hx => by
    rw [← SSet.yonedaEquiv_comp, hx, Equiv.apply_symm_apply]
  have h₁ := hfst _ (pullback.lift_fst (SSet.yonedaEquiv.symm r) (𝟙 _)
    (by rw [Category.id_comp, SSet.yonedaEquiv_symm_comp, hr]))
  have h₀ : (pullback.fst parArrow.{u} f).app _ (edgeOverImage parArrow (leftArrow.app _ e)) =
      leftArrow.app _ e := hfst _ (pullback.lift_fst _ _ _)
  have hsnd : (pullback.snd parArrow.{u} f).app _ r' = SSet.yonedaEquiv (𝟙 Δ[1]) ∧
      (pullback.snd parArrow.{u} f).app _ (edgeOverImage parArrow (leftArrow.app _ e)) =
        SSet.yonedaEquiv (𝟙 Δ[1]) :=
    ⟨(SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ (pullback.lift_snd _ _ _)),
      (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg _ (pullback.lift_snd _ _ _))⟩
  have hs : (pullback parArrow.{u} f).δ 1 r' =
      (pullback parArrow.{u} f).δ 1 (edgeOverImage parArrow (leftArrow.app _ e)) := by
    refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_) <;>
      rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    · refine congrArg _ ((SSet.δ_naturality_apply _ 1 r').trans ?_)
      refine Eq.trans ?_ (SSet.δ_naturality_apply _ 1 _).symm
      rw [h₁, h₀]
      exact ComposableArrows.ext₀ rfl
    · refine congrArg _ ((SSet.δ_naturality_apply _ 1 r').trans ?_)
      refine Eq.trans ?_ (SSet.δ_naturality_apply _ 1 _).symm
      rw [hsnd.1, hsnd.2]
  let τ : (Δ[1] : SSet.{u + 1}) _⦋2⦌ := SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 1)
  obtain ⟨σ, hσ₂, hσ₁, -⟩ := IsCoCartesianEdge.exists_two_simplex he r' hs τ
    (by rw [hsnd.2]; exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    (by rw [hsnd.1]; exact SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  let ρ : ComposableArrows Par.{u} 2 := (pullback.fst parArrow.{u} f).app _ σ
  have hρ₂ : (nerve Par.{u}).δ 2 ρ = leftArrow.app _ e :=
    (SSet.δ_naturality_apply (pullback.fst parArrow.{u} f) 2 σ).symm.trans (hσ₂ ▸ h₀)
  have hρ₁ : (nerve Par.{u}).δ 1 ρ = r :=
    (SSet.δ_naturality_apply (pullback.fst parArrow.{u} f) 1 σ).symm.trans (hσ₁ ▸ h₁)
  have hb : ρ.obj 1 = par .one :=
    congrArg (fun c : ComposableArrows Par.{u} 1 => c.obj 1) hρ₂
  have hA : isRight (ρ.map' 0 1) = false := by
    refine Eq.trans ?_ ((congrArg (fun c : ComposableArrows Par.{u} 1 =>
      isRight (c.map' 0 1)) hρ₂).trans ?_)
    · rfl
    · rfl
  have hC : isRight (ρ.map' 0 2) = true := by
    refine Eq.trans ?_ ((congrArg (fun c : ComposableArrows Par.{u} 1 =>
      isRight (c.map' 0 1)) hρ₁).trans ?_)
    · rfl
    · rfl
  rw [ρ.map'_comp 0 1 2 (by omega) (by omega), isRight_comp _ _ hb, hA] at hC
  exact Bool.false_ne_true hC

/-- **A map of families keeps colimits over every tuple**: the constant map of the truth values
at truth does not keep the empty one. -/
theorem not_isHeckeMap_constTrue (s : (nerve HeckeActionOperad.{u + 1}) _⦋0⦌) :
    ¬ IsHeckeMap (truthsOver s) (truthsOver s) (SSet.const (truth True)) :=
  LanglandsTheory.HeckeMapExamples.not_isHeckeMap_constTrue s

end HeckeMaps

section Value

variable {k : Type u} [Field k] [CharZero k] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  (X : Over (Spec (CommRingCat.of k))) {BG : Prestack k}
  (η : classifyingPoints k Hd ⟶ BG.obj)

/-- The source of intertwining: two points with a colour. -/
abbrev twoDomain : SSet.{u + 1} :=
  satakeDomain (SSet.const (colour X (BG := BG) 0) : two.{u} ⟶ _) (𝟙 _)

/-- The first of two points of the source, in its fibre over the module. -/
def twoDomainPoint : (Δ[0] : SSet.{u + 1}) ⟶
    fibre ((pullback.fst _ _ : twoDomain X (BG := BG) ⟶ _) ≫ overModule.{u}) moduleVertex :=
  SSet.Subcomplex.lift (pullback.lift (SSet.const (pt 0)) (SSet.const (colour X 0))
    (by rw [SSet.comp_const, Category.comp_id]))
    (range_le_fibre _ _ _ (by rw [pullback.lift_fst_assoc, SSet.comp_const]))

/-- **A functor that is not the map of families over the module does not intertwine.** -/
theorem not_intertwinesHecke_value :
    ¬ IntertwinesHecke overModule.{u} X η (coloursA := SSet.const (colour X 0)) overModule
      (SSet.const (pt 0) : two.{u} ⟶ two.{u}) (SSet.const (colour X 0)) (SSet.const (pt 0))
      (S := 𝟙 _) (fibrePoint 0) (fibrePoint 1) (pullback.fst _ _) (twoDomainPoint X) (𝟙 _) := by
  rintro ⟨h, -, -, -, -, -, he⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  have h1 := le_of_areNaturallyEquivalent_poset he o
  have hL : ((twoDomainPoint X (BG := BG) ≫
      fibreMap (pullback.fst _ _) h.proj moduleVertex).app _ o).1 = pt 0 := by
    change (((twoDomainPoint X (BG := BG) ≫ fibreMap (pullback.fst _ _) h.proj moduleVertex) ≫
      (fibre _ moduleVertex).ι).app _ o) = _
    rw [Category.assoc, fibreMap, SSet.Subcomplex.lift_ι, ← Category.assoc, twoDomainPoint,
      SSet.Subcomplex.lift_ι, pullback.lift_fst]
    exact InfinityCat.const_app_zero _ _
  have hR : ((𝟙 (Δ[0] : SSet.{u + 1}) ≫ fibrePoint.{u} 1).app _ o).1 = pt 1 := by
    rw [Category.id_comp, fibrePoint]
    erw [InfinityCat.const_app_zero]
  rw [hL, hR] at h1
  exact absurd (show (1 : Fin 2) ≤ 0 from h1) (by decide)

/-- **The chosen lift is over the inclusion of the crystals.** -/
theorem not_intertwinesHecke_lift :
    ¬ IntertwinesHecke overModule.{u} X η (coloursA := SSet.const (colour X 0)) overModule
      (SSet.const (pt 0) : two.{u} ⟶ two.{u}) (SSet.const (colour X 0)) (SSet.const (pt 0))
      (S := 𝟙 _) (fibrePoint 1) (fibrePoint 0) (pullback.fst _ _) (twoDomainPoint X) (𝟙 _) := by
  rintro ⟨_, -, -, -, -, he, -⟩
  let o := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  rw [twoDomainPoint, SSet.Subcomplex.lift_ι_assoc, pullback.lift_fst] at he
  have h := congrArg (fun f => f.app (op ⦋0⦌) o) he
  simp only [fibrePoint, InfinityCat.const_app_zero] at h
  exact absurd (congrArg (fun w : two.{u} _⦋0⦌ => (w.obj 0).down) h) (by decide)

end Value

end LanglandsStatement.IsLanglandsFunctor

end
