import Canon.FactorizationHomology.SurfaceHomologyFunctor
import Canon.FactorizationHomology.Models.SurfaceMonoidValues
import Canon.FactorizationHomology.Models.SurfaceUnit
import Canon.Lemmas.FactorizationHomology.SurfaceSymMon
import Canon.Lemmas.FurtherTheory.ConicalExcision.ContractibleTarget
import Canon.Lemmas.FurtherTheory.InfinityCat.MapsOverBase
import Canon.Lemmas.InfinityCat.CechNerveEquivalence
import Canon.Lemmas.InfinityCat.LeftKanExtensionAlong

/-!
# Tests for symmetric monoidal factorization homology of surfaces

* link: a symmetric monoidal functor whose restriction to disks is a disk algebra is a
  factorization homology functor with coefficients in this restriction exactly when the functor
  between underlying ∞-categories is the factorization homology with these coefficients
  (`isSurfaceFactorizationHomologyFunctor_ι_comp_iff`); a factorization homology functor with
  any equivalent coefficients gives that one (`IsSurfaceFactorizationHomologyFunctor.ι_comp`);
* property: a factorization homology functor with coefficients in `A` is one with coefficients in
  every algebra equivalent to `A` (`IsSurfaceFactorizationHomologyFunctor.of_equivalent`); in a
  target all whose objects are isomorphic, each in one way, every functor is one with all
  coefficients (`isSurfaceFactorizationHomologyFunctor_codiscrete`);
* value: whatever functor restricts to the algebra of a commutative monoid `A`, its value at a
  surface is one copy of `A` for each component
  (`IsSurfaceFactorizationHomologyFunctor.exists_equiv_of_monoid`);
* example: a commutative monoid `A`, in sets with products, gives the functor
  `M ↦ (π₀ M →₀ A)`, for framed and oriented surfaces
  (`isSurfaceFactorizationHomologyFunctor_ofMonoid`), whose value at a connected open subset of
  the plane is `A` (`ofMonoid_app_pt_connected`); the unit algebra gives the functor constant at
  the point; in truth values the algebra "false" gives "false";
* non-examples: "has a boundary point" is symmetric monoidal and is not factorization homology
  with coefficients in its restriction to planes; "true" is a left Kan extension from disks
  and is not, as it is not symmetric monoidal; "false" is not factorization homology with
  coefficients that are true at the plane.
-/

namespace FactorizationHomology

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat

variable {s b : Bool}

section General

variable {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} [IsSymmetricMonoidal q]

/-- Link with the factorization homology of the underlying ∞-categories. -/
theorem isSurfaceFactorizationHomologyFunctor_ι_comp_iff (F : (Mfld2Op.{u} s).1 ⟶ V)
    (hF : IsSymMonFunctor (Mfld2Op.{u} s).2 q F)
    (hA : IsDiskAlgebra s b q ((Disk2Op s b).ι ≫ F)) :
    IsSurfaceFactorizationHomologyFunctor.{u, v} s b q ((Disk2Op s b).ι ≫ F) F ↔
      IsSurfaceFactorizationHomology.{u, v} s b q ((Disk2Op s b).ι ≫ F)
        (underlyingMap F hF.1) := by
  constructor
  · rintro ⟨-, h, -⟩
    exact ⟨hA, preimage_ι_comp_underlyingMap F hF.1,
      (isLeftKanExtendedFromDisk2_iff b F hF.1).1 h⟩
  · rintro ⟨-, -, h⟩
    exact ⟨hF, (isLeftKanExtendedFromDisk2_iff b F hF.1).2 h,
      areNaturallyEquivalentOver_self q _⟩

/-- The coefficients matter up to equivalence: a factorization homology functor is one with
coefficients in its own restriction to disks. -/
theorem IsSurfaceFactorizationHomologyFunctor.ι_comp
    {A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : IsSurfaceFactorizationHomologyFunctor.{u, v} s b q A F) :
    IsSurfaceFactorizationHomologyFunctor.{u, v} s b q ((Disk2Op s b).ι ≫ F) F :=
  ⟨h.1, h.2.1, areNaturallyEquivalentOver_self q _⟩

/-- The coefficients matter up to equivalence: a factorization homology functor with coefficients
in `A` is one with coefficients in every algebra that is equivalent to `A`. -/
theorem IsSurfaceFactorizationHomologyFunctor.of_equivalent
    {A A' : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V} {F : (Mfld2Op.{u} s).1 ⟶ V}
    (h : IsSurfaceFactorizationHomologyFunctor.{u, v} s b q A F)
    (hA : AreNaturallyEquivalentOver q A A') :
    IsSurfaceFactorizationHomologyFunctor.{u, v} s b q A' F := by
  have := h.2.2.innerFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have := quasicategory_of_innerFibration q
  have := FurtherTheory.quasicategory_mapOver (((Disk2Op.{u} s b).ι ≫ F) ≫ q) q
  have base : ∀ {B B' : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ V},
      AreNaturallyEquivalentOver q B B' → B' ≫ q = B ≫ q := fun ⟨_, k, _, h₁, hq, _⟩ => by
    rw [← h₁, Category.assoc, hq, ι₁_fst_assoc]
  obtain ⟨e, he⟩ := (FurtherTheory.areNaturallyEquivalentOver_iff_exists_edge rfl (base h.2.2)).1
    h.2.2
  obtain ⟨e', he'⟩ := (FurtherTheory.areNaturallyEquivalentOver_iff_exists_edge (base h.2.2)
    ((base hA).trans (base h.2.2))).1 hA
  exact ⟨h.1, h.2.1, (FurtherTheory.areNaturallyEquivalentOver_iff_exists_edge rfl _).2
    (exists_isInvertibleEdge_composite he he')⟩

end General

/-- Example.  In a target all whose objects are isomorphic, each in one way, every functor over the
nerve of pointed finite sets is the factorization homology functor of all coefficients. -/
theorem isSurfaceFactorizationHomologyFunctor_codiscrete {T : Type (u + 1)} [Nonempty T]
    (A : (Disk2Op.{u} s b : SSet.{u + 1}) ⟶ FurtherTheory.CodiscreteTarget.target T)
    (F : (Mfld2Op.{u} s).1 ⟶ FurtherTheory.CodiscreteTarget.target T)
    (hA : A ≫ FurtherTheory.CodiscreteTarget.proj T = (Disk2Op.{u} s b).ι ≫ (Mfld2Op.{u} s).2)
    (hF : F ≫ FurtherTheory.CodiscreteTarget.proj T = (Mfld2Op.{u} s).2) :
    IsSurfaceFactorizationHomologyFunctor.{u, v} s b (FurtherTheory.CodiscreteTarget.proj T) A F :=
  ⟨(FurtherTheory.CodiscreteTarget.isSymMonFunctor_iff _ _).2 hF,
    (isLeftKanExtendedFromDisk2_iff b F hF).2 fun M _ =>
      FurtherTheory.CodiscreteTarget.isColimitCocone_underlying <| by
        rw [← Category.assoc, ι₁_subcomplexOverCocone, const_comp],
    FurtherTheory.CodiscreteTarget.areNaturallyEquivalentOver (by rw [Category.assoc, hF, hA])⟩

section Sets

variable (A : Type) [AddCommMonoid A]

/-- The map of a commutative monoid is a symmetric monoidal functor on all surfaces. -/
theorem isSymMonFunctor_ofMonoid (s : Bool) :
    IsSymMonFunctor (Mfld2Op.{0} s).2 TypeProd.proj (Mfld2Op.ofMonoid s A) := by
  refine ⟨Mfld2Op.ofMonoid_comp_proj A, fun e he => ?_⟩
  exact (TypeProd.isSymMonFunctor_nerveMap_free A).2 _
    (OperadicNerve.isCoCartesianEdge_toNerve_typeFunctor (Surface.planeComponents s)
      (isConstantOnEdges_planeComponents s) (fun _ => True)
      ⟨(Surface.plane.{0} s).restrict ⊥, trivial, Surface.isEmpty_restrict_bot _,
        fun W => Surface.nonempty_unique_hom_of_isEmpty _ W⟩
      (fun X Y _ _ => let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion X Y
        ⟨S, inl, inr, trivial, h⟩)
      (fun _ _ _ _ hS => Surface.bijective_planeComponents_of_isDisjointUnion hS)
      ⟨e, fun _ _ => trivial⟩ (isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ he))

/-- Example. The functor `M ↦ (π₀ M →₀ A)` is the factorization homology functor of a
commutative monoid `A` in sets with products. -/
theorem isSurfaceFactorizationHomologyFunctor_ofMonoid (s b : Bool) :
    IsSurfaceFactorizationHomologyFunctor.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) (Mfld2Op.ofMonoid s A) :=
  ⟨isSymMonFunctor_ofMonoid A s, isLeftKanExtendedFromDisk2_ofMonoid A b,
    areNaturallyEquivalentOver_self _ _⟩

/-- Value. At a connected non-empty open subset of the plane, such as the plane, an annulus or
a punctured plane, the functor of `A` is `A`. -/
theorem ofMonoid_app_pt_connected (U : TopologicalSpace.Opens (Surface.plane.{0} s))
    (hne : (U : Set (Surface.plane.{0} s)).Nonempty)
    (hU : _root_.IsPreconnected (U : Set (Surface.plane.{0} s))) :
    ∃ T : Type, (Mfld2Op.ofMonoid s A).app _ (Mfld2Op.pt ((Surface.plane.{0} s).restrict U)) =
      nerveEquiv.symm (TypeProd.single.obj T) ∧ Nonempty (T ≃ A) :=
  ⟨_, Mfld2Op.ofMonoid_app_pt A _, nonempty_equiv_of_preconnected_opens_plane A U hne hU⟩

/-- Value, whatever functor computes it. A factorization homology functor that is the algebra
of `A` on the disks sends a surface with a small set of points to one copy of `A` for every
component, finitely supported. -/
theorem IsSurfaceFactorizationHomologyFunctor.exists_equiv_of_monoid
    {F : (Mfld2Op.{0} s).1 ⟶ nerve TypeProd}
    (h : IsSurfaceFactorizationHomologyFunctor.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A) F)
    (hF : (Disk2Op.{0} s b).ι ≫ F = (Disk2Op.{0} s b).ι ≫ Mfld2Op.ofMonoid s A)
    (M : Surface.{0} s) [Small.{v} M] :
    ∃ T : Type, ((underlyingMap F h.1.1).app _ (Mfld2Op.vertex M)).1 =
        nerveEquiv.symm (TypeProd.single.obj T) ∧
      Nonempty (T ≃ (ConnectedComponents M.planePoints →₀ A)) := by
  refine exists_equiv_of_isSurfaceFactorizationHomology_ofMonoid (b := b) A ?_ M
  exact ⟨isDiskAlgebra_ofMonoid A b, (preimage_ι_comp_underlyingMap F h.1.1).trans (by rw [hF]),
    (isLeftKanExtendedFromDisk2_iff b F h.1.1).1 h.2.1⟩

/-- Example. The functor constant at the one-point set is the factorization homology functor
of the unit algebra. -/
theorem isSurfaceFactorizationHomologyFunctor_unit (s b : Bool) :
    IsSurfaceFactorizationHomologyFunctor.{0, v} s b TypeProd.proj
      ((Disk2Op.{0} s b).ι ≫ Mfld2Op.unitOfTypeProd s) (Mfld2Op.unitOfTypeProd s) :=
  ⟨⟨Mfld2Op.unitOfTypeProd_comp_proj s, fun _ _ => TypeProd.isCoCartesianEdge_unitMap _⟩,
    isLeftKanExtendedFromDisk2_unitOfTypeProd s b, areNaturallyEquivalentOver_self _ _⟩

end Sets

section TruthValues

/-- Example. "False" is the factorization homology functor of the zero algebra. -/
theorem isSurfaceFactorizationHomologyFunctor_false (s b : Bool) :
    IsSurfaceFactorizationHomologyFunctor.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h)
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  ⟨Mfld2Op.isSymMonFunctor_ofInvariant_false s,
    Mfld2Op.isLeftKanExtendedFromDisk2_ofInvariant_false s b,
    areNaturallyEquivalentOver_self _ _⟩

/-- Non-example. "Has a boundary point" is symmetric monoidal and restricts to planes, where it
is "false", but it is not their left Kan extension: the half-plane has a boundary point. -/
theorem not_isSurfaceFactorizationHomologyFunctor_boundary (s : Bool) :
    ¬ IsSurfaceFactorizationHomologyFunctor.{u, v} s false PropFam.proj
      ((Disk2Op s false).ι ≫ Mfld2Op.ofInvariant
        (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g)
      (Mfld2Op.ofInvariant (fun M : Surface.{u} s => ∃ x : M, M.corners.IsBoundaryPoint x)
        fun _ _ g => Surface.exists_isBoundaryPoint_of_hom g) :=
  fun h => Mfld2Op.not_isLeftKanExtendedFromDisk2_ofInvariant_boundary s h.2.1

/-- Non-example. "True" extends its restriction to disks as a left Kan extension, but it does
not send the empty surface, the unit, to the unit. -/
theorem not_isSurfaceFactorizationHomologyFunctor_true (s b : Bool) :
    ¬ IsSurfaceFactorizationHomologyFunctor.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h)
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => True) fun _ _ _ h => h) :=
  fun h => Mfld2Op.not_isSymMonFunctor_ofInvariant_true s h.1

/-- Non-example. "False" is not the factorization homology functor of coefficients that are
true at the plane, such as "non-empty". -/
theorem not_isSurfaceFactorizationHomologyFunctor_nonempty_false (s b : Bool) :
    ¬ IsSurfaceFactorizationHomologyFunctor.{u, v} s b PropFam.proj
      ((Disk2Op s b).ι ≫ Mfld2Op.ofInvariant (fun M : Surface.{u} s => Nonempty M)
        fun _ _ g h => h.map (Surface.Hom.toContinuousMap g))
      (Mfld2Op.ofInvariant (fun _ : Surface.{u} s => False) fun _ _ _ h => h) :=
  fun h => Mfld2Op.not_areNaturallyEquivalentOver_ofInvariant _ _ b _ _ id
    (Surface.nonempty_disk ∅) h.2.2

end TruthValues

end FactorizationHomology
