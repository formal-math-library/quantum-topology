import Canon.DerivedGeometry.DeRham
import Canon.DerivedGeometry.DeRhamPrestack.Sanity
import Canon.Lemmas.DerivedGeometry.DModCoproduct
import Canon.Lemmas.DerivedGeometry.DeRhamLine.HorizontalFunctions
import Canon.Lemmas.DerivedGeometry.QCohTwistedSheaf
import Canon.Lemmas.DerivedGeometry.SupportedDModules
import Canon.Lemmas.DerivedGeometry.ToDeRhamNatural
import Canon.Lemmas.InfinityCat.InvertibleClass
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.FurtherNotions.PointModules.Skyscraper

/-!
# Tests for D-modules on prestacks

* On a point with a tangent vector D-modules are the complexes over the ground ring
  (`exists_trivialFibration_dmod`), as on the point.
* D-modules form an infinity-category and not a space: some map of them is not invertible
  (`exists_edge_not_invertible`).  Every prestack has one.
* A D-module is more than its quasi-coherent sheaf: on the affine line an endomorphism of the
  structure sheaf as a D-module is multiplication by a constant, so not every map of the sheaves
  under D-modules is one of D-modules (`exists_not_full_underlyingPullback`).
* D-modules on a disjoint union are the families of D-modules on its parts, so on two points not
  every D-module is constant (`bijective_functor_map_coproduct`).
* Pullback is functorial, and its values are those at the image points.  The quasi-coherent sheaf
  under the pullback of a D-module is the pullback of the one under the D-module
  (`exists_underlyingPullback_dmodPullback`).
* Pullback sees the points over reduced algebras alone: a closed subscheme given by nilpotent
  functions has the same D-modules (`isIso_dmodPullback_of_ker_le_nilradical`), though not the same
  quasi-coherent sheaves (`exists_isEquivalence_functor_map_and_not`), and a tangent vector
  pulls back as the constant map does (`exists_ne_dmodPullback_eq`).
* Pullback depends on the map: two maps of the point to a doubled point pull back differently
  (`exists_dmodPullback_ne`).
-/

namespace DerivedGeometry.DeRhamSanity

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
  CommDGAlgCat
open Prestack.TwistedSheaf (atBit Interval)

noncomputable section

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : Type u} [Field K] [Algebra ℚ K]

/-- D-modules on a point with a tangent vector are the complexes over the ground ring. -/
theorem exists_trivialFibration_dmod :
    ∃ e : (Prestack.DMod (specOf (dualNumbers k)) : SSet.{u + 1}) ⟶ underlying (vectProj k),
      trivialFibrations e := by
  obtain ⟨e, he, h⟩ := exists_trivialFibration_dmod_dualNumbers (k := k)
  exact ⟨fibreMap e h _, MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) (isPullback_fibreMap_ι e h _) he⟩

/-- Some map of complexes is not invertible. -/
theorem exists_edge_not_invertible_vect :
    ∃ (x : (underlying (vectProj K) : SSet.{u + 1}) _⦋0⦌) (e : Edge x x),
      ¬ InfinityCat.IsInvertibleEdge e := by
  let R := groundSemifree K
  have hR := isSymmetricMonoidal_modProj R
  have := hR.isCoCartesianFibration.1
  have : Quasicategory (moduleCategory R) := quasicategory_fibre (modProj (algebraVertex R)) _
  obtain ⟨φ⟩ := nonempty_zeroHomology_mulEquiv_end R
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := moduleCategory R) (φ 0)
  refine ⟨unitObject R, e, fun h => ?_⟩
  have h₁ : IsIso (φ 0) := he ▸ (InfinityCat.isInvertibleEdge_iff_isIso_class e).1 h
  have h₂ : IsUnit (0 : zeroHomology R.1) := (MulEquiv.isUnit_map φ).1
    ((isUnit_iff_isIso _).2 h₁)
  have : Nontrivial (zeroHomology R.1) :=
    (bijective_algebraMap_zeroHomology_groundAlgebra (k := K)).1.nontrivial
  exact not_isUnit_zero h₂

/-- D-modules form an infinity-category and not only a space: some map of them is not
invertible. -/
theorem exists_edge_not_invertible :
    ∃ (Y : Prestack K) (e : (Prestack.DMod Y : SSet.{u + 1}) _⦋1⦌),
      ¬ InfinityCat.IsInvertibleEdge
        (Edge.mk' (e.1 : (Prestack.DModTensor Y : SSet.{u + 1}) _⦋1⦌)) := by
  obtain ⟨p, hp, h⟩ := exists_trivialFibration_dmod_dualNumbers (k := K)
  obtain ⟨x, ε, hε⟩ := exists_edge_not_invertible_vect (K := K)
  have hf : trivialFibrations (fibreMap p h (NFin.pt.{u + 1} 1)) := MorphismProperty.of_isPullback
    (P := (MorphismProperty.monomorphisms SSet.{u + 1}).rlp) (isPullback_fibreMap_ι p h _) hp
  obtain ⟨σ, hσ⟩ := exists_section_of_trivialFibrations hf
  refine ⟨_, σ.app _ ε.edge, fun hi => hε ?_⟩
  have he : (fibreMap p h (NFin.pt.{u + 1} 1)).app _ (σ.app _ ε.edge) = ε.edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hσ _) _
  have : InnerFibration (vectProj K) :=
    (isSymmetricMonoidal_modProj (groundSemifree K)).isCoCartesianFibration.1
  have he' : p.app _ (σ.app _ ε.edge).1 = ε.edge.1 := congrArg Subtype.val he
  obtain ⟨ζ, hζ, hζi⟩ := InfinityCat.exists_invertible_fibre_edge (q := vectProj K)
    (s := NFin.pt.{u + 1} 1) (hi.map p) (by
      obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 ε.edge.2
      obtain rfl : φ = SimplexCategory.σ 0 := Subsingleton.elim _ _
      exact (congrArg ((vectProj K).app _) he').trans hφ.symm)
  obtain rfl : ζ = ε.edge := Subtype.ext (hζ.trans he')
  exact InfinityCat.isInvertibleEdge_of_edge_eq (f := Edge.mk' ε.edge) (f' := ε) rfl hζi

/-- The coordinate of the affine line is not a constant. -/
theorem coordinate_ne_algebraMap {F : Type u} [Field F] [CharZero F] (c : F) :
    CommDGAlgCat.toZeroHomology (polynomialDGAlgebra F 1).1
      ⟨MvPolynomial.X (0 : Fin 1), mem_degreeZeroDeg_zero _, rfl⟩ ≠ algebraMap F _ c := fun h => by
  have key (a : F) : a = c := by
    have h₁ := congrArg (zeroHomologyMap (FurtherNotions.PointModules.lineValue a)) h
    rw [FurtherNotions.PointModules.zeroHomologyMap_lineValue, MvPolynomial.aeval_X,
      AlgHom.commutes] at h₁
    exact bijective_algebraMap_zeroHomology_scalars.1 h₁
  exact zero_ne_one ((key 0).trans (key 1).symm)

/-- A D-module is more than its quasi-coherent sheaf: on the affine line not every map of the
sheaves under D-modules is one of D-modules. -/
theorem exists_not_full_underlyingPullback {F : Type u} [Field F] [CharZero F] :
    ∃ q : DeRhamLine.linePrestack F ⟶ Prestack.deRham (DeRhamLine.linePrestack F),
      Prestack.IsToDeRham q ∧ ¬ (hoFunctor.map (Prestack.underlyingPullback q :
        (Prestack.DMod (DeRhamLine.linePrestack F) : SSet.{u + 1}) ⟶
          Prestack.QCoh (DeRhamLine.linePrestack F))).toFunctor.Full := by
  obtain ⟨q, hq⟩ := Prestack.exists_isToDeRham (DeRhamLine.linePrestack F)
  refine ⟨q, hq, fun hf => ?_⟩
  let x := Prestack.Spec.dgIdentityPoint (algebraVertex (polynomialDGAlgebra F 1))
  have hx : (Prestack.dgPoints.algebra _).app _ x = algebraVertex (polynomialDGAlgebra F 1) := rfl
  have hy : (Prestack.dgPoints.algebra _).app _ ((Prestack.dgPointsMap q).app _ x) =
    algebraVertex (polynomialDGAlgebra F 1) := hx
  have := isEquivalence_hoFunctor_map (Prestack.isEquivalence_pointValue
    (isCoCartesianFibration_moduleFamilyProj F) hx
      (SatakeTheory.AnimatedEquivalence.isStronglyInitial_dgIdentityPoint _))
  have : (hoFunctor.map (Prestack.pointValue hy)).toFunctor.Full := by
    rw [← Prestack.underlyingPullback_comp_pointValue q hx rfl hy, hoFunctor.map_comp]
    exact inferInstanceAs ((hoFunctor.map (Prestack.underlyingPullback q)).toFunctor ⋙
      (hoFunctor.map (Prestack.pointValue hx)).toFunctor).Full
  obtain ⟨u, hu⟩ := (hoFunctor.map (Prestack.pointValue hy)).toFunctor.map_surjective
    (scalarEnd (CommDGAlgCat.toZeroHomology _ ⟨MvPolynomial.X (0 : Fin 1),
      mem_degreeZeroDeg_zero _, rfl⟩) ((hoFunctor.map (Prestack.pointValue hy)).toFunctor.obj
        (hoObj (Prestack.structureSheaf _))))
  obtain ⟨c, hc⟩ := DeRhamLine.exists_constant_of_end hq hy u
  exact coordinate_ne_algebraMap c
    ((Prestack.bijective_scalarEnd_structureSheaf hy).1 (hu.symm.trans hc))

/-- Every prestack has a D-module, the pullback of the trivial one of the point. -/
theorem nonempty_DMod (Y : Prestack k) :
    Nonempty ((Prestack.DMod Y : SSet.{u + 1}) _⦋0⦌) :=
  QCohSanity.nonempty_QCoh _

/-- Pullback of D-modules along the identity is the identity. -/
theorem dmodPullback_id (Y : Prestack k) : Prestack.dmodPullback (𝟙 Y) = 𝟙 _ :=
  Prestack.dmodPullback_id Y

/-- Pullback of D-modules along a composite is the composite of the pullbacks. -/
theorem dmodPullback_comp {X Y Z : Prestack k} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Prestack.dmodPullback (f ≫ g) = Prestack.dmodPullback g ≫ Prestack.dmodPullback f :=
  Prestack.dmodPullback_comp f g

/-- The value of a pulled back D-module at a point is the value at the image of the point. -/
theorem dmodPullback_evaluation {X Y : Prestack k} (f : X ⟶ Y)
    (x : (Prestack.dgPoints (Prestack.deRham X) : SSet.{u + 1}) _⦋0⦌) :
    Prestack.dmodPullback f ≫ Prestack.evaluation (Prestack.deRham X) x ≫ (Mod _).ι =
      Prestack.evaluation (Prestack.deRham Y)
        ((Prestack.dgPointsMap (Prestack.deRhamMap f)).app _ x) ≫ (Mod _).ι :=
  QCohSanity.pullback_evaluation _ x

/-- D-modules on a disjoint union are the families of D-modules on its parts: on two points they
are the pairs of complexes. -/
theorem bijective_functor_map_coproduct {ι : Type (u + 1)} {Y : Prestack k} {Y' : ι → Prestack k}
    (f : ∀ i, Y' i ⟶ Y) (hf : ∀ n, Function.Bijective fun p : Σ i, (Y' i).points.obj n =>
      (Prestack.Hom.points (f p.1)).app n p.2) (n : SimplexCategoryᵒᵖ) :
    Function.Bijective fun (M : (Prestack.DMod Y : SSet.{u + 1}).obj n) i =>
      ((Prestack.DMod.functor k).map (f i).op).app n M := by
  let c : op ⦋0⦌ ⟶ n := (SimplexCategory.const n.unop ⦋0⦌ 0).op
  have hpt {W : Prestack k} (M : (Prestack.DMod W : SSet.{u + 1}).obj n) :
      (Prestack.dmodProj W).app n M.1 = NFin.{u + 1}.map c (NFin.pt 1) := by
    obtain ⟨g, hg⟩ := M.2
    obtain rfl : g = c := Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _)))
    exact hg.symm
  refine ⟨fun M N h => Subtype.ext (Prestack.dmodPullback_jointly_injective f hf n
    ((hpt M).trans (hpt N).symm) fun i => congrArg Subtype.val (congrFun h i)), fun M => ?_⟩
  obtain ⟨N, hN, h⟩ := Prestack.exists_dmodPullback_eq f hf n _ (fun i => (M i).1)
    fun i => hpt (M i)
  exact ⟨⟨N, c, hN.symm⟩, funext fun i => Subtype.ext (h i)⟩

/-- D-modules can be supported in a closed subscheme: for a function `f` on an affine scheme some
D-module has a fibre that is zero exactly at the rational points where `f` is not zero.  On the
affine line it can be zero at one point and not at another, so it is no local system. -/
theorem exists_isZeroVertex_fibre_iff {F : Type u} [Field F] [CharZero F] (R : CommAlgCat.{u} F)
    (f : R) :
    ∃ M : (Prestack.DMod (functorPrestack (coyoneda.obj (op R))) : SSet.{u + 1}) _⦋0⦌,
      ∀ φ : R ⟶ CommAlgCat.of F F,
        IsZeroVertex _ (((Prestack.DMod.functor F).map
          (functorPrestackMap (coyoneda.map φ.op)).op).app _ M) ↔ φ.hom f ≠ 0 :=
  DerivedGeometry.exists_isZeroVertex_fibre_iff R f

/-- If `f` is bijective on points over reduced algebras, so that `f_dR` is an isomorphism, then
pullback of D-modules along it is an isomorphism. -/
theorem isIso_dmodPullback {X Y : Prestack k} (f : X ⟶ Y) [IsIso (Prestack.deRhamMap f)] :
    IsIso (Prestack.dmodPullback f) := by
  refine ⟨Prestack.pullback (inv (Prestack.deRhamMap f)), ?_, ?_⟩ <;>
    simp only [Prestack.dmodPullback] <;> rw [← QCohSanity.pullback_comp]
  · rw [IsIso.inv_hom_id]; exact QCohSanity.pullback_id _
  · rw [IsIso.hom_inv_id]; exact QCohSanity.pullback_id _

/-- A closed subscheme given by nilpotent functions has the same D-modules, by pullback. -/
theorem isIso_dmodPullback_of_ker_le_nilradical {R S : CommAlgCat.{u} k} (φ : R ⟶ S)
    (hs : Function.Surjective φ.hom) (hk : RingHom.ker φ.hom ≤ nilradical R) :
    IsIso (Prestack.dmodPullback (functorPrestackMap (coyoneda.map φ.op))) :=
  have := isIso_deRhamMap_of_ker_le_nilradical φ hs hk
  isIso_dmodPullback _

/-- The functor `Y ↦ D-mod(Y)` acts on single D-modules by pullback. -/
theorem functor_map_ι {X Y : Prestack k} (f : X ⟶ Y) :
    (Prestack.DMod.functor k).map f.op ≫ (Prestack.DMod X).ι =
      (Prestack.DMod Y).ι ≫ Prestack.dmodPullback f :=
  rfl

/-- It need not have the same quasi-coherent sheaves: pullback to the closed point of a point with a
tangent vector is an equivalence for D-modules, and not for quasi-coherent sheaves. -/
theorem exists_isEquivalence_functor_map_and_not [Nontrivial k] :
    ∃ f : specOf (CommAlgCat.of k k) ⟶ specOf (dualNumbers k),
      InfinityCat.IsEquivalence ((Prestack.DMod.functor k).map f.op) ∧
        ¬ InfinityCat.IsEquivalence (Prestack.underlyingPullback f) := by
  obtain ⟨f, -, -, h, h'⟩ := Prestack.exists_dualNumber_pullback (k := k)
  exact ⟨f, h, h'⟩

/-- There the tuples of D-modules, with their tensor products, agree by pullback too. -/
theorem exists_isEquivalence_dmodPullback_and_not [Nontrivial k] :
    ∃ f : specOf (CommAlgCat.of k k) ⟶ specOf (dualNumbers k),
      InfinityCat.IsEquivalence (Prestack.dmodPullback f) ∧
        ¬ InfinityCat.IsEquivalence (Prestack.underlyingPullback f) := by
  obtain ⟨f, -, h, -, h'⟩ := Prestack.exists_dualNumber_pullback (k := k)
  exact ⟨f, h, h'⟩

/-- The quasi-coherent sheaf under the pullback of a D-module is the pullback of the sheaf under the
D-module. -/
theorem exists_underlyingPullback_dmodPullback {X Y : Prestack k} (f : X ⟶ Y) :
    ∃ (p : X ⟶ Prestack.deRham X) (q : Y ⟶ Prestack.deRham Y),
      Prestack.IsToDeRham p ∧ Prestack.IsToDeRham q ∧
        AreNaturallyEquivalent
          (InfinityCat.underlyingMap (Prestack.dmodPullback f) (Prestack.dmodPullback_proj f) ≫
            Prestack.underlyingPullback p)
          (Prestack.underlyingPullback q ≫ Prestack.underlyingPullback f) := by
  have := (QCohSanity.isSymmetricMonoidal_qcohProj X).1.isCoCartesianFibration.1
  have : Quasicategory (Prestack.QCoh X : SSet.{u + 1}) := quasicategory_fibre _ _
  obtain ⟨p, q, hp, hq, h⟩ := Prestack.exists_toDeRham_pullback f
  exact ⟨p, q, hp, hq, h.symm⟩

/-- Different maps of prestacks can pull D-modules back in the same way: a tangent vector of the
affine line does so as the constant map. -/
theorem exists_ne_dmodPullback_eq [Nontrivial k] :
    ∃ f g : functorPrestack (coyoneda.obj (op (dualNumbers k))) ⟶
        functorPrestack (forget (CommAlgCat.{u} k)),
      f ≠ g ∧ Prestack.dmodPullback f = Prestack.dmodPullback g := by
  obtain ⟨f, g, hne, h⟩ := exists_ne_deRhamMap_eq (k := k)
  exact ⟨f, g, hne, by rw [Prestack.dmodPullback, Prestack.dmodPullback, h]⟩

/-- Pullback of D-modules depends on the map: two maps of the point to a doubled point pull the
D-modules back differently. -/
theorem exists_dmodPullback_ne :
    ∃ (Y : Prestack ℚ) (f g : Prestack.point ℚ ⟶ Y),
      Prestack.dmodPullback f ≠ Prestack.dmodPullback g := by
  obtain ⟨s, hs⟩ := Prestack.TwistedSheaf.exists_twistedSheaf_values
  obtain ⟨r, hr₁, hr₂⟩ := isIso_deRham_point (k := ℚ)
  let i : Prestack.point ℚ ⟶ Prestack.deRham (Prestack.point ℚ) :=
    ObjectProperty.homMk (Over.homMk r hr₂)
  let q : Prestack.deRham Prestack.TwistedSheaf.twoPoints ⟶ Prestack.TwistedSheaf.twoPoints :=
    ObjectProperty.homMk (Over.homMk
      ((fibreProduct Prestack.TwistedSheaf.twoPoints.proj (animatedAlgebras.reducedPoints ℚ)).ι ≫
        lift (snd _ _) (fst _ _ ≫ snd (animatedAlgebras ℚ) Interval))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (lift_fst _ _))))
  have hq : ∀ b, atBit b = i ≫ Prestack.deRhamMap (atBit b) ≫ q := fun b =>
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (by
      ext d x
      refine Prod.ext ?_ rfl
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hr₂ d) x).symm))
  refine ⟨_, atBit true, atBit false, fun h => hs ?_⟩
  have e : Prestack.pullback (atBit true) = Prestack.pullback (atBit false) := by
    rw [hq true, hq false, QCohSanity.pullback_comp, QCohSanity.pullback_comp,
      QCohSanity.pullback_comp, QCohSanity.pullback_comp]
    exact congrArg (fun p => (Prestack.pullback q ≫ p) ≫ Prestack.pullback i) h
  rw [e]

end

end DerivedGeometry.DeRhamSanity
