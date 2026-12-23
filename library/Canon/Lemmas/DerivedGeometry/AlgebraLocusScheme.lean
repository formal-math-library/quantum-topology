import Canon.Lemmas.DerivedGeometry.AlgebraLocus
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Schemes that underlie loci of algebras

Whatever scheme is said to underlie the prestack cut out by a property of algebras, it has a point
over each algebra with the property, compatibly with maps of algebras and with inclusions of loci,
and its residue fields have the property.

## Main results

* `DerivedGeometry.locusPoint_map`: the points, compatibly with maps of algebras.
* `DerivedGeometry.locusPoint_comp`: inclusions of loci carry them to each other.
* `DerivedGeometry.exists_property_algHom_residueField`: the residue fields.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k] (P : CommAlgCat.{u} k → Prop)
  (hP : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → P R → P S)

/-- The algebras with the property, mapped to the points of the locus on ordinary algebras. -/
def algebrasToLocus :
    nerve (ObjectProperty.FullSubcategory P) ⟶ (classicalPoints (algebraLocus P hP).obj).left :=
  SSet.Subcomplex.lift
    (lift (SSet.Subcomplex.lift
        (nerveMap (ObjectProperty.ι P) ≫ animatedAlgebras.ofAlgebraFunctor k)
        (InfinityCat.range_le_fullSubcomplex _ fun y => by
          obtain ⟨R, rfl⟩ := nerveEquiv.symm.surjective y
          exact hP (piZeroOfAlgebraIso R.obj).inv R.property))
      (nerveMap (ObjectProperty.ι P)))
    (by rintro d _ ⟨x, rfl⟩; rfl)

variable {X₀ : Over (Spec (CommRingCat.of k))}
  (e : (classicalPoints (algebraLocus P hP).obj).left ⟶ schemePointsNerve X₀)

/-- The functor that gives each algebra with the property its point of the scheme. -/
def pointFunctor :
    ObjectProperty.FullSubcategory P ⥤
      ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements where
  obj R := nerveEquiv ((algebrasToLocus P hP ≫ e).app (op ⦋0⦌) (nerveEquiv.symm R))
  map g := nerve.homEquiv ((nerve.edgeMk g).map (algebrasToLocus P hP ≫ e))
  map_id R := by
    refine Eq.trans (congrArg nerve.homEquiv ?_) (nerve.homEquiv_id _)
    rw [nerve.edgeMk_id]
    exact SSet.Edge.map_id (X := nerve (ObjectProperty.FullSubcategory P)) _ _
  map_comp f g := (nerve.homEquiv_comp
    (SSet.Edge.CompStruct.map ((nerve.nonempty_compStruct_iff f g (f ≫ g)).2 rfl).some
      (algebrasToLocus P hP ≫ e))).symm

variable (he : IsUnderlyingScheme (algebraLocus P hP).obj X₀ e)

include he in
/-- The point of an algebra lies over it. -/
theorem pointFunctor_π :
    pointFunctor P hP e ⋙ CategoryOfElements.π _ = ObjectProperty.ι P := by
  have h : (algebrasToLocus P hP ≫ e) ≫ schemePointsProjection X₀ =
      nerveMap (ObjectProperty.ι P) := by
    rw [Category.assoc, he.1]
    rfl
  refine CategoryTheory.Functor.ext (fun R => congrArg (fun m : nerve (ObjectProperty.FullSubcategory P) ⟶
      nerve (CommAlgCat.{u} k) => nerveEquiv (m.app (op ⦋0⦌) (nerveEquiv.symm R))) h) fun R S g => ?_
  have harr := congrArg (fun m : nerve (ObjectProperty.FullSubcategory P) ⟶ nerve (CommAlgCat.{u} k)
    => Arrow.mk ((m.app (op ⦋1⦌) (ComposableArrows.mk₁ g)).hom)) h
  obtain ⟨w₀, w₁, h'⟩ := (Arrow.mk_eq_mk_iff _ _).1 harr
  have key : ∀ {a b c d : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements}
      (p : a = b) (m : b ⟶ c) (q : c = d),
      (eqToHom p ≫ m ≫ eqToHom q).val =
        eqToHom (congrArg Sigma.fst p) ≫ m.val ≫ eqToHom (congrArg Sigma.fst q) := by
    rintro a b c d rfl m rfl
    simp
  have key₂ : ∀ {a b c d a' b' : CommAlgCat.{u} k} (p : a = b) (q : b = c) (r : d = a')
      (t : a' = b') (m : c ⟶ d),
      eqToHom p ≫ (eqToHom q ≫ m ≫ eqToHom r) ≫ eqToHom t =
        eqToHom (p.trans q) ≫ m ≫ eqToHom (r.trans t) := by
    rintro a b c d a' b' rfl rfl rfl rfl m
    simp
  exact (key _ _ _).trans ((congrArg (fun t => eqToHom _ ≫ t ≫ eqToHom _) h').trans
    (key₂ _ _ _ _ _))

/-- The point of an algebra with the property. -/
def locusPoint (R : CommAlgCat.{u} k) (h : P R) :
    (algSpec (CommRingCat.of k)).obj (op R) ⟶ X₀ :=
  ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).map
    (eqToHom (congrArg (fun F => F.obj ⟨R, h⟩) (pointFunctor_π P hP e he)))
    ((pointFunctor P hP e).obj ⟨R, h⟩).2

/-- The points go to each other along maps of algebras. -/
theorem locusPoint_map {R S : CommAlgCat.{u} k} (h : P R) (h' : P S) (g : R ⟶ S) :
    (algSpec (CommRingCat.of k)).map g.op ≫ locusPoint P hP e he R h =
      locusPoint P hP e he S h' := by
  let F := pointFunctor P hP e
  let G := (Scheme.schemePoints (CommRingCat.of k)).obj X₀
  let m : (⟨R, h⟩ : ObjectProperty.FullSubcategory P) ⟶ ⟨S, h'⟩ := ObjectProperty.homMk g
  have hm : (F.map m).val = eqToHom (congrArg (fun F => F.obj ⟨R, h⟩) (pointFunctor_π P hP e he)) ≫
      g ≫ eqToHom (congrArg (fun F => F.obj ⟨S, h'⟩) (pointFunctor_π P hP e he)).symm :=
    CategoryTheory.Functor.congr_hom (pointFunctor_π P hP e he) m
  change G.map g (G.map _ (F.obj ⟨R, h⟩).2) = G.map _ (F.obj ⟨S, h'⟩).2
  rw [← (F.map m).2, hm]
  erw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
  refine congrArg (fun φ => G.map φ (F.obj ⟨R, h⟩).2) ?_
  have key : ∀ {a b c d : CommAlgCat.{u} k} (p : a = b) (q : c = d) (φ : b ⟶ c),
      eqToHom p ≫ φ = (eqToHom p ≫ φ ≫ eqToHom q) ≫ eqToHom q.symm := by
    rintro a b c d rfl rfl φ
    simp
  exact key _ _ _

variable {Q : CommAlgCat.{u} k → Prop} (hQ : ∀ ⦃R S : CommAlgCat.{u} k⦄, (R ⟶ S) → Q R → Q S)
  {Y₀ : Over (Spec (CommRingCat.of k))}
  (e' : (classicalPoints (algebraLocus Q hQ).obj).left ⟶ schemePointsNerve Y₀)
  (he' : IsUnderlyingScheme (algebraLocus Q hQ).obj Y₀ e')

/-- A map of schemes that underlies the inclusion of loci carries the points to each other. -/
theorem locusPoint_comp (hPQ : ∀ R, P R → Q R) {f : X₀ ⟶ Y₀}
    (hf : IsUnderlyingMap (algebraLocusMap hP hQ hPQ).hom e e' f)
    (R : CommAlgCat.{u} k) (h : P R) :
    locusPoint P hP e he R h ≫ f = locusPoint Q hQ e' he' R (hPQ R h) := by
  have hv := congrArg (fun m => nerveEquiv (m.app _ ((algebrasToLocus P hP).app (op ⦋0⦌)
    (nerveEquiv.symm (⟨R, h⟩ : ObjectProperty.FullSubcategory P))))) hf
  have hw : ((pointFunctor Q hQ e').obj ⟨R, hPQ R h⟩) =
      (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)).obj
        ((pointFunctor P hP e).obj ⟨R, h⟩) := hv
  have key : ∀ (z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).Elements)
      (w : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements) (q : w.1 = R) (p : z.1 = R),
      z = (CategoryOfElements.map ((Scheme.schemePoints (CommRingCat.of k)).map f)).obj w →
      ((Scheme.schemePoints (CommRingCat.of k)).map f).app R
          (((Scheme.schemePoints (CommRingCat.of k)).obj X₀).map (eqToHom q) w.2) =
        ((Scheme.schemePoints (CommRingCat.of k)).obj Y₀).map (eqToHom p) z.2 := by
    rintro z w q p rfl
    exact ConcreteCategory.congr_hom
      (((Scheme.schemePoints (CommRingCat.of k)).map f).naturality (eqToHom q)) w.2
  exact key _ _ _ _ hw

include he in
/-- An algebra over which the scheme has a point has the property. -/
theorem property_of_locus_point (R : CommAlgCat.{u} k)
    (a : (algSpec (CommRingCat.of k)).obj (op R) ⟶ X₀) : P R := by
  obtain ⟨-, -, G, -, H, h₀, h₁, hH⟩ := he.2
  let z : ((Scheme.schemePoints (CommRingCat.of k)).obj X₀).Elements := ⟨R, a⟩
  let z₀ : (schemePointsNerve X₀) _⦋0⦌ := nerveEquiv.symm z
  let v := G.app _ z₀
  let c : SSet.Edge (nerveEquiv.symm (nerveEquiv (e.app _ v)) : (schemePointsNerve X₀) _⦋0⦌)
      (nerveEquiv.symm z) :=
    SSet.Edge.mk (SSet.yonedaEquiv (lift (SSet.const z₀) (𝟙 _) ≫ H))
      ((InfinityCat.δ_one_component H z₀).trans ((congrArg (fun m => m.app _ z₀) h₀).trans
        (nerveEquiv.symm_apply_apply _).symm))
      ((InfinityCat.δ_zero_component H z₀).trans (congrArg (fun m => m.app _ z₀) h₁))
  obtain ⟨g, -⟩ := nerve.edgeMk_surjective c
  have hv := property_of_vertex hP v
  rw [← congrArg (fun m => m.app _ v) he.1] at hv
  exact hP g.val hv

include he in
/-- A residue field of the scheme, with an algebra structure that makes it a point, has the
property. -/
theorem exists_property_algHom_residueField (z : X₀.left) :
    ∃ (L : CommAlgCat.{u} k) (a : (algSpec (CommRingCat.of k)).obj (op L) ⟶ X₀)
      (t : ((algSpec (CommRingCat.of k)).obj (op L)).left), P L ∧ a.left t = z := by
  let ψ := Spec.preimage (X₀.left.fromSpecResidueField z ≫ X₀.hom)
  let : Algebra k (X₀.left.residueField z) := ψ.hom.toAlgebra
  let L : CommAlgCat.{u} k := CommAlgCat.of k (X₀.left.residueField z)
  let p : (algSpec (CommRingCat.of k)).obj (op L) ⟶ X₀ :=
    Over.homMk (X₀.left.fromSpecResidueField z) (Spec.map_preimage _).symm
  exact ⟨L, p, (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (X₀.left.residueField z)),
    property_of_locus_point P hP e he L p, Scheme.fromSpecResidueField_apply _ _⟩

end DerivedGeometry

end
