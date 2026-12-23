import Canon.DerivedGeometry.Ran
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.DeRhamOpens
import Canon.Lemmas.DerivedGeometry.IndProper.CoverSheaves
import Canon.Lemmas.DerivedGeometry.IndProper.FibreProductSquares
import Canon.Lemmas.DerivedGeometry.QCohSmall.DGPointOpens
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy

/-!
# Sheaves do not see the difference between a functor and a union of opens covering it

Let subfunctors of a functor of points be open and cover it over reduced algebras: a point over a
reduced algebra has opens covering the spectrum, and a pushforward to a reduced algebra lies in a
subfunctor exactly when the spectrum maps into its open.  Then, when modules descend along basic
covers, the de Rham prestack of their union has the sheaves of that of the functor, also after
base change along any map of prestacks.  An example are the two charts of a projective line.

## Main results

* `DerivedGeometry.Prestack.isEquivalence_sheafPullback_of_descends`: descent along the dg
  points makes pullback an equivalence of sheaves.
* `DerivedGeometry.isEquivalence_sheafPullback_mapLeft_iSup`: the union has the same sheaves.
-/

universe u v

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open InfinityCat
open InfinityCat.MarkedPair (Descends)
open InfinityCat.LeftLocalization

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [CommRing k]

namespace Prestack

variable {X Y : Prestack k}

/-- The dg points in the image of a map of prestacks are those over the points in its image. -/
theorem range_dgPointsMap (f : X ⟶ Y) {U : Set (Y.points _⦋0⦌)}
    (h : Subcomplex.range (Hom.points f) = InfinityCat.fullSubcomplex Y.points U) :
    Subcomplex.range (dgPointsMap f) =
      InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1}) {z | z.1.1 ∈ U} := by
  refine le_antisymm ?_ fun Δ z hz => ?_
  · rintro Δ _ ⟨z, rfl⟩ v
    exact h.le Δ ⟨z.1.1, rfl⟩ v
  · obtain ⟨x, hx⟩ : z.1.1 ∈ (Subcomplex.range (Hom.points f)).obj Δ := h.ge Δ hz
    refine ⟨⟨(x, z.1.2), ?_⟩, Subtype.ext (Prod.ext hx rfl)⟩
    exact (proj_app_points f Δ x).symm.trans
      ((congrArg (fun y => Y.proj.app Δ y) hx).trans z.2)

/-- Descent along the dg points of a map makes pullback along it an equivalence of sheaves. -/
theorem isEquivalence_sheafPullback_of_descends [Algebra ℚ k] (f : X ⟶ Y)
    (h : Descends (moduleFamilyProj k)
      (dgPoints.algebra Y ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1))) (dgPointsMap f)) :
    (sheafPullback f).IsEquivalence := by
  have hb : ∀ Z : Prestack k,
      MarkedPair.baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        dgPoints.algebra Z ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := fun Z => by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      comp_const]
  have hb' : MarkedPair.baseAt (dgPoints.algebra X ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
      dgPointsMap f ≫ dgPoints.algebra Y ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := by
    rw [hb X]
    exact (congrArg (· ≫ _) (dgPointsMap_algebra f)).symm.trans (Category.assoc _ _ _)
  exact InfinityCat.isEquivalence_hoFunctor_map ((Descends.iff_isEquivalence
    (isCoCartesianFamily_moduleFamilyProj k).1.1 (hb Y) hb'
    (whiskerLeft_underlyingPullback_family f)).2 h)

end Prestack

/-- A base change of a map with image the simplices on some vertices has as image the simplices
on the preimage of these vertices. -/
theorem range_of_isPullback {A B C D : SSet.{u + 1}} {f : A ⟶ B} {g : A ⟶ C} {h : B ⟶ D}
    {i : C ⟶ D} (sq : IsPullback f g h i) {U : Set (D _⦋0⦌)}
    (hh : Subcomplex.range h = InfinityCat.fullSubcomplex D U) :
    Subcomplex.range g = InfinityCat.fullSubcomplex C (i.app _ ⁻¹' U) := by
  refine le_antisymm ?_ fun Δ z hz => ?_
  · rintro Δ _ ⟨w, rfl⟩ v
    show i.app _ (C.map v.op _) ∈ U
    rw [NatTrans.naturality_apply, show i.app Δ (g.app Δ w) = h.app Δ (f.app Δ w) from
      (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w Δ) w).symm]
    exact hh.le Δ ⟨_, rfl⟩ v
  · obtain ⟨x, hx⟩ : i.app Δ z ∈ (Subcomplex.range h).obj Δ := hh.ge Δ fun v => by
      rw [← NatTrans.naturality_apply]
      exact hz v
    obtain ⟨w, -, hw⟩ := Types.exists_of_isPullback (sq.map ((evaluation _ _).obj Δ)) x z hx
    exact ⟨w, hw⟩

variable {F : CommAlgCat.{u} k ⥤ Type u} {ι : Type v} (P : ι → Subfunctor F)

/-- A point with values in a field lies in one of the subfunctors covering over reduced
algebras. -/
theorem exists_mem_deRhamImage_of_isField
    (hP : ∀ (R : CommAlgCat.{u} k), IsReduced R → ∀ x : F.obj R,
      ∃ W : ι → TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, ∃ a, p ∈ W a) ∧
        ∀ a {S : CommAlgCat.{u} k} (g : R ⟶ S), IsReduced S → (F.map g x ∈ (P a).obj S ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W a : Set _)))
    (v : (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).points _⦋0⦌)
    (hv : IsField (pointRing (animatedAlgebras.piZero k)
      (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).proj v)) :
    ∃ a, v ∈ deRhamImage (P a).ι := by
  let A := pointRing (animatedAlgebras.piZero k)
    (ClassicalPrestack.deRham (ClassicalPrestack.ofFunctor F)).proj v
  let R := (deRhamPointAt F v).1
  have hR : R = (CommAlgCat.nilradicalReduction k).obj A := deRhamPointAt_fst F v
  have hb : Function.Bijective (Ideal.Quotient.mk (nilradical A)) := by
    let := hv.toField
    exact ⟨(RingHom.injective_iff_ker_eq_bot _).2 
      (by rw [Ideal.mk_ker]; exact nilradical_eq_zero A),
      Ideal.Quotient.mk_surjective⟩
  have hfield : IsField R := hR ▸ (RingEquiv.ofBijective _ hb).toMulEquiv.symm.isField hv
  let := hfield.toField
  obtain ⟨W, hcov, hW⟩ := hP R inferInstance (deRhamPointAt F v).2
  obtain ⟨a, ha⟩ := hcov default
  have h := (hW a (𝟙 R) inferInstance).2 fun q _ => by
    rwa [Subsingleton.elim q default]
  rw [Functor.map_id_apply] at h
  exact ⟨a, ⟨_, h⟩, rfl⟩

/-- **A union of opens covering a functor over reduced algebras has its sheaves**, after any
base change of de Rham prestacks. -/
theorem isEquivalence_sheafPullback_mapLeft_iSup [Algebra ℚ k]
    (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hdesc : ∀ (s : (DGAlgebra k) _⦋0⦌) (n : ℕ) (f : Fin n →
        pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (𝟙 (DGAlgebra k)) s),
      Ideal.span (Set.range f) = ⊤ → Descends (moduleFamilyProj k)
        (sliceEnd s ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)))
        (InfinityCat.fullSubcomplex (slice s)
          (unitArrows (toAnimated k ≫ animatedAlgebras.piZero k) f)).ι)
    (hP : ∀ (R : CommAlgCat.{u} k), IsReduced R → ∀ x : F.obj R,
      ∃ W : ι → TopologicalSpace.Opens (PrimeSpectrum R), (∀ p, ∃ a, p ∈ W a) ∧
        ∀ a {S : CommAlgCat.{u} k} (g : R ⟶ S), IsReduced S → (F.map g x ∈ (P a).obj S ↔
          Set.range (PrimeSpectrum.comap g.hom.toRingHom) ⊆ (W a : Set _)))
    {V T : Prestack k} {g : deRhamOfFunctor.obj F ⟶ V}
    {g' : deRhamOfFunctor.obj (⨆ a, P a).toFunctor ⟶ V} (t : T ⟶ V)
    (hg : deRhamOfFunctor.map (⨆ a, P a).ι ≫ g = g') :
    (Prestack.sheafPullback
      (Prestack.fibreProduct.mapLeft (g := t) (deRhamOfFunctor.map (⨆ a, P a).ι) hg)).IsEquivalence
      := by
  subst hg
  let i := deRhamOfFunctor.map (⨆ a, P a).ι
  let Z := Prestack.fibreProduct g t
  let p := (Prestack.fibreProduct.fst g t).hom.left
  let j : Prestack.fibreProduct (i ≫ g) t ⟶ Z := Prestack.fibreProduct.mapLeft (g := t) i rfl
  have hi : ∀ R, Function.Injective ((⨆ a, P a).ι.app R) := fun R => Subtype.val_injective
  have hmono : Mono i.hom.left := mono_deRhamMap_ofFunctorMap _ hi
  have hpb := Prestack.fibreProduct.isPullback_fst_mapLeft i g t
  have : Mono (Prestack.Hom.points j) :=
    MorphismProperty.of_isPullback (P := MorphismProperty.monomorphisms SSet.{u + 1}) hpb hmono
  have := Prestack.mono_dgPointsMap j
  have hrange : Subcomplex.range (Prestack.Hom.points j) =
      InfinityCat.fullSubcomplex Z.points (p.app _ ⁻¹' deRhamImage (⨆ a, P a).ι) :=
    range_of_isPullback hpb (range_deRhamMap_ofFunctorMap _ hi)
  let Q : ι → Set ((Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌) := fun a =>
    {z | p.app _ z.1.1 ∈ deRhamImage (P a).ι}
  have hproj : p ≫ (deRhamOfFunctor.obj F).proj = Z.proj :=
    Over.w (Prestack.fibreProduct.fst g t).hom
  have hQ : ∀ a, IsZariskiOpen (toAnimated k ≫ animatedAlgebras.piZero k)
      (Prestack.dgPoints.algebra Z) (Q a) := fun a => by
    refine IsZariskiOpen.dgPoints (P := p.app _ ⁻¹' deRhamImage (P a).ι) fun z => ?_
    suffices h : IsZariskiOpen (animatedAlgebras.piZero k) (deRhamOfFunctor.obj F).proj
        (deRhamImage (P a).ι) by
      rw [← hproj]
      obtain ⟨W, hW⟩ := h (p.app _ z)
      exact ⟨W, fun y e => hW _ (e.map p)⟩
    refine isZariskiOpen_deRhamImage (P a).ι fun R hR x => ?_
    obtain ⟨W, -, hW⟩ := hP R hR x
    exact ⟨W a, fun f hS => Iff.trans
      ⟨fun ⟨z, hz⟩ => Eq.subst (motive := fun w => w ∈ (P a).obj _) hz z.2,
      fun h => ⟨⟨_, h⟩, rfl⟩⟩ (hW a f hS)⟩
  have hfield : ∀ z, IsField (pointRing (toAnimated k ≫ animatedAlgebras.piZero k)
      (Prestack.dgPoints.algebra Z) z) → ∃ a, z ∈ Q a := fun z hz => by
    refine exists_mem_deRhamImage_of_isField P hP (p.app _ z.1.1) ?_
    have e : pointRing (animatedAlgebras.piZero k) (deRhamOfFunctor.obj F).proj (p.app _ z.1.1) =
        pointRing (toAnimated k ≫ animatedAlgebras.piZero k) (Prestack.dgPoints.algebra Z) z :=
      congrArg (fun A => nerveEquiv ((animatedAlgebras.piZero k).app _ A))
        ((Prestack.proj_app_points (Prestack.fibreProduct.fst g t) _ z.1.1).trans z.2)
    rw [← e] at hz
    exact hz
  have hU : {z : (Prestack.dgPoints Z : SSet.{u + 1}) _⦋0⦌ |
      z.1.1 ∈ p.app _ ⁻¹' deRhamImage (⨆ a, P a).ι} = ⋃ a, Q a := by
    ext z
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Q]
    constructor
    · rintro ⟨⟨x, hx⟩, e⟩
      rw [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      exact hx.imp fun a ha => ⟨⟨x, ha⟩, e⟩
    · rintro ⟨a, x, hx⟩
      exact ⟨⟨x.1, le_iSup P a _ x.2⟩, hx⟩
  have hd := descends_iUnion_of_isZariskiOpen hT hdesc (X := (Prestack.dgPoints Z : SSet.{u + 1}))
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (Prestack.isPullback_dgPoints Z) Z.2) Q hQ
    hfield
  rw [← hU] at hd
  refine Prestack.isEquivalence_sheafPullback_of_descends j ?_
  have he := Prestack.range_dgPointsMap j hrange
  let e := Subcomplex.toRange (Prestack.dgPointsMap j) ≫ (Subcomplex.eqToIso he).hom
  rw [show Prestack.dgPointsMap j = e ≫ (InfinityCat.fullSubcomplex _ _).ι from rfl]
  exact hd.comp (MarkedPair.descends_of_isIso (isCoCartesianFamily_moduleFamilyProj k).1.1 e)

end DerivedGeometry

end
