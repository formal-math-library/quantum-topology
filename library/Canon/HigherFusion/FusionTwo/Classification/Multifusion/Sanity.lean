import Canon.HigherFusion.FusionTwo.Classification.Multifusion
import Canon.HigherFusion.FusionTwo.Classification.Multifusion.Witnesses.GradedEdge
import Canon.Lemmas.ComplementaryLemmas.ZeroTwoCategory
import Canon.Lemmas.FurtherTheory.FusionTwo.MonoidalEquivalenceTrans
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.HigherFusion.FusionTwo.IntegerGraded
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceRefl
import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.FusionTwo.PathGray.SameImage
import Canon.Lemmas.HigherFusion.FusionTwo.Resolution.StrictNerve
import Canon.Lemmas.HigherFusion.FusionTwo.SuperDelooping
import Canon.Lemmas.HigherFusion.FusionTwo.ZeroResolution
import Canon.Lemmas.FurtherNotions.GrayMonoidal.GrayHomomorphism
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Centre.Identification
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Multifusion.EndUnit
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.InfinitelyManySimples
import Canon.Lemmas.ShortProofs.FusionTwo.GradedPaths.Relabel
import Canon.Lemmas.ShortProofs.HigherFusion.CentralFunctorLaws
import Canon.Lemmas.ShortProofs.HigherFusion.ZeroFiniteSemisimple
import Canon.Lemmas.ShortProofs.WeakEquivalence.Biessential
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
import Canon.Lemmas.InfinityCat.KanInvertible

/-!
# Tests for multifusion 2-categories with identified centres

* 2-vector spaces graded by a finite group are multifusion, as is the zero 2-category.
* 2-vector spaces graded by `0` and `1` under multiplication have no duals, the delooping of
  super vector spaces has no zero object, and 2-vector spaces graded by the integers have
  infinitely many simple objects: none of them is multifusion.
* A multifusion 2-category is detected by finitely many objects, and the endomorphisms of its unit
  form a multifusion category.
* Every multifusion 2-category is identified with a functor, which is faithful and dominant, as is
  every functor that has an identification; source and target are symmetric.
* 2-vector spaces are identified with the identity of the endomorphisms of their unit, by given
  functors in only one way.  For those graded by a group with a non-trivial character, the
  endomorphisms of the unit are not identified with the central ones, and the forgetful functor that
  they are identified with is not full.
* The points of the 3-groupoid are the identified multifusion 2-categories, and two of them are in
  one path component when compatible monoidal equivalences join them, so only if they are monoidally
  equivalent.
* The edges of the 3-groupoid are the compatible monoidal equivalences, and a point can have several
  edges to itself.  A 2-morphism, that is a monoidal equivalence between two compatible monoidal
  equivalences, gives a homotopy: they have the same image in every groupoid.
* An edge need not have an inverse, so the simplicial set is not itself fibrant.
* The 3-groupoid of the identity of the zero category is contractible: a multifusion 2-category
  whose unit has only zero endomorphisms has one compatible monoidal equivalence to the zero one.
* A compatible monoidal equivalence is a bijection on the equivalence classes of objects, and need
  not be an isomorphism.  It respects units, tensor products and composites up to equivalence, and
  need not respect tensor products strictly.
* A compatible monoidal equivalence is determined by its compatibility on central endomorphisms,
  and its functor by the values.  Those from `X` to `Y` are the strict ones from the resolution of
  `X` to `Y`.
* Identifications of graded 2-vector spaces that differ by a central element of the group are
  distinct points joined by a path; no path over the identity joins them.
-/

namespace HigherFusion.MultifusionSanity

open CategoryTheory Bicategory Limits MonoidalCategory TensorCat DouglasReutter ShortProofs

universe w u v₁ u₁ v₂ u₂

variable (k : Type 1) [Field k]

theorem exists_detectedBy_of_isMultifusion (L : Type w) [Field L] [IsAlgClosed L]
    (C : LinearGrayCat.{w, u} L (Fin 1)) (h : C.IsMultifusion) :
    ∃ (n : ℕ) (p : Fin n → C.hom 0 0), (C.hom 0 0).DetectedBy p := by
  have hC := h.isFiniteSemisimpleTwoCategory
  let S := {X : (C.hom 0 0).Obj // Simple (𝟙 X)}
  let r : S → S → Prop := fun X Y => Nonempty (Bicategory.Equivalence X.1 Y.1)
  have : Finite (Quot r) := hC.finite_equivalenceClasses
  let e := Finite.equivFin (Quot r)
  refine ⟨Nat.card (Quot r), fun a => (e.symm a).out.1, fun y' y h H => ?_⟩
  obtain ⟨D⟩ := exists_simpleSummands hC y
  refine D.isZero_of_ρ (k := L) fun i => ?_
  let X : S := ⟨D.obj i, D.simple i⟩
  let Q : S → Prop := fun A => ∀ f : y ⟶ A.1, IsZero (h ≫ f)
  have hQ : ∀ {A B : S}, Bicategory.Equivalence A.1 B.1 → Q B → Q A := fun E hB f =>
    (LinearTwoCat.isZero_comp_right E.inv (hB (f ≫ E.hom))).of_iso
      ((Bicategory.rightUnitor (h ≫ f)).symm ≪≫ whiskerLeftIso _ E.unit ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso (Bicategory.associator _ _ _) _)
  have hQ' : ∀ {A B : S}, Bicategory.Equivalence A.1 B.1 → Q A → Q B := fun E hA f =>
    (LinearTwoCat.isZero_comp_right E.hom (hA (f ≫ E.inv))).of_iso
      ((Bicategory.rightUnitor (h ≫ f)).symm ≪≫ whiskerLeftIso _ E.counit.symm ≪≫
        (Bicategory.associator _ _ _).symm ≪≫ whiskerRightIso (Bicategory.associator _ _ _) _)
  have hr : ∀ {A B : S}, Relation.EqvGen r A B → (Q A ↔ Q B) := fun hAB => by
    induction hAB with
    | rel _ _ hE => exact ⟨hQ' hE.some, hQ hE.some⟩
    | refl _ => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have hX : Q X ↔ Q (e.symm (e (Quot.mk r X))).out :=
    hr (Quot.eqvGen_exact (by rw [Quot.out_eq, e.symm_apply_apply]))
  exact hX.2 (H (e (Quot.mk r X))) (D.ρ i)

theorem not_isMultifusion_integerGraded (L : Type) [Field L] [IsAlgClosed L] :
    ¬ (integerGraded L).IsMultifusion := fun h => by
  obtain ⟨n, p, hp⟩ := exists_detectedBy_of_isMultifusion L _ h
  exact not_detectedBy_integerGraded L p hp

theorem not_isMultifusion_superDelooping :
    ¬ (Delooping.superCentralCat k).toGrayCat.IsMultifusion := fun h => by
  obtain ⟨Z, hZ⟩ := h.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.exists_isZero
  obtain ⟨x, hx⟩ := WittContext.exists_not_isZero (Delooping.superContext k) 0 0
  exact hx hZ

section Identified

variable {k : Type w} [Field k] {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F]
  [Linear k F] [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {C : CentralCat.{w, u} k (Fin 1) E}

theorem isMultifusion_endUnit {D : LinearGrayCat.{w, u} k (Fin 1)} (hD : D.IsMultifusion) :
    TensorCat.IsMultifusion k (D.EndUnit 0) :=
  FurtherProofs.MultifusionClassification.isMultifusion_endUnit hD

theorem exists_identification [IsAlgClosed k] [CharZero k] (D : LinearGrayCat.{w, u} k (Fin 1))
    (hD : D.IsMultifusion) : ∃ (E : Type (u + 1)) (_ : Category.{u} E) (_ : Preadditive E)
      (_ : Linear k E) (_ : MonoidalCategory E) (_ : BraidedCategory E) (F : Type (u + 1))
      (_ : Category.{u} F) (_ : Preadditive F) (_ : Linear k F) (_ : MonoidalCategory F)
      (_ : BraidedCategory F) (π : E ⥤ F) (_ : π.Braided) (J : D.CentralFunctor E),
      Nonempty (Identification π ⟨D, J⟩) :=
  let ⟨E, _, _, _, _, _, F, _, _, _, _, _, π, _, _, _, J, h⟩ :=
    FurtherProofs.MultifusionClassification.exists_identification D hD
  ⟨E, _, _, _, _, inferInstance, F, _, _, _, _, inferInstance, π, inferInstance, J, h.2.2.2.2⟩

theorem finite_hom_of_identification (X : Identification π C) (g g' : F) :
    Module.Finite k (g ⟶ g') := by
  obtain ⟨_, _, _, _⟩ := X.centre_linear
  obtain ⟨-, hfin, -⟩ := X.isMultifusion.isFiniteSemisimpleTwoCategory.isFiniteSemisimple
    (C.toGrayCat.unit 0) (C.toGrayCat.unit 0)
  have := hfin (X.centre.obj g) (X.centre.obj g')
  exact Module.Finite.of_injective (X.centre.mapLinearMap k) X.centre.map_injective

theorem exists_isZero_id_of_identification (X : Identification π C) :
    ∃ x : C.toGrayCat.hom 0 0, IsZero (𝟙 x) :=
  X.isMultifusion.isFiniteSemisimpleTwoCategory.hasFiniteDirectSums.exists_isZero

theorem faithful_of_identification (X : Identification π C) : π.Faithful :=
  have := X.isEquivalence_lift
  FurtherProofs.MultifusionClassification.faithful_of_square C.central X.square

theorem exists_iso_app (X : Identification π C) (z : C.toGrayCat.CentralEnd) :
    ∃ e, Nonempty ((C.central.fn 0).obj e ≅ z.app 0) := by
  have := X.isEquivalence_lift
  obtain ⟨e, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := C.central.lift) z
  exact ⟨e, ⟨(LinearGrayCat.CentralEnd.eval 0).mapIso i⟩⟩

theorem exists_centre_obj_iso_iff (X : Identification π C) (z : C.toGrayCat.EndUnit 0) :
    (∃ g, Nonempty (X.centre.obj g ≅ z)) ↔
      ∀ y : C.toGrayCat.EndUnit 0, (β_ z y).hom ≫ (β_ y z).hom = 𝟙 _ :=
  ⟨fun h y => (congrFun X.essImage_centre z).mp h y trivial,
    fun h => (congrFun X.essImage_centre z).mpr fun y _ => h y⟩

theorem braiding_comp_braiding_of_identification (X : Identification π C) (g g' : F) :
    (β_ g g').hom ≫ (β_ g' g).hom = 𝟙 _ := by
  have := X.centre_linear.2.2.2
  refine X.centre.map_injective ?_
  have h := (exists_centre_obj_iso_iff X (X.centre.obj g)).1 ⟨g, ⟨Iso.refl _⟩⟩ (X.centre.obj g')
  rw [X.centre.map_comp, X.centre.map_id, Functor.map_braiding, Functor.map_braiding]
  simp [reassoc_of% h]

theorem braiding_comp_braiding_source (X : Identification π C) (e e' : E) :
    (β_ e e').hom ≫ (β_ e' e).hom = 𝟙 _ := by
  have := faithful_of_identification X
  have h := HigherFusion.CentralFunctorLaws.map_doubleBraiding C.central 0 e e'
  refine π.map_injective (X.centre_linear.2.2.2.map_injective ?_)
  have h' := X.square.hom.naturality ((β_ e e').hom ≫ (β_ e' e).hom)
  rw [h, Category.id_comp] at h'
  refine ((X.square.app (e ⊗ e')).cancel_iso_hom_left _ _).1 (h'.symm.trans ?_)
  simp

theorem isDominant_of_identification [IsAlgClosed k] (X : Identification π C) :
    IsDominant π :=
  have := X.isEquivalence_lift
  have := X.centre_linear.2.2.1
  have := X.centre_linear.2.2.2
  FurtherProofs.MultifusionClassification.isDominant_of_square C.central X.square
    X.isMultifusion X.essImage_centre

theorem exists_retract_obj [IsAlgClosed k] (X : Identification π C) (z : F) :
    ∃ (e : E) (s : z ⟶ π.obj e) (r : π.obj e ⟶ z), s ≫ r = 𝟙 z := by
  obtain ⟨_, _, _, _⟩ := X.centre_linear
  have := X.isEquivalence_lift
  obtain ⟨c, s, r, hsr⟩ := FurtherProofs.MultifusionClassification.exists_retract_of_mugerCenter
    (fun i j => by
      obtain rfl := Subsingleton.elim i 0
      obtain rfl := Subsingleton.elim j 0
      exact X.isMultifusion.isFiniteSemisimpleTwoCategory) X.isMultifusion.hasDuals
    ((congrFun X.essImage_centre _).mp ⟨z, ⟨Iso.refl _⟩⟩)
  obtain ⟨e, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := C.central.lift) c
  let j : X.centre.obj (π.obj e) ≅ c.app 0 :=
    (X.square.app e).symm ≪≫ (LinearGrayCat.CentralEnd.eval 0).mapIso i
  exact ⟨e, X.centre.preimage (s ≫ j.inv), X.centre.preimage (j.hom ≫ r),
    X.centre.map_injective (by simp [hsr])⟩

theorem isEmpty_identification (hE : ¬ IsZero (𝟙_ E)) (hπ : IsZero (π.obj (𝟙_ E))) :
    IsEmpty (Identification π C) := by
  refine ⟨fun X => hE ?_⟩
  have := faithful_of_identification X
  exact (IsZero.iff_id_eq_zero _).2 (π.map_injective (hπ.eq_of_src _ _))

theorem existsUnique_centreIso (X Y : Identification (𝟭 E) C) : ∃! c : X.centre ≅ Y.centre,
    NatTrans.IsMonoidal c.hom ∧ ∀ e, X.square.hom.app e ≫ c.hom.app e = Y.square.hom.app e := by
  have := X.square_isMonoidal
  have := Y.square_isMonoidal
  let c : X.centre ≅ Y.centre := (Functor.leftUnitor _).symm ≪≫ X.square.symm ≪≫ Y.square ≪≫
    Functor.leftUnitor _
  refine ⟨c, ⟨?_, fun e => by simp [c]⟩, fun d hd => ?_⟩
  · dsimp only [c, Iso.trans_hom, Iso.symm_hom]
    infer_instance
  · refine Iso.ext (NatTrans.ext (funext fun e => (cancel_epi (X.square.hom.app e)).1 ?_))
    exact (hd.2 e).trans (by simp [c])

end Identified

section Equivalences

variable {k : Type w} [Field k]

/-- Two objects are equivalent. -/
def Equivalent {B : Type u} [Bicategory.{u, u} B] (a b : B) : Prop :=
  Nonempty (Bicategory.Equivalence a b)

theorem Equivalent.map {B C : LinearTwoCat.{w, u} k} {f : B → C} (Φ : LinearTwoFun B C f)
    {a b : B} (e : Equivalent a b) : Equivalent (f a) (f b) :=
  ⟨.mkOfAdjointifyCounit
    (eqToIso (Φ.map_id a).symm ≪≫ (Φ.map a a).mapIso e.some.unit ≪≫ eqToIso (Φ.map_comp _ _))
    (eqToIso (Φ.map_comp _ _).symm ≪≫ (Φ.map b b).mapIso e.some.counit ≪≫
      eqToIso (Φ.map_id b))⟩

theorem Equivalent.of_map {B C : LinearTwoCat.{w, u} k} {f : B → C} {Φ : LinearTwoFun B C f}
    (hΦ : Φ.IsEquivalence) {a b : B} (e : Equivalent (f a) (f b)) : Equivalent a b :=
  ShortProofs.HigherFusion.nonempty_equivalence_of_map
    (ShortProofs.WeakEquivalence.toPseudofunctor Φ) hΦ.1 e.some

variable {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] {F : Type u₂} [Category.{v₂} F] [Preadditive F] [Linear k F]
  [MonoidalCategory F] [BraidedCategory F] {π : E ⥤ F} [π.Braided]
  {X Y : IdentifiedMultifusion.{w, u} (k := k) π}

/-- The value of a compatible monoidal equivalence at an object. -/
def image (f : X ⟶ Y) (x : X.toCentralCat.toGrayCat.hom 0 0) : Y.toCentralCat.toGrayCat.hom 0 0 :=
  (f.toHom.functor.obj 0 0 (LinearGrayCat.of x)).1

/-- The value of a compatible monoidal equivalence at a 1-morphism. -/
def imageMap (f : X ⟶ Y) {x x' : X.toCentralCat.toGrayCat.hom 0 0} (p : x ⟶ x') :
    image f x ⟶ image f x' :=
  (((f.toHom.functor.fn 0 0).map _ _).obj
    (LinearGrayCat.gen (x := LinearGrayCat.of x) (y := LinearGrayCat.of x') p)).1

theorem equivalent_value_iff {D : LinearGrayCat.{w, u} k (Fin 1)}
    {x y : D.resolution.left.hom 0 0} :
    Equivalent x.1 y.1 ↔ Equivalent x y :=
  ⟨.of_map (D.resolution.prop 0 0), .map (D.counit.fn 0 0)⟩

theorem equivalent_obj_iff (f : X ⟶ Y) {x y : X.toCentralCat.toGrayCat.resolution.left.hom 0 0} :
    Equivalent (f.toHom.functor.obj 0 0 x).1 (f.toHom.functor.obj 0 0 y).1 ↔
      Equivalent x.1 y.1 :=
  equivalent_value_iff.trans (Iff.trans ⟨.of_map f.isEquivalence, .map (f.toHom.functor.fn 0 0)⟩
    equivalent_value_iff.symm)

theorem equivalent_image_iff (f : X ⟶ Y) {x x' : X.toCentralCat.toGrayCat.hom 0 0} :
    Equivalent (image f x) (image f x') ↔ Equivalent x x' :=
  equivalent_obj_iff f

theorem exists_equivalent_image (f : X ⟶ Y) (y : Y.toCentralCat.toGrayCat.hom 0 0) :
    ∃ x, Equivalent (image f x) y := by
  obtain ⟨x, hx⟩ := f.isEquivalence.2 (LinearGrayCat.of y)
  have h : Equivalent (image f x.1) (f.toHom.functor.obj 0 0 x).1 :=
    (equivalent_obj_iff f).2 ⟨.id x.1⟩
  exact ⟨x.1, ShortProofs.HigherFusion.nonempty_equivalence_trans h.some
    (equivalent_value_iff.2 hx).some⟩

theorem equivalent_image_unit (f : X ⟶ Y) : Equivalent
    (image f (X.toCentralCat.toGrayCat.unit 0)) (Y.toCentralCat.toGrayCat.unit 0) := by
  have h : (f.toHom.functor.obj 0 0 (X.toCentralCat.toGrayCat.resolution.left.unit 0)).1 =
      Y.toCentralCat.toGrayCat.unit 0 := congrArg Sigma.fst (f.toHom.functor.obj_unit 0)
  exact h ▸ (equivalent_obj_iff f).2 ⟨.id (X.toCentralCat.toGrayCat.unit 0)⟩

theorem equivalent_image_tensor (f : X ⟶ Y) (x x' : X.toCentralCat.toGrayCat.hom 0 0) :
    Equivalent (image f (X.toCentralCat.toGrayCat.tensor x x'))
      (Y.toCentralCat.toGrayCat.tensor (image f x) (image f x')) := by
  have h : (f.toHom.functor.obj 0 0 (X.toCentralCat.toGrayCat.resolution.left.tensor
        (LinearGrayCat.of x) (LinearGrayCat.of x'))).1 =
      Y.toCentralCat.toGrayCat.tensor (image f x) (image f x') :=
    congrArg Sigma.fst (f.toHom.functor.obj_tensor _ _)
  exact h ▸ (equivalent_obj_iff f).2 ⟨.id (X.toCentralCat.toGrayCat.tensor x x')⟩

theorem nonempty_imageMap_comp_iso (f : X ⟶ Y) {x x' x'' : X.toCentralCat.toGrayCat.hom 0 0}
    (p : x ⟶ x') (q : x' ⟶ x'') :
    Nonempty (imageMap f (p ≫ q) ≅ imageMap f p ≫ imageMap f q) := by
  let g {x x' : X.toCentralCat.toGrayCat.hom 0 0} (p : x ⟶ x') :
      LinearGrayCat.of x ⟶ LinearGrayCat.of x' := LinearGrayCat.gen p
  have e : g (p ≫ q) ≅ g p ≫ g q := LinearGrayCat.isoMk (Iso.refl (p ≫ q))
  exact ⟨((Y.toCentralCat.toGrayCat.counit.fn 0 0).map _ _).mapIso
    (((f.toHom.functor.fn 0 0).map _ _).mapIso e ≪≫
      eqToIso ((f.toHom.functor.fn 0 0).map_comp _ _))⟩

theorem hom_ext [IsAlgClosed k] (f g : X ⟶ Y) (h : f.toHom = g.toHom) : f = g := by
  obtain ⟨Φ, _, _, c, _, hc⟩ := f
  obtain ⟨Ψ, _, _, d, _, hd⟩ := g
  dsimp only at h
  subst h
  obtain rfl : c = d := Iso.ext (NatTrans.ext (funext fun z => by
    obtain ⟨e, s, r, hsr⟩ := exists_retract_obj X.identification z
    have : IsSplitEpi r := IsSplitEpi.mk' ⟨s, hsr⟩
    have h : c.hom.app (π.obj e) = d.hom.app (π.obj e) :=
      (cancel_epi ((Φ.functor.endMap 0).map (X.squareIso.hom.app e))).1
        ((hc e).trans (hd e).symm)
    have h' := c.hom.naturality r
    rw [h, ← d.hom.naturality r] at h'
    exact (cancel_epi _).1 h'))
  rfl

theorem functor_eq_of_comp_counit_eq (f g : X ⟶ Y)
    (h : f.toHom.functor ≫ Y.toCentralCat.toGrayCat.counit =
      g.toHom.functor ≫ Y.toCentralCat.toGrayCat.counit) : f.toHom.functor = g.toHom.functor :=
  (LinearGrayCat.extend_comp_counit_eq f.preservesGenerators).symm.trans
    ((congrArg LinearGrayCat.extend h).trans
      (LinearGrayCat.extend_comp_counit_eq g.preservesGenerators))

open IdentifiedMultifusion in
theorem bijective_toStrict_map_comp : Function.Bijective
    (fun f : X ⟶ Y => (toStrict.map f ≫ counitHom Y : toStrict.obj X ⟶ Y)) :=
  (adjunction.homEquiv X Y).symm.bijective

theorem image_tensor_ne (x x' : X.toCentralCat.toGrayCat.hom 0 0) :
    image (IdentifiedMultifusion.unitHom X) (X.toCentralCat.toGrayCat.tensor x x') ≠
      (IdentifiedMultifusion.toStrict.obj X).toCentralCat.toGrayCat.tensor
        (image (IdentifiedMultifusion.unitHom X) x) (image (IdentifiedMultifusion.unitHom X) x') :=
  fun h => absurd (show 1 = 2 from congrArg
    (fun w : X.toCentralCat.toGrayCat.Word 0 0 => w.letters.length) h) (by decide)

theorem not_isIso_unitHom (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    ¬ IsIso (IdentifiedMultifusion.unitHom X).toHom.functor := fun ⟨Ψ, _, h⟩ => by
  let D := X.toCentralCat.toGrayCat.resolution.left
  let y := Ψ.obj 0 0 (LinearGrayCat.of (D.unit 0))
  have h₁ : (IdentifiedMultifusion.unitHom X).toHom.functor.obj 0 0 y =
      LinearGrayCat.of (D.unit 0) := congrArg (fun Φ : D.resolution.left ⟶ D.resolution.left =>
      LinearGrayCat.Functor.obj Φ 0 0 (LinearGrayCat.of (D.unit 0))) h
  have h₂ : y = D.unit 0 := congrArg Sigma.fst h₁
  rw [h₂] at h₁
  exact absurd (show 0 = 1 from congrArg (fun w : D.Word 0 0 => w.letters.length)
    (((IdentifiedMultifusion.unitHom X).toHom.functor.obj_unit 0).symm.trans h₁)) (by decide)

open LinearGrayCat FurtherProofs in
theorem elt_unit_centre (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    Word.elt (Functor.LaxMonoidal.ε X.centre) =
      Cells.cell (Functor.LaxMonoidal.ε X.identification.centre) := by
  rw [Functor.LaxMonoidal.comp_ε]
  exact (Word.elt_comp _ _).trans ((congrArg (· * _) (Cells.cell_id _)).trans (one_mul _))

open LinearGrayCat FurtherProofs in
theorem elt_centreIso_unit (f : X ⟶ Y) :
    Word.elt ((f.toHom.functor.endMap 0).map (Functor.LaxMonoidal.ε X.centre)) *
        Word.elt (f.centreIso.hom.app (𝟙_ F)) =
      Cells.cell (Functor.LaxMonoidal.ε Y.identification.centre) := by
  have h := congrArg Word.elt f.isMonoidal.unit
  rw [Functor.LaxMonoidal.comp_ε, LinearGrayCat.Functor.endMap_ε, Category.assoc] at h
  exact (((Word.elt_comp _ _).trans ((congrArg₂ (· * ·) (Word.elt_eqToHom _)
    (Word.elt_comp _ _)).trans (one_mul _))).symm.trans h).trans (elt_unit_centre Y)

/-- The point of the 3-groupoid given by an identified multifusion 2-category. -/
def point (X : IdentifiedMultifusion.{w, u} (k := k) π) :
    (identificationSpace.{w, u} (k := k) π).obj (.op (.mk 0)) :=
  nerveEquiv.symm X

theorem point_bijective : Function.Bijective (point (k := k) (π := π)) :=
  nerveEquiv.symm.bijective

theorem isEmpty_obj_zero (hE : ¬ IsZero (𝟙_ E)) (hπ : IsZero (π.obj (𝟙_ E))) :
    IsEmpty ((identificationSpace.{w, u} (k := k) π).obj (.op (.mk 0))) :=
  ⟨fun x => (isEmpty_identification hE hπ).false
    (nerveEquiv (C := IdentifiedMultifusion.{w, u} (k := k) π) x).identification⟩

theorem mk_point_eq_iff : SSet.π₀.mk (point X) = SSet.π₀.mk (point Y) ↔
    Relation.EqvGen (fun X Y : IdentifiedMultifusion.{w, u} (k := k) π => Nonempty (X ⟶ Y))
      X Y := by
  rw [SSet.π₀.mk_eq_mk_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have key : ∀ x y : (identificationSpace.{w, u} (k := k) π).obj (.op (.mk 0)),
        Relation.EqvGen SSet.π₀Rel x y → Relation.EqvGen
          (fun X Y : IdentifiedMultifusion.{w, u} (k := k) π => Nonempty (X ⟶ Y))
          (nerveEquiv (C := IdentifiedMultifusion.{w, u} (k := k) π) x)
          (nerveEquiv (C := IdentifiedMultifusion.{w, u} (k := k) π) y) := fun x y h => by
      induction h with
      | rel _ _ h => exact .rel _ _ ⟨nerve.homEquiv h.some⟩
      | refl _ => exact .refl _
      | symm _ _ _ h => exact .symm _ _ h
      | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'
    exact key _ _ h
  · induction h with
    | rel _ _ h => exact .rel _ _ ⟨nerve.edgeMk h.some⟩
    | refl _ => exact .refl _
    | symm _ _ _ h => exact .symm _ _ h
    | trans _ _ _ _ _ h h' => exact .trans _ _ _ h h'

theorem areMonoidallyEquivalent_of_mk_point_eq (h : SSet.π₀.mk (point X) = SSet.π₀.mk (point Y)) :
    AreMonoidallyEquivalent k (X.toCentralCat.toGrayCat.monoidalBicategory 0)
      (Y.toCentralCat.toGrayCat.monoidalBicategory 0) := by
  rw [mk_point_eq_iff] at h
  induction h with
  | rel X Y h =>
    have hc (X : IdentifiedMultifusion.{w, u} (k := k) π) :=
      LinearGrayCat.Functor.areMonoidallyEquivalent 0 X.toCentralCat.toGrayCat.counit
        ((LinearGrayCat.resolution _).prop 0 0)
    exact FurtherTheory.areMonoidallyEquivalent_trans (areMonoidallyEquivalent_symm k (hc X))
      (FurtherTheory.areMonoidallyEquivalent_trans
        (h.some.toHom.functor.areMonoidallyEquivalent 0 h.some.isEquivalence) (hc Y))
  | refl _ => exact areMonoidallyEquivalent_refl k _
  | symm _ _ _ h => exact areMonoidallyEquivalent_symm k h
  | trans _ _ _ _ _ h h' => exact FurtherTheory.areMonoidallyEquivalent_trans h h'

/-- A 2-morphism of the 3-groupoid between two compatible monoidal equivalences: a monoidal
equivalence between them that agrees with their compatibilities. -/
structure TwoMorphism (f g : X ⟶ Y) where
  /-- The monoidal equivalence. -/
  toHomotopy : FurtherNotions.PathGray.Homotopy f.toHom.functor g.toHom.functor
  /-- It agrees with the compatibilities on central endomorphisms. -/
  central (i : Fin 1) (e : E) :
    (toHomotopy.endIso i ((X.toCentralCat.resolution.central.fn i).obj e)).hom ≫
      (g.toHom.compat.iso i).hom.app e = (f.toHom.compat.iso i).hom.app e
  /-- It agrees with those on Müger centres. -/
  centre (z : F) : (toHomotopy.endIso 0 (X.centre.obj z)).hom ≫ g.centreIso.hom.app z =
    f.centreIso.hom.app z

theorem map_eq_map_of_twoMorphism {f g : X ⟶ Y} (θ : TwoMorphism f g) {H : Type*} [Groupoid H]
    (P : IdentifiedMultifusion.{w, u} (k := k) π ⥤ H) : P.map f = P.map g := by
  have h := θ.toHomotopy.map_eq_map (f := IdentifiedMultifusion.toStrict.map f)
    (g := IdentifiedMultifusion.toStrict.map g) θ.central θ.centre
    (StrictIdentified.toIdentified ⋙ P)
  have hn (f : X ⟶ Y) := congrArg P.map (IdentifiedMultifusion.unit.naturality f)
  simp only [Functor.map_comp] at hn
  exact (cancel_mono (P.map (IdentifiedMultifusion.unit.app Y))).1
    ((hn f).trans ((congrArg (P.map _ ≫ ·) h).trans (hn g).symm))

end Equivalences

section Graded

variable (L : Type) [Field L] [IsAlgClosed L] (G : Type) [Group G]

theorem isMultifusion_gray [Finite G] : (GradedPaths.gray L G).IsMultifusion :=
  GradedString.isMultifusion_gray L G

omit [IsAlgClosed L] in
theorem not_isMultifusion_gray_zeroOne : ¬ (GradedPaths.gray L (ZMod 2)).IsMultifusion := fun h =>
  GradedPaths.not_hasDuals (m := (0 : ZMod 2)) (by decide) h.hasDuals

omit [IsAlgClosed L] in
theorem not_isMultifusion_gray_integers :
    ¬ (GradedPaths.gray L (Multiplicative ℤ)).IsMultifusion := fun h =>
  GradedPaths.not_isFiniteSemisimpleTwoCategory h.isFiniteSemisimpleTwoCategory

/-- 2-vector spaces, identified with the identity of the endomorphisms of their unit. -/
noncomputable def vecIdentification : Identification.{0, 0} (k := L)
    (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))
    ⟨GradedPaths.gray L PUnit.{1}, GradedPaths.unitCentral L PUnit.{1}⟩ where
  isMultifusion := GradedString.isMultifusion_gray L PUnit.{1}
  isEquivalence_lift := GradedPaths.isEquivalence_lift
  centre := 𝟭 _
  centreBraided := (inferInstance : (𝟭 (GradedPaths.UnitEnd L PUnit.{1})).Braided)
  centre_linear := ⟨inferInstanceAs (𝟭 (GradedPaths.UnitEnd L PUnit.{1})).Additive,
    inferInstanceAs ((𝟭 (GradedPaths.UnitEnd L PUnit.{1})).Linear L),
    inferInstanceAs (𝟭 (GradedPaths.UnitEnd L PUnit.{1})).Full,
    inferInstanceAs (𝟭 (GradedPaths.UnitEnd L PUnit.{1})).Faithful⟩
  essImage_centre := by
    ext z
    exact ⟨fun _ y _ => GradedPaths.braiding_comp_braiding z y, fun _ => ⟨z, ⟨Iso.refl z⟩⟩⟩
  square := (Functor.leftUnitor (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))).symm
  square_isMonoidal := (inferInstance :
    NatTrans.IsMonoidal (Functor.leftUnitor (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))).inv)

open GradedPaths in
omit [IsAlgClosed L] in
theorem exists_sends {M : Type} [Monoid M] (z : UnitEnd L M) {q : Path M}
    (hq : q ∈ (z : unitSpace L M ⟶ unitSpace L M).paths) :
    ∃ e : 𝟙_ (UnitEnd L M) ⟶ z, Sends (X := unitSpace L M) (Y := unitSpace L M) e ([], []) q := by
  classical
  refine ⟨(⟨fun x y => if x = ([], []) ∧ y = q then 1 else 0, fun x y h => ?_⟩ :
    Cell (𝟙 (unitSpace L M)) (z : unitSpace L M ⟶ unitSpace L M)), fun y => ?_⟩
  · obtain ⟨rfl, rfl⟩ := (ite_ne_right_iff.1 h).1
    exact ⟨mem_id.2 ⟨Finset.mem_singleton_self _, rfl⟩, hq, (fst_eq_nil hq).symm,
      (tip_eq_nil hq).symm⟩
  · exact if_congr ⟨fun h => h.2.symm, fun h => ⟨rfl, h.symm⟩⟩ rfl rfl

open GradedPaths in
omit [IsAlgClosed L] in
theorem eq_of_centre_eq (X Y : Identification.{0, 0} (k := L) (𝟭 (UnitEnd L PUnit.{1}))
    ⟨gray L PUnit.{1}, unitCentral L PUnit.{1}⟩) (h : X.centre = Y.centre)
    (h' : HEq X.centreBraided Y.centreBraided) : X = Y := by
  obtain ⟨_, _, F, _, _, s, hs⟩ := X
  obtain ⟨_, _, F', _, _, t, ht⟩ := Y
  dsimp only at h h'
  subst h
  obtain rfl := eq_of_heq h'
  congr 1
  have h₁ : s.hom.app (𝟙_ _) = t.hom.app (𝟙_ _) :=
    (cancel_epi (Functor.LaxMonoidal.ε ((unitCentral L PUnit.{1}).fn 0))).1
      (hs.unit.trans ht.unit.symm)
  refine Iso.ext (NatTrans.ext (funext fun z => ?_))
  refine cell_ext_mem (X := unitSpace L PUnit.{1}) (Y := unitSpace L PUnit.{1}) fun q hq y _ => ?_
  obtain ⟨e, he⟩ := exists_sends L z hq
  have h₂ : e ≫ s.hom.app z = e ≫ t.hom.app z :=
    (s.hom.naturality e).trans ((congrArg (· ≫ _) h₁).trans (t.hom.naturality e).symm)
  exact (mat_comp_of_sends he _ _).symm.trans ((congrArg (fun c => mat
    (X := unitSpace L PUnit.{1}) (Y := unitSpace L PUnit.{1}) c ([], []) y) h₂).trans
      (mat_comp_of_sends he _ _))

omit [IsAlgClosed L] in
theorem isEmpty_identification_unitCentral (χ : G →* Lˣ) (hχ : χ ≠ 1) :
    IsEmpty (Identification.{0, 0} (k := L) (𝟭 (GradedPaths.UnitEnd L G))
      ⟨GradedPaths.gray L G, GradedPaths.unitCentral L G⟩) :=
  ⟨fun X => GradedPaths.not_isEquivalence_lift_unitCentral χ hχ X.isEquivalence_lift⟩

omit [IsAlgClosed L] in
theorem not_full_forget (χ : G →* Lˣ) (hχ : χ ≠ 1) : ¬ (GradedString.forget L G).Full :=
  GradedPaths.not_full_forget χ hχ

/-- 2-vector spaces as an identified multifusion 2-category. -/
noncomputable abbrev vec :
    IdentifiedMultifusion.{0, 0} (k := L) (𝟭 (GradedPaths.UnitEnd L PUnit.{1})) :=
  .mk _ (vecIdentification L)

/-- Relabelling the steps of paths, as an equivalence of identified 2-vector spaces. -/
noncomputable def relabel (σ : ℕ ↪ ℕ) : StrictIdentified.Hom (vec L) (vec L) where
  toHom := GradedPaths.relabelHom L PUnit.{1} σ
  isEquivalence :=
    ⟨fun X Y => GradedPaths.isEquivalence_relabFunctor σ X Y, fun Y => ⟨Y, ⟨.id Y⟩⟩⟩
  centreIso := GradedPaths.relabelEndIso L PUnit.{1} σ 0
  isMonoidal := GradedPaths.isMonoidal_relabelEndIso σ 0
  square := fun _ => (congrArg (· ≫ _)
    (((GradedPaths.relabelGray L PUnit.{1} σ).endMap 0).map_id _)).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm)

theorem exists_hom_not_isIso :
    ∃ (X Y : IdentifiedMultifusion.{0, 0} (k := L) (𝟭 (GradedPaths.UnitEnd L PUnit.{1})))
      (f : X ⟶ Y), ¬ IsIso f.toHom.functor :=
  ⟨vec L, _, IdentifiedMultifusion.unitHom (vec L), not_isIso_unitHom (vec L)⟩

theorem exists_obj_tensor_ne :
    ∃ (X Y : IdentifiedMultifusion.{0, 0} (k := L) (𝟭 (GradedPaths.UnitEnd L PUnit.{1})))
      (f : X ⟶ Y) (x x' : X.toCentralCat.toGrayCat.hom 0 0),
      (f.toHom.functor.obj 0 0 (LinearGrayCat.of (X.toCentralCat.toGrayCat.tensor x x'))).1 ≠
        Y.toCentralCat.toGrayCat.tensor (f.toHom.functor.obj 0 0 (LinearGrayCat.of x)).1
          (f.toHom.functor.obj 0 0 (LinearGrayCat.of x')).1 :=
  ⟨vec L, _, IdentifiedMultifusion.unitHom (vec L), (vec L).toCentralCat.toGrayCat.unit 0,
    (vec L).toCentralCat.toGrayCat.unit 0, image_tensor_ne _ _⟩

theorem exists_edge_ne : ∃ (x : (identificationSpace.{0, 0} (k := L)
    (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))).obj (.op (.mk 0))) (e e' : SSet.Edge x x), e ≠ e' := by
  let σ : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  let f : vec L ⟶ vec L := StrictIdentified.toWeak (relabel L σ)
  refine ⟨point (vec L), nerve.edgeMk f, nerve.edgeMk (𝟙 (vec L)), fun h => ?_⟩
  have h' : f = 𝟙 (vec L) := (nerve.homEquiv_edgeMk _).symm.trans
    ((congrArg nerve.homEquiv h).trans (nerve.homEquiv_edgeMk _))
  have h'' : relabel L σ = StrictIdentified.Hom.id (vec L) :=
    StrictIdentified.toIdentified.map_injective (h'.trans
      (StrictIdentified.toIdentified.map_id (vec L)).symm)
  exact GradedPaths.relabelGray_ne_id (σ := σ) (n := 0) (Nat.succ_ne_zero 0)
    (congrArg (fun t : StrictIdentified.Hom (vec L) (vec L) => t.toHom.functor) h'')

theorem exists_edge_not_invertible : ∃ (x y : (identificationSpace.{0, 0} (k := L)
    (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))).obj (.op (.mk 0))) (e : SSet.Edge x y),
    ∀ e' : SSet.Edge y x,
      IsEmpty (e.CompStruct e' (.id x)) ∨ IsEmpty (e'.CompStruct e (.id y)) := by
  refine ⟨point (vec L), _, nerve.edgeMk (IdentifiedMultifusion.unitHom (vec L)), fun e' => ?_⟩
  by_contra! h
  obtain ⟨⟨c⟩, ⟨c'⟩⟩ := h
  have h := (congrArg (· ≫ nerve.homEquiv e') (nerve.homEquiv_edgeMk _).symm).trans
    ((nerve.homEquiv_comp c).trans (nerve.homEquiv_id _))
  have h' := (congrArg (nerve.homEquiv e' ≫ ·) (nerve.homEquiv_edgeMk _).symm).trans
    ((nerve.homEquiv_comp c').trans (nerve.homEquiv_id _))
  exact not_isIso_unitHom (vec L) ⟨_, congrArg (fun t => t.toHom.functor) h,
    congrArg (fun t => t.toHom.functor) h'⟩

variable {L G} [Finite G]

open GradedPaths GradedString LinearGrayCat FurtherProofs in
theorem character_eq_of_hom (χ : G →* Lˣ) {h h' : G} (f : vertex L h ⟶ vertex L h')
    (hf : f.toHom = 𝟙 (graded L G).resolution) : χ h = χ h' := by
  let e := characterAction (k := L) χ
  have h₁ : Word.elt (f.centreIso.hom.app (𝟙_ (UnitEnd L G))) = 1 := by
    have h₁ := elt_centreIso_unit f
    obtain ⟨Φ, _, _, c, hc, hs⟩ := f
    dsimp only at hf
    subst hf
    exact (one_mul _).symm.trans ((congrArg (· * _) ((elt_unit_centre (vertex L h)).trans
      (Cells.cell_id (𝟙_ (UnitEnd L G))))).symm.trans (h₁.trans (Cells.cell_id (𝟙_ (UnitEnd L G)))))
  have h₂ : e.ρ h = e.ρ h' := by
    refine (square_app L h e).symm.trans (Eq.trans ?_ (square_app L h' e))
    have h₂ := congrArg Word.elt (f.square e)
    obtain ⟨Φ, _, _, c, hc, hs⟩ := f
    dsimp only at hf
    subst hf
    refine Cells.cell_injective ((mul_one _).symm.trans ((congrArg (_ * ·) h₁.symm).trans
      ((Word.elt_comp _ _).symm.trans (h₂.trans ((Word.elt_comp _ _).trans
        ((congrArg (· * _) (Cells.cell_id _)).trans (one_mul _)))))))
  exact Units.ext <| (mat_characterAction L χ h).symm.trans <| (congrArg (fun t =>
    mat (X := unitSpace L G) (Y := unitSpace L G) t ([], []) ([], [])) h₂).trans
      (mat_characterAction L χ h')

open GradedPaths GradedString in
theorem exists_ne_mk_eq (χ : G →* Lˣ) {z : G} (hz : ∀ g, z * g = g * z) (hχ : χ z ≠ 1) :
    ∃ x y : (identificationSpace.{0, 0} (k := L) (forget L G)).obj (.op (.mk 0)),
      x ≠ y ∧ SSet.π₀.mk x = SSet.π₀.mk y := by
  refine ⟨point (vertex L (1 * z)), point (vertex L 1), fun e => hχ (Units.ext ?_),
    mk_point_eq_iff.2 (.rel _ _ ⟨StrictIdentified.toWeak (shift L z hz 1)⟩)⟩
  have e' := Sigma.mk.inj_iff.1 (point_bijective.1 e)
  have h := congrArg (fun X : Identification.{0, 0} (forget L G) (graded L G) =>
    mat (X := unitSpace L G) (Y := unitSpace L G) (X.square.hom.app (characterAction χ))
      ([], []) ([], [])) (eq_of_heq e'.2)
  dsimp only at h
  rw [square_app, square_app] at h
  have h' := (mat_characterAction L χ _).symm.trans (h.trans (mat_characterAction L χ _))
  simpa using h'

end Graded

section Zero

theorem isMultifusion_zeroGrayCat : (ZeroModel.grayCat k).IsMultifusion where
  isFiniteSemisimpleTwoCategory :=
    ShortProofs.HigherFusion.ZeroModel.isFiniteSemisimpleTwoCategory k
  hasDuals := ZeroModel.hasDuals k

/-- The zero 2-category, identified with the identity of the zero category. -/
noncomputable def zeroIdentification :
    Identification (𝟭 (ZeroModel.UnitEnd k)) (ZeroModel.central k) where
  isMultifusion := isMultifusion_zeroGrayCat k
  isEquivalence_lift := ZeroModel.isEquivalence_lift k
  centre := 𝟭 (ZeroModel.UnitEnd k)
  centre_linear := ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩
  essImage_centre := by
    ext z
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨z, ⟨Iso.refl z⟩⟩⟩
  square := NatIso.ofComponents (fun e => eqToIso (Subsingleton.elim _ _))
    fun _ => Subsingleton.elim _ _
  square_isMonoidal := ⟨Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

theorem exists_isZero_unit : ∃ X : IdentifiedMultifusion.{1, 0} (k := k) (𝟭 (ZeroModel.UnitEnd k)),
    IsZero (𝟙_ (X.toCentralCat.toGrayCat.EndUnit 0)) :=
  ⟨.mk _ (zeroIdentification k), ZeroModel.isZero_hom k _⟩

theorem isWeakEquivalence_from_zero : HigherCat.IsWeakEquivalence
    (SSet.stdSimplex.isTerminalObj₀.from
      (identificationSpace.{1, 0} (k := k) (𝟭 (ZeroModel.UnitEnd k)))) :=
  ComplementaryLemmas.ZeroTwoCategory.isWeakEquivalence_from_nerve (zeroIdentification k)

end Zero

section Kan

/-- In a category whose nerve is a Kan complex every morphism is invertible. -/
theorem exists_inverse_of_kanComplex_nerve {C : Type*} [Category* C] [SSet.KanComplex (nerve C)]
    {X Y : C} (f : X ⟶ Y) : ∃ g : Y ⟶ X, f ≫ g = 𝟙 X ∧ g ≫ f = 𝟙 Y := by
  obtain ⟨a, b, ⟨c⟩, ⟨c'⟩⟩ := InfinityCat.isInvertibleEdge_of_kanComplex (nerve.edgeMk f)
  have h : f ≫ nerve.homEquiv a = 𝟙 X := (congrArg (· ≫ _) (nerve.homEquiv_edgeMk f).symm).trans
    ((nerve.homEquiv_comp c).trans (nerve.homEquiv_id _))
  have h' : nerve.homEquiv b ≫ f = 𝟙 Y := (congrArg (_ ≫ ·) (nerve.homEquiv_edgeMk f).symm).trans
    ((nerve.homEquiv_comp c').trans (nerve.homEquiv_id _))
  have hab : nerve.homEquiv b = nerve.homEquiv a :=
    (Category.comp_id _).symm.trans ((congrArg (_ ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h').trans (Category.id_comp _))))
  exact ⟨_, h, hab ▸ h'⟩

/-- The 3-groupoid is not fibrant: an equivalence need not have a strict inverse. -/
theorem not_kanComplex_identificationSpace (L : Type) [Field L] [IsAlgClosed L] :
    ¬ SSet.KanComplex (identificationSpace.{0, 0} (k := L)
      (𝟭 (GradedPaths.UnitEnd L PUnit.{1}))) := fun hK => by
  have : SSet.KanComplex (nerve (IdentifiedMultifusion.{0, 0} (k := L)
    (𝟭 (GradedPaths.UnitEnd L PUnit.{1})))) := hK
  obtain ⟨g, h, h'⟩ := exists_inverse_of_kanComplex_nerve
    (C := IdentifiedMultifusion.{0, 0} (k := L) (𝟭 (GradedPaths.UnitEnd L PUnit.{1})))
    (X := vec L) (IdentifiedMultifusion.unitHom (vec L))
  exact not_isIso_unitHom (vec L) ⟨_, congrArg (fun t => t.toHom.functor) h,
    congrArg (fun t => t.toHom.functor) h'⟩

end Kan

end HigherFusion.MultifusionSanity
