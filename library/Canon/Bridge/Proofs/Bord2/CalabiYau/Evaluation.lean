/-
Evaluations at a Calabi–Yau object in the two encodings.
-/
import Canon.Bridge.Proofs.Bord2.CalabiYau.ChangeData
import Canon.Bridge.Proofs.Bord2.CalabiYau.Image
import Canon.Bridge.Proofs.Bord2.CalabiYau.Objects
import Canon.Bridge.Proofs.Bord2.CalabiYau.Squares
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Homomorphism
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Modification
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauValue
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomBicategory
import Canon.Lemmas.Bicategory.CalabiYauImageUnique
import Canon.Other.Proofs.Lemmas.Category.Bicategory.Biequivalence.Composite
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EvaluationAt

/-!
# Evaluation at a Calabi–Yau object in the two encodings

Let `P` be a Calabi–Yau object of a bundled symmetric monoidal bicategory `B` and `C` a second
one. An evaluation at `P` of the unbundled homomorphisms that is a biequivalence gives a
homomorphism from the bundled homomorphisms to the Calabi–Yau objects of `C` which is an
equivalence, takes a homomorphism to an image of `P`, and takes transformations and modifications
to their components at the object of `P`.

## Main results

* `Canon.Bridge.exists_equivalence_calabiYau_of_isEvaluationAt`: the comparison of evaluations.
* `Canon.Bridge.exists_equivalence_calabiYau_of_unique`: the same for every Calabi–Yau object on
  an object whose Serre automorphism has one trivialisation.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Canon.Bridge

variable {B : SymMonBicat.{w₁, v₁, u₁}} {C : SymMonBicat.{w₂, v₂, u₂}}

attribute [local instance] symMon

variable (P : B.CalabiYauObject) (Z : Bicategory.SymmetricMonoidalHomomorphism B C)

/-- The image of the object of `P`, with the images of its duality data and trivialisation. -/
def imageObject (h : IsFullyDualizableObject ((Hom.hom Z).obj P.dual.pair.left)) :
    C.CalabiYauObject :=
  ⟨toAdjointDualPair ((Hom.hom Z).imageSerreData (toSerreData B P.dual)),
    (isFullyDualizableObject_iff C _).2 h,
    (Hom.hom Z).imageSerreIso (toSerreData B P.dual) ≪≫ Z.map₂Iso P.triv ≪≫ Z.mapId _⟩

/-- The value at a Calabi–Yau object is an image of it. -/
theorem isCalabiYauImage_calabiYauValue : Z.IsCalabiYauImage P (Z.calabiYauValue P) :=
  ⟨_, _, (Z.calabiYauValue P).dual.pair.cuspLeft, (Z.calabiYauValue P).dual.pair.cuspRight, _,
    (Z.calabiYauValue P).dual.adj, (Z.calabiYauValue P).fullyDualizable, Z.mapEvSquare _, _,
    Z.mateEquiv_mapEvSquare P.dual.adj, rfl⟩

variable (h : IsFullyDualizableObject ((Hom.hom Z).obj P.dual.pair.left))

/-- The image object is an image of `P` in the sense of the bundled structures. -/
theorem isCalabiYauImage_imageObject : Z.IsCalabiYauImage P (imageObject P Z h) := by
  let d := toSerreData B P.dual
  let T := (Hom.hom Z).toSymmetricMonoidalHomomorphismData
  refine ⟨T.imageEv d.ev, T.imageCoev d.coev,
    (toAdjointDualPair (T.imageSerreData d)).pair.cuspLeft,
    (toAdjointDualPair (T.imageSerreData d)).pair.cuspRight, T.imageCoev d.evRight,
    (T.imageSerreData d).adj, (isFullyDualizableObject_iff C _).2 h,
    (T.imageEvSquare d.ev).symm, (T.imageCoevSquare d.evRight).symm,
    imageSquares_mate (T.tensorComparison _ _) T.unitComparison (T.mapAdjunction d.adj), ?_⟩
  have e := serreSquarePasting_eq Z.toSyllepticMonoidalHomomorphismData d
  exact congrArg (fun t => ({ imageObject P Z h with
      triv := t ≪≫ Z.map₂Iso P.triv ≪≫ Z.mapId _ } : C.CalabiYauObject))
    (((congrArg Iso.symm e).trans (Iso.symm_symm_eq _)).symm)

/-- The identity from the value with transported trivialisation to the image object is
compatible. -/
theorem isCompatible_imageObject :
    (toCalabiYauObj ⟨_, h, (Hom.hom Z).trivialisationImage (d := toSerreData B P.dual) h
      P.triv⟩).IsCompatible (imageObject P Z h) (𝟙 _) := by
  refine (isCompatible_iff_exists_evalLift (X := toCalabiYauObj _) (Y := imageObject P Z h)
    (Bicategory.IsEquivalence.id _)).2 ⟨(Hom.hom Z).changeLift (toSerreData B P.dual) h, ?_⟩
  have e := isCompatible_isoOfIdSides
    (serreSquare ((Hom.hom Z).changeLift (toSerreData B P.dual) h)).symm
    ((Hom.hom Z).imageSerreIso (toSerreData B P.dual) ≪≫ Z.map₂Iso P.triv ≪≫ Z.mapId _)
  unfold SymmetricMonoidalHomomorphism.trivialisationImage
    SymmetricMonoidalHomomorphism.serreComparison
  show BicatSquare.IsCompatible _ _ ((BicatSquare.isoOfIdSides _ ≪≫ _) ≪≫ _ ≪≫ _) _
  rw [Iso.trans_assoc]
  exact e

/-- In a hom category of Calabi–Yau objects, an invertible 2-cell between given 1-cells is one
between 1-morphisms with those underlying 1-cells. -/
theorem exists_heq_of_iso {X X' : CalabiYauObject C.carrier} {a a' : C.carrier} (hX : X.obj = a)
    (hX' : X'.obj = a') {f g : X ⟶ X'} {u v : a ⟶ a'} (hf : HEq f.map u) (hg : HEq g.map v)
    (η : u ≅ v) : ∃ α : f ⟶ g, HEq α.hom η.hom := by
  subst hX hX'
  cases hf
  cases hg
  exact ⟨η, HEq.rfl⟩

/-- An isomorphism of 1-morphisms of Calabi–Yau objects is one of the underlying 1-cells. -/
theorem nonempty_iso_of_iso {X X' : CalabiYauObject C.carrier} {a a' : C.carrier} (hX : X.obj = a)
    (hX' : X'.obj = a') {f g : X ⟶ X'} {u v : a ⟶ a'} (hf : HEq f.map u) (hg : HEq g.map v)
    (α : f ≅ g) : Nonempty (u ≅ v) := by
  subst hX hX'
  cases hf
  cases hg
  exact ⟨α.hom⟩

variable {F : Canon.SymmetricMonoidalHomomorphism B.carrier C.carrier ⥤ᵖ CalabiYauObject C.carrier}

include P in
/-- A biequivalence that is an evaluation at `P` on unbundled homomorphisms gives an equivalence
from bundled homomorphisms to Calabi–Yau objects which is an evaluation at `P`. -/
theorem exists_equivalence_calabiYau_of_isEvaluationAt
    (hE : IsEvaluationAt (d := toSerreData B P.dual) P.triv F) (hF : IsBiequivalence F) :
    ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism B C ⥤ᵖ C.CalabiYauObject,
      Φ.IsEquivalence ∧
        (∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
          Φ.obj Z = Z.calabiYauValue P) ∧
        (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
          (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
          HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
        (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
          {θ θ' : Bicategory.SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
          HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
        (∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
          HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
        ∀ {Z Z' Z'' : Bicategory.SymmetricMonoidalHomomorphism B C} (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
          HEq (Φ.mapComp θ θ').hom.hom
            (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) := by
  let x := P.dual.pair.left
  let d := toSerreData B P.dual
  have hx : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
      IsFullyDualizableObject ((Hom.hom Z).obj x) := fun Z => (hE.obj_eq (Hom.hom Z)).fst
  let value : Bicategory.SymmetricMonoidalHomomorphism B C → CalabiYauObject C.carrier :=
    fun Z => ⟨_, hx Z, (Hom.hom Z).trivialisationImage (d := d) (hx Z) P.triv⟩
  have hobj : ∀ Z, F.obj (Hom.hom Z) = value Z := fun Z => (hE.obj_eq (Hom.hom Z)).snd
  have hinv : ∀ Z, (imageObject P Z (hx Z)).IsCompatible (toCalabiYauObj (value Z)) (𝟙 _) :=
    fun Z => (isCompatible_imageObject P Z (hx Z)).of_inverse (λ_ _).symm (λ_ _)
  have hcompat : ∀ {Z Z'} (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
      Bicategory.IsEquivalence (θ.app x) ∧
        (imageObject P Z (hx Z)).IsCompatible (imageObject P Z' (hx Z')) (θ.app x) :=
    fun {Z Z'} θ => by
    have he := (Hom.trans θ).isInternalEquivalence_app d.toDualData
    have hc := (isCompatible_toCalabiYauObj_iff (X := value Z) (Y := value Z') he).2
      ((Hom.trans θ).isCompatible_app d (hx Z) (hx Z') P.triv)
    exact ⟨he, ((hinv Z).comp (hc.comp (isCompatible_imageObject P Z' (hx Z')))).of_iso he
      (λ_ _ ≪≫ ρ_ _)⟩
  have hto : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C, (imageObject P Z (hx Z)).IsCompatible (Z.calabiYauValue P) (𝟙 _) := fun Z =>
    ((isCalabiYauImage_imageObject P Z (hx Z)).exists_isCompatible
      (isCalabiYauImage_calabiYauValue P Z)).2
  have hfrom : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C, (Z.calabiYauValue P).IsCompatible (imageObject P Z (hx Z)) (𝟙 _) := fun Z =>
    ((isCalabiYauImage_calabiYauValue P Z).exists_isCompatible
      (isCalabiYauImage_imageObject P Z (hx Z))).2
  have hid : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C, Bicategory.IsEquivalence (𝟙 ((Hom.hom Z).obj x)) := fun Z =>
    Bicategory.IsEquivalence.id _
  have hout : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C, (Z.calabiYauValue P).IsCompatible (toCalabiYauObj (value Z)) (𝟙 _) := fun Z =>
    ((hfrom Z).comp (hinv Z)).of_iso (hid Z) (λ_ _)
  have hback : ∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C, (toCalabiYauObj (value Z)).IsCompatible
      (Z.calabiYauValue P) (𝟙 _) := fun Z =>
    ((isCompatible_imageObject P Z (hx Z)).comp (hto Z)).of_iso (hid Z) (λ_ _)
  have hvalue : ∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C} (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
      (Z.calabiYauValue P).IsCompatible (Z'.calabiYauValue P) (θ.app x) := fun {Z Z'} θ =>
    ((hfrom Z).comp ((hcompat θ).2.comp (hto Z'))).of_iso (hcompat θ).1 (λ_ _ ≪≫ ρ_ _)
  let Φ : Bicategory.SymmetricMonoidalHomomorphism B C ⥤ᵖ C.CalabiYauObject :=
    { obj := fun Z => Z.calabiYauValue P
      map := fun θ =>
        ⟨θ.app x, (isEquivalence_iff_exists_equivalence _).1 (hcompat θ).1, hvalue θ⟩
      map₂ := fun {Z Z' θ θ'} m =>
        @asIso _ _ _ _ (m.app x) ((Hom.modEquiv m).isIso_app d)
      map₂_id := fun _ => Iso.ext rfl
      map₂_comp := fun _ _ => Iso.ext rfl
      mapId := fun _ => calabiYauIsoMk (Iso.refl _)
      mapComp := fun _ _ => calabiYauIsoMk (Iso.refl _)
      map₂_whisker_left := fun {_ _ _} θ {_ _} m => Iso.ext (by
        change θ.app x ◁ m.app x = 𝟙 _ ≫ θ.app x ◁ m.app x ≫ 𝟙 _
        simp)
      map₂_whisker_right := fun {_ _ _ _ _} m θ => Iso.ext (by
        change m.app x ▷ θ.app x = 𝟙 _ ≫ m.app x ▷ θ.app x ≫ 𝟙 _
        simp)
      map₂_associator := fun {_ _ _ _} θ θ' θ'' => Iso.ext (by
        change (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ''.app x ≫
          (α_ (θ.app x) (θ'.app x) (θ''.app x)).hom ≫ θ.app x ◁ 𝟙 _ ≫ 𝟙 _
        simp)
      map₂_left_unitor := fun θ => Iso.ext (by
        change (λ_ (θ.app x)).hom = 𝟙 _ ≫ 𝟙 _ ▷ θ.app x ≫ (λ_ (θ.app x)).hom
        simp)
      map₂_right_unitor := fun θ => Iso.ext (by
        change (ρ_ (θ.app x)).hom = 𝟙 _ ≫ θ.app x ◁ 𝟙 _ ≫ (ρ_ (θ.app x)).hom
        simp) }
  refine ⟨Φ, isEquivalence_of_isBiequivalence ⟨fun Y => ?_, fun Z Z' => ?_⟩,
    fun _ => rfl, fun θ => HEq.rfl, fun m => HEq.rfl, fun _ => HEq.rfl, fun _ _ => HEq.rfl⟩
  · obtain ⟨T, hT⟩ := (hF.comp (isBiequivalence_toCalabiYau C)).essSurj Y
    refine ⟨Hom.ofHom T, ?_⟩
    obtain ⟨f, g, ⟨η⟩, ⟨ε⟩⟩ : AreEquivalentObjects (toCalabiYauObj (value (Hom.ofHom T))) Y := by
      rw [← hobj, Hom.hom_ofHom]
      exact hT
    let i : Φ.obj (Hom.ofHom T) ⟶ toCalabiYauObj (value (Hom.ofHom T)) :=
      ⟨𝟙 _, ⟨Bicategory.Equivalence.id _, rfl⟩, hout _⟩
    let j : toCalabiYauObj (value (Hom.ofHom T)) ⟶ Φ.obj (Hom.ofHom T) :=
      ⟨𝟙 _, ⟨Bicategory.Equivalence.id _, rfl⟩, hback _⟩
    exact ⟨i ≫ f, g ≫ j,
      ⟨((WeakInverse.mk (calabiYauIsoMk (f := 𝟙 _) (g := i ≫ j) (λ_ _).symm)
        (calabiYauIsoMk (f := j ≫ i) (g := 𝟙 _) (λ_ _))).comp (WeakInverse.mk η ε)).unit⟩,
      ⟨((WeakInverse.mk (calabiYauIsoMk (f := 𝟙 _) (g := i ≫ j) (λ_ _).symm)
        (calabiYauIsoMk (f := j ≫ i) (g := 𝟙 _) (λ_ _))).comp (WeakInverse.mk η ε)).counit⟩⟩
  · have hmap := fun θ : Z ⟶ Z' => hE.map_eq (Hom.trans θ)
    have hX := congrArg CalabiYauObject.obj (hobj Z)
    have hX' := congrArg CalabiYauObject.obj (hobj Z')
    have := hF.isEquivalence_mapFunctor (Hom.hom Z) (Hom.hom Z')
    refine { faithful := ⟨fun {θ θ' m n} e => ?_⟩, full := ⟨fun {θ θ'} η => ?_⟩,
             essSurj := ⟨fun g => ?_⟩ }
    · refine Hom.modEquiv.injective ((F.mapFunctor (Hom.hom Z) (Hom.hom Z')).map_injective
        (Iso.ext (eq_of_heq ((hE.map₂_eq _).trans (HEq.trans ?_ (hE.map₂_eq _).symm)))))
      exact heq_of_eq (congrArg Iso.hom e)
    · obtain ⟨α, hα⟩ := exists_heq_of_iso hX hX' (hmap θ) (hmap θ') η
      obtain ⟨μ, hμ⟩ := (F.mapFunctor (Hom.hom Z) (Hom.hom Z')).map_surjective α
      refine ⟨Hom.modEquiv.symm μ, Iso.ext ?_⟩
      exact eq_of_heq ((hE.map₂_eq μ).symm.trans
        ((heq_of_eq (congrArg Iso.hom hμ)).trans hα))
    · have hg := (isEquivalence_iff_exists_equivalence g.1).2 g.2.1
      have hc : CalabiYauObject.IsCompatible (value Z) (value Z') g.1 :=
        (isCompatible_toCalabiYauObj_iff (X := value Z) (Y := value Z') hg).1
          (((hback Z).comp (g.2.2.comp (hout Z'))).of_iso hg
            (λ_ _ ≪≫ ρ_ _))
      obtain ⟨g', hg'⟩ : ∃ g' : F.obj (Hom.hom Z) ⟶ F.obj (Hom.hom Z'), HEq g'.map g.1 := by
        rw [hobj Z, hobj Z']
        exact ⟨⟨g.1, hg, hc⟩, HEq.rfl⟩
      obtain ⟨θ, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage
        (F := F.mapFunctor (Hom.hom Z) (Hom.hom Z')) g'
      obtain ⟨i⟩ := nonempty_iso_of_iso hX hX' (hE.map_eq θ) hg' e
      exact ⟨Hom.ofTrans θ, ⟨calabiYauIsoMk i⟩⟩

omit P Z in
/-- An object with one trivialisation of the Serre automorphism of some duality data has one for
all duality data: a Calabi–Yau object on it is determined by its duality data. -/
theorem eq_of_dual_eq {x : B.carrier} {d : SerreData x}
    (hu : Subsingleton (serreAutomorphism d ≅ 𝟙 x))
    {P P' : B.CalabiYauObject} (hP : P.dual.pair.left = x) (h : P'.dual = P.dual) : P' = P := by
  obtain ⟨D, hfd, t⟩ := P
  obtain ⟨D', hfd', t'⟩ := P'
  obtain rfl : D' = D := h
  obtain rfl : D'.pair.left = x := hP
  let Q : (D'.serre ≅ 𝟙 D'.pair.left) → B.CalabiYauObject := fun s => ⟨D', hfd, s⟩
  have key : ∀ s, ∃ s₀, SymMonBicat.CalabiYauObject.IsCompatible (Q s)
      ⟨toAdjointDualPair d, hfd, s₀⟩ (𝟙 D'.pair.left) := fun s =>
    ((Q s).existsUnique_triv_isCompatible (toAdjointDualPair d) hfd
      (Bicategory.IsEquivalence.id _)).exists
  obtain ⟨s₀, hs⟩ := key t
  obtain ⟨s₀', hs'⟩ := key t'
  obtain rfl : s₀' = s₀ := hu.elim _ _
  let Q₀ : B.CalabiYauObject := ⟨toAdjointDualPair d, hfd, s₀'⟩
  exact congrArg Q ((Q₀.existsUnique_triv_isCompatible D' hfd
    (Bicategory.IsEquivalence.id _)).unique (hs'.of_inverse (λ_ _).symm (λ_ _))
      (hs.of_inverse (λ_ _).symm (λ_ _)))

omit P Z in
/-- A biequivalence that is an evaluation at some trivialisation, on an object with only one
trivialisation, gives for every Calabi–Yau object on that object an equivalence which is an
evaluation at it. -/
theorem exists_equivalence_calabiYau_of_unique {x : B.carrier} {d : SerreData x}
    (hu : Subsingleton (serreAutomorphism d ≅ 𝟙 x)) {t : serreAutomorphism d ≅ 𝟙 x}
    (hE : IsEvaluationAt t F) (hF : IsBiequivalence F) (P : B.CalabiYauObject)
    (hP : P.dual.pair.left = x) :
    ∃ Φ : Bicategory.SymmetricMonoidalHomomorphism B C ⥤ᵖ C.CalabiYauObject,
      Φ.IsEquivalence ∧
        (∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
          Φ.obj Z = Z.calabiYauValue P) ∧
        (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
          (θ : Bicategory.SymmetricMonoidalTransformation Z Z'),
          HEq (Φ.map θ).1 (θ.app P.dual.pair.left)) ∧
        (∀ {Z Z' : Bicategory.SymmetricMonoidalHomomorphism B C}
          {θ θ' : Bicategory.SymmetricMonoidalTransformation Z Z'} (m : θ.Modification θ'),
          HEq (Φ.map₂ m).hom (m.app P.dual.pair.left)) ∧
        (∀ Z : Bicategory.SymmetricMonoidalHomomorphism B C,
          HEq (Φ.mapId Z).hom.hom (𝟙 (𝟙 (Z.obj P.dual.pair.left)))) ∧
        ∀ {Z Z' Z'' : Bicategory.SymmetricMonoidalHomomorphism B C} (θ : Z ⟶ Z') (θ' : Z' ⟶ Z''),
          HEq (Φ.mapComp θ θ').hom.hom
            (𝟙 (θ.app P.dual.pair.left ≫ θ'.app P.dual.pair.left)) := by
  subst hP
  let Q : B.CalabiYauObject := ⟨toAdjointDualPair d, P.fullyDualizable, t⟩
  obtain ⟨s, hs, -⟩ := P.existsUnique_triv_isCompatible (toAdjointDualPair d) P.fullyDualizable
    (Bicategory.IsEquivalence.id _)
  obtain rfl : s = t := hu.elim _ _
  obtain ⟨l, hl⟩ := (isCompatible_iff_exists_evalLift (X := Q) (Y := P)
    (Bicategory.IsEquivalence.id _)).1 (hs.of_inverse (λ_ _).symm (λ_ _))
  exact exists_equivalence_calabiYau_of_isEvaluationAt P (hE.of_lift l hl) hF

end Canon.Bridge
