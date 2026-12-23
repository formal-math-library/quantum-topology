import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison.EquivariantMaps
import Canon.AlgebraicTopology.StableHomotopy.SignTwist.Sanity
import Canon.AlgebraicTopology.StableHomotopy.SuperLine
import Canon.AlgebraicTopology.StableHomotopy.SuperLine.Sanity
import Canon.CobordismProgram.SpectrumMaps.Sanity
import Canon.Lemmas.HigherCat.TrivialActionFixedPoints
import Canon.Lemmas.Supplements.TheorySpaces.FixedPointSuspension
import Canon.Lemmas.Supplements.TheorySpaces.SignFamilies
import Canon.Lemmas.Supplements.TheorySpaces.TrivialGroup
import Canon.Lemmas.FurtherNotions.TheorySpaces.ConstantPullback
import Canon.Lemmas.FurtherNotions.TheorySpaces.TrivialActionNotFull

/-!
# Tests for the spaces of equivariant maps and of Hermitian theories

* The components of the space of equivariant maps are the maps in the homotopy category of
  `ℤ/2`-spectra. The map that underlies a point commutes with the involutions up to homotopy, so the
  equivalence of the sphere spectrum with its twist by `γ` underlies no point.
* For the trivial actions, equivariant maps are families over `Bℤ/2` of maps of spectra. There may
  be more of them than maps.
* Hermitian theories are such families too, and the maps to the spectrum `A_H`. For the trivial
  group in dimension one every theory underlies exactly two of them: the form on a line has a sign.
  With `Σ²Hℤ` in place of `Σ²Iℤ(1)` there are two.
* The identity of `A` is a Hermitian theory. For the twist of `A` by `γ` alone this fails.
-/

namespace FurtherNotions.TheorySpacesSanity

open CategoryTheory Simplicial Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces
open CobordismProgram.SpectrumMapsSanity (vertexOf spectrumMapsFunctor_map_vertexOf
  spectrumMapsFunctor_op_map_vertexOf homotopyClassesEquiv homotopyClassesEquiv_map
  homotopyClassesEquiv_op_map homotopyClassesEquiv_vertexOf)

noncomputable section

/-! ### Equivariant maps -/

variable {X Y X' Y' : GSpectrum.{0} ℤˣ}

/-- The underlying map of a point of `Map_{ℤ/2}(X, Y)`. -/
abbrev underlying (X Y : GSpectrum.{0} ℤˣ) : equivariantMaps X Y ⟶
    spectrumMaps X.toSequentialSpectrum Y.toSequentialSpectrum :=
  homotopyFixedPoints.forget (discreteSSet ℤˣ) (conjugationMaps X Y)

/-- Conjugation takes the point of a map of spectra to that of the conjugate map. -/
theorem conjugation_vertexOf (f : X.toSequentialSpectrum ⟶ Y.toSequentialSpectrum) (g : ℤˣ) :
    (conjugation X Y g).app (op ⦋0⦌) (vertexOf f) =
      vertexOf (X.actMap g⁻¹ ≫ f ≫ Y.actMap g) := by
  refine (congrArg (((spectrumMapsFunctor.obj (op X.toSequentialSpectrum)).map
    (Y.actMap g)).app (op ⦋0⦌)) (spectrumMapsFunctor_op_map_vertexOf (X.actMap g⁻¹) f)).trans
      ((spectrumMapsFunctor_map_vertexOf _ _).trans (congrArg vertexOf (Category.assoc _ _ _)))

/-- Every equivariant map of spectra is a point of the space of equivariant maps. -/
theorem exists_point (f : X ⟶ Y) :
    ∃ z : (equivariantMaps X Y) _⦋0⦌, (underlying X Y).app (op ⦋0⦌) z = vertexOf f.hom := by
  have hf (g : ℤˣ) : (conjugation X Y g).app (op ⦋0⦌) (vertexOf f.hom) = vertexOf f.hom := by
    refine (conjugation_vertexOf f.hom g).trans (congrArg vertexOf ?_)
    refine SequentialSpectrum.hom_ext fun n x => ?_
    refine (f.hom_act n g (X.act n g⁻¹ x)).symm.trans (congrArg _ ?_)
    rw [← X.act_mul, mul_inv_cancel, X.act_one]
  have hc (c : SimplexCategoryᵒᵖ) (g : (discreteSSet ℤˣ).obj c) :
      smulApp (discreteSSet ℤˣ) (conjugationMaps X Y) g
        ((conjugationMaps X Y).map (c.unop.const ⦋0⦌ 0).op (vertexOf f.hom)) =
      (conjugationMaps X Y).map (c.unop.const ⦋0⦌ 0).op (vertexOf f.hom) := by
    have h := ConcreteCategory.congr_hom ((conjugation X Y (discreteSSet.toPoint g)).naturality
      (c.unop.const ⦋0⦌ 0).op) (vertexOf f.hom)
    exact h.trans (congrArg ((conjugationMaps X Y).map (c.unop.const ⦋0⦌ 0).op)
      (hf (discreteSSet.toPoint g)))
  obtain ⟨z, hz⟩ := exists_homotopyFixedPoints_eq_const (discreteSSet ℤˣ) (conjugationMaps X Y)
    (vertexOf f.hom) hc (op ⦋0⦌)
  refine ⟨z, (homotopyFixedPoints.forget_app_of_eq_const (discreteSSet ℤˣ) (conjugationMaps X Y)
    (vertexOf f.hom) _ z hz).trans ?_⟩
  have e : (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
  exact (congrArg (fun θ : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ =>
    (conjugationMaps X Y).map θ.op (vertexOf f.hom)) e).trans
      ((conjugationMaps X Y).map_id_apply _ _)

/-- The component of every equivariant map underlies a component of the equivariant maps. -/
theorem exists_underlying_eq (f : X ⟶ Y) : ∃ z : SSet.π₀ (equivariantMaps X Y),
    SSet.mapπ₀ (underlying X Y) z = componentOf f.hom := by
  obtain ⟨z, hz⟩ := exists_point f
  exact ⟨SSet.π₀.mk z, congrArg SSet.π₀.mk hz⟩

/-- The underlying map of a point commutes with the two actions up to homotopy. -/
theorem underlying_comm (z : SSet.π₀ (equivariantMaps X Y)) (g : ℤˣ) :
    SequentialSpectrum.toHomotopyCategory.map (X.actMap g) ≫
        homotopyClassesEquiv _ _ (SSet.mapπ₀ (underlying X Y) z) =
      homotopyClassesEquiv _ _ (SSet.mapπ₀ (underlying X Y) z) ≫
        SequentialSpectrum.toHomotopyCategory.map (Y.actMap g) := by
  induction z with | mk a =>
  obtain ⟨e, h1, h0⟩ := homotopyFixedPoints.exists_edge_forget_smulApp (discreteSSet ℤˣ)
    (conjugationMaps X Y) a (discreteSSet.ofPoint _ g)
  have h : SSet.mapπ₀ (underlying X Y) (SSet.π₀.mk a) =
      SSet.mapπ₀ (conjugation X Y g) (SSet.mapπ₀ (underlying X Y) (SSet.π₀.mk a)) :=
    SSet.π₀.sound (SSet.Edge.mk e h1 h0)
  have h' := (congrArg (homotopyClassesEquiv _ _) h).trans ((congrArg (homotopyClassesEquiv _ _)
    (SSet.mapπ₀_comp_apply _ _ _)).trans ((homotopyClassesEquiv_map _ _ _).trans
      (congrArg (· ≫ _) (homotopyClassesEquiv_op_map _ _ _))))
  refine (congrArg (_ ≫ ·) h').trans ?_
  rw [← Category.assoc, ← Category.assoc, ← Functor.map_comp, ← actMap_mul, inv_mul_cancel,
    actMap_one, CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- A map of spectra that underlies a point commutes with the two actions up to homotopy. -/
theorem map_comm_of_mem_range (f : X.toSequentialSpectrum ⟶ Y.toSequentialSpectrum)
    (hf : SSet.π₀.mk (vertexOf f) ∈ Set.range (SSet.mapπ₀ (underlying X Y))) (g : ℤˣ) :
    SequentialSpectrum.toHomotopyCategory.map (X.actMap g ≫ f) =
      SequentialSpectrum.toHomotopyCategory.map (f ≫ Y.actMap g) := by
  obtain ⟨z, hz⟩ := hf
  have h := underlying_comm z g
  rw [hz, homotopyClassesEquiv_vertexOf] at h
  exact (Functor.map_comp _ _ _).trans (h.trans (Functor.map_comp _ _ _).symm)

/-- Not every map of spectra is equivariant up to homotopy: the equivalence of the sphere spectrum
with its twist by `γ` underlies no point of the space of equivariant maps. -/
theorem loopUnit_notMem_range :
    SSet.π₀.mk (vertexOf SequentialSpectrum.sphereSpectrum.{0}.loopUnit) ∉
      Set.range (SSet.mapπ₀ (underlying
        ((GSpectrum.trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum)
        (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
          SequentialSpectrum.sphereSpectrum)))) := by
  intro hz
  let f : ((GSpectrum.trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum.{0}).toSequentialSpectrum ⟶
      (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj
        SequentialSpectrum.sphereSpectrum)).toSequentialSpectrum :=
    SequentialSpectrum.sphereSpectrum.loopUnit
  let e := SequentialSpectrum.Hom.homotopyGroupMap f 0 SequentialSpectrum.sphereUnit
  have h1 : e = e⁻¹ := by
    have h := SequentialSpectrum.homotopyGroupMap_eq_of_map_eq (map_comm_of_mem_range f hz (-1)) 0
      SequentialSpectrum.sphereUnit
    refine ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).symm.trans h).trans
      ((SequentialSpectrum.Hom.homotopyGroupMap_comp _ _ _ _).trans
        (GSpectrum.homotopyGroupMap_actHom_gammaTwist_trivial _ 0 _))
  have h2 : SequentialSpectrum.sphereUnit.{0} = SequentialSpectrum.sphereUnit⁻¹ :=
    (SequentialSpectrum.weakEquivalences_loopUnit _ 0).1 (h1.trans (map_inv _ _).symm)
  have h3 := @SequentialSpectrum.injective_zpow_sphereUnit.{0} 1 (-1) (by simpa using h2)
  omega

/-- The components of `Map_{ℤ/2}(X, Y)` are the maps from `X` to `Y` in the homotopy category of
`ℤ/2`-spectra, naturally in both. -/
theorem exists_equiv_borelHomotopyClasses :
    ∃ e : ∀ X Y : GSpectrum.{0} ℤˣ,
        GSpectrum.BorelHomotopyClasses X Y ≃ SSet.π₀ (equivariantMaps X Y),
      ∀ {X X' Y Y' : GSpectrum.{0} ℤˣ} (f : X' ⟶ X) (h : Y ⟶ Y')
        (u : GSpectrum.BorelHomotopyClasses X Y),
        e X' Y' ((GSpectrum.toBorelHomotopyCategory ℤˣ).map f ≫ u ≫
            (GSpectrum.toBorelHomotopyCategory ℤˣ).map h) =
          SSet.mapπ₀ (equivariantMaps.map f h) (e X Y u) :=
  ⟨equivariantClassesEquiv, equivariantClassesEquiv_map⟩

/-- The underlying map of a simplex is its value at the unit. -/
theorem underlying_app (n : SimplexCategoryᵒᵖ) (a : (equivariantMaps X Y).obj n) :
    (underlying X Y).app n a = a.1.app n (𝟙 n) fun _ => oneApp (discreteSSet ℤˣ) n :=
  homotopyFixedPoints.forget_app_apply (discreteSSet ℤˣ) (conjugationMaps X Y) n a

/-- Passing to underlying maps is natural. -/
theorem map_underlying (f : X' ⟶ X) (h : Y ⟶ Y') :
    equivariantMaps.map f h ≫ underlying X' Y' = underlying X Y ≫ conjugationMap f h := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun a => ?_)
  refine (underlying_app n ((equivariantMaps.map f h).app n a)).trans ?_
  exact congrArg (fun z => (conjugationMap f h).app n z) (underlying_app n a).symm

/-- Passing to underlying maps is natural, on components. -/
theorem mapπ₀_map_underlying (f : X' ⟶ X) (h : Y ⟶ Y') (z : SSet.π₀ (equivariantMaps X Y)) :
    SSet.mapπ₀ (underlying X' Y') (SSet.mapπ₀ (equivariantMaps.map f h) z) =
      SSet.mapπ₀ (conjugationMap f h) (SSet.mapπ₀ (underlying X Y) z) :=
  (SSet.mapπ₀_comp_apply _ _ z).symm.trans ((congrArg (fun k => SSet.mapπ₀ k z)
    (map_underlying f h)).trans (SSet.mapπ₀_comp_apply _ _ z))

/-- The induced map `Map_{ℤ/2}(X, Y) → Map_{ℤ/2}(X', Y')` takes the point of an equivariant map `g`
to one whose underlying map is the composite `f ≫ g ≫ h`. -/
theorem exists_map_underlying_eq (f : X' ⟶ X) (g : X ⟶ Y) (h : Y ⟶ Y') :
    ∃ z : SSet.π₀ (equivariantMaps X Y), SSet.mapπ₀ (underlying X Y) z = componentOf g.hom ∧
      SSet.mapπ₀ (underlying X' Y') (SSet.mapπ₀ (equivariantMaps.map f h) z) =
        componentOf (f ≫ g ≫ h).hom := by
  obtain ⟨z, hz⟩ := exists_underlying_eq g
  refine ⟨z, hz, (mapπ₀_map_underlying f h z).trans ((congrArg _ hz).trans
    ((SSet.mapπ₀_comp_apply _ _ _).trans ?_))⟩
  exact (congrArg _ (mapπ₀_source_componentOf _ _)).trans
    ((mapπ₀_target_componentOf _ _).trans (congrArg componentOf (Category.assoc _ _ _)))

/-- The action of `ℤ/2` on the maps between two spectra with the trivial action is trivial. -/
theorem smulApp_conjugationMaps_trivial (P A : SequentialSpectrum.{0}) (c : SimplexCategoryᵒᵖ)
    (g : (discreteSSet ℤˣ).obj c) (y : (conjugationMaps ((GSpectrum.trivial ℤˣ).obj P)
      ((GSpectrum.trivial ℤˣ).obj A)).obj c) : smulApp (discreteSSet ℤˣ) _ g y = y :=
  have h : conjugation ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A)
      (discreteSSet.toPoint g) = 𝟙 _ := bimap_id spectrumMapsFunctor _ _
  congrArg (fun k : conjugationMaps ((GSpectrum.trivial ℤˣ).obj P)
    ((GSpectrum.trivial ℤˣ).obj A) ⟶ conjugationMaps _ _ => k.app c y) h

/-- For the trivial actions, equivariant maps are families over `Bℤ/2` of maps of spectra. The map
under a family is its value at the vertex of `Bℤ/2`. -/
theorem exists_iso_families (P A : SequentialSpectrum.{0}) :
    ∃ e : (ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A) ≅
        equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A),
      ∀ v, e.hom ≫ underlying _ _ = ihomEvalAt (nerve (SingleObj ℤˣ)) _ v :=
  have h := smulApp_conjugationMaps_trivial P A
  ⟨@asIso _ _ _ _ _ (isIso_nerveToFixedPoints h), nerveToFixedPoints_forget h⟩

/-- For the trivial actions there may be more equivariant maps than maps: from the desuspended
sphere to the Eilenberg–MacLane spectrum of `ℤ/2` there is one map up to homotopy, but the class of
`Bℤ/2` in degree one gives a second equivariant map. -/
theorem exists_nontrivial_equivariantMaps : ∃ P A : SequentialSpectrum.{0},
    Subsingleton (SequentialSpectrum.HomotopyClasses P A) ∧ Nontrivial (SSet.π₀ (equivariantMaps
      ((GSpectrum.trivial ℤˣ).obj P) ((GSpectrum.trivial ℤˣ).obj A))) := by
  obtain ⟨P, A, h, h'⟩ := exists_nontrivial_borelHomotopyClasses
  exact ⟨P, A, h, (equivariantClassesEquiv _ _).symm.nontrivial⟩

/-! ### Maps to the Hermitian lines -/

section HermitianLines

variable {A F : SequentialSpectrum.{0}}

/-- The equivariant maps from `P` to `A^γ ∧ S^{σ-1}`, for the trivial action on `P`, are families
over `Bℤ/2` of maps from `P` to `A`, up to homotopy. -/
theorem exists_isWeakEquivalence_families (P A : SequentialSpectrum.{0}) :
    ∃ (W : SSet.{0}) (f : equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A) ⟶ W)
      (g : (ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A) ⟶ W),
      IsWeakEquivalence f ∧ IsWeakEquivalence g := by
  obtain ⟨e, -⟩ := exists_iso_families P A
  exact ⟨_, hermitianFamily P A, e.hom ≫ equivariantMaps.map (𝟙 _) (familyUnit A),
    isWeakEquivalence_hermitianFamily P A, (isWeakEquivalence_of_isIso _).comp
      (isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
        (borelWeakEquivalences_familyUnit A))⟩

/-- A weak equivalence of the targets is one of the spaces of underlying maps. -/
theorem isWeakEquivalence_conjugationMap (P : SequentialSpectrum.{0}) {Y Y' : GSpectrum.{0} ℤˣ}
    (h : Y ⟶ Y') (h' : GSpectrum.borelWeakEquivalences ℤˣ h) :
    IsWeakEquivalence (conjugationMap (𝟙 ((GSpectrum.trivial ℤˣ).obj P)) h) :=
  (isWeakEquivalence_restriction (𝟙 P) (MorphismProperty.id_mem _ _) _).comp
    (isWeakEquivalence_spectrumMapsFunctor_map P h.hom h')

/-- The equivariant maps from `P` to `A^γ ∧ S^{σ-1}` correspond to the families over `Bℤ/2` of maps
from `P` to `A`, so that the underlying map corresponds to the value at the vertex of `Bℤ/2`. -/
theorem exists_equiv_families (P A : SequentialSpectrum.{0}) :
    ∃ (a : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A)) ≃
        SSet.π₀ ((ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps P A)))
      (b : SSet.π₀ (spectrumMaps P (barStarTwist A).toSequentialSpectrum) ≃
        SSet.π₀ (spectrumMaps P A)),
      ∀ v x, b (SSet.mapπ₀ (underlying _ _) x) = SSet.mapπ₀ (ihomEvalAt _ _ v) (a x) := by
  let T := (GSpectrum.trivial ℤˣ).obj P
  obtain ⟨i, hi⟩ := exists_iso_families P A
  let e := Equiv.ofBijective _ (@isWeakEquivalence_of_isIso _ _ i.hom i.isIso_hom).bijective_mapπ₀
  have ha {Y Y'} (h : Y ⟶ Y') (h' : GSpectrum.borelWeakEquivalences ℤˣ h) :=
    (isWeakEquivalence_equivariantMaps_map (𝟙 T) h (MorphismProperty.id_mem _ _) h').bijective_mapπ₀
  let a₁ := Equiv.ofBijective _ (ha _ (borelWeakEquivalences_familyUnit A))
  let a₂ := Equiv.ofBijective _ (ha _ (borelWeakEquivalences_familyEval A))
  let b₁ := Equiv.ofBijective _ (isWeakEquivalence_conjugationMap P _
    (borelWeakEquivalences_familyUnit A)).bijective_mapπ₀
  let b₂ := Equiv.ofBijective _ (isWeakEquivalence_conjugationMap P _
    (borelWeakEquivalences_familyEval A)).bijective_mapπ₀
  refine ⟨a₂.trans (a₁.symm.trans e.symm), b₂.trans b₁.symm, fun v x => b₁.symm_apply_eq.2 ?_⟩
  refine (mapπ₀_map_underlying (𝟙 T) (familyEval A) x).symm.trans
    ((congrArg (SSet.mapπ₀ (underlying T _)) (a₁.apply_symm_apply (a₂ x)).symm).trans
      ((mapπ₀_map_underlying (𝟙 T) (familyUnit A) _).trans (congrArg b₁ ?_)))
  exact (congrArg (SSet.mapπ₀ (underlying T _)) (e.apply_symm_apply (a₁.symm (a₂ x))).symm).trans
    ((SSet.mapπ₀_comp_apply _ _ _).symm.trans (congrArg (fun k => SSet.mapπ₀ k _) (hi v)))

open Supplements.TheorySpaces FurtherTheory.FreeSuspension FurtherNotions.CharacterDual in
/-- **Hermitian lines** (Example 6.47): for the Eilenberg–MacLane spectrum `Σ²Hℤ`, the spectrum of
complex lines, there are two classes of Hermitian lines, one for each sign of the form. -/
theorem exists_card_hermitianLines : ∃ X : SequentialSpectrum.{0},
    IsConcentrated ℤ 2 X ∧ Nat.card (SSet.π₀ (equivariantMaps
      ((GSpectrum.trivial ℤˣ).obj SequentialSpectrum.sphereSpectrum) (barStarTwist X))) = 2 := by
  let X := spectrumRealisation.obj (cocyclesFrom ℤ 0)
  obtain ⟨a, -⟩ := exists_equiv_families SequentialSpectrum.sphereSpectrum X
  obtain ⟨f, hf⟩ := exists_isWeakEquivalence_infiniteLoop ⟨Iso.refl _⟩ X
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation X
  have : SSet.KanComplex (infiniteLoop X) := coherentMapsSpace.kanComplex hL _
  have : SSet.KanComplex (spectrumMaps SequentialSpectrum.sphereSpectrum X) :=
    coherentMapsSpace.kanComplex hL _
  obtain ⟨e⟩ :=
    nonempty_equiv_homotopyClass (isOmegaSpectrum_cocyclesFrom (A := ℤ) (m := 0)) signSpace
  refine ⟨X, isConcentrated_cocyclesFrom ℤ 0, (Nat.card_congr ?_).trans
    card_homotopyClass_cocycleSpace_two⟩
  exact a.trans ((Equiv.ofBijective _ bijective_toComponent).symm.trans ((Equiv.ofBijective _
    (SSet.bijective_postcomp_of_isWeakEquivalence (K := signSpace) hf)).trans
      ((classesEquiv signSpace X).trans e)))

/-- An equivalence of `A` with the spectrum under `A^γ ∧ S^{σ-1}` underlies an equivariant map: the
action on `A^γ ∧ S^{σ-1}` is trivial up to homotopy. For `A^γ` alone this fails. -/
theorem exists_weakEquivalence_underlying_eq (A : SequentialSpectrum.{0}) :
    ∃ (f : A ⟶ (barStarTwist A).toSequentialSpectrum)
      (z : SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj A) (barStarTwist A))),
      SequentialSpectrum.weakEquivalences f ∧ SSet.mapπ₀ (underlying _ _) z = componentOf f := by
  let T := (GSpectrum.trivial ℤˣ).obj A
  let Z := A.suspension
  let f : A ⟶ Z.loop.suspension.loop := A.loopUnit ≫ Z.loop.loopUnit
  obtain ⟨y, hy⟩ := exists_point (familyUnit A)
  obtain ⟨z, hz⟩ := (isWeakEquivalence_hermitianFamily A A).bijective_mapπ₀.2 (SSet.π₀.mk y)
  refine ⟨f, z, MorphismProperty.comp_mem _ _ _ A.weakEquivalences_loopUnit
    Z.loop.weakEquivalences_loopUnit, (isWeakEquivalence_conjugationMap A _
      (borelWeakEquivalences_familyEval A)).bijective_mapπ₀.1 ?_⟩
  have h₁ : SSet.mapπ₀ (conjugationMap (𝟙 T) (familyEval A)) (SSet.mapπ₀ (underlying _ _) z) =
      componentOf A.loopUnit :=
    (mapπ₀_map_underlying (𝟙 T) (familyEval A) z).symm.trans
      ((congrArg (SSet.mapπ₀ _) hz).trans (congrArg SSet.π₀.mk hy))
  have h₂ : SSet.mapπ₀ (conjugationMap (𝟙 T) (familyEval A)) (componentOf f) =
      componentOf ((𝟙 A ≫ f) ≫ SequentialSpectrum.loopMap Z.loopCounit) :=
    (SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg (SSet.mapπ₀ _)
      (mapπ₀_source_componentOf _ _)).trans (mapπ₀_target_componentOf _ _))
  refine h₁.trans (Eq.trans (congrArg componentOf ?_) h₂.symm)
  rw [Category.id_comp, Category.assoc, SequentialSpectrum.loopUnit_loopMap_loopCounit,
    Category.comp_id]

variable {ev : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj F)
  (GSpectrum.deltaTwist (GSpectrum.gammaTwist ((GSpectrum.trivial ℤˣ).obj A)))}
  (h : GSpectrum.IsHomotopyFixedPointSpectrum ev)

/-- The classes of maps to the homotopy fixed points `A_H` of `A^γ ∧ S^{σ-1}` are the components of
the equivariant maps to `A^γ ∧ S^{σ-1}`. -/
def hermitianClassesEquiv (P : SequentialSpectrum.{0}) :
    SequentialSpectrum.HomotopyClasses P F ≃
      SSet.π₀ (equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (barStarTwist A)) :=
  (Equiv.ofBijective _ (h P)).trans (equivariantClassesEquiv _ _)

theorem hermitianClassesEquiv_map {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (v : SequentialSpectrum.HomotopyClasses P F) :
    hermitianClassesEquiv h P' (SequentialSpectrum.toHomotopyCategory.map f ≫ v) =
      SSet.mapπ₀ (equivariantMaps.map ((GSpectrum.trivial ℤˣ).map f) (𝟙 _))
        (hermitianClassesEquiv h P v) := by
  let T := Action.trivialHomotopyFunctor ℤˣ
  let Q := GSpectrum.toBorelHomotopyCategory ℤˣ
  refine Eq.trans (congrArg (equivariantClassesEquiv _ _) ?_)
    (equivariantClassesEquiv_map ((GSpectrum.trivial ℤˣ).map f) (𝟙 (barStarTwist A)) (T.map v ≫ ev))
  have e₁ : T.map (SequentialSpectrum.toHomotopyCategory.map f) =
      Q.map ((GSpectrum.trivial ℤˣ).map f) := (Category.id_comp _).trans rfl
  refine (congrArg (· ≫ ev) ((T.map_comp _ v).trans (congrArg (· ≫ T.map v) e₁))).trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (Q.map _ ≫ ·) ((Category.comp_id _).symm.trans
    (congrArg ((T.map v ≫ ev) ≫ ·) (Q.map_id _).symm)))

end HermitianLines

/-! ### Hermitian theories -/

/-- The homotopy groups of the target `Σ^{n+1} J` of theories of dimension `n` are those of `J`,
shifted by `n + 1`. -/
theorem nonempty_mulEquiv_homotopyGroup_dimensionTarget (J : SequentialSpectrum.{0}) (n : ℕ)
    (k : ℤ) : Nonempty ((Supplements.dimensionTarget n J).homotopyGroup (k + (n + 1 : ℕ)) ≃*
      J.homotopyGroup k) :=
  SequentialSpectrum.nonempty_mulEquiv_homotopyGroup_iterate_suspension J (n + 1) k

section Hermitian

variable (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
  (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ)

/-- The map `Σᵏ MTG → Ω (Σᵏ MTG [1])` that reads the circle as a new coordinate. -/
def toLoopShiftOne : SequentialSpectrum.madsenTillmannSuspension ρ ⟶
    (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop :=
  (SequentialSpectrum.madsenTillmannSuspension ρ).loopUnit ≫ SequentialSpectrum.loopMap
    (StiefelThom.suspensionToShift (MilnorJoin G) true ρ.toMonoidHom)

theorem weakEquivalences_toLoopShiftOne :
    SequentialSpectrum.weakEquivalences (toLoopShiftOne ρ) :=
  MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
      (StiefelThom.weakEquivalences_suspensionToShift _))

/-- The restriction of the Hermitian theories along the equivalence `Σᵏ MTG → Ω (Σᵏ MTG [1])`. -/
def toEquivariantMaps : hermitianTheories n ρ ⟶ equivariantMaps
    ((GSpectrum.trivial ℤˣ).obj (SequentialSpectrum.madsenTillmannSuspension ρ))
      (barStarTwist (Supplements.dimensionTarget n andersonDual)) :=
  equivariantMaps.map ((GSpectrum.trivial ℤˣ).map (toLoopShiftOne ρ)) (𝟙 _)

theorem isWeakEquivalence_toEquivariantMaps : IsWeakEquivalence (toEquivariantMaps n ρ) :=
  isWeakEquivalence_equivariantMaps_map _ _ (weakEquivalences_toLoopShiftOne ρ)
    (MorphismProperty.id_mem _ _)

/-- **Hermitian theories are families over `Bℤ/2` of theories**, as in (6.43): up to homotopy, a
Hermitian theory is a map from `Bℤ/2` to the space of maps from `Σᵏ MTG` to `Σ^{n+1} Iℤ(1)`. -/
theorem exists_isWeakEquivalence_hermitianTheories :
    ∃ (W : SSet.{0}) (f : hermitianTheories n ρ ⟶ W)
      (g : (ihom (nerve (SingleObj ℤˣ))).obj (spectrumMaps
        (SequentialSpectrum.madsenTillmannSuspension ρ)
        (Supplements.dimensionTarget n andersonDual)) ⟶ W),
      IsWeakEquivalence f ∧ IsWeakEquivalence g := by
  obtain ⟨W, f, g, hf, hg⟩ := exists_isWeakEquivalence_families
    (SequentialSpectrum.madsenTillmannSuspension ρ) (Supplements.dimensionTarget n andersonDual)
  exact ⟨W, toEquivariantMaps n ρ ≫ f, g, (isWeakEquivalence_toEquivariantMaps n ρ).comp hf, hg⟩

/-- Hermitian theories are the maps from `Σᵏ MTG` to the spectrum `A_H` of the homotopy fixed points
of `A^γ ∧ S^{σ-1}`, for `A = Σ^{n+1} Iℤ(1)`. -/
theorem nonempty_equiv_hermitianTheories {F : SequentialSpectrum.{0}}
    {ev : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj F)
      (barStarTwist (Supplements.dimensionTarget n andersonDual))}
    (h : GSpectrum.IsHomotopyFixedPointSpectrum ev) :
    Nonempty (SequentialSpectrum.HomotopyClasses (SequentialSpectrum.madsenTillmannSuspension ρ) F ≃
      SSet.π₀ (hermitianTheories n ρ)) :=
  ⟨(hermitianClassesEquiv h _).trans
    (Equiv.ofBijective _ (isWeakEquivalence_toEquivariantMaps n ρ).bijective_mapπ₀).symm⟩

/-- **The formula of Definition 8.3**: for the spectrum `F = Iℤ(1)_H` of Hermitian super lines, the
homotopy fixed points of `Iℤ(1)^γ ∧ S^{σ-1}`, Hermitian theories are the maps from `Σᵏ MTG` to
`Σ^{n+1} F`. -/
theorem exists_equiv_hermitianTheories :
    ∃ (F : SequentialSpectrum.{0}) (ev : GSpectrum.BorelHomotopyClasses
        ((GSpectrum.trivial ℤˣ).obj F) (barStarTwist andersonDual)),
      GSpectrum.IsHomotopyFixedPointSpectrum ev ∧
        ∀ (n : ℕ) {k : ℕ} {G : Type} [Group G] [TopologicalSpace G]
          (ρ : G →ₜ* Matrix.orthogonalGroup (Fin k) ℝ),
          Nonempty (SequentialSpectrum.HomotopyClasses
            (SequentialSpectrum.madsenTillmannSuspension ρ)
              (SequentialSpectrum.suspension^[n + 1] F) ≃ SSet.π₀ (hermitianTheories n ρ)) := by
  obtain ⟨F, ev, h⟩ := GSpectrum.exists_isHomotopyFixedPointSpectrum_of_finite
    (barStarTwist andersonDual)
  refine ⟨F, ev, h, fun n _ _ _ _ ρ => ?_⟩
  obtain ⟨ev', h'⟩ :=
    Supplements.TheorySpaces.exists_isHomotopyFixedPointSpectrum_barStarTwist (n + 1) h
  exact nonempty_equiv_hermitianTheories n ρ h'

/-- **Super Hermitian lines** (Example 6.49): for the trivial group in dimension one, every theory
underlies exactly two Hermitian theories, one for each sign of the form. -/
theorem card_hermitianTheories_one [Subsingleton G] (t : SSet.π₀ (spectrumMaps
      (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop
      (barStarTwist (Supplements.dimensionTarget 1 andersonDual)).toSequentialSpectrum)) :
    Nat.card {x : SSet.π₀ (hermitianTheories 1 ρ) // SSet.mapπ₀ (underlying _ _) x = t} = 2 := by
  obtain ⟨i⟩ := Supplements.TheorySpaces.nonempty_madsenTillmannSuspension_iso_sphereSpectrum ρ
  obtain ⟨a, b, h⟩ := exists_equiv_families
    (SequentialSpectrum.madsenTillmannSuspension ρ).shiftOne.loop
      (Supplements.dimensionTarget 1 andersonDual)
  refine (Nat.card_congr (a.subtypeEquiv fun x => ?_)).trans
    (Supplements.TheorySpaces.card_families_sphere ⟨(Localization.Construction.wIso _
      (weakEquivalences_toLoopShiftOne ρ)).symm ≪≫ i⟩ (ComposableArrows.mk₀ (SingleObj.star ℤˣ))
        (b t))
  exact b.injective.eq_iff.symm.trans (Eq.congr_left (h _ x))

end Hermitian

end

end FurtherNotions.TheorySpacesSanity
