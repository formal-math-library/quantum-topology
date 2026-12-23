import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.CategoryTheory.Triangulated.Recollement.Sanity
import Canon.Lemmas.ComplementaryLemmas.FourFunctors.FibreSums
import Canon.Lemmas.ComplementaryLemmas.Perverse.ClosedPoints
import Canon.Lemmas.ComplementaryLemmas.Perverse.Dimension
import Canon.Lemmas.ComplementaryLemmas.Perverse.FamilyTStructure
import Canon.Lemmas.ComplementaryLemmas.Perverse.FiniteSchemes
import Canon.Lemmas.ComplementaryLemmas.Perverse.Line
import Canon.Lemmas.ComplementaryLemmas.Perverse.ProjectiveLine
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Adjunction.Unique

namespace CategoryTheory

open Limits Pretriangulated Opposite ZeroObject

namespace Triangulated

namespace SixFunctorExample

variable (C : Type*) [Category* C] (E : Type*) [Category* E] [Preadditive E] [HasZeroObject E]
  [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]

/-- The constant formalism: `D_X = E` for every `X` and all four functors the identity. -/
noncomputable def const : FourFunctorFormalism C (fun _ : C => E) where
  pushforward _ := 𝟭 E
  pushforwardProper _ := 𝟭 E
  pullback _ := 𝟭 E
  pullbackShriek _ := 𝟭 E
  adjPullback _ := Adjunction.id
  adjShriek _ := Adjunction.id
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := (Functor.leftUnitor _).symm
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := (Functor.leftUnitor _).symm
  forgetSupports _ := 𝟙 _

/-- The homotopy category `K(Vect_ℚ)` of `ℤ`-indexed complexes of `ℚ`-vector spaces. -/
abbrev KQ := HomotopyCategory (ModuleCat.{0} ℚ) (ComplexShape.up ℤ)

/-- Degenerate witness: the one-point category of spaces, `D(pt) = K(Vect_ℚ)`, all four
functors the identity. -/
noncomputable def _root_.SixFunctorPoint.formalism :
    FourFunctorFormalism (Discrete PUnit.{1}) (fun _ => KQ) :=
  const _ _

/-- Degenerate witness: over the point formalism, the family of all objects satisfies Property 0
for the zero duality and the identity tensor action. -/
theorem _root_.SixFunctorPoint.descends :
    SixFunctorPoint.formalism.DescendsToQuotient (fun _ _ => True)
      (fun _ => (Functor.const _).obj 0)
      (E := fun _ => KQ) (fun _ => (Functor.const KQ).obj (𝟭 KQ)) :=
  ⟨fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial, fun _ _ _ => trivial,
    fun _ _ _ => trivial, fun _ _ _ _ => trivial⟩

section FiniteSets

open ComplementaryLemmas ComplementaryLemmas.FiniteSets

/-- The four functors for finite sets: the sheaves on a finite set are the families of objects of
`E`, the inverse images `f^* = f^!` are the pull-backs, and the direct images `f_* = f_!` are the
sums over the fibres. -/
noncomputable def finiteSets : FourFunctorFormalism FintypeCat.{0} (fun I => Family E I.obj) where
  pushforward f := sum E f
  pushforwardProper f := sum E f
  pullback f := pull E f
  pullbackShriek f := pull E f
  adjPullback f := pullAdj f
  adjShriek f := sumAdj f
  pullbackId _ := Iso.refl _
  pullbackComp _ _ := Iso.refl _
  pullback_assoc f g h := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact five_ids (L.obj (h (g (f i))))
  pullback_id_comp f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullback_comp_id f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullbackShriekId _ := Iso.refl _
  pullbackShriekComp _ _ := Iso.refl _
  pullbackShriek_assoc f g h := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact five_ids (L.obj (h (g (f i))))
  pullbackShriek_id_comp f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  pullbackShriek_comp_id f := by
    ext L i
    rw [CategoryTheory.eqToHom_app, Family.app_eqToHom]
    exact three_ids (L.obj (f i))
  forgetSupports _ := 𝟙 _
  forgetSupports_id I := by
    ext K j
    rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
      conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
    exact codiagonal_diagonal_id K.obj j
  forgetSupports_comp f g := by
    ext K j
    rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
      conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app,
      Adjunction.comp_unit_app, Adjunction.comp_counit_app]
    exact codiagonal_diagonal_comp f g K.obj j

attribute [local instance] HasDerivedCategory.standard

/-- The derived category of `ℚ`-vector spaces. -/
abbrev DQ := DerivedCategory (ModuleCat.{0} ℚ)

/-- The vector space `ℚ` in degree `0`. -/
noncomputable abbrev line : DQ := (DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of ℚ ℚ)

/-- The derived categories of `ℚ`-vector spaces on finite schemes over an algebraically closed
field: the perverse t-structure is the standard one at each point, since finite schemes have
dimension `0`. -/
noncomputable def finiteSchemes :
    PerverseFourFunctorFormalism FintypeCat.{0} (fun I => Family DQ I.obj) where
  toFourFunctorFormalism := finiteSets DQ
  schemes := Perverse.finiteSets (AlgebraicClosure ℚ)
  isZero_of_disjoint f g K h := (Family.isZero_iff _).2 fun j => by
    refine (IsZero.iff_id_eq_zero _).2 (fibre_ext fun i hi => ?_)
    exact absurd h (Perverse.SchemeCategory.not_disjoint_range _ (FintypeCat.homMk fun _ => i)
      (FintypeCat.homMk fun _ => j) (by ext; exact hi))
  constant := ⟨fun _ => line⟩
  isLine_constant := Family.isLine_point (Perverse.isLine_ring ℚ)
  perverse I := Family.tStructure DerivedCategory.TStructure.t I.obj
  le_zero_iff {I} K := by
    have h (i : ℤ) : ((finiteSets DQ).stalkSupport (Perverse.finiteSets (AlgebraicClosure ℚ))
        (⟨fun _ => line⟩ : Family DQ PUnit) K i).Nonempty ↔
          ∃ (j : I.obj) (f : line ⟶ (K.obj j)⟦i⟧), f ≠ 0 := by
      constructor
      · rintro ⟨y, x, -, f, hf⟩
        exact ⟨x PUnit.unit, f.app PUnit.unit, fun h => hf (Family.hom_ext fun _ => h)⟩
      · rintro ⟨j, f, hf⟩
        have y : ((Perverse.finiteSets (AlgebraicClosure ℚ)).scheme.obj
          (Perverse.finiteSets (AlgebraicClosure ℚ)).point).left := Classical.arbitrary _
        exact ⟨_, FintypeCat.homMk fun _ => j, ⟨y, rfl⟩, ⟨fun _ => f⟩,
          fun h => hf (congrArg (fun g => Family.Hom.app g PUnit.unit) h)⟩
    refine ((forall_congr' fun j => Perverse.le_zero_iff (Perverse.isSeparator_ring ℚ) _).trans
      ?_).trans (forall_congr' fun i => forall_congr' fun n => imp_congr_left
        ((Perverse.le_topologicalKrullDim_closure_iff _ n).trans (and_congr_left' (h i)))).symm
    constructor
    · rintro H i n ⟨⟨j, f, hf⟩, rfl⟩
      by_contra hi
      exact hf (H j i (by omega) f)
    · intro H j i hi f
      by_contra hf
      have := H i 0 ⟨⟨j, f, hf⟩, rfl⟩
      omega

end FiniteSets

end SixFunctorExample

open SixFunctorExample RecollementExample

variable {C : Type*} [Category* C] {D : C → Type*} [∀ X, Category* (D X)]
  [∀ X, Preadditive (D X)] [∀ X, HasZeroObject (D X)] [∀ X, HasShift (D X) ℤ]
  [∀ X (n : ℤ), (shiftFunctor (D X) n).Additive] [∀ X, Pretriangulated (D X)]

/-- Degenerate case: every pretriangulated `E` carries the constant four-functor formalism over
any category of spaces.
Catalogue: rt-con-six-functor-formalism. -/
theorem FourFunctorFormalism.nonempty_const (C : Type*) [Category* C] (E : Type*) [Category* E]
    [Preadditive E] [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated E] : Nonempty (FourFunctorFormalism C (fun _ : C => E)) :=
  ⟨const C E⟩

/-- Non-instance: zero-at-identity data do not form a formalism. If `D_X` has a nonzero object
`K`, then `(𝟙 X)^*K` is nonzero, so no formalism has `(𝟙 X)^*` the zero functor.
Catalogue: rt-con-six-functor-formalism. -/
theorem FourFunctorFormalism.not_isZero_pullback_id_obj (F : FourFunctorFormalism C D) (X : C)
    {K : D X} (hK : ¬ IsZero K) : ¬ IsZero ((F.pullback (𝟙 X)).obj K) :=
  fun h => hK (h.of_iso ((F.pullbackId X).app K).symm)

/-- The forget-supports morphism of an identity, `R𝟙_! ⟶ R𝟙_*`, is an isomorphism.
Catalogue: rt-con-six-functor-formalism. -/
theorem FourFunctorFormalism.isIso_forgetSupports_id (F : FourFunctorFormalism C D) (X : C) :
    IsIso (F.forgetSupports (𝟙 X)) := by
  rw [F.forgetSupports_id]
  infer_instance

/-- Maps whose forget-supports morphism `Rf_! ⟶ Rf_*` is an isomorphism (the proper maps, in
the sources) are closed under composition.
Catalogue: rt-con-six-functor-formalism. -/
theorem FourFunctorFormalism.isIso_forgetSupports_comp (F : FourFunctorFormalism C D)
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso (F.forgetSupports f)]
    [IsIso (F.forgetSupports g)] : IsIso (F.forgetSupports (f ≫ g)) := by
  rw [F.forgetSupports_comp]
  have : IsIso (F.forgetSupports f ◫ F.forgetSupports g) :=
    (NatIso.hcomp (asIso (F.forgetSupports f)) (asIso (F.forgetSupports g))).isIso_hom
  infer_instance

/-- `f^!` is determined by `Rf_!`: two formalisms with isomorphic `Rf_!` have isomorphic `f^!`
(both are right adjoints of it).
Catalogue: rt-def-inverse-image-exceptional-inverse-image-functors-f-f. -/
theorem FourFunctorFormalism.nonempty_pullbackShriek_iso (F G : FourFunctorFormalism C D)
    {X Y : C} (f : X ⟶ Y) (e : F.pushforwardProper f ≅ G.pushforwardProper f) :
    Nonempty (F.pullbackShriek f ≅ G.pullbackShriek f) :=
  ⟨((F.adjShriek f).ofNatIsoLeft e).rightAdjointUniq (G.adjShriek f)⟩

/-- `f^*` is determined by `Rf_*`: two formalisms with isomorphic `Rf_*` have isomorphic `f^*`
(both are left adjoints of it).
Catalogue: rt-def-inverse-image-exceptional-inverse-image-functors-f-f. -/
theorem FourFunctorFormalism.nonempty_pullback_iso (F G : FourFunctorFormalism C D)
    {X Y : C} (f : X ⟶ Y) (e : F.pushforward f ≅ G.pushforward f) :
    Nonempty (F.pullback f ≅ G.pullback f) :=
  ⟨((F.adjPullback f).ofNatIsoRight e).leftAdjointUniq (G.adjPullback f)⟩

/-- `(𝟙 X)^!` kills exactly the zero objects, and `(g ∘ f)^!K` is zero exactly when `f^!g^!K` is.
Catalogue: rt-def-inverse-image-exceptional-inverse-image-functors-f-f. -/
theorem FourFunctorFormalism.isZero_pullbackShriek_id_obj_iff_and_comp
    (F : FourFunctorFormalism C D) {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) (K : D X) (L : D Z) :
    (IsZero ((F.pullbackShriek (𝟙 X)).obj K) ↔ IsZero K) ∧
      (IsZero ((F.pullbackShriek (f ≫ g)).obj L) ↔
        IsZero ((F.pullbackShriek f).obj ((F.pullbackShriek g).obj L))) :=
  ⟨⟨fun h => h.of_iso ((F.pullbackShriekId X).app K).symm,
      fun h => h.of_iso ((F.pullbackShriekId X).app K)⟩,
    ⟨fun h => h.of_iso ((F.pullbackShriekComp f g).app L).symm,
      fun h => h.of_iso ((F.pullbackShriekComp f g).app L)⟩⟩

/-- The zero subcategories satisfy Property 0 for every formalism, duality and tensor action
preserving zero morphisms.
Catalogue: rt-def-property-0-quotient-categories-inherit-six-functor-formalism. -/
theorem FourFunctorFormalism.descendsToQuotient_isZero (F : FourFunctorFormalism C D)
    (𝔻 : ∀ X, (D X)ᵒᵖ ⥤ D X) [∀ X, (𝔻 X).PreservesZeroMorphisms] {E : C → Type*}
    [∀ X, Category* (E X)] (act : ∀ X, E X ⥤ D X ⥤ D X)
    [∀ X (M : E X), ((act X).obj M).PreservesZeroMorphisms] :
    F.DescendsToQuotient (fun _ K => IsZero K) 𝔻 act :=
  ⟨fun f _ h => (F.pullback f).map_isZero h, fun f _ h => (F.pullbackShriek f).map_isZero h,
    fun f _ h => (F.pushforward f).map_isZero h,
    fun f _ h => (F.pushforwardProper f).map_isZero h, fun X _ h => (𝔻 X).map_isZero h.op,
    fun X M _ h => ((act X).obj M).map_isZero h⟩

/-- Non-instance: when some `D_X` has a nonzero object, the nonzero objects do not satisfy
Property 0 for the zero tensor action.
Catalogue: rt-def-property-0-quotient-categories-inherit-six-functor-formalism. -/
theorem FourFunctorFormalism.not_descendsToQuotient_not_isZero (F : FourFunctorFormalism C D)
    (𝔻 : ∀ X, (D X)ᵒᵖ ⥤ D X) (X : C) (K : D X) (hK : ¬ IsZero K) :
    ¬ F.DescendsToQuotient (fun _ K => ¬ IsZero K) 𝔻
      (fun X => (Functor.const (D X)).obj ((Functor.const (D X)).obj 0)) :=
  fun h => h.tensor X K K hK (isZero_zero (D X))

section PerverseTStructure

open ComplementaryLemmas.Perverse

/-- The cohomology in degree `i` of the constant sheaf placed in degree `-n` has non-zero stalks at
all closed points if `i = -n`, and none otherwise. -/
theorem PerverseFourFunctorFormalism.mem_stalkSupport_shift_constant
    (P : PerverseFourFunctorFormalism C D) {X : C} (a : X ⟶ P.schemes.point) (n i : ℤ)
    (y : (P.schemes.scheme.obj X).left) :
    y ∈ P.stalkSupport P.schemes P.constant (((P.pullback a).obj P.constant)⟦n⟧) i ↔
      i = -n ∧ ∃ x : P.schemes.point ⟶ X, y ∈ Set.range (P.schemes.scheme.map x).left := by
  have e (x : P.schemes.point ⟶ X) :
      (P.pullback x).obj (((P.pullback a).obj P.constant)⟦n⟧) ≅ P.constant⟦n⟧ :=
    ((P.pullback x).commShiftIso n).app _ ≪≫ (shiftFunctor _ n).mapIso
      ((P.pullbackComp x a).symm.app P.constant ≪≫
        eqToIso (by rw [P.schemes.hom_point_ext (x ≫ a) (𝟙 _)]) ≪≫
          (P.pullbackId P.schemes.point).app P.constant)
  exact ⟨fun ⟨x, hx, hf⟩ => ⟨(P.isLine_constant.exists_ne_zero_iff (e x) i).1 hf, x, hx⟩,
    fun ⟨hi, x, hx⟩ => ⟨x, hx, (P.isLine_constant.exists_ne_zero_iff (e x) i).2 hi⟩⟩

/-- The constant sheaf of `X` placed in degree `-n` lies in `ᵖD^{≤0}(X)` if and only if
`dim X ≤ n`. -/
theorem PerverseFourFunctorFormalism.le_zero_shift_constant_iff
    (P : PerverseFourFunctorFormalism C D) {X : C} (a : X ⟶ P.schemes.point) (n : ℤ) :
    (P.perverse X).le 0 (((P.pullback a).obj P.constant)⟦n⟧) ↔
      ∀ m : ℕ, m ≤ topologicalKrullDim (P.schemes.scheme.obj X).left → (m : ℤ) ≤ n := by
  have h₁ : P.stalkSupport P.schemes P.constant (((P.pullback a).obj P.constant)⟦n⟧) (-n) =
      ⋃ x : P.schemes.point ⟶ X, Set.range (P.schemes.scheme.map x).left := by
    ext y
    simp only [P.mem_stalkSupport_shift_constant a, Set.mem_iUnion, true_and]
  have h₂ (i : ℤ) (hi : i ≠ -n) :
      P.stalkSupport P.schemes P.constant (((P.pullback a).obj P.constant)⟦n⟧) i = ∅ :=
    Set.eq_empty_of_forall_notMem fun y hy =>
      hi ((P.mem_stalkSupport_shift_constant a n i y).1 hy).1
  rw [P.le_zero_iff]
  constructor
  · intro h m hm
    have := h (-n) m
    rw [h₁, topologicalKrullDim_closure (P.schemes.dense_iUnion_range X), neg_neg] at this
    exact this hm
  · intro h i m hm
    rcases eq_or_ne i (-n) with rfl | hi
    · rw [h₁, topologicalKrullDim_closure (P.schemes.dense_iUnion_range X)] at hm
      rw [neg_neg]
      exact h m hm
    · rw [h₂ i hi, topologicalKrullDim_closure_empty] at hm
      exact absurd hm (by simp)

/-- On the point `ᵖD^{≤0}` consists of the complexes without cohomology in positive degrees. -/
theorem PerverseFourFunctorFormalism.le_zero_point_iff (P : PerverseFourFunctorFormalism C D)
    (K : D P.schemes.point) : (P.perverse P.schemes.point).le 0 K ↔
      ∀ i : ℤ, 0 < i → ∀ f : P.constant ⟶ K⟦i⟧, f = 0 := by
  have e (i : ℤ) : ((P.pullback (𝟙 P.schemes.point)).obj K)⟦i⟧ ≅ K⟦i⟧ :=
    (shiftFunctor _ i).mapIso ((P.pullbackId _).app K)
  have h (i : ℤ) : (P.stalkSupport P.schemes P.constant K i).Nonempty ↔
      ∃ f : P.constant ⟶ K⟦i⟧, f ≠ 0 := by
    constructor
    · rintro ⟨y, x, -, f, hf⟩
      obtain rfl := P.schemes.hom_point_ext x (𝟙 _)
      exact ⟨f ≫ (e i).hom, fun h => hf (by rw [← cancel_mono (e i).hom, h, zero_comp])⟩
    · rintro ⟨f, hf⟩
      have y : (P.schemes.scheme.obj P.schemes.point).left := Classical.arbitrary _
      refine ⟨(P.schemes.scheme.map (𝟙 _)).left y, 𝟙 _, ⟨y, rfl⟩, f ≫ (e i).inv, fun h => hf ?_⟩
      rw [← cancel_mono (e i).inv, h, zero_comp]
  simp only [P.le_zero_iff, le_topologicalKrullDim_closure_iff, h]
  constructor
  · intro H i hi f
    by_contra hf
    have := H i 0 ⟨⟨f, hf⟩, rfl⟩
    omega
  · rintro H i n ⟨⟨f, hf⟩, rfl⟩
    by_contra hi
    exact hf (H i (by omega) f)

/-- The constant sheaf on the point is perverse. -/
theorem PerverseFourFunctorFormalism.heart_constant (P : PerverseFourFunctorFormalism C D) :
    (P.perverse P.schemes.point).heart P.constant :=
  P.isLine_constant.mem_heart _ P.le_zero_point_iff

/-- The skyscraper sheaf at a closed point is not the inverse image of a sheaf on the point, if
there is another closed point. -/
theorem PerverseFourFunctorFormalism.isEmpty_skyscraper_iso (P : PerverseFourFunctorFormalism C D)
    {X : C} {x y : P.schemes.point ⟶ X} (h : x ≠ y) (a : X ⟶ P.schemes.point)
    (L : D P.schemes.point) :
    IsEmpty ((P.pushforwardProper x).obj P.constant ≅ (P.pullback a).obj L) := ⟨fun e => by
  have hL : IsZero L := (P.isZero_of_disjoint x y P.constant (P.schemes.disjoint_range h)).of_iso
    ((P.pullbackId _).symm.app L ≪≫ eqToIso (by rw [P.schemes.hom_point_ext (𝟙 _) (y ≫ a)]) ≪≫
      (P.pullbackComp y a).app L ≪≫ (P.pullback y).mapIso e.symm)
  refine P.isLine_constant.not_isZero (((P.pushforwardProper a).map_isZero
    (((P.pullback a).map_isZero hL).of_iso e)).of_iso ?_)
  exact (P.pushforwardProperId _).symm.app P.constant ≪≫
    eqToIso (by rw [P.schemes.hom_point_ext (𝟙 _) (x ≫ a)]) ≪≫
      (P.pushforwardProperComp x a).app P.constant⟩

/-- One category with identity functors for all schemes is not such a formalism, if a scheme has two
closed points. -/
theorem PerverseFourFunctorFormalism.eq_of_eq_const {E : Type*} [Category* E] [Preadditive E]
    [HasZeroObject E] [HasShift E ℤ] [∀ n : ℤ, (shiftFunctor E n).Additive] [Pretriangulated E]
    (P : PerverseFourFunctorFormalism C (fun _ => E)) (hP : P.toFourFunctorFormalism = const C E)
    {X : C} (x y : P.schemes.point ⟶ X) : x = y := by
  by_contra h
  have := P.isZero_of_disjoint x y P.constant (P.schemes.disjoint_range h)
  rw [hP] at this
  exact P.isLine_constant.not_isZero this

end PerverseTStructure

variable [∀ X, IsTriangulated (D X)]

/-- A perverse sheaf has no perverse cohomology off degree `0`: `ᵖH^n K = 0` for `n ≠ 0`.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
theorem PerverseFourFunctorFormalism.isZero_perverseCohomology_obj_of_heart
    (P : PerverseFourFunctorFormalism C D) (X : C) (K : D X) (hK : (P.perverse X).heart K)
    (n : ℤ) (hn : n ≠ 0) : IsZero ((P.perverseCohomology X n).obj K).obj := by
  have : (P.perverse X).IsLE K 0 := (((P.perverse X).mem_heart_iff K).1 hK).1
  have : (P.perverse X).IsGE K 0 := (((P.perverse X).mem_heart_iff K).1 hK).2
  rcases lt_or_gt_of_ne hn with h | h
  · have : (P.perverse X).IsGE (K⟦n⟧) (-n) := (P.perverse X).isGE_shift K 0 n (-n)
    have : (P.perverse X).IsGE (K⟦n⟧) (0 + 1) :=
      (P.perverse X).isGE_of_ge _ (0 + 1) (-n) (by omega)
    exact ((P.perverse X).truncGE 0).map_isZero
      ((P.perverse X).isZero_truncLT_obj_of_isGE (0 + 1) (K⟦n⟧))
  · have : (P.perverse X).IsLE (K⟦n⟧) (-n) := (P.perverse X).isLE_shift K 0 n (-n)
    have : (P.perverse X).IsLE (K⟦n⟧) (-1) :=
      (P.perverse X).isLE_of_le _ (-n) (-1) (by omega)
    exact (P.perverse X).isZero_truncGE_obj_of_isLE (-1) 0 (by omega)
      (((P.perverse X).truncLE 0).obj (K⟦n⟧))

/-- Degrees on `D(Y)` are read perversely through the derived functors: `f^*` commutes with the
shift, so `ᵖH^n(f^*K) ≅ ᵖH^0(f^*(K[n]))`.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
theorem PerverseFourFunctorFormalism.nonempty_perverseCohomology_pullback_obj_iso
    (P : PerverseFourFunctorFormalism C D) {X Y : C} (f : X ⟶ Y) (K : D Y) (n : ℤ) :
    Nonempty (((P.perverseCohomology X n).obj ((P.pullback f).obj K)).obj ≅
      ((P.perverseCohomology X 0).obj ((P.pullback f).obj (K⟦n⟧))).obj) :=
  ⟨((P.perverse X).truncGELE 0 0).mapIso ((((P.pullback f).commShiftIso n).app K).symm ≪≫
    ((shiftFunctorZero (D X) ℤ).app _).symm)⟩

/-- A perverse sheaf `K` is its own `ᵖH^0`.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
theorem PerverseFourFunctorFormalism.perverseCohomology_zero_obj_iso
    (P : PerverseFourFunctorFormalism C D) (X : C) (K : D X) (hK : (P.perverse X).heart K) :
    Nonempty (((P.perverseCohomology X 0).obj K).obj ≅ K) := by
  obtain ⟨h₁, h₂⟩ := ((P.perverse X).mem_heart_iff _).1 hK
  exact ⟨((P.perverse X).truncGELE 0 0).mapIso ((shiftFunctorZero (D X) ℤ).app K) ≪≫
    ((P.perverse X).truncGE 0).mapIso (asIso (((P.perverse X).truncLEι 0).app K)) ≪≫
    (asIso (((P.perverse X).truncGEπ 0).app K)).symm⟩

/-- Cohomological grading: for a perverse sheaf `K`, `ᵖH^1(K[-1]) ≅ K`.
Catalogue: rt-not-derived-category-perverse-sheaves. -/
theorem PerverseFourFunctorFormalism.perverseCohomology_one_shift_obj_iso
    (P : PerverseFourFunctorFormalism C D) (X : C) (K : D X) (hK : (P.perverse X).heart K) :
    Nonempty (((P.perverseCohomology X 1).obj (K⟦(-1 : ℤ)⟧)).obj ≅ K) := by
  obtain ⟨h₁, h₂⟩ := ((P.perverse X).mem_heart_iff _).1 hK
  exact ⟨((P.perverse X).truncGELE 0 0).mapIso
      ((shiftFunctorCompIsoId (D X) (-1 : ℤ) 1 (by omega)).app K) ≪≫
    ((P.perverse X).truncGE 0).mapIso (asIso (((P.perverse X).truncLEι 0).app K)) ≪≫
    (asIso (((P.perverse X).truncGEπ 0).app K)).symm⟩

variable {DF D' DU : Type*} [Category* DF] [Category* D'] [Category* DU] [Preadditive DF]
  [Preadditive D'] [Preadditive DU] [HasZeroObject DF] [HasZeroObject D'] [HasZeroObject DU]
  [HasShift DF ℤ] [HasShift D' ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DF n).Additive]
  [∀ n : ℤ, (shiftFunctor D' n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
  [Pretriangulated DF] [Pretriangulated D'] [Pretriangulated DU]

namespace Recollement

variable (R : Recollement DF D' DU)

/-- (1.4.6.1) `i_*` of `i^! ⟶ i^*` is the composite `i_*i^!K ⟶ K ⟶ i_*i^*K` of adjunction
morphisms.
Catalogue: rt-con-canonical-morphisms-i-i-j-j. -/
theorem iLowerStar_map_iUpperShriekToIUpperStar_app (K : D') :
    R.iLowerStar.map (R.iUpperShriekToIUpperStar.app K) =
      R.adjIShriek.counit.app K ≫ R.adjI.unit.app K := by
  have h2 := IsIso.eq_inv_of_inv_hom_id (R.adjI.right_triangle_components (R.iUpperShriek.obj K))
  have h := R.adjI.unit.naturality (R.adjIShriek.counit.app K)
  dsimp at h
  rw [h, h2]
  simp only [Recollement.iUpperShriekToIUpperStar, NatTrans.comp_app, Functor.comp_obj,
    Functor.whiskerLeft_app, NatIso.isIso_inv_app, Functor.id_obj, Functor.whiskerRight_app,
    Functor.map_comp, Functor.map_inv, Adjunction.inv_counit_map, Adjunction.unit_naturality]

/-- (1.4.6.1) On `i_*A`, identified with `A` through `i^!i_*A ≅ A ≅ i^*i_*A`, the morphism
`i^! ⟶ i^*` is the identity.
Catalogue: rt-con-canonical-morphisms-i-i-j-j. -/
theorem unit_comp_iUpperShriekToIUpperStar_app_comp_counit (A : DF) :
    R.adjIShriek.unit.app A ≫ R.iUpperShriekToIUpperStar.app (R.iLowerStar.obj A) ≫
      R.adjI.counit.app A = 𝟙 A := by
  apply R.adjI.fullyFaithfulROfIsIsoCounit.map_injective
  simp only [Functor.id_obj, Functor.comp_obj, Functor.map_comp,
    iLowerStar_map_iUpperShriekToIUpperStar_app, Category.assoc,
    Adjunction.right_triangle_components, Category.comp_id, Adjunction.left_triangle_components,
    Functor.map_id]

/-- (1.4.6.2) `j^*` of `j_! ⟶ j_*`, identified through `B ≅ j^*j_!B` and `j^*j_*B ≅ B`, is the
identity.
Catalogue: rt-con-canonical-morphisms-i-i-j-j. -/
theorem unit_comp_jUpperStar_map_canonicalMap_app_comp_counit (B : DU) :
    R.adjJShriek.unit.app B ≫ R.jUpperStar.map (R.canonicalMap.app B) ≫
      R.adjJ.counit.app B = 𝟙 B := by
  have h := R.adjJ.counit.naturality ((inv R.adjJShriek.unit).app B)
  dsimp at h
  simp only [Recollement.canonicalMap, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.map_comp, Category.assoc, h]
  simp only [Functor.id_obj, Functor.comp_obj, NatIso.isIso_inv_app,
    Adjunction.left_triangle_components_assoc, IsIso.hom_inv_id]

/-- For the degenerate recollement `U = X` (`F = ∅`), `i^!` is zero and `i^! ⟶ i^*` is
the zero morphism.
Catalogue: rt-con-canonical-morphisms-i-i-j-j. -/
theorem iUpperShriekToIUpperStar_trivialOpen (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] (K : C) :
    IsZero ((trivialOpen C).iUpperShriek.obj K) ∧
      (trivialOpen C).iUpperShriekToIUpperStar.app K = 0 :=
  ⟨isZeroZ C _, (isZeroZ C _).eq_of_src _ _⟩

/-- (1.4.21) On an object `i_*A` of the heart, `ᵖi^!(i_*A) ⟶ ᵖi^*(i_*A)` is an isomorphism.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
theorem isIso_pHeartIUpperShriekToIUpperStar_app_iLowerStar [IsTriangulated DF]
    {tU : TStructure DU} {tF : TStructure DF} (g : R.GluedTStructure tU tF) (A : DF)
    (hA : g.t.heart (R.iLowerStar.obj A)) :
    IsIso ((R.pHeartIUpperShriekToIUpperStar g).app ⟨R.iLowerStar.obj A, hA⟩) := by
  have : IsIso (R.adjIShriek.counit.app (R.iLowerStar.obj A)) :=
    IsIso.of_isIso_fac_left (R.adjIShriek.left_triangle_components A)
  have : IsIso (R.iUpperShriekToIUpperStar.app (R.iLowerStar.obj A)) := by
    dsimp [Recollement.iUpperShriekToIUpperStar]; infer_instance
  dsimp [Recollement.pHeartIUpperShriekToIUpperStar]
  exact Functor.map_isIso (tF.homology 0) (R.iUpperShriekToIUpperStar.app (R.iLowerStar.obj A))

/-- (1.4.21) For the degenerate recollement `U = X` (`F = ∅`), `ᵖi^!A` is zero and
`ᵖi^!A ⟶ ᵖi^*A` is the zero morphism.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
theorem pHeartIUpperShriekToIUpperStar_trivialOpen (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (t' : TStructure (Z C))
    (g : (trivialOpen C).GluedTStructure t t') (A : g.t.heart.FullSubcategory) :
    IsZero (((trivialOpen C).iUpperShriek.pHeart g.t t').obj A) ∧
      ((trivialOpen C).pHeartIUpperShriekToIUpperStar g).app A = 0 :=
  have h := IsZero.of_full_of_faithful_of_isZero t'.heart.ι _ (isZeroZ C _)
  ⟨h, h.eq_of_src _ _⟩

/-- (1.4.21) For the degenerate recollement `U = X`, `ᵖj_! ⟶ ᵖj_*` is an isomorphism.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
theorem isIso_pHeartCanonicalMap_trivialOpen (C : Type*) [Category* C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [Pretriangulated C] [IsTriangulated C] (t : TStructure C) (t' : TStructure (Z C))
    (g : (trivialOpen C).GluedTStructure t t') (B : t.heart.FullSubcategory) :
    IsIso (((trivialOpen C).pHeartCanonicalMap g).app B) := by
  have hc : (trivialOpen C).canonicalMap.app B.obj = 𝟙 _ := by
    simp only [trivialOpen, Functor.id_obj, Recollement.canonicalMap, Adjunction.id_unit,
      Functor.whiskerLeft_id', IsIso.inv_id, NatTrans.comp_app, Functor.comp_obj, NatTrans.id_app,
      Functor.whiskerRight_app, Functor.id_map, Category.comp_id]
  have : IsIso ((trivialOpen C).canonicalMap.app B.obj) := by rw [hc]; exact IsIso.id _
  dsimp [Recollement.pHeartCanonicalMap]
  exact Functor.map_isIso (g.t.homology 0) ((trivialOpen C).canonicalMap.app B.obj)

/-- (1.4.21 b)) `ᵖj^*` of (1.4.21.3) `ᵖj_!B ⟶ ᵖj_*B` is an isomorphism for every `B` in the
heart of `D_U`: `j^*` is t-exact for the glued t-structure, so `ᵖj^*ᵖH^0 = ᵖH^0 j^*` inverts
every morphism that `j^*` inverts, and `j^*` of `j_!B ⟶ j_*B` is `B = B`.
Catalogue: rt-con-canonical-comparison-morphisms-p-i-p-i-p-j-p-j-their-section. -/
theorem isIso_jUpperStar_pHeart_map_pHeartCanonicalMap_app [IsTriangulated D']
    [IsTriangulated DU] {tU : TStructure DU} {tF : TStructure DF} (g : R.GluedTStructure tU tF)
    (B : tU.heart.FullSubcategory) :
    IsIso ((R.jUpperStar.pHeart g.t tU).map ((R.pHeartCanonicalMap g).app B)) := by
  have h := R.unit_comp_jUpperStar_map_canonicalMap_app_comp_counit B.obj
  have : IsIso (R.adjJShriek.unit.app B.obj ≫ R.jUpperStar.map (R.canonicalMap.app B.obj) ≫
      R.adjJ.counit.app B.obj) := by
    rw [h]; exact IsIso.id _
  have := IsIso.of_isIso_comp_left (R.adjJShriek.unit.app B.obj)
    (R.jUpperStar.map (R.canonicalMap.app B.obj) ≫ R.adjJ.counit.app B.obj)
  have := IsIso.of_isIso_comp_right (R.jUpperStar.map (R.canonicalMap.app B.obj))
    (R.adjJ.counit.app B.obj)
  suffices H : ∀ {K L : D'} (f : K ⟶ L), IsIso (R.jUpperStar.map f) →
      IsIso ((R.jUpperStar.pHeart g.t tU).map ((g.t.homology 0).map f)) from
    H (R.canonicalMap.app B.obj) this
  intro K L f _
  let Ψ : D' ⥤ DU := R.jUpperStar ⋙ shiftFunctor DU (0 : ℤ) ⋙ tU.truncGELE 0 0
  let e : shiftFunctor DU (0 : ℤ) ⋙ tU.truncGELE 0 0 ≅ tU.truncGELE 0 0 :=
    Functor.isoWhiskerRight (shiftFunctorZero DU ℤ) _ ≪≫ Functor.leftUnitor _
  have hΨ : ∀ {A B : D'} (u : A ⟶ B), IsIso ((tU.truncGELE 0 0).map (R.jUpperStar.map u)) →
      IsIso (Ψ.map u) := fun u hu =>
    (NatIso.isIso_map_iff e (R.jUpperStar.map u)).2 hu
  have ha : ∀ M : D', IsIso (Ψ.map ((g.t.truncLEι 0).app M)) := fun M => by
    apply hΨ
    have : tU.IsGE (R.jUpperStar.obj ((g.t.truncGE (0 + 1)).obj M)) (0 + 1) :=
      ⟨((g.ge_iff _ _).1 (g.t.ge_of_isGE _ (0 + 1))).1⟩
    have := tU.isIso₁_truncLT_map_of_isGE _
      (R.jUpperStar.map_distinguished _ (g.t.triangleLTGE_distinguished (0 + 1) M)) (0 + 1) this
    have : IsIso ((tU.truncLE 0).map (R.jUpperStar.map ((g.t.truncLEι 0).app M))) := this
    exact Functor.map_isIso (tU.truncGE 0) ((tU.truncLE 0).map _)
  have hb : ∀ M : D', IsIso (Ψ.map ((g.t.truncGEπ 0).app M)) := fun M => by
    apply hΨ
    have : tU.IsLE (R.jUpperStar.obj ((g.t.truncLT 0).obj M)) (-1) :=
      have := g.t.isLE_truncLT_obj M 0 (-1)
      ⟨((g.le_iff _ _).1 (g.t.le_of_isLE _ (-1))).1⟩
    have := tU.isIso₂_truncGE_map_of_isLE _
      (R.jUpperStar.map_distinguished _ (g.t.triangleLTGE_distinguished 0 M)) (-1) 0
      (by omega) this
    have : IsIso ((tU.truncGE 0).map (R.jUpperStar.map ((g.t.truncGEπ 0).app M))) := this
    have : IsIso ((tU.truncLEGE 0 0).map (R.jUpperStar.map ((g.t.truncGEπ 0).app M))) :=
      Functor.map_isIso (tU.truncLE 0) ((tU.truncGE 0).map _)
    exact (NatIso.isIso_map_iff (tU.truncGELEIsoLEGE 0 0) _).2 this
  have hf : IsIso (Ψ.map (f⟦(0 : ℤ)⟧')) := by
    apply hΨ
    rw [← NatIso.naturality_2 (shiftFunctorZero D' ℤ) f]
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.map_comp]
    infer_instance
  have h1 := (g.t.truncLEι 0).naturality (f⟦(0 : ℤ)⟧')
  have h2 := (g.t.truncGEπ 0).naturality ((g.t.truncLE 0).map (f⟦(0 : ℤ)⟧'))
  have := ha (K⟦(0 : ℤ)⟧)
  have := ha (L⟦(0 : ℤ)⟧)
  have := hb ((g.t.truncLE 0).obj (K⟦(0 : ℤ)⟧))
  have := hb ((g.t.truncLE 0).obj (L⟦(0 : ℤ)⟧))
  have hc : IsIso (Ψ.map ((g.t.truncGELE 0 0).map (f⟦(0 : ℤ)⟧'))) := by
    have k1 : IsIso (Ψ.map ((g.t.truncLE 0).map (f⟦(0 : ℤ)⟧'))) := by
      have := congrArg Ψ.map h1
      simp only [Functor.map_comp, Functor.id_map] at this
      have : IsIso (Ψ.map ((g.t.truncLE 0).map (f⟦(0 : ℤ)⟧')) ≫
          Ψ.map ((g.t.truncLEι 0).app _)) := by
        rw [this]; infer_instance
      exact IsIso.of_isIso_comp_right _ (Ψ.map ((g.t.truncLEι 0).app _))
    have := congrArg Ψ.map h2
    simp only [Functor.map_comp, Functor.id_map] at this
    have : IsIso (Ψ.map ((g.t.truncGEπ 0).app _) ≫
        Ψ.map ((g.t.truncGE 0).map ((g.t.truncLE 0).map (f⟦(0 : ℤ)⟧')))) := by
      rw [← this]; infer_instance
    have : IsIso (Ψ.map ((g.t.truncGEπ 0).app _) ≫
        Ψ.map ((g.t.truncGELE 0 0).map (f⟦(0 : ℤ)⟧'))) := this
    exact IsIso.of_isIso_comp_left (Ψ.map ((g.t.truncGEπ 0).app _)) _
  exact (isIso_iff_of_reflects_iso _ tU.heart.ι).1 hc

end Recollement

end Triangulated

end CategoryTheory
