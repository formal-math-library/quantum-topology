/-
Tests for the 2-groupoid of braided fusion categories.
-/
import Canon.CategoryTheory.Bicategory.Quotient
import Canon.CategoryTheory.Monoidal.Fusion.BraidedEquivalenceBicategory
import Canon.Lemmas.FurtherTheory.OrthogonalGroup.Isometry
import Canon.Lemmas.FurtherTheory.VecG.IdentityAutomorphisms
import Canon.Lemmas.TensorCat.BraidedFusionBundle
import Canon.Lemmas.TensorCat.Picard.InversionExample
import Canon.Lemmas.TensorCat.MonoidRep
import Canon.Lemmas.TensorCat.PairVec
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SignRep
import Canon.Lemmas.TensorCat.SimpleBicone
import Canon.Lemmas.TensorCat.SimpleUnit
import Canon.TensorCat.Basic.Sanity
import Canon.TensorCat.Simples
import Mathlib.CategoryTheory.Action.Limits
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Tests for `EqBr`

* The lines of `ℤ/3` are an object; inversion is a 1-endomorphism that is not isomorphic to the
  identity.
* The unit object of an object is not zero.
* 1-morphisms preserve the braiding and compose left to right.
* All 1-morphisms have inverses up to 2-isomorphism and all 2-morphisms are invertible.
* The identity of the vector spaces graded by `ℤ/3` has three automorphisms, the characters of
  `ℤ/3`.
* The truncation is a groupoid, in which the lines of `ℤ/3` have two automorphisms.
* The objects are the braided fusion categories of `TensorCat.BraidedFusionCategory`, bundled.
* `Rep(ℤ/2)` with the exchange of factors is an object of rank two; with the Koszul sign it is
  another one, on the same fusion category, and no 1-morphism joins the two; the double braiding
  of the lines of `ℤ/3` is not the identity.
* Pairs of vector spaces, representations of `ℤ/2` in characteristic two and representations of
  the sequences of signs carry no object.
* Over an algebraically closed field of characteristic zero an object is a braiding on a rigid
  bilinear semisimple abelian monoidal category with finite-dimensional spaces of morphisms,
  finitely many simple objects and simple unit.
-/

noncomputable section

namespace CategoryTheory.BraidedEquivalenceBicategorySanity

open MonoidalCategory Functor.LaxMonoidal TensorCat.InversionExample

universe w v u

attribute [local instance] linesBraided lines_isFusion

/-- The lines of `ℤ/3`, as an object. -/
def threeLines : BraidedFusionCat ℂ where
  carrier := lines.carrier

/-- **Real example.**  Inversion is a 1-morphism that is not isomorphic to the identity. -/
theorem exists_not_iso_id :
    ∃ f : threeLines ⟶ threeLines, IsEmpty (f ≅ 𝟙 threeLines) :=
  ⟨inversionAut, ⟨fun e => inversionAut_ne_one (congr_toSkeleton_of_iso e)⟩⟩

variable {k : Type w} [Field k] {A B D : BraidedFusionCat.{w, v, u} k}

/-- **Non-example.**  In an object the identity of the unit is not zero, so a zero category is
no object. -/
theorem id_unit_ne_zero (A : BraidedFusionCat.{w, v, u} k) : 𝟙 (𝟙_ A.carrier) ≠ 0 := by
  intro h
  refine one_ne_zero (α := k) ((TensorCat.IsFusion.unit_end (k := k) (C := A.carrier)).1 ?_)
  rw [map_one, map_zero]
  exact h

/-- A 1-morphism preserves the braiding. -/
theorem preserves_braiding (f : A ⟶ B) (X Y : A.carrier) :
    μ f.of.obj.toFunctor X Y ≫ f.of.obj.toFunctor.map (β_ X Y).hom =
      (β_ (f.of.obj.toFunctor.obj X) (f.of.obj.toFunctor.obj Y)).hom ≫
        μ f.of.obj.toFunctor Y X :=
  f.of.property.2.2.2 X Y

/-- Composition applies the first factor first. -/
theorem comp_obj (f : A ⟶ B) (g : B ⟶ D) (X : A.carrier) :
    (f ≫ g).of.obj.toFunctor.obj X = g.of.obj.toFunctor.obj (f.of.obj.toFunctor.obj X) :=
  rfl

/-- Every 1-morphism is invertible up to a 2-isomorphism. -/
theorem exists_inverse (f : A ⟶ B) :
    ∃ g : B ⟶ A, Nonempty (f ≫ g ≅ 𝟙 A) ∧ Nonempty (g ≫ f ≅ 𝟙 B) :=
  ⟨BraidedEquivalenceGroupoid.inv f, ⟨BraidedEquivalenceGroupoid.compInvIso f⟩,
    ⟨BraidedEquivalenceGroupoid.invCompIso f⟩⟩

/-- Every 2-morphism is invertible. -/
theorem two_morphism_isIso {f g : A ⟶ B} (η : f ⟶ g) : IsIso η :=
  inferInstanceAs (IsIso (C := BraidedEquivalenceGroupoid k A.carrier B.carrier) η)

/-- Complex vector spaces graded by `ℤ/3`, with the exchange of factors, as an object. -/
def gradedSpaces : BraidedFusionCat ℂ where
  carrier := TensorCat.VecG ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle
    (1 : groupCohomology.mulAbelianCocycles₃ (Multiplicative (ZMod 3)) ℂˣ))

/-- The 2-morphism of a character of `ℤ/3`. -/
def characterCell (χ : Multiplicative (ZMod 3) →* ℂˣ) : 𝟙 gradedSpaces ⟶ 𝟙 gradedSpaces :=
  BraidedEquivalenceGroupoid.homMk (TensorCat.VecG.characterIso _ χ).hom
    (TensorCat.VecG.isMonoidal_characterIso χ) (TensorCat.VecG.characterIso _ χ).isIso_hom

/-- **Value.**  The 2-automorphisms of the identity of the vector spaces graded by `ℤ/3` are the
three characters of `ℤ/3`. -/
theorem card_identity_automorphisms : Nat.card (𝟙 gradedSpaces ⟶ 𝟙 gradedSpaces) = 3 := by
  have h : Function.Bijective characterCell := by
    refine ⟨fun χ χ' h => ?_, fun η => ?_⟩
    · exact TensorCat.VecG.characterIso_injective (congrArg BraidedEquivalenceGroupoid.natTrans h)
    · have h : NatTrans.IsMonoidal (F₁ := 𝟭 gradedSpaces.carrier) (F₂ := 𝟭 gradedSpaces.carrier)
          (BraidedEquivalenceGroupoid.natTrans η) := η.iso.hom.hom.isMonoidal
      obtain ⟨χ, h⟩ := @TensorCat.VecG.exists_eq_characterIso ℂ _ (Multiplicative (ZMod 3)) _
        (groupCohomology.mulAbelianCocycles₃.toCocycle 1) (BraidedEquivalenceGroupoid.natTrans η) h
      exact ⟨χ, BraidedEquivalenceGroupoid.hom_ext fun X => (NatTrans.congr_app h X).symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ h),
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity]
  simp

/-- An object carries a structure of braided fusion category, with its own braiding. -/
theorem exists_structure {K : Type w} [Field K] (X : BraidedFusionCat.{w, v, u} K) :
    ∃ S : TensorCat.BraidedFusionCategory K X.carrier, S.braiding = X.braided :=
  X.exists_braidedFusionCategory

/-- Every structure of a braided fusion category is bundled by an object with the same category,
tensor product and braiding. -/
theorem exists_object {K : Type w} [Field K] {C : Type u} [c : Category.{v} C] [Preadditive C]
    [Linear K C] [m : MonoidalCategory C] (S : TensorCat.BraidedFusionCategory K C) :
    ∃ X : BraidedFusionCat.{w, v, u} K,
      X.carrier = C ∧ HEq X.category c ∧ HEq X.monoidal m ∧ HEq X.braided S.braiding :=
  BraidedFusionCat.exists_eq_braidedFusionCategory S

section Examples

/-- The exchange of factors, without sign, as a braiding of the representations of `ℤ/2`. -/
@[implicit_reducible] def exchange : BraidedCategory TensorCat.SVec.1 :=
  (inferInstance : BraidedCategory TensorCat.SVec.Rep)

/-- **Real example.**  `Rep(ℤ/2)` over `ℂ` with the exchange of factors. -/
def repTwo : BraidedFusionCat.{0, 0, 1} ℂ where
  carrier := TensorCat.SVec.1
  braided := exchange
  isFusion := TensorCat.SVec.isFusion

/-- The braiding of `Rep(ℤ/2)` is symmetric. -/
theorem repTwo_symmetry (X Y : repTwo.carrier) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) :=
  SymmetricCategory.symmetry (C := TensorCat.SVec.Rep) X Y

/-- **Value.**  `Rep(ℤ/2)` has rank two: its simple objects are the unit and the sign line. -/
theorem rank_repTwo : TensorCat.rank repTwo.carrier = 2 := by
  open TensorCat in
  have hu : Simple (𝟙_ SVec.1) := SVec.simple_unit
  have hf : Simple SVec.fermion := SVec.simple_fermion
  change Nat.card (TensorCat.SimpleClass TensorCat.SVec.1) = 2
  refine Nat.card_eq_two_iff.2 ⟨TensorCat.SimpleClass.mk (𝟙_ SVec.1), TensorCat.SimpleClass.mk SVec.fermion,
    fun h => ?_, Set.eq_univ_of_forall fun a => ?_⟩
  · obtain ⟨e⟩ := _root_.Quotient.exact h
    exact SVec.not_nonempty_fermion_iso_unit ⟨e.symm⟩
  · obtain ⟨X, rfl⟩ := _root_.Quotient.exists_rep a
    have := X.2
    rcases SVec.nonempty_iso_unit_or_fermion_of_simple X.1 with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    exacts [Or.inl (_root_.Quotient.sound ⟨e⟩), Or.inr (_root_.Quotient.sound ⟨e⟩)]

/-- The same fusion category with the Koszul sign in the braiding. -/
def sVec : BraidedFusionCat.{0, 0, 1} ℂ where
  carrier := TensorCat.SVec.1
  braided := TensorCat.SVec.instSymmetricCategory.toBraidedCategory
  isFusion := TensorCat.SVec.isFusion

/-- The braiding is chosen: in `Rep(ℤ/2)` the sign line braids with itself by `1`, in the other
object on the same fusion category by `-1`. -/
theorem braiding_is_chosen :
    (BraidedCategory.braiding (C := repTwo.carrier) TensorCat.SVec.fermion
        TensorCat.SVec.fermion).hom = 𝟙 _ ∧
      (BraidedCategory.braiding (C := sVec.carrier) TensorCat.SVec.fermion
        TensorCat.SVec.fermion).hom = -𝟙 _ :=
  ⟨TensorCat.SVec.swap_fermion_fermion, TensorCat.SVec.braiding_fermion_fermion⟩

/-- 1-morphisms are braided: none joins `Rep(ℤ/2)` with the exchange of factors to the object with
the Koszul sign, on the same fusion category. -/
theorem isEmpty_repTwo_sVec : IsEmpty (repTwo ⟶ sVec) := by
  refine ⟨fun f => ?_⟩
  open TensorCat.SVec in
  let F : TensorCat.SVec.1 ⥤ TensorCat.SVec.1 := f.of.obj.toFunctor
  let _ : F.LaxMonoidal := f.of.obj.laxMonoidal
  obtain ⟨⟨hε, hμ⟩, ⟨_, _⟩, hE, hβ⟩ := f.of.property
  have hE : F.IsEquivalence := hE
  have hμ : IsIso (μ F TensorCat.SVec.fermion TensorCat.SVec.fermion) :=
    hμ TensorCat.SVec.fermion TensorCat.SVec.fermion
  have hε : IsIso (ε F) := hε
  let x : TensorCat.SVec.1 := F.obj TensorCat.SVec.fermion
  have hx : (β_ x x).hom = 𝟙 _ := by
    have h : μ F TensorCat.SVec.fermion TensorCat.SVec.fermion ≫ F.map
        (BraidedCategory.braiding (C := repTwo.carrier) TensorCat.SVec.fermion
          TensorCat.SVec.fermion).hom = (β_ x x).hom ≫ μ F _ _ :=
      hβ TensorCat.SVec.fermion TensorCat.SVec.fermion
    rw [braiding_is_chosen.1] at h
    rw [← cancel_mono (μ F TensorCat.SVec.fermion TensorCat.SVec.fermion), ← h, Category.id_comp]
    exact (congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _)
  have hs : Simple x := by
    have : Simple ((𝟭 TensorCat.SVec.1).obj TensorCat.SVec.fermion) :=
      TensorCat.SVec.simple_fermion
    have : Simple (F.asEquivalence.inverse.obj x) :=
      Simple.of_iso (F.asEquivalence.unitIso.app TensorCat.SVec.fermion).symm
    exact F.asEquivalence.inverse.simple_of_simple_obj x
  rcases TensorCat.SVec.nonempty_iso_unit_or_fermion_of_simple x with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
  · exact TensorCat.SVec.not_nonempty_fermion_iso_unit
      ⟨F.preimageIso (i ≪≫ asIso (ε F))⟩
  · have h := BraidedCategory.braiding_naturality i.hom i.hom
    rw [hx, Category.id_comp, TensorCat.SVec.braiding_fermion_fermion, Preadditive.comp_neg,
      Category.comp_id] at h
    have h0 : (i.hom ⊗ₘ i.hom) = 0 := by
      have h2 : (2 : ℂ) • (i.hom ⊗ₘ i.hom) = 0 := by
        rw [two_smul]
        nth_rewrite 1 [← h]
        exact neg_add_cancel _
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    obtain ⟨j⟩ := TensorCat.SVec.nonempty_fermion_tensor_fermion_iso_unit
    refine id_nonzero (𝟙_ TensorCat.SVec.1) ?_
    rw [← j.inv_hom_id, ← Category.id_comp j.hom, ← MonoidalCategory.id_tensorHom_id,
      ← i.inv_hom_id, ← MonoidalCategory.tensorHom_comp_tensorHom, h0]
    simp

/-- The braiding need not be symmetric: the double braiding of the line of degree one of `ℤ/3`
with itself is not the identity. -/
theorem exists_not_symmetric :
    ∃ (A : BraidedFusionCat.{0, 0, 1} ℂ) (X Y : A.carrier),
      (β_ X Y).hom ≫ (β_ Y X).hom ≠ 𝟙 (X ⊗ Y) := by
  refine ⟨threeLines, TensorCat.VecG.single ℂ _ (Multiplicative.ofAdd 1),
    TensorCat.VecG.single ℂ _ (Multiplicative.ofAdd 1), fun h => ?_⟩
  have h' := (TensorCat.VecG.double_braiding_single (ζ := cocycle) (Multiplicative.ofAdd 1)
    (Multiplicative.ofAdd 1)).symm.trans h
  have hs : ((cocycle.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) *
      cocycle.1.2 (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) : ℂˣ) : ℂ) = 1 := by
    have hmat := congrArg (fun φ => TensorCat.VecG.mat φ (PUnit.unit, PUnit.unit)
      (PUnit.unit, PUnit.unit)) h'
    have hone : TensorCat.VecG.mat (𝟙 (TensorCat.VecG.single ℂ
        (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle) (Multiplicative.ofAdd 1) ⊗
        TensorCat.VecG.single ℂ (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle)
          (Multiplicative.ofAdd 1))) (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 :=
      TensorCat.VecG.mat_id_apply_self _ _
    simp at hmat ⊢
    exact hmat.trans hone
  have h2 : root ^ (2 : ℕ) = 1 := by
    have h3 : character (1 * 1) * character (1 * 1) = 1 := Units.ext hs
    rw [one_mul, ← AddChar.map_add_eq_mul, character, AddChar.zmodChar_apply] at h3
    exact h3
  exact absurd ((isPrimitiveRoot_root.pow_eq_one_iff_dvd 2).1 h2) (by decide)

/-- An object is given by a category with linear monoidal structure and braiding. -/
theorem isFusion_of_carrier {K : Type w} [Field K] {C : Type u} [c : Category.{v} C]
    [p : Preadditive C] [l : Linear K C] [m : MonoidalCategory C]
    (A : BraidedFusionCat.{w, v, u} K) (h : A.carrier = C) (hc : HEq A.category c)
    (hp : HEq A.preadditive p) (hl : HEq A.linear l) (hm : HEq A.monoidal m) :
    TensorCat.IsFusion K C := by
  obtain ⟨D⟩ := A
  dsimp only at h hc hp hl hm
  subst h
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hp
  obtain rfl := eq_of_heq hl
  obtain rfl := eq_of_heq hm
  exact ‹TensorCat.IsFusion K D›

/-- **Non-example.**  No object is carried by pairs of vector spaces: the unit is not simple. -/
theorem no_object_pairs (K : Type) [Field K] :
    ¬ ∃ A : BraidedFusionCat.{0, 0, 1} K,
      A.carrier = (Discrete Limits.WalkingPair ⥤ FGModuleCat.{0} K) ∧
        HEq A.category
          (inferInstance : Category (Discrete Limits.WalkingPair ⥤ FGModuleCat.{0} K)) ∧
        HEq A.preadditive
          (inferInstance : Preadditive (Discrete Limits.WalkingPair ⥤ FGModuleCat.{0} K)) ∧
        HEq A.linear
          (inferInstance : Linear K (Discrete Limits.WalkingPair ⥤ FGModuleCat.{0} K)) ∧
        HEq A.monoidal
          (inferInstance : MonoidalCategory (Discrete Limits.WalkingPair ⥤ FGModuleCat.{0} K)) :=
  fun ⟨A, h, hc, hp, hl, hm⟩ =>
    TensorCat.pairFGModuleCat_unit_end_not_surjective
      (isFusion_of_carrier A h hc hp hl hm).unit_end.2

/-- **Non-example.**  No object is carried by the representations of `ℤ/2` in characteristic
two, which are not semisimple. -/
theorem no_object_modular (K : Type) [Field K] [CharP K 2] :
    ¬ ∃ A : BraidedFusionCat.{0, 0, 1} K,
      A.carrier = FDRep K (Multiplicative (ZMod 2)) ∧
        HEq A.category (inferInstance : Category (FDRep K (Multiplicative (ZMod 2)))) ∧
        HEq A.preadditive (inferInstance : Preadditive (FDRep K (Multiplicative (ZMod 2)))) ∧
        HEq A.linear (inferInstance : Linear K (FDRep K (Multiplicative (ZMod 2)))) ∧
        HEq A.monoidal
          (inferInstance : MonoidalCategory (FDRep K (Multiplicative (ZMod 2)))) :=
  fun ⟨A, h, hc, hp, hl, hm⟩ =>
    TensorCat.BasicSanity.not_isFusion_fdRep_cyclicTwo K (isFusion_of_carrier A h hc hp hl hm)

/-- **Non-example.**  No object is carried by the representations of the sequences of signs,
which are semisimple and symmetric with infinitely many simple objects. -/
theorem no_object_infinite_rank :
    ¬ ∃ A : BraidedFusionCat.{0, 0, 1} ℂ,
      A.carrier = FDRep ℂ (ℕ → ℤˣ) ∧
        HEq A.category (inferInstance : Category (FDRep ℂ (ℕ → ℤˣ))) ∧
        HEq A.preadditive (inferInstance : Preadditive (FDRep ℂ (ℕ → ℤˣ))) ∧
        HEq A.linear (inferInstance : Linear ℂ (FDRep ℂ (ℕ → ℤˣ))) ∧
        HEq A.monoidal (inferInstance : MonoidalCategory (FDRep ℂ (ℕ → ℤˣ))) :=
  fun ⟨A, h, hc, hp, hl, hm⟩ =>
    TensorCat.BasicSanity.not_isFusion_fdRep_signs ℂ
      (by rw [ringChar.eq_zero]; decide) (isFusion_of_carrier A h hc hp hl hm)

end Examples

section SourceField

/-- Over the source's fields every object has the source's properties: it is rigid, bilinear,
semisimple, with finite-dimensional spaces of morphisms, finitely many simple objects and a
simple unit. -/
theorem source_properties {K : Type w} [Field K] [IsAlgClosed K] [CharZero K]
    (A : BraidedFusionCat.{w, v, u} K) :
    Nonempty (RigidCategory A.carrier) ∧
      (∃ hp : MonoidalPreadditive A.carrier, @MonoidalLinear K _ A.carrier _ _ _ _ hp) ∧
      TensorCat.IsSemisimple A.carrier ∧ (∀ X Y : A.carrier, Module.Finite K (X ⟶ Y)) ∧
      Finite (TensorCat.SimpleClass A.carrier) ∧ Simple (𝟙_ A.carrier) := by
  have h := A.isFusion
  refine ⟨h.rigid, ⟨h.monoidalPreadditiveB, h.monoidalLinear⟩,
    h.toIsMultifusion.toIsSemisimple, h.finite_hom, ?_,
    TensorCat.IsFusion.simple_unit K A.carrier⟩
  obtain ⟨n, S, hS, hall⟩ := h.finite_simples
  refine Finite.of_surjective
    (fun i : Fin n => @TensorCat.SimpleClass.mk A.carrier _ _ (S i) (hS i)) fun a => ?_
  obtain ⟨⟨X, hX⟩, rfl⟩ := _root_.Quotient.exists_rep a
  obtain ⟨i, ⟨e⟩⟩ := hall X hX
  exact ⟨i, _root_.Quotient.sound ⟨e.symm⟩⟩

/-- Conversely, over the source's fields a braiding on a rigid bilinear semisimple abelian
monoidal category with finite-dimensional spaces of morphisms, finitely many simple objects and
simple unit is an object. -/
theorem exists_of_source {K : Type} [Field K] [IsAlgClosed K] [CharZero K] {C : Type}
    [c : Category.{0} C] [a : Abelian C] [Linear K C] [m : MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear K C] [b : BraidedCategory C]
    (hr : Nonempty (RigidCategory C)) (hfin : ∀ X Y : C, Module.Finite K (X ⟶ Y))
    (hss : TensorCat.IsSemisimple C) [Finite (TensorCat.SimpleClass C)]
    [Simple (𝟙_ C)] :
    ∃ A : BraidedFusionCat.{0, 0, 0} K,
      A.carrier = C ∧ HEq A.category c ∧ HEq A.monoidal m ∧ HEq A.braided b := by
  have hb : Limits.HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (TensorCat.SimpleClass C)
  have hmulti : TensorCat.IsMultifusion K C :=
    { abelian := ⟨a, rfl⟩
      finite_hom := hfin
      hasFiniteLength := fun X => TensorCat.BasicSanity.hasFiniteLength_of_isSemisimpleObject
        (hss.isSemisimpleObject X)
      rigid := hr
      monoidalPreadditiveB := ‹_›
      monoidalLinear := ‹_›
      isSemisimpleObject := hss.isSemisimpleObject
      enoughProjectives := ⟨fun X =>
        ⟨{ p := X, f := 𝟙 X
           projective := TensorCat.BasicSanity.projective_of_isSemisimple X }⟩⟩
      finite_simples := ⟨n, fun i => (e.symm i).out, fun _ => inferInstance, fun X hX => by
        refine ⟨e (TensorCat.SimpleClass.mk X), ?_⟩
        dsimp only
        rw [e.symm_apply_apply]
        exact ⟨(Classical.choice (_root_.Quotient.mk_out (s := TensorCat.simpleSetoid C)
          ⟨X, hX⟩)).symm⟩⟩ }
  have hF : TensorCat.IsFusion K C :=
    TensorCat.BasicSanity.isFusion_iff_simple_unit.2 ⟨hmulti, ‹_›⟩
  exact ⟨{ carrier := C }, rfl, HEq.rfl, HEq.rfl, HEq.rfl⟩

end SourceField

end CategoryTheory.BraidedEquivalenceBicategorySanity

namespace ComplementaryLemmas.BraidedEquivalences

open CategoryTheory Bicategory TensorCat TensorCat.InversionExample FurtherTheory
  BraidedEquivalenceBicategorySanity MonoidalCategory

universe w v u

attribute [local instance] linesBraided lines_isFusion

variable {k : Type w} [Field k] {A B : BraidedFusionCat.{w, v, u} k}

/-- The truncation is a groupoid: every class of braided equivalences is invertible. -/
theorem isGroupoid_ho : IsGroupoid (Ho (BraidedFusionCat.{w, v, u} k)) where
  all_isIso f := by
    induction f using Quotient.inductionOn with | _ f =>
    exact ⟨Ho.homMk (BraidedEquivalenceGroupoid.inv f),
      Quotient.sound ⟨BraidedEquivalenceGroupoid.compInvIso f⟩,
      Quotient.sound ⟨BraidedEquivalenceGroupoid.invCompIso f⟩⟩

/-- Two braided equivalences agree in the truncation if and only if there is a monoidal natural
isomorphism between them. -/
theorem homMk_eq_iff (f g : A ⟶ B) : Ho.homMk f = Ho.homMk g ↔
    ∃ τ : f.of.obj.toFunctor ≅ g.of.obj.toFunctor, NatTrans.IsMonoidal τ.hom :=
  Quotient.eq.trans ⟨fun ⟨e⟩ => ⟨asIso (BraidedEquivalenceGroupoid.natTrans e.hom),
    e.hom.iso.hom.hom.isMonoidal⟩, fun ⟨τ, hτ⟩ => ⟨BraidedEquivalenceGroupoid.isoMk τ hτ⟩⟩

/-- **Value.**  In the truncation the lines of `ℤ/3` have two automorphisms, the identity and
inversion. -/
theorem card_ho_threeLines : Nat.card (Ho.mk threeLines ⟶ Ho.mk threeLines) = 2 := by
  refine (natCard_braidedAutGroup (k := ℂ) (C := VecG ℂ
    (groupCohomology.mulAbelianCocycles₃.toCocycle cocycle)) (VecG.isGroupOfSimples_single ℂ _)
      (VecG.braiding_single_self _)).trans ?_
  have h : ∀ (σ : MulAut (Multiplicative (ZMod 3))) (g : Multiplicative (ZMod 3)),
      (σ g).toAdd * (σ g).toAdd = g.toAdd * g.toAdd := by decide
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun σ g => congrArg character (h σ g))).trans
    ((Nat.card_eq_fintype_card (α := MulAut (Multiplicative (ZMod 3)))).trans (by decide))

end ComplementaryLemmas.BraidedEquivalences

end
