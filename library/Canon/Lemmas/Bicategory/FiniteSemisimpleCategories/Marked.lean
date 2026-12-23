/-
The 2-category of finite semisimple categories with marked classes of objects.
-/
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.Objects
import Canon.Lemmas.Bicategory.FiniteSemisimpleCategories.SumRetract

/-!
# Finite semisimple categories with marked parts

Fix an index type `L` and a condition `Q`.  The objects of `FinSemisimpleLinCat.Marked k L Q` are
finite semisimple categories with classes of objects `part l`, each closed under retracts of
finite sums, that satisfy `Q`; the 1-morphisms are the linear functors that send each part into
the part with the same index and the 2-morphisms are all natural transformations.  These are the
models in which all but one of the axioms of a finite semisimple 2-category hold.

## Main results

* `CategoryTheory.FinSemisimpleLinCat.Marked.linearIsFiniteSemisimple_hom`
* `CategoryTheory.FinSemisimpleLinCat.Marked.hasFiniteDirectSums`
* `CategoryTheory.FinSemisimpleLinCat.Marked.hasAdjoints`: for gradings.
* `CategoryTheory.FinSemisimpleLinCat.Marked.exists_monadSplitting`: for conditions stable
  under pulling back along a separable adjunction.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Semisimple CategoryTheory.Bicategory

universe v

namespace CategoryTheory.FinSemisimpleLinCat

variable {k : Type v} [Field k]

/-- Classes of objects of a finite semisimple category, indexed by `L` and closed under retracts
of finite sums. -/
structure Marking (L : Type) (C : FinSemisimpleLinCat.{v, v, v + 1} k) where
  /-- The class of objects with a given index. -/
  part : L → ObjectProperty C.carrier
  /-- Each class is closed under retracts of finite sums. -/
  of_sumRetract : ∀ l X, IsSumRetractOf (part l) X → part l X

attribute [local instance] prodPreadditive prodLinear

variable {L : Type} {C D : FinSemisimpleLinCat.{v, v, v + 1} k}

namespace Marking

variable (M : Marking L C)

/-- Zero objects lie in every part. -/
theorem part_of_isZero (l : L) {X : C} (h : IsZero X) : M.part l X :=
  M.of_sumRetract l X (IsSumRetractOf.of_isZero h)

/-- Retracts of objects of a part lie in it. -/
theorem part_of_retract (l : L) {X A : C} (hA : M.part l A) (s : X ⟶ A) (t : A ⟶ X)
    (h : s ≫ t = 𝟙 X) : M.part l X :=
  M.of_sumRetract l X (IsSumRetractOf.of_retract hA s t h)

/-- The parts are closed under isomorphism. -/
theorem part_of_iso (l : L) {X A : C} (hA : M.part l A) (e : X ≅ A) : M.part l X :=
  M.part_of_retract l hA e.hom e.inv e.hom_inv_id

/-- A grading: the parts are orthogonal and every object is a sum of objects in them. -/
structure IsGrading : Prop where
  /-- Morphisms between different parts vanish. -/
  eq_zero : ∀ l m, l ≠ m → ∀ A B, M.part l A → M.part m B → ∀ f : A ⟶ B, f = 0
  /-- The parts generate. -/
  generating : ∀ X, IsSumRetractOf (fun A => ∃ l, M.part l A) X

/-- A grading in which no part is zero unless all are. -/
structure IsBalanced : Prop extends IsGrading M where
  /-- If one part is zero then so is each. -/
  isZero_of_isZero : ∀ l m, (∀ X, M.part l X → IsZero X) → ∀ X, M.part m X → IsZero X

/-- The marking of a product by the products of the parts. -/
def prod [IsAlgClosed k] (N : Marking L D) : Marking L (prod C D) where
  part l X := M.part l X.1 ∧ N.part l X.2
  of_sumRetract l _ h :=
    haveI : (CategoryTheory.Prod.fst C.carrier D.carrier).Additive := ⟨rfl⟩
    haveI : (CategoryTheory.Prod.snd C.carrier D.carrier).Additive := ⟨rfl⟩
    ⟨M.of_sumRetract l _
      (h.map (CategoryTheory.Prod.fst C.carrier D.carrier) fun _ hA => hA.1),
    N.of_sumRetract l _
      (h.map (CategoryTheory.Prod.snd C.carrier D.carrier) fun _ hA => hA.2)⟩

/-- The marking pulled back along a functor. -/
def comap (r : D ⟶ C) : Marking L D where
  part l Y := M.part l (r.functor.obj Y)
  of_sumRetract l _ h := M.of_sumRetract l _ (h.map r.functor fun _ hA => hA)

end Marking

/-- A finite semisimple category with a marking that satisfies the condition `Q`. -/
structure Marked (k : Type v) [Field k] (L : Type)
    (Q : ∀ C : FinSemisimpleLinCat.{v, v, v + 1} k, Marking L C → Prop) where
  /-- The category. -/
  cat : FinSemisimpleLinCat.{v, v, v + 1} k
  /-- Its marking. -/
  marking : Marking L cat
  /-- The condition holds. -/
  prop : Q cat marking

namespace Marked

variable {Q : ∀ C : FinSemisimpleLinCat.{v, v, v + 1} k, Marking L C → Prop}

/-- The functors that send each part into the part with the same index. -/
def preserving (a b : Marked k L Q) : ObjectProperty (a.cat ⟶ b.cat) := fun F =>
  ∀ l X, a.marking.part l X → b.marking.part l (F.functor.obj X)

instance : CategoryStruct (Marked k L Q) where
  Hom a b := (preserving a b).FullSubcategory
  id a := ⟨𝟙 a.cat, fun _ _ h => h⟩
  comp F G := ⟨F.obj ≫ G.obj, fun l _ h => G.property l _ (F.property l _ h)⟩

instance homCategory (a b : Marked k L Q) : Category (a ⟶ b) :=
  inferInstanceAs (Category (preserving a b).FullSubcategory)

instance : Bicategory (Marked k L Q) where
  homCategory := homCategory
  whiskerLeft F _ _ η := ObjectProperty.homMk (F.obj ◁ η.hom)
  whiskerRight η H := ObjectProperty.homMk (η.hom ▷ H.obj)
  associator F G H := ObjectProperty.isoMk _ (α_ F.obj G.obj H.obj)
  leftUnitor F := ObjectProperty.isoMk _ (λ_ F.obj)
  rightUnitor F := ObjectProperty.isoMk _ (ρ_ F.obj)
  whiskerLeft_id F G := ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_id F.obj G.obj)
  whiskerLeft_comp F _ _ _ η θ :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerLeft_comp F.obj η.hom θ.hom)
  id_whiskerLeft η := ObjectProperty.hom_ext _ (Bicategory.id_whiskerLeft η.hom)
  comp_whiskerLeft F G _ _ η :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerLeft F.obj G.obj η.hom)
  id_whiskerRight F G := ObjectProperty.hom_ext _ (Bicategory.id_whiskerRight F.obj G.obj)
  comp_whiskerRight η θ H :=
    ObjectProperty.hom_ext _ (Bicategory.comp_whiskerRight η.hom θ.hom H.obj)
  whiskerRight_id η := ObjectProperty.hom_ext _ (Bicategory.whiskerRight_id η.hom)
  whiskerRight_comp η G H :=
    ObjectProperty.hom_ext _ (Bicategory.whiskerRight_comp η.hom G.obj H.obj)
  whisker_assoc F _ _ η H :=
    ObjectProperty.hom_ext _ (Bicategory.whisker_assoc F.obj η.hom H.obj)
  whisker_exchange η θ := ObjectProperty.hom_ext _ (Bicategory.whisker_exchange η.hom θ.hom)
  pentagon F G H I := ObjectProperty.hom_ext _ (Bicategory.pentagon F.obj G.obj H.obj I.obj)
  triangle F G := ObjectProperty.hom_ext _ (Bicategory.triangle F.obj G.obj)

instance homPreadditive (a b : Marked k L Q) : Preadditive (a ⟶ b) :=
  inferInstanceAs (Preadditive (preserving a b).FullSubcategory)

instance homLinear (a b : Marked k L Q) : Linear k (a ⟶ b) :=
  inferInstanceAs (Linear k (preserving a b).FullSubcategory)

/-- Preservation of parts passes to retracts of finite sums of functors. -/
theorem preserving_of_sumRetract (a b : Marked k L Q) (F : a.cat ⟶ b.cat)
    (h : IsSumRetractOf (preserving a b) F) : preserving a b F := fun l X hX => by
  obtain ⟨n, G, π, ι, hG, hsum⟩ := (h).exists_fin
  refine b.marking.of_sumRetract l _ (IsSumRetractOf.mk (fun i => (G i).functor.obj X)
    (fun i => NatTrans.app (π i) X) (fun i => NatTrans.app (ι i) X) (fun i => hG i l X hX) ?_)
  exact (sum_app Finset.univ (fun i => π i ≫ ι i) X).symm.trans
    (congrArg (fun t : F ⟶ F => NatTrans.app t X) hsum)

variable [IsAlgClosed k]

instance locallyLinear : LocallyLinear k (Marked k L Q) where
  homFinite a b := ⟨fun F G => SemisimpleAbelian.finite_hom_fullSubcategory k _ F G
    (((FinSemisimpleLinCat.locallyLinear k).homFinite a.cat b.cat).finiteDimensional_hom _ _)⟩
  whiskerLeft_add F _ _ η θ := ObjectProperty.hom_ext _
    ((FinSemisimpleLinCat.locallyLinear k).whiskerLeft_add F.obj η.hom θ.hom)
  whiskerLeft_smul F _ _ c η := ObjectProperty.hom_ext _
    ((FinSemisimpleLinCat.locallyLinear k).whiskerLeft_smul F.obj c η.hom)
  add_whiskerRight η θ H := ObjectProperty.hom_ext _
    ((FinSemisimpleLinCat.locallyLinear k).add_whiskerRight η.hom θ.hom H.obj)
  smul_whiskerRight c η H := ObjectProperty.hom_ext _
    ((FinSemisimpleLinCat.locallyLinear k).smul_whiskerRight c η.hom H.obj)

/-- The categories of 1-morphisms are finite semisimple. -/
theorem linearIsFiniteSemisimple_hom (a b : Marked k L Q) :
    Linear.IsFiniteSemisimple k (a ⟶ b) := by
  have := isFiniteSemisimpleCategory_hom a.cat b.cat
  have := isFiniteSemisimpleCategory_fullSubcategory_of_sumRetract k (preserving a b)
    (preserving_of_sumRetract a b)
  exact linearIsFiniteSemisimple_of_isFiniteSemisimpleCategory (k := k)
    (preserving a b).FullSubcategory

/-- The identity of an object is simple exactly when the category is. -/
theorem simple_id_iff (a : Marked k L Q) : Simple (𝟙 a) ↔ Simple (𝟙 a.cat) :=
  have := isFiniteSemisimpleCategory_hom a.cat a.cat
  simple_fullSubcategory_iff_of_sumRetract k (preserving a a) (preserving_of_sumRetract a a) _

/-- A simple object has one simple object of its category, and each part contains all objects
or only zero ones. -/
theorem exists_generator_of_simple (a : Marked k L Q) [Simple (𝟙 a)] :
    ∃ S : a.cat, 𝟙 S ≠ 0 ∧ (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) ∧
      ∀ l, (a.marking.part l S → ∀ X, a.marking.part l X) ∧
        (¬ a.marking.part l S → ∀ X, a.marking.part l X → IsZero X) := by
  have := (simple_id_iff a).1 ‹_›
  obtain ⟨S, h0, hs, hd⟩ := exists_unique_family_of_simple_id (C := a.cat)
  refine ⟨S, h0, hs, fun l => ⟨fun hS X => ?_, fun hS X hX => ?_⟩⟩
  · obtain ⟨d⟩ := hd X
    exact a.marking.of_sumRetract l X
      (IsSumRetractOf.mk (fun _ => S) d.π d.ι (fun _ => hS) d.total)
  · obtain ⟨d⟩ := hd X
    refine (IsZero.iff_id_eq_zero _).2 ?_
    rw [← d.total]
    exact Finset.sum_eq_zero fun j _ =>
      absurd (a.marking.part_of_retract l hX (d.ι j) (d.π j) (d.ι_π j)) hS

omit [IsAlgClosed k] in
/-- In a grading a non-zero object with scalar endomorphisms lies in some part. -/
theorem exists_part_of_scalar {M : Marking L C} (hM : M.IsGrading) {S : C} (h0 : 𝟙 S ≠ 0)
    (hs : ∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) : ∃ l, M.part l S := by
  obtain ⟨n, A, π, ι, hA, hsum⟩ := (hM.generating S).exists_fin
  obtain ⟨i, hi⟩ : ∃ i, π i ≫ ι i ≠ 0 := by
    by_contra! h
    exact h0 (hsum.symm.trans (Finset.sum_eq_zero fun i _ => h i))
  obtain ⟨c, hc⟩ := hs (π i ≫ ι i)
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hi (hc.trans (zero_smul k _))
  obtain ⟨l, hl⟩ := hA i
  refine ⟨l, M.part_of_retract l hl (c⁻¹ • π i) (ι i) ?_⟩
  rw [Linear.smul_comp, hc, smul_smul, inv_mul_cancel₀ hc0, one_smul]

section DirectSums

variable (hzero : ∀ (Z : FinSemisimpleLinCat.{v, v, v + 1} k) (M : Marking L Z),
    (∀ X : Z, IsZero X) → Q Z M)
  (hprod : ∀ a b : Marked k L Q, Q (prod a.cat b.cat) (a.marking.prod b.marking))

include hzero hprod in
/-- There are a zero object and direct sums. -/
theorem hasFiniteDirectSums : HasFiniteDirectSums (Marked k L Q) where
  homBiproducts a b := (linearIsFiniteSemisimple_hom a b).1.toHasFiniteBiproducts
  whiskerLeft_add := LocallyLinear.whiskerLeft_add (k := k)
  add_whiskerRight := LocallyLinear.add_whiskerRight (k := k)
  exists_isZero := by
    have h : ∀ X : (zeroCategory.{v, v, v + 1} k), IsZero X := fun _ =>
      (IsZero.iff_id_eq_zero (C := TensorCat.ZeroCat.{v, v + 1}) _).2
        (Subsingleton.elim (α := PUnit.{v + 1}) _ _)
    exact ⟨⟨zeroCategory k, ⟨fun _ _ => True, fun _ _ _ => trivial⟩, hzero _ _ h⟩,
      SemisimpleAbelian.isZero_fullSubcategory _ (isZero_of_forall_isZero _ h)⟩
  nonempty_binaryDirectSum a b := by
    have : HasZeroObject a.cat := hasZeroObject_of_hasFiniteBiproducts a.cat
    have : HasZeroObject b.cat := hasZeroObject_of_hasFiniteBiproducts b.cat
    let P : Marked k L Q := ⟨prod a.cat b.cat, a.marking.prod b.marking, hprod a b⟩
    let i₁ : a ⟶ P := ⟨inl a.cat b.cat, fun l _ h =>
      ⟨h, b.marking.part_of_isZero l (isZero_zero _)⟩⟩
    let i₂ : b ⟶ P := ⟨inr a.cat b.cat, fun l _ h =>
      ⟨a.marking.part_of_isZero l (isZero_zero _), h⟩⟩
    let p₁ : P ⟶ a := ⟨fst a.cat b.cat, fun _ _ h => h.1⟩
    let p₂ : P ⟶ b := ⟨snd a.cat b.cat, fun _ _ h => h.2⟩
    let S := binaryDirectSum (C := a.cat) (D := b.cat)
    have htot := IsBilimit.binary_total S.isBilimit
    exact ⟨{
      pt := P
      ι₁ := i₁
      ι₂ := i₂
      π₁ := p₁
      π₂ := p₂
      ιπ₁ := ObjectProperty.isoMk _ S.ιπ₁
      ιπ₂ := ObjectProperty.isoMk _ S.ιπ₂
      isZero_ι₁_π₂ := SemisimpleAbelian.isZero_fullSubcategory _ S.isZero_ι₁_π₂
      isZero_ι₂_π₁ := SemisimpleAbelian.isZero_fullSubcategory _ S.isZero_ι₂_π₁
      bicone :=
        { pt := 𝟙 P
          fst := ObjectProperty.homMk S.bicone.fst
          snd := ObjectProperty.homMk S.bicone.snd
          inl := ObjectProperty.homMk S.bicone.inl
          inr := ObjectProperty.homMk S.bicone.inr
          inl_fst := ObjectProperty.hom_ext _ S.bicone.inl_fst
          inl_snd := ObjectProperty.hom_ext _ S.bicone.inl_snd
          inr_fst := ObjectProperty.hom_ext _ S.bicone.inr_fst
          inr_snd := ObjectProperty.hom_ext _ S.bicone.inr_snd }
      isBilimit := isBinaryBilimitOfTotal _
        (ObjectProperty.hom_ext _ htot)
      biconeIso := Iso.refl _ }⟩

end DirectSums

/-- An adjunction of marked functors from one of the underlying functors. -/
def adjunctionMk {a b : Marked k L Q} {F : a ⟶ b} {G : b ⟶ a}
    (adj : Bicategory.Adjunction F.obj G.obj) : Bicategory.Adjunction F G where
  unit := ObjectProperty.homMk adj.unit
  counit := ObjectProperty.homMk adj.counit
  left_triangle := by
    rw [leftZigzag_eq]
    exact ObjectProperty.hom_ext _ ((leftZigzag_eq _ _).symm.trans adj.left_triangle)
  right_triangle := by
    rw [rightZigzag_eq]
    exact ObjectProperty.hom_ext _ ((rightZigzag_eq _ _).symm.trans adj.right_triangle)

omit [IsAlgClosed k] in
/-- The components of the two triangle identities of an adjunction. -/
theorem triangle_app {F : C ⟶ D} {G : D ⟶ C} (adj : Bicategory.Adjunction F G) :
    (∀ X : C, F.functor.map (NatTrans.app adj.unit X) ≫
      NatTrans.app adj.counit (F.functor.obj X) = 𝟙 (F.functor.obj X)) ∧
    ∀ Y : D, NatTrans.app adj.unit (G.functor.obj Y) ≫
      G.functor.map (NatTrans.app adj.counit Y) = 𝟙 (G.functor.obj Y) := by
  constructor
  · intro X
    have h := app_eq_of_eq' ((leftZigzag_eq _ _).symm.trans adj.left_triangle) X
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)
  · intro Y
    have h := app_eq_of_eq' ((rightZigzag_eq _ _).symm.trans adj.right_triangle) Y
    exact ((congrArg (_ ≫ ·) (Category.id_comp _)).symm.trans h).trans (Category.id_comp _)
where
  /-- Equal 2-morphisms have equal components. -/
  app_eq_of_eq' {A B : FinSemisimpleLinCat.{v, v, v + 1} k} {F G : A ⟶ B} {α β : F ⟶ G}
      (h : α = β) (X : A) : NatTrans.app α X = NatTrans.app β X := h ▸ rfl

section Adjoints

omit [IsAlgClosed k] in
/-- The right adjoint of a functor of gradings is one. -/
theorem preserving_rightAdjoint {M : Marking L C} {N : Marking L D} (hM : M.IsGrading)
    (hN : N.IsGrading) {F : C ⟶ D} (hF : ∀ l X, M.part l X → N.part l (F.functor.obj X))
    {G : D ⟶ C} (adj : Bicategory.Adjunction F G) (l : L) (Y : D) (hY : N.part l Y) :
    M.part l (G.functor.obj Y) := by
  obtain ⟨n, A, π, ι, hA, hsum⟩ := (hM.generating (G.functor.obj Y)).exists_fin
  refine M.of_sumRetract l _ (IsSumRetractOf.mk_of_ne_zero A π ι (fun i hi => ?_) hsum)
  obtain ⟨m, hm⟩ := hA i
  by_contra hl
  have hml : m ≠ l := fun h => hl (h ▸ hm)
  apply hi
  have hz : F.functor.map (ι i) ≫ NatTrans.app adj.counit Y = 0 :=
    hN.eq_zero m l hml _ _ (hF m _ hm) hY _
  have hn : ι i ≫ NatTrans.app adj.unit (G.functor.obj Y) =
      NatTrans.app adj.unit (A i) ≫ G.functor.map (F.functor.map (ι i)) :=
    NatTrans.naturality adj.unit (ι i)
  rw [← Category.comp_id (ι i), ← (triangle_app adj).2 Y, ← Category.assoc (ι i), hn,
    Category.assoc, ← Functor.map_comp, hz, Functor.map_zero]
  simp

omit [IsAlgClosed k] in
/-- The left adjoint of a functor of gradings is one. -/
theorem preserving_leftAdjoint {M : Marking L C} {N : Marking L D} (hM : M.IsGrading)
    (hN : N.IsGrading) {F : C ⟶ D} (hF : ∀ l X, M.part l X → N.part l (F.functor.obj X))
    {G : D ⟶ C} (adj : Bicategory.Adjunction G F) (l : L) (Y : D) (hY : N.part l Y) :
    M.part l (G.functor.obj Y) := by
  obtain ⟨n, A, π, ι, hA, hsum⟩ := (hM.generating (G.functor.obj Y)).exists_fin
  refine M.of_sumRetract l _ (IsSumRetractOf.mk_of_ne_zero A π ι (fun i hi => ?_) hsum)
  obtain ⟨m, hm⟩ := hA i
  by_contra hl
  have hml : l ≠ m := fun h => hl (h.symm ▸ hm)
  apply hi
  have hz : NatTrans.app adj.unit Y ≫ F.functor.map (π i) = 0 :=
    hN.eq_zero l m hml _ _ hY (hF m _ hm) _
  have hn : G.functor.map (F.functor.map (π i)) ≫ NatTrans.app adj.counit (A i) =
      NatTrans.app adj.counit (G.functor.obj Y) ≫ π i :=
    NatTrans.naturality adj.counit (π i)
  rw [← Category.id_comp (π i), ← (triangle_app adj).1 Y, Category.assoc, Category.assoc,
    ← reassoc_of% hn, ← Functor.map_comp_assoc, hz, Functor.map_zero]
  simp

/-- Functors of gradings have adjoints on both sides. -/
theorem hasAdjoints (hQ : ∀ a : Marked k L Q, a.marking.IsGrading) {a b : Marked k L Q}
    (F : a ⟶ b) : HasAdjoints F := by
  obtain ⟨⟨G, ⟨adj⟩⟩, ⟨G', ⟨adj'⟩⟩⟩ := FinSemisimpleLinCat.hasAdjoints F.obj
  exact ⟨⟨⟨G, preserving_rightAdjoint (hQ a) (hQ b) F.property adj⟩, ⟨adjunctionMk adj⟩⟩,
    ⟨⟨G', preserving_leftAdjoint (hQ a) (hQ b) F.property adj'⟩, ⟨adjunctionMk adj'⟩⟩⟩

end Adjoints

omit [IsAlgClosed k] in
/-- If `s` is a section of the counit, the right adjoint is faithful. -/
theorem eq_zero_of_map_eq_zero {l : C ⟶ D} {r : D ⟶ C} {ε : r ≫ l ⟶ 𝟙 D} {s : 𝟙 D ⟶ r ≫ l}
    (hs : s ≫ ε = 𝟙 (𝟙 D)) {Y Y' : D} (f : Y ⟶ Y') (hf : r.functor.map f = 0) : f = 0 := by
  have h : ∀ Z : D, NatTrans.app s Z ≫ NatTrans.app ε Z = 𝟙 Z := fun Z =>
    congrArg (fun t : 𝟙 D ⟶ 𝟙 D => NatTrans.app t Z) hs
  have hn : f ≫ NatTrans.app s Y' = NatTrans.app s Y ≫ l.functor.map (r.functor.map f) :=
    NatTrans.naturality s f
  rw [← Category.comp_id f, ← h Y']
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans (by
    rw [hf, Functor.map_zero, comp_zero, zero_comp]))

omit [IsAlgClosed k] in
/-- A grading pulls back along a separable adjunction. -/
theorem isGrading_comap {M : Marking L C} (hM : M.IsGrading) {l : C ⟶ D} {r : D ⟶ C}
    (hl : ∀ i X, M.part i X → M.part i (r.functor.obj (l.functor.obj X)))
    {ε : r ≫ l ⟶ 𝟙 D} {s : 𝟙 D ⟶ r ≫ l} (hs : s ≫ ε = 𝟙 (𝟙 D)) : (M.comap r).IsGrading where
  eq_zero i j hij A B hA hB f :=
    eq_zero_of_map_eq_zero hs f (hM.eq_zero i j hij _ _ hA hB _)
  generating Y := by
    obtain ⟨n, A, π, ι, hA, hsum⟩ := (hM.generating (r.functor.obj Y)).exists_fin
    refine IsSumRetractOf.mk (fun i => l.functor.obj (A i))
      (fun i => NatTrans.app s Y ≫ l.functor.map (π i))
      (fun i => l.functor.map (ι i) ≫ NatTrans.app ε Y)
      (fun i => (hA i).imp fun j hj => hl j _ hj) ?_
    simp only [Category.assoc, ← Functor.map_comp_assoc]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, hsum]
    exact (congrArg (NatTrans.app s Y ≫ ·)
      ((congrArg (· ≫ NatTrans.app ε Y) (l.functor.map_id _)).trans (Category.id_comp _))).trans
        (congrArg (fun t : 𝟙 D ⟶ 𝟙 D => NatTrans.app t Y) hs)

/-- The monad under a monad of marked functors. -/
@[reducible]
def monObjObj {a : Marked k L Q} (p : a ⟶ a) [MonObj p] :
    MonObj (C := EndMonoidal a.cat) p.obj where
  one := (MonObj.one (X := p)).hom
  mul := (MonObj.mul (X := p)).hom
  one_mul := by
    have h := congrArg InducedCategory.Hom.hom (MonObj.one_mul p)
    exact h
  mul_one := by
    have h := congrArg InducedCategory.Hom.hom (MonObj.mul_one p)
    exact h
  mul_assoc := by
    have h := congrArg InducedCategory.Hom.hom (MonObj.mul_assoc p)
    exact h

/-- Separable monads split when the condition is stable under pulling back along separable
adjunctions. -/
theorem exists_monadSplitting
    (hQ : ∀ (a : Marked k L Q) (D : FinSemisimpleLinCat.{v, v, v + 1} k) (l : a.cat ⟶ D)
      (r : D ⟶ a.cat),
      (∀ i X, a.marking.part i X → a.marking.part i (r.functor.obj (l.functor.obj X))) →
      ∀ (ε : r ≫ l ⟶ 𝟙 D) (s : 𝟙 D ⟶ r ≫ l), s ≫ ε = 𝟙 (𝟙 D) → Q D (a.marking.comap r))
    (a : Marked k L Q) (p : a ⟶ a) [MonObj p] (hp : IsSeparableMonad p) :
    ∃ (b : Marked k L Q) (l : a ⟶ b) (r : b ⟶ a) (S : MonadSplitting p l r),
      IsSplitEpi S.adj.counit := by
  obtain ⟨c, hdom, hcod, hsec⟩ := hp
  let := monObjObj p
  obtain ⟨D, l, r, S, ⟨⟨s⟩⟩⟩ := FinSemisimpleLinCat.exists_monadSplitting.{v, v, v + 1}
    a.cat p.obj ⟨c.hom,
      by have h := congrArg InducedCategory.Hom.hom hdom; exact h,
      by have h := congrArg InducedCategory.Hom.hom hcod; exact h,
      by have h := congrArg InducedCategory.Hom.hom hsec; exact h⟩
  have hl : ∀ i X, a.marking.part i X → a.marking.part i (r.functor.obj (l.functor.obj X)) :=
    fun i X hX => a.marking.part_of_retract i (p.property i X hX)
      (NatTrans.app S.ψ.hom X) (NatTrans.app S.ψ.inv X)
      (congrArg (fun t : l ≫ r ⟶ l ≫ r => NatTrans.app t X) S.ψ.hom_inv_id)
  let b : Marked k L Q :=
    ⟨D, a.marking.comap r, hQ a D l r hl S.adj.counit s.section_ s.id⟩
  let l' : a ⟶ b := ⟨l, hl⟩
  let r' : b ⟶ a := ⟨r, fun _ _ h => h⟩
  exact ⟨b, l', r',
    { adj := adjunctionMk (F := l') (G := r') S.adj
      ψ := ObjectProperty.isoMk _ S.ψ
      unit_ψ := ObjectProperty.hom_ext _ S.unit_ψ
      mul_ψ := ObjectProperty.hom_ext _ S.mul_ψ },
    IsSplitEpi.mk' ⟨ObjectProperty.homMk s.section_, ObjectProperty.hom_ext _ s.id⟩⟩

end Marked

end CategoryTheory.FinSemisimpleLinCat
