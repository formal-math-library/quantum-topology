import Canon.AlgebraicTopology.ModelCategory.QuillenAdjunction
import Canon.AlgebraicTopology.ModelCategory.QuillenAdjunction.Sanity
import Mathlib.CategoryTheory.Monoidal.Closed.Types

open CategoryTheory
open HomotopicalAlgebra Limits MonoidalCategory

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.QuillenAdjunction

section TruncatedSet

/-- Every square in `Type` from an injection to a surjection admits a diagonal filler. -/
theorem types_hasLiftingProperty
    {S T U V : Type} (u : S ⟶ T) (q : U ⟶ V)
    (hu : Function.Injective u) (hq : Function.Surjective q) :
    HasLiftingProperty u q := by
  refine ⟨fun {top bot} sq => ?_⟩
  -- Extend `top` along `u`, using a section of `q` away from the image of `u`.
  obtain ⟨d, hd, hd'⟩ :
      ∃ d : T → U, (∀ s, d (u s) = top s) ∧ ∀ t, q (d t) = bot t := by
    refine ⟨Function.extend u top fun t => Function.surjInv hq (bot t),
      fun s => hu.extend_apply _ _ s, fun t => ?_⟩
    by_cases ht : ∃ s, u s = t
    · obtain ⟨s, rfl⟩ := ht
      rw [hu.extend_apply]
      simpa using ConcreteCategory.congr_hom sq.w s
    · rw [Function.extend_apply' _ _ _ ht]
      exact Function.surjInv_eq hq (bot t)
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom d) ?_ ?_⟩⟩
  · ext s
    exact hd s
  · ext t
    exact hd' t

/-- If the target of `u` is empty, then `u` lifts on the left against any map of types. -/
theorem types_hasLiftingProperty_of_isEmpty
    {S T U V : Type} (u : S ⟶ T) (q : U ⟶ V) [IsEmpty T] :
    HasLiftingProperty u q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (u s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`. A map counts
as one exactly when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: a map is one when it is
surjective or its source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ q => IsEmpty S ∨ Function.Surjective q⟩

/-- The cofibrations for the (−1)-truncated model structure, namely the monomorphisms of
types. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (u : S ⟶ T) :
    weakEquivalences Type u ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (u : S ⟶ T) :
    fibrations Type u ↔ IsEmpty S ∨ Function.Surjective u :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (u : S ⟶ T) :
    cofibrations Type u ↔ Function.Injective u :=
  mono_iff_injective u

/-- (−1)-truncated trivial fibrations are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (u : S ⟶ T)
    (hu : trivialFibrations Type u) :
    Function.Surjective u := by
  obtain ⟨hfib, hwe⟩ := hu
  intro t
  rcases (trunc_fibrations_iff u).1 hfib with hS | hsurj
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff u).1 hwe).2 ⟨t⟩
    exact (hS.false s).elim
  · exact hsurj t

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ hu hv := Iff.trans hu hv
  of_postcomp _ _ hv huv := Iff.trans huv (Iff.symm hv)
  of_precomp _ _ hu huv := Iff.trans (Iff.symm hu) huv

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret hv => by
    refine ⟨?_, ?_⟩
    · rintro ⟨s⟩
      obtain ⟨t'⟩ := hv.1 ⟨ret.i.left s⟩
      exact ⟨ret.r.right t'⟩
    · rintro ⟨t⟩
      obtain ⟨s'⟩ := hv.2 ⟨ret.i.right t⟩
      exact ⟨ret.r.left s'⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} ret hv => by
    rcases hv with hnone | honto
    · exact Or.inl ⟨fun s => hnone.false (ret.i.left s)⟩
    · refine Or.inr fun t => ?_
      obtain ⟨w, hw⟩ := honto (ret.i.right t)
      have hcomm := ConcreteCategory.congr_hom ret.r.w w
      have hid := ConcreteCategory.congr_hom ret.retract_right t
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at hcomm hid
      refine ⟨ret.r.left w, ?_⟩
      rw [hcomm, hw, hid]
      rfl⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  change (MorphismProperty.monomorphisms Type).IsStableUnderRetracts
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (u : S ⟶ T) (q : U ⟶ V)
    [Cofibration u] [WeakEquivalence u] [Fibration q] :
    HasLiftingProperty u q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with hU | hq
  · refine ⟨fun {top bot} sq => ?_⟩
    -- A point of `T` would yield one of `S`, hence one of the empty type `U`.
    have hT : IsEmpty T := ⟨fun t => by
      obtain ⟨s⟩ := ((trunc_weakEquivalences_iff u).1 (mem_weakEquivalences u)).2 ⟨t⟩
      exact hU.false (top s)⟩
    have hlift := types_hasLiftingProperty_of_isEmpty u q
    exact hlift.sq_hasLift sq
  · exact types_hasLiftingProperty u q ((trunc_cofibrations_iff u).1 (mem_cofibrations u)) hq

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (u : S ⟶ T) (q : U ⟶ V)
    [Cofibration u] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty u q :=
  types_hasLiftingProperty u q
    ((trunc_cofibrations_iff u).1 (mem_cofibrations u))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. A map `S ⟶ T` factors through `S ⊕ (S × T)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {S T} u => ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => u s) (fun c => c.2)), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective,
      ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩,
        fun ⟨w⟩ => w.elim (fun s => ⟨s⟩) (fun c => ⟨c.1⟩)⟩⟩
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨s⟩⟩
    · exact Or.inl ⟨fun w => w.elim (fun s => hS.false s) (fun c => hS.false c.1)⟩
    · exact Or.inr fun t => ⟨Sum.inr (s, t), rfl⟩

/-- Axiom CM5b. A map `S ⟶ T` factors through `S ⊕ T` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {S T} u => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => u s) id), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨Or.inr fun t => ⟨Sum.inr t, rfl⟩,
      ⟨fun ⟨w⟩ => ⟨Sum.elim (fun s => u s) id w⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure. Cofibrations are injections, a weak
equivalence is a map whose source is inhabited iff its target is, and a fibration is a map that is
surjective or has empty source. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- Taking the product with `Bool` is left Quillen for the (−1)-truncated model structure.
Its right adjoint is `Bool → -`, it keeps injections injective, and it neither creates nor destroys
inhabitedness. -/
theorem trunc_isLeftQuillen_tensorLeft :
    (tensorLeft Bool).IsLeftQuillen := by
  have hmono : ∀ {S T : Type} (u : S ⟶ T), cofibrations Type u →
      cofibrations Type ((tensorLeft Bool).map u) := by
    intro S T u hu
    have hinj := (trunc_cofibrations_iff u).1 hu
    refine (trunc_cofibrations_iff _).2 fun a b hab => ?_
    have hpair : (a.1, u a.2) = (b.1, u b.2) := hab
    obtain ⟨hfst, hsnd⟩ := Prod.mk.inj hpair
    exact Prod.ext hfst (hinj hsnd)
  exact
    { preservesColimits := Adjunction.leftAdjoint_preservesColimits (ihom.adjunction Bool)
      cofibrations_le := fun S T u hu => hmono u hu
      trivialCofibrations_le := fun S T u hu => by
        obtain ⟨hc, hw⟩ := hu
        have hinh := (trunc_weakEquivalences_iff u).1 hw
        refine ⟨hmono u hc, ?_⟩
        exact ⟨fun ⟨a⟩ => ⟨((a : Bool × S).1, (hinh.1 ⟨(a : Bool × S).2⟩).some)⟩,
          fun ⟨b⟩ => ⟨((b : Bool × T).1, (hinh.2 ⟨(b : Bool × T).2⟩).some)⟩⟩ }

/-- For the (−1)-truncated structure, the functor `Bool × -` qualifies as a 1-cell of
`ModCat`. -/
theorem trunc_isOneCell_tensorLeft :
    QuillenSide.left.IsOneCell (tensorLeft Bool) := by
  refine ⟨?_, trunc_isLeftQuillen_tensorLeft⟩
  exact inferInstance

end TruncatedSet

/-- `Type` with the (−1)-truncated model structure, packaged as a `ModelCat` and so a 0-cell of both
`ModCat` and `ModCat_r`. It presents the homotopy theory of propositions
(Riehl–Verity, *Elements*, Example C.1.4). -/
def truncModelCat :
    ModelCat.{0, 1} := @ModelCat.mk Type _ truncModelCategory

/-- The functor `Bool × -`, with right adjoint `Bool → -`, as a left Quillen endofunctor of the
(−1)-truncated model category of types; this is a 1-cell of `ModCat`. -/
def truncProdBool :
    ModelCat.QuillenHom .left truncModelCat truncModelCat :=
  { functor := (tensorLeft Bool : Type ⥤ Type), isOneCell := trunc_isOneCell_tensorLeft }

/-- The object of the bicategory `ModCat` given by the (−1)-truncated model category of types. -/
def truncModCatObj :
    ModelCat.Bicat.{0, 1} .left := ⟨truncModelCat⟩

/-- The endomorphism of `truncModCatObj` in the bicategory `ModCat` given by `Bool × -`. -/
def truncProdBoolOneCell :
    truncModCatObj ⟶ truncModCatObj := truncProdBool

/-- A quintet in `Q(Cat)` whose vertical sides are identities. Its top and bottom are the functors
`* ⥤ Fin 2` picking out `0` and `1`, and it is filled by the natural transformation `0 ⟶ 1`
(May–Ponto, §16.5: the 2-cells of `Q(Cat)` are natural transformations `kf → gj`). -/
def quintetZeroOne :
    Bicategory.Quintet (pointAt 0) (pointAt 1) :=
  ⟨𝟙 _, 𝟙 _, Cat.Hom₂.ofNatTrans
    { app := fun _ =>
        homOfLE (X := Fin 2) (x := 0) (y := 1) (by decide)
      naturality := by intros; rfl }⟩

end HT.Witnesses.AlgebraicTopology.ModelCategory.QuillenAdjunction
