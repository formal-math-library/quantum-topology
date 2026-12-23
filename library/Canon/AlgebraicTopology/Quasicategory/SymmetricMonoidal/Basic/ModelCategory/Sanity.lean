import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic.ModelCategory
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory Simplicial Opposite SSet HomotopicalAlgebra

noncomputable section

namespace SymmetricMonoidalBasicSanity

variable {V : Type*}
  [Category V] [MonoidalCategory V] [SymmetricCategory V]
  [MonoidalClosed V] [ModelCategory V]

/-- Consequence of the laws (true of every term): the unit axiom in the form given by the source.
After composing with the left unitor, the map `E ⊗ K ⟶ 𝟙 ⊗ K ≅ K` is a weak equivalence. -/
theorem unit_axiom_unitor
    [SymmetricMonoidalModelCategory V] {E : V} (e : E ⟶ 𝟙_ V) [IsCofibrant E]
    [WeakEquivalence e] (K : V) [IsCofibrant K] :
    WeakEquivalence (e ▷ K ≫ (λ_ K).hom) :=
  have _whisk : WeakEquivalence (e ▷ K) := SymmetricMonoidalModelCategory.unit_axiom e K
  inferInstance

/-- The unit axiom on the other side: `K ⊗ E ⟶ K ⊗ 𝟙` is also a weak equivalence, being
conjugate to `E ⊗ K ⟶ 𝟙 ⊗ K` through the braiding. -/
theorem unit_axiom_right
    [SymmetricMonoidalModelCategory V] {E : V} (e : E ⟶ 𝟙_ V) [IsCofibrant E]
    [WeakEquivalence e] (K : V) [IsCofibrant K] :
    WeakEquivalence (K ◁ e) := by
  have _whisk : WeakEquivalence (e ▷ K) := SymmetricMonoidalModelCategory.unit_axiom e K
  rw [show K ◁ e = ((β_ K E).hom ≫ e ▷ K) ≫ (β_ K (𝟙_ V)).inv from
    (Iso.eq_comp_inv _).2 (BraidedCategory.braiding_naturality_right _ _)]
  infer_instance

omit [SymmetricCategory V] in
/-- For cofibrant `K`, the functor `- ⊗ K` sends trivial cofibrations to weak
equivalences. Since `S ⊗ ∅` is initial, `j ▷ K` is the pushout-product of `j` with `∅ ⟶ K`. -/
theorem weakEquivalence_whiskerRight
    [MonoidalModelCategory V] {S T : V} (j : S ⟶ T) [Cofibration j]
    [WeakEquivalence j] (K : V) [IsCofibrant K] :
    WeakEquivalence (j ▷ K) := by
  let po :=
    Functor.PushoutObjObj.ofHasPushout (curriedTensor V) j (initial.to K)
  have emptyS := (initialIsInitial (C := V)).isInitialObj (tensorLeft S)
  have emptyT := (initialIsInitial (C := V)).isInitialObj (tensorLeft T)
  have _isoLeg : IsIso (((curriedTensor V).map j).app (⊥_ V)) :=
    ⟨emptyT.to _, emptyS.hom_ext _ _, emptyT.hom_ext _ _⟩
  have _isoInr : IsIso po.inr := po.isPushout.isIso_inr_of_isIso
  have cofK : Cofibration (initial.to K) := (isCofibrant_iff K).1 inferInstance
  have quillen :=
    MonoidalModelCategory.isLeftQuillenBifunctor_tensor j (initial.to K) inferInstance cofK
  have _acyclic : WeakEquivalence po.ι := quillen.2 (Or.inl inferInstance)
  have through : po.inr ≫ po.ι = j ▷ K := po.inr_ι
  rw [← through]
  infer_instance

/-- The degenerate case noted in the source: when the unit of a closed symmetric monoidal model
category is cofibrant, the unit axiom comes for free, by Ken Brown's factorization of
`e : E ⟶ 𝟙`. -/
theorem symmetricMonoidalModelCategory_of_isCofibrant_unit
    [MonoidalModelCategory V] [IsCofibrant (𝟙_ V)] :
    SymmetricMonoidalModelCategory V where
  unit_axiom {E} e _ _ K _ := by
    obtain ⟨B⟩ : Nonempty (CofibrantBrownFactorization e) := inferInstance
    have _wi := weakEquivalence_whiskerRight B.i K
    have _ws := weakEquivalence_whiskerRight B.s K
    have split : B.s ▷ K ≫ B.p ▷ K = 𝟙 _ := by
      rw [← comp_whiskerRight, B.s_p, id_whiskerRight]
    have _wsplit : WeakEquivalence (B.s ▷ K ≫ B.p ▷ K) := by
      rw [split]
      infer_instance
    have _wp := weakEquivalence_of_precomp (B.s ▷ K) (B.p ▷ K)
    rw [← B.fac, comp_whiskerRight]
    infer_instance

section TruncatedSet

/-- In `Type`, an injection has the left lifting property against any surjection. -/
theorem types_hasLiftingProperty
    {S T E D : Type} (j : S ⟶ T) (r : E ⟶ D) (inj : Function.Injective j)
    (surj : Function.Surjective r) :
    HasLiftingProperty j r := by
  refine ⟨fun {top bottom} square => ?_⟩
  have values : ∀ t : T, ∃ e : E, r e = bottom t ∧ ∀ s : S, j s = t → e = top s := by
    intro t
    by_cases inRange : ∃ s : S, j s = t
    · obtain ⟨s, rfl⟩ := inRange
      exact ⟨top s, ConcreteCategory.congr_hom square.w s, fun s' same => by rw [inj same]⟩
    · obtain ⟨e, he⟩ := surj (bottom t)
      exact ⟨e, he, fun s hs => (inRange ⟨s, hs⟩).elim⟩
  choose lift below above using values
  refine ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom lift) ?_ ?_⟩⟩
  · ext s
    exact above (j s) s rfl
  · ext t
    exact below t

/-- A map into an empty type has the left lifting property against all maps of types. -/
theorem types_hasLiftingProperty_of_isEmpty
    {S T E D : Type} (j : S ⟶ T) (r : E ⟶ D) [IsEmpty T] :
    HasLiftingProperty j r := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun t => isEmptyElim t) ?_ ?_⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: maps whose
source and target are either both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: surjections, and all maps out
of an empty type. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun S _ r => IsEmpty S ∨ Function.Surjective r⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms, which are
the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨.monomorphisms Type⟩

attribute [local instance] truncWeakEquivalences
attribute [local instance] truncFibrations truncCofibrations

/-- Unfolds the definition of a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff
    {S T : Type} (g : S ⟶ T) :
    weakEquivalences Type g ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.refl _

/-- Unfolds the definition of a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff
    {S T : Type} (g : S ⟶ T) :
    fibrations Type g ↔ IsEmpty S ∨ Function.Surjective g :=
  Iff.refl _

/-- The (−1)-truncated cofibrations are exactly the injective maps. -/
theorem trunc_cofibrations_iff
    {S T : Type} (g : S ⟶ T) :
    cofibrations Type g ↔ Function.Injective g :=
  mono_iff_injective g

/-- A trivial fibration of the (−1)-truncated structure is a surjection. -/
theorem trunc_surjective_of_trivialFibration
    {S T : Type} (g : S ⟶ T) (triv : trivialFibrations Type g) :
    Function.Surjective g := by
  obtain ⟨fib, weq⟩ := triv
  intro t
  rcases (trunc_fibrations_iff g).1 fib with noS | onto
  · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff g).1 weq).2 ⟨t⟩
    exact (noS.false s).elim
  · exact onto t

/-- The (−1)-truncated weak equivalences satisfy two-out-of-three. -/
local instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem _ _ first second := Iff.trans first second
  of_postcomp _ _ second both := Iff.trans both (Iff.symm second)
  of_precomp _ _ first both := Iff.trans (Iff.symm first) both

/-- (−1)-truncated weak equivalences are closed under retracts. -/
local instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} R weq => by
    refine ⟨?_, ?_⟩
    · rintro ⟨s⟩
      obtain ⟨t⟩ := weq.1 ⟨R.i.left s⟩
      exact ⟨R.r.right t⟩
    · rintro ⟨t⟩
      obtain ⟨s⟩ := weq.2 ⟨R.i.right t⟩
      exact ⟨R.r.left s⟩⟩

/-- (−1)-truncated fibrations are closed under retracts. -/
local instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ _ _} R fib => by
    rcases fib with none | onto
    · exact Or.inl ⟨fun s => none.false (R.i.left s)⟩
    · refine Or.inr fun t => ?_
      obtain ⟨e, he⟩ := onto (R.i.right t)
      have commutes := ConcreteCategory.congr_hom R.r.w e
      have back := ConcreteCategory.congr_hom R.retract_right t
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at commutes back
      refine ⟨R.r.left e, ?_⟩
      rw [commutes, he, back]
      rfl⟩

/-- (−1)-truncated cofibrations are closed under retracts. -/
local instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts :=
  (inferInstance : (MorphismProperty.monomorphisms Type).IsStableUnderRetracts)

/-- Axiom CM4a, that trivial cofibrations lift against fibrations. -/
theorem trunc_cm4a
    {S T E D : Type} (j : S ⟶ T) (r : E ⟶ D)
    [Cofibration j] [WeakEquivalence j] [Fibration r] :
    HasLiftingProperty j r := by
  rcases (trunc_fibrations_iff r).1 (mem_fibrations r) with noE | onto
  · refine ⟨fun {top _} square => ?_⟩
    have _noT : IsEmpty T := ⟨fun t => by
      obtain ⟨s⟩ := ((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 ⟨t⟩
      exact noE.false (top s)⟩
    have lifts := types_hasLiftingProperty_of_isEmpty j r
    exact lifts.sq_hasLift square
  · exact types_hasLiftingProperty j r ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) onto

/-- Axiom CM4b, that cofibrations lift against trivial fibrations. -/
theorem trunc_cm4b
    {S T E D : Type} (j : S ⟶ T) (r : E ⟶ D)
    [Cofibration j] [Fibration r] [WeakEquivalence r] :
    HasLiftingProperty j r :=
  types_hasLiftingProperty j r
    ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration r ⟨mem_fibrations r, mem_weakEquivalences r⟩)

/-- Axiom CM5a. The middle object `S ⊕ (S × T)` splits a map `S ⟶ T` into a trivial
cofibration followed by a fibration. -/
local instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {S T} g => ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) (fun c => c.2)), ?_, ?_, ?_⟩⟩⟩
  · ext
    rfl
  · refine ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ⟨?_, ?_⟩⟩
    · rintro ⟨s⟩
      exact ⟨Sum.inl s⟩
    · rintro ⟨m⟩
      exact m.elim (fun s => ⟨s⟩) (fun c => ⟨c.1⟩)
  · rcases isEmpty_or_nonempty S with noS | ⟨⟨base⟩⟩
    · exact Or.inl ⟨fun m => m.elim (fun s => noS.false s) (fun c => noS.false c.1)⟩
    · exact Or.inr fun t => ⟨Sum.inr (base, t), rfl⟩

/-- Axiom CM5b. The middle object `S ⊕ T` splits a map `S ⟶ T` into a cofibration
followed by a trivial fibration. -/
local instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {S T} g => ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s => g s) id), ?_, ?_, ?_⟩⟩⟩
  · ext
    rfl
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · refine ⟨Or.inr fun t => ⟨Sum.inr t, rfl⟩, ⟨?_, ?_⟩⟩
    · rintro ⟨m⟩
      exact ⟨Sum.elim (fun s => g s) id m⟩
    · rintro ⟨t⟩
      exact ⟨Sum.inr t⟩

/-- The model structure on `Type` that sees only (−1)-truncations. Injections are the
cofibrations, a map `S ⟶ T` is a weak equivalence when `Nonempty S ↔ Nonempty T`, and the
fibrations are the surjections and the maps with empty source. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The pushout-product on underlying sets. For injective `f₁` and `f₂`, a pushout of
`B₁ × A₂ ← A₁ × A₂ → A₁ × B₂` maps injectively to `B₁ × B₂`. -/
theorem pushoutProduct_injective_aux
    {A₁ B₁ A₂ B₂ W : Type}
    {f₁ : A₁ → B₁} {f₂ : A₂ → B₂}
    {inl : B₁ × A₂ → W} {inr : A₁ × B₂ → W} {m : W → B₁ × B₂}
    (onLeft : ∀ s : B₁ × A₂, m (inl s) = (s.1, f₂ s.2))
    (onRight : ∀ s : A₁ × B₂, m (inr s) = (f₁ s.1, s.2))
    (glue : ∀ s : A₁ × A₂, inl (f₁ s.1, s.2) = inr (s.1, f₂ s.2))
    (cover : ∀ c, (∃ s, inl s = c) ∨ ∃ t, inr t = c)
    (inj₁ : Function.Injective f₁) (inj₂ : Function.Injective f₂) :
    Function.Injective m := by
  intro c d same
  rcases cover c with ⟨⟨b, a⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ <;>
  rcases cover d with ⟨⟨b', a'⟩, rfl⟩ | ⟨⟨a', b'⟩, rfl⟩ <;>
  simp only [onLeft, onRight, Prod.mk.injEq] at same
  · obtain ⟨fst, snd⟩ := same
    rw [fst, inj₂ snd]
  · obtain ⟨rfl, rfl⟩ := same
    exact glue (a', a)
  · obtain ⟨rfl, rfl⟩ := same
    exact (glue (a, a')).symm
  · obtain ⟨fst, snd⟩ := same
    rw [inj₁ fst, snd]

/-- The pushout-product of two injections, formed with the cartesian product on `Type`,
is injective. -/
theorem curriedTensor_injective_ι
    {A₁ B₁ A₂ B₂ : Type} {g₁ : A₁ ⟶ B₁} {g₂ : A₂ ⟶ B₂}
    (po : (curriedTensor Type).PushoutObjObj g₁ g₂)
    (inj₁ : Function.Injective g₁) (inj₂ : Function.Injective g₂) :
    Function.Injective po.ι :=
  pushoutProduct_injective_aux
    (inl := po.inl) (inr := po.inr) (f₁ := g₁) (f₂ := g₂)
    (fun s => ConcreteCategory.congr_hom po.inl_ι s)
    (fun s => ConcreteCategory.congr_hom po.inr_ι s)
    (fun s => ConcreteCategory.congr_hom po.isPushout.w s)
    (Types.eq_or_eq_of_isPushout po.isPushout)
    inj₁ inj₂

/-- Degenerate example: the (−1)-truncated model structure makes `Type`, with `×`, a symmetric
monoidal model category. Pushout-products of injections are injective, and when one factor is a
weak equivalence, the source of the pushout-product is inhabited exactly if the target is. The
unit axiom holds because a weak equivalence `E ⥲ 1` makes `E` inhabited. It would also follow from
`symmetricMonoidalModelCategory_of_isCofibrant_unit`, as every object, the unit included, is
cofibrant. -/
theorem trunc_symmetricMonoidalModelCategory :
    SymmetricMonoidalModelCategory Type where
  isLeftQuillenBifunctor_tensor {A₁ B₁ A₂ B₂} g₁ g₂ cof₁ cof₂ := by
    have inj₁ := (trunc_cofibrations_iff g₁).1 (mem_cofibrations g₁)
    have inj₂ := (trunc_cofibrations_iff g₂).1 (mem_cofibrations g₂)
    refine ⟨?_, fun acyclic => ?_⟩
    · exact (cofibration_iff _).2
        ((trunc_cofibrations_iff _).2 (curriedTensor_injective_ι _ inj₁ inj₂))
    let po :=
      Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) g₁ g₂
    rw [weakEquivalence_iff]
    rw [trunc_weakEquivalences_iff]
    refine ⟨fun ⟨c⟩ => ⟨po.ι c⟩, fun ⟨d⟩ => ?_⟩
    let both : B₁ × B₂ := d
    rcases acyclic with weq | weq
    · obtain ⟨a⟩ :=
        ((trunc_weakEquivalences_iff g₁).1 (mem_weakEquivalences g₁)).2 ⟨both.1⟩
      exact ⟨po.inr ((a, both.2) : A₁ × B₂)⟩
    · obtain ⟨a⟩ :=
        ((trunc_weakEquivalences_iff g₂).1 (mem_weakEquivalences g₂)).2 ⟨both.2⟩
      exact ⟨po.inl ((both.1, a) : B₁ × A₂)⟩
  unit_axiom {E} e _ weq K _ := by
    obtain ⟨pt⟩ :=
      ((trunc_weakEquivalences_iff e).1 (mem_weakEquivalences e)).2 ⟨PUnit.unit⟩
    rw [weakEquivalence_iff]
    rw [trunc_weakEquivalences_iff]
    refine ⟨fun ⟨c⟩ => ⟨(e ▷ K) c⟩, fun ⟨d⟩ => ?_⟩
    let both : PUnit × K := d
    exact ⟨((pt, both.2) : E × K)⟩

end TruncatedSet

end SymmetricMonoidalBasicSanity

