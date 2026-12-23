import Canon.AlgebraicTopology.ModelCategory.Monoidal
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory Limits
open MonoidalCategory HomotopicalAlgebra

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.Monoidal

/-- In `Type`, injections have the left lifting property against surjections. -/
theorem types_hasLiftingProperty {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    (inj : Function.Injective j) (surj : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {top bot} square => ?_⟩
  -- Over each `y` we pick a point compatible with `top` on the fibre of `j`.
  have fibre (y : L) : ∃ m : M, q m = bot y ∧ ∀ k : K, j k = y → m = top k := by
    rcases Classical.em (∃ k, j k = y) with ⟨k, rfl⟩ | miss
    · exact ⟨top k, ConcreteCategory.congr_hom square.w k, fun k' e => by rw [inj e]⟩
    · obtain ⟨m, hm⟩ := surj (bot y)
      exact ⟨m, hm, fun k e => (miss ⟨k, e⟩).elim⟩
  choose s hs₁ hs₂ using fibre
  exact ⟨⟨⟨TypeCat.ofHom s, by ext k; exact hs₂ (j k) k rfl, by ext y; exact hs₁ y⟩⟩⟩

/-- A map into an empty type has the left lifting property against everything. -/
theorem types_hasLiftingProperty_of_isEmpty {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N)
    [IsEmpty L] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨CommSq.LiftStruct.mk (TypeCat.ofHom fun y => isEmptyElim y) ?_ ?_⟩⟩⟩
  · ext k
    exact isEmptyElim (j k)
  · ext y
    exact isEmptyElim y

/-- The weak equivalences for the (−1)-truncated model structure on `Type`: a map
`U ⟶ V` is one exactly when `U` and `V` are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun U V _ => (Nonempty U ↔ Nonempty V)⟩

/-- The fibrations for the (−1)-truncated model structure: maps that are surjective or
have empty source. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun U _ g => IsEmpty U ∨ Function.Surjective g⟩

/-- The cofibrations for the (−1)-truncated model structure: the monomorphisms, that is,
the injective maps. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- The (−1)-truncated weak equivalences, unfolded. -/
theorem trunc_weakEquivalences_iff {U V : Type} (g : U ⟶ V) :
    weakEquivalences Type g ↔ (Nonempty U ↔ Nonempty V) :=
  Iff.refl _

/-- The (−1)-truncated fibrations, unfolded. -/
theorem trunc_fibrations_iff {U V : Type} (g : U ⟶ V) :
    fibrations Type g ↔ IsEmpty U ∨ Function.Surjective g :=
  Iff.refl _

/-- The (−1)-truncated cofibrations are precisely the injections. -/
theorem trunc_cofibrations_iff {U V : Type} (g : U ⟶ V) :
    cofibrations Type g ↔ Function.Injective g :=
  mono_iff_injective g

/-- A trivial fibration of the (−1)-truncated structure is onto. -/
theorem trunc_surjective_of_trivialFibration {U V : Type} (g : U ⟶ V)
    (triv : trivialFibrations Type g) : Function.Surjective g := by
  obtain ⟨fib, weq⟩ := triv
  refine ((trunc_fibrations_iff g).1 fib).elim (fun emp v => ?_) id
  obtain ⟨u⟩ := ((trunc_weakEquivalences_iff g).1 weq).2 ⟨v⟩
  exact (emp.false u).elim

/-- The (−1)-truncated weak equivalences satisfy two-out-of-three. -/
instance trunc_twoOutOfThree :
    MorphismProperty.HasTwoOutOfThreeProperty (weakEquivalences Type) where
  comp_mem u v hu hv :=
    ((trunc_weakEquivalences_iff u).1 hu).trans ((trunc_weakEquivalences_iff v).1 hv)
  of_postcomp u v hv huv :=
    ((trunc_weakEquivalences_iff (u ≫ v)).1 huv).trans ((trunc_weakEquivalences_iff v).1 hv).symm
  of_precomp u v hu huv :=
    ((trunc_weakEquivalences_iff u).1 hu).symm.trans ((trunc_weakEquivalences_iff (u ≫ v)).1 huv)

/-- (−1)-truncated weak equivalences are closed under retracts. -/
instance trunc_weakEquivalences_retracts :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences Type) :=
  ⟨fun {_ _ _ _ _ _} ret hv => by
    refine ⟨fun ⟨a⟩ => ?_, fun ⟨b⟩ => ?_⟩
    · obtain ⟨c⟩ := hv.1 ⟨ret.i.left a⟩
      exact ⟨ret.r.right c⟩
    · obtain ⟨c⟩ := hv.2 ⟨ret.i.right b⟩
      exact ⟨ret.r.left c⟩⟩

/-- (−1)-truncated fibrations are closed under retracts. -/
instance trunc_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations Type) :=
  ⟨fun {_ _ _ _ _ _} ret hv => by
    rcases hv with emp | onto
    · exact Or.inl ⟨fun a => emp.false (ret.i.left a)⟩
    · refine Or.inr fun b => ?_
      obtain ⟨c, hc⟩ := onto (ret.i.right b)
      have comm := ConcreteCategory.congr_hom ret.r.w c
      have back := ConcreteCategory.congr_hom ret.retract_right b
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at comm back
      refine ⟨ret.r.left c, ?_⟩
      rw [comm, hc]
      exact back⟩

/-- (−1)-truncated cofibrations are closed under retracts. -/
instance trunc_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations Type) :=
  inferInstanceAs
    (MorphismProperty.IsStableUnderRetracts (MorphismProperty.monomorphisms Type))

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N) [Cofibration j]
    [WeakEquivalence j] [Fibration q] : HasLiftingProperty j q := by
  rcases isEmpty_or_nonempty L with emp | inh
  · exact types_hasLiftingProperty_of_isEmpty j q
  · -- A point of `K` gives a point of `M` in any square, which forces `q` to be onto.
    obtain ⟨k⟩ := ((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 inh
    refine ⟨fun {top _} square => ?_⟩
    have surj : Function.Surjective q :=
      ((trunc_fibrations_iff q).1 (mem_fibrations q)).resolve_left fun emp => emp.false (top k)
    have inj : Function.Injective j := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
    exact (types_hasLiftingProperty j q inj surj).sq_hasLift square

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {K L M N : Type} (j : K ⟶ L) (q : M ⟶ N) [Cofibration j]
    [Fibration q] [WeakEquivalence q] : HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. A map `g : U ⟶ V` factors through `U ⊕ (U × V)` as a trivial cofibration
followed by a fibration. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {U V} g => ⟨⟨U ⊕ (U × V), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun u => g u) (fun r => r.2)), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective,
      ⟨fun ⟨u⟩ => ⟨Sum.inl u⟩, fun ⟨t⟩ => t.elim (fun u => ⟨u⟩) (fun r => ⟨r.1⟩)⟩⟩
  · rcases isEmpty_or_nonempty U with emp | inh
    · exact Or.inl ⟨fun t => t.elim (fun u => emp.false u) (fun r => emp.false r.1)⟩
    · exact Or.inr fun v => ⟨Sum.inr (inh.some, v), rfl⟩

/-- Axiom CM5b. A map `g : U ⟶ V` factors through `U ⊕ V` as a cofibration followed by a
trivial fibration. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {U V} g => ⟨⟨U ⊕ V, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun u => g u) id), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact ⟨Or.inr fun v => ⟨Sum.inr v, rfl⟩,
      ⟨fun ⟨t⟩ => ⟨Sum.elim (fun u => g u) id t⟩, fun ⟨v⟩ => ⟨Sum.inr v⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injective maps, the
weak equivalences are the maps `g : U ⟶ V` for which `Nonempty U ↔ Nonempty V`, and the fibrations
are the maps that are surjective or start at the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The pushout-product argument for plain functions. Let `f₁ : K₁ → L₁` and
`f₂ : K₂ → L₂` be injective and let `Q` be covered by `L₁ × K₂` and `K₁ × L₂`, glued along
`K₁ × K₂`; then the induced map `Q → L₁ × L₂` is injective. -/
theorem pushoutProduct_injective_aux {K₁ L₁ K₂ L₂ Q : Type}
    {f₁ : K₁ → L₁} {f₂ : K₂ → L₂}
    {inl : L₁ × K₂ → Q} {inr : K₁ × L₂ → Q} {κ : Q → L₁ × L₂}
    (onL : ∀ u, κ (inl u) = (u.1, f₂ u.2))
    (onR : ∀ u, κ (inr u) = (f₁ u.1, u.2))
    (glue : ∀ u : K₁ × K₂, inl (f₁ u.1, u.2) = inr (u.1, f₂ u.2))
    (cover : ∀ t, (∃ u, inl u = t) ∨ ∃ v, inr v = t)
    (inj₁ : Function.Injective f₁) (inj₂ : Function.Injective f₂) :
    Function.Injective κ := by
  intro s t hst
  rcases cover s with ⟨⟨a, b⟩, rfl⟩ | ⟨⟨a, b⟩, rfl⟩ <;>
  rcases cover t with ⟨⟨c, d⟩, rfl⟩ | ⟨⟨c, d⟩, rfl⟩ <;>
  simp only [onL, onR, Prod.mk.injEq] at hst
  · obtain ⟨rfl, e⟩ := hst
    rw [inj₂ e]
  · obtain ⟨rfl, rfl⟩ := hst
    exact glue (c, b)
  · obtain ⟨rfl, rfl⟩ := hst
    exact (glue (a, d)).symm
  · obtain ⟨e, rfl⟩ := hst
    rw [inj₁ e]

/-- The pushout-product, formed with `×`, of two injections of types is injective. -/
theorem curriedTensor_injective_ι {K₁ L₁ K₂ L₂ : Type}
    {g₁ : K₁ ⟶ L₁} {g₂ : K₂ ⟶ L₂}
    (po : (curriedTensor Type).PushoutObjObj g₁ g₂)
    (inj₁ : Function.Injective g₁) (inj₂ : Function.Injective g₂) :
    Function.Injective po.ι := by
  refine pushoutProduct_injective_aux (f₁ := g₁) (f₂ := g₂) (inl := po.inl) (inr := po.inr)
    (fun u => ?_) (fun u => ?_) (fun u => ?_)
    (Types.eq_or_eq_of_isPushout po.isPushout) inj₁ inj₂
  · exact ConcreteCategory.congr_hom po.inl_ι u
  · exact ConcreteCategory.congr_hom po.inr_ι u
  · exact ConcreteCategory.congr_hom po.isPushout.w u

/-- The pushout-product condition for `×` and the (−1)-truncated model structure on
`Type`. Pushout-products of injections are injective; if moreover one of the two factors is a weak
equivalence, then the source of the pushout-product is inhabited exactly when its target is. -/
theorem trunc_pushoutProduct : HomotopicalAlgebra.IsLeftQuillenBifunctor (curriedTensor Type) := by
  intro K₁ L₁ K₂ L₂ g₁ g₂ cof₁ cof₂
  have inj₁ := (trunc_cofibrations_iff g₁).1 (mem_cofibrations g₁)
  have inj₂ := (trunc_cofibrations_iff g₂).1 (mem_cofibrations g₂)
  refine ⟨?_, fun side => ?_⟩
  · exact (cofibration_iff _).2
      ((trunc_cofibrations_iff _).2 (curriedTensor_injective_ι _ inj₁ inj₂))
  · let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) g₁ g₂
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ⟨fun ⟨s⟩ => ⟨po.ι s⟩, fun ⟨t⟩ => ?_⟩
    let pair : L₁ × L₂ := t
    rcases side with weq | weq
    · obtain ⟨k⟩ := ((trunc_weakEquivalences_iff g₁).1 (mem_weakEquivalences g₁)).2 ⟨pair.1⟩
      exact ⟨po.inr ((k, pair.2) : K₁ × L₂)⟩
    · obtain ⟨k⟩ := ((trunc_weakEquivalences_iff g₂).1 (mem_weakEquivalences g₂)).2 ⟨pair.2⟩
      exact ⟨po.inl ((pair.1, k) : L₁ × K₂)⟩

/-- The (−1)-truncated model structure makes `Type`, with `×` as tensor product, a monoidal model
category: `×` has the pushout-product property (Hovey–Shipley–Smith, Definition 5.3.2). In this
structure the cofibrations are the injections and the weak equivalences are the maps with
`Nonempty U ↔ Nonempty V` (Riehl–Verity, *Elements*, Example C.1.4). -/
theorem truncMonoidalModelCategory :
    MonoidalModelCategory Type :=
  ⟨trunc_pushoutProduct⟩

end HT.Witnesses.AlgebraicTopology.ModelCategory.Monoidal

