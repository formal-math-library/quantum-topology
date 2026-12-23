import Canon.AlgebraicTopology.ModelCategory.Enriched
import Canon.AlgebraicTopology.ModelCategory.Enriched.Sanity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.Topology.Category.TopCat.Monoidal
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.UnitInterval

open CategoryTheory
open Limits MonoidalCategory
open MonoidalLeftAction HomotopicalAlgebra
open EnrichedModelCategorySanity (selfClosedModule)

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.ModelCategory.Enriched

section TruncatedSet

/-- Among maps of types, injections have the left lifting property against surjections. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (inj : Function.Injective j) (surj : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {u v} comm => ?_⟩
  -- Choose the diagonal one point of `T` at a time, following `u` on the image of `j`.
  have fibre (t : T) : ∃ x : U, q x = v t ∧ ∀ s : S, j s = t → u s = x := by
    rcases Classical.em (∃ s, j s = t) with ⟨s, rfl⟩ | miss
    · have square := ConcreteCategory.congr_hom comm.w s
      exact ⟨u s, square, fun s' hit => by rw [inj hit]⟩
    · obtain ⟨x, above⟩ := surj (v t)
      exact ⟨x, above, fun s hit => (miss ⟨s, hit⟩).elim⟩
  choose diag diag_q diag_j using fibre
  refine ⟨⟨⟨TypeCat.ofHom diag, ?_, ?_⟩⟩⟩
  · ext s
    exact (diag_j (j s) s rfl).symm
  · ext t
    exact diag_q t

/-- A map into an empty type has the left lifting property against every map of types. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  refine ⟨fun _ => ⟨⟨⟨TypeCat.ofHom fun t => isEmptyElim t, ?_, ?_⟩⟩⟩⟩
  · ext s
    exact isEmptyElim (j s)
  · ext t
    exact isEmptyElim t

/-- The weak equivalences for the (−1)-truncated model structure on `Type`. A map is one
exactly when its source and target are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type := ⟨fun S T _ => (Nonempty S ↔ Nonempty T)⟩

/-- The fibrations for the (−1)-truncated model structure: maps with empty source,
together with all surjections. -/
abbrev truncFibrations :
    CategoryWithFibrations Type := ⟨fun S _ g => IsEmpty S ∨ Function.Surjective g⟩

/-- The cofibrations for the (−1)-truncated model structure, namely the monomorphisms of
types. -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type := ⟨MorphismProperty.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (g : S ⟶ T) :
    weakEquivalences Type g ↔ (Nonempty S ↔ Nonempty T) := Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (g : S ⟶ T) :
    fibrations Type g ↔ IsEmpty S ∨ Function.Surjective g := Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (g : S ⟶ T) :
    cofibrations Type g ↔ Function.Injective g := mono_iff_injective g

/-- (−1)-truncated trivial fibrations are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (g : S ⟶ T)
    (triv : trivialFibrations Type g) :
    Function.Surjective g := by
  obtain ⟨fib, we⟩ := triv
  intro t
  obtain ⟨s⟩ := ((trunc_weakEquivalences_iff g).1 we).2 ⟨t⟩
  rcases (trunc_fibrations_iff g).1 fib with void | onto
  · exact (void.false s).elim
  · exact onto t

/-- Two-out-of-three holds for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    (weakEquivalences Type).HasTwoOutOfThreeProperty where
  comp_mem u v hu hv :=
    (trunc_weakEquivalences_iff (u ≫ v)).2
      (((trunc_weakEquivalences_iff u).1 hu).trans ((trunc_weakEquivalences_iff v).1 hv))
  of_postcomp u v hv huv :=
    (trunc_weakEquivalences_iff u).2
      (((trunc_weakEquivalences_iff (u ≫ v)).1 huv).trans
        ((trunc_weakEquivalences_iff v).1 hv).symm)
  of_precomp u v hu huv :=
    (trunc_weakEquivalences_iff v).2
      (((trunc_weakEquivalences_iff u).1 hu).symm.trans
        ((trunc_weakEquivalences_iff (u ≫ v)).1 huv))

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    (weakEquivalences Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ u v} ret hv => by
    have base := (trunc_weakEquivalences_iff v).1 hv
    exact (trunc_weakEquivalences_iff u).2
      ⟨fun ⟨s⟩ => (base.1 ⟨ret.i.left s⟩).elim fun z => ⟨ret.r.right z⟩,
        fun ⟨t⟩ => (base.2 ⟨ret.i.right t⟩).elim fun z => ⟨ret.r.left z⟩⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    (fibrations Type).IsStableUnderRetracts :=
  ⟨fun {_ _ _ _ u v} ret hv => by
    refine (trunc_fibrations_iff u).2 (((trunc_fibrations_iff v).1 hv).imp ?_ ?_)
    · exact fun void => ⟨fun s => void.false (ret.i.left s)⟩
    · intro onto t
      obtain ⟨z, above⟩ := onto (ret.i.right t)
      have square := ConcreteCategory.congr_hom ret.r.w z
      have back := ConcreteCategory.congr_hom ret.retract_right t
      simp only [Arrow.mk_hom, ConcreteCategory.comp_apply] at square back
      rw [above] at square
      exact ⟨ret.r.left z, square.trans back⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    (cofibrations Type).IsStableUnderRetracts := by
  have stable : (MorphismProperty.monomorphisms Type).IsStableUnderRetracts := inferInstance
  exact stable

/-- Axiom CM4a, lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  rcases (trunc_fibrations_iff q).1 (mem_fibrations q) with void | onto
  · -- A square over an empty `U` can only exist when `S`, and therefore `T`, is empty.
    refine ⟨fun {u _} comm => ?_⟩
    have noPoint : IsEmpty T := ⟨fun t => by
      obtain ⟨s⟩ := ((trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)).2 ⟨t⟩
      exact void.false (u s)⟩
    have lifts := types_hasLiftingProperty_of_isEmpty j q
    exact lifts.sq_hasLift comm
  · exact types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j)) onto

/-- Axiom CM4b, lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. A map `S ⟶ T` factors through `S ⊕ (S × T)` as a trivial cofibration and
then a fibration. -/
instance trunc_cm5a :
    (trivialCofibrations Type).HasFactorization (fibrations Type) :=
  ⟨fun {S T} u => by
    refine ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun s => u s) (fun r => r.2)), ?_, ⟨?_, ?_⟩, ?_⟩⟩
    · ext s
      rfl
    · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
    · exact ⟨fun ⟨s⟩ => ⟨Sum.inl s⟩, fun ⟨z⟩ => z.elim (fun s => ⟨s⟩) (fun r => ⟨r.1⟩)⟩
    · by_cases point : Nonempty S
      · obtain ⟨s⟩ := point
        exact Or.inr fun t => ⟨Sum.inr (s, t), rfl⟩
      · exact Or.inl ⟨fun z => z.elim (fun s => point ⟨s⟩) (fun r => point ⟨r.1⟩)⟩⟩

/-- Axiom CM5b. A map `S ⟶ T` factors through `S ⊕ T` as a cofibration and then a trivial
fibration. -/
instance trunc_cm5b :
    (cofibrations Type).HasFactorization (trivialFibrations Type) :=
  ⟨fun {S T} u => by
    refine ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
      TypeCat.ofHom (Sum.elim (fun s => u s) id), ?_, ?_, ⟨?_, ?_⟩⟩⟩
    · ext s
      rfl
    · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
    · exact Or.inr fun t => ⟨Sum.inr t, rfl⟩
    · exact ⟨fun ⟨z⟩ => ⟨Sum.elim (fun s => u s) id z⟩, fun ⟨t⟩ => ⟨Sum.inr t⟩⟩⟩

/-- `Type` with its (−1)-truncated model structure. The cofibrations are the injections; a map
`f : X ⟶ Y` is a weak equivalence when `Nonempty X ↔ Nonempty Y`, and a fibration when it is
surjective or `X` is empty. -/
abbrev truncModelCategory :
    ModelCategory Type :=
  { cm4a := trunc_cm4a, cm4b := trunc_cm4b }

attribute [local instance]
  truncModelCategory

/-- The pushout-product computation for plain functions. Suppose `Q` is covered by
`B × C` and `A × D`, glued along `A × C`. If `f₁ : A → B` and `f₂ : C → D` are injective, then so
is the induced map `Q → B × D`. -/
theorem pushoutProduct_injective_aux {A B C D Q : Type}
    {f₁ : A → B} {f₂ : C → D} {inl : B × C → Q} {inr : A × D → Q}
    {ι : Q → B × D}
    (on_inl : ∀ z, ι (inl z) = (z.1, f₂ z.2))
    (on_inr : ∀ z, ι (inr z) = (f₁ z.1, z.2))
    (glue : ∀ z : A × C, inl (f₁ z.1, z.2) = inr (z.1, f₂ z.2))
    (cover : ∀ q, (∃ z, inl z = q) ∨ ∃ z, inr z = q)
    (inj₁ : Function.Injective f₁) (inj₂ : Function.Injective f₂) :
    Function.Injective ι := by
  intro q q' same
  rcases cover q with ⟨⟨b, c⟩, rfl⟩ | ⟨⟨a, d⟩, rfl⟩
  · rcases cover q' with ⟨⟨b', c'⟩, rfl⟩ | ⟨⟨a', d'⟩, rfl⟩
    · have e : (b, f₂ c) = (b', f₂ c') :=
        (on_inl (b, c)).symm.trans (same.trans (on_inl (b', c')))
      obtain ⟨eb, ec⟩ := Prod.mk.inj e
      rw [eb, inj₂ ec]
    · have e : (b, f₂ c) = (f₁ a', d') :=
        (on_inl (b, c)).symm.trans (same.trans (on_inr (a', d')))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact glue (a', c)
  · rcases cover q' with ⟨⟨b', c'⟩, rfl⟩ | ⟨⟨a', d'⟩, rfl⟩
    · have e : (f₁ a, d) = (b', f₂ c') :=
        (on_inr (a, d)).symm.trans (same.trans (on_inl (b', c')))
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact (glue (a, c')).symm
    · have e : (f₁ a, d) = (f₁ a', d') :=
        (on_inr (a, d)).symm.trans (same.trans (on_inr (a', d')))
      obtain ⟨ea, ed⟩ := Prod.mk.inj e
      rw [inj₁ ea, ed]

/-- Injections of types have injective pushout-product with respect to `×`. -/
theorem curriedTensor_injective_ι {A B C D : Type} {u : A ⟶ B} {v : C ⟶ D}
    (po : (curriedTensor Type).PushoutObjObj u v)
    (hu : Function.Injective u) (hv : Function.Injective v) :
    Function.Injective po.ι := by
  refine pushoutProduct_injective_aux (f₁ := u) (f₂ := v) (inl := po.inl) (inr := po.inr)
    ?_ ?_ ?_ (Types.eq_or_eq_of_isPushout po.isPushout) hu hv
  exacts [fun z => ConcreteCategory.congr_hom po.inl_ι z,
    fun z => ConcreteCategory.congr_hom po.inr_ι z,
    fun z => ConcreteCategory.congr_hom po.isPushout.w z]

/-- The pushout-product condition for `×` and the (−1)-truncated model structure on
`Type`. Injections have an injective pushout-product, and when one of the two is a weak
equivalence, an element of the target yields an element of the source. -/
theorem trunc_pushoutProduct :
    HomotopicalAlgebra.IsLeftQuillenBifunctor
      (curriedTensor Type) := by
  intro S T U V u v _ _
  refine ⟨?_, fun acyclic => ?_⟩
  · have hu := (trunc_cofibrations_iff u).1 (mem_cofibrations u)
    have hv := (trunc_cofibrations_iff v).1 (mem_cofibrations v)
    exact (cofibration_iff _).2
      ((trunc_cofibrations_iff _).2 (curriedTensor_injective_ι _ hu hv))
  · let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor Type) u v
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ?_
    refine ⟨fun ⟨z⟩ => ⟨po.ι z⟩, fun ⟨t⟩ => ?_⟩
    let pair : T × V := t
    rcases acyclic with wu | wv
    · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff u).1 (mem_weakEquivalences u)).2 ⟨pair.1⟩
      exact ⟨po.inr ((s, pair.2) : S × V)⟩
    · obtain ⟨s⟩ := ((trunc_weakEquivalences_iff v).1 (mem_weakEquivalences v)).2 ⟨pair.2⟩
      exact ⟨po.inl ((pair.1, s) : T × U)⟩

/-- A type with a (−1)-truncated weak equivalence to `𝟙_ Type` is inhabited. -/
theorem trunc_nonempty_of_weakEquivalence {R : Type} (ε : R ⟶ 𝟙_ Type)
    [WeakEquivalence ε] : Nonempty R :=
  ((trunc_weakEquivalences_iff ε).1 (mem_weakEquivalences ε)).2 ⟨PUnit.unit⟩

/-- A map `R × S ⟶ S`, such as the second projection, is a (−1)-truncated weak equivalence
whenever `R` is inhabited. -/
theorem trunc_weakEquivalence_snd {R S : Type} [Nonempty R]
    (g : R ⊗ S ⟶ S) : WeakEquivalence g := by
  rw [weakEquivalence_iff]
  refine (trunc_weakEquivalences_iff g).2 ⟨fun ⟨z⟩ => ⟨g z⟩, fun ⟨s⟩ => ?_⟩
  exact ⟨((Classical.arbitrary R, s) : R × S)⟩

/-- A map `S × R ⟶ S`, such as the first projection, is a (−1)-truncated weak equivalence
whenever `R` is inhabited. -/
theorem trunc_weakEquivalence_fst {R S : Type} [Nonempty R]
    (g : S ⊗ R ⟶ S) : WeakEquivalence g := by
  rw [weakEquivalence_iff]
  refine (trunc_weakEquivalences_iff g).2 ⟨fun ⟨z⟩ => ⟨g z⟩, fun ⟨s⟩ => ?_⟩
  exact ⟨((s, Classical.arbitrary R) : S × R)⟩

/-- The (−1)-truncated model structure makes `Type` a `Type`-model category, for the action of
`Type` on itself by cartesian product. This is an instance of the fact that closed monoidal model
categories with the unit axioms are enriched over themselves (Riehl, *Categorical homotopy
theory*, Example 11.4.8). -/
theorem truncEnrichedModelCategory :
    MonoidalEnrichedModelCategory Type Type where
  monoidalModelCategory :=
    ⟨trunc_pushoutProduct⟩
  weakEquivalence_unit_tensor ε _ _ _ _ := by
    have := trunc_nonempty_of_weakEquivalence ε
    exact trunc_weakEquivalence_snd _
  weakEquivalence_tensor_unit ε _ _ _ _ := by
    have := trunc_nonempty_of_weakEquivalence ε
    exact trunc_weakEquivalence_fst _
  nonempty_closedModule :=
    Nonempty.intro (selfClosedModule Type)
  hasLimits := inferInstance
  hasColimits := inferInstance
  isLeftQuillenBifunctor_action :=
    trunc_pushoutProduct
  weakEquivalence_unit_action ε _ _ _ _ := by
    have := trunc_nonempty_of_weakEquivalence ε
    exact trunc_weakEquivalence_snd _

/-- `Bool` as a cylinder on the one-point type, its two ends being `false` and `true`. -/
def boolCylinder :
    Cylinder (𝟙_ Type) where
  I := Bool
  i₀ := TypeCat.ofHom (fun _ => false)
  i₁ := TypeCat.ofHom (fun _ => true)
  π := TypeCat.ofHom (fun _ => PUnit.unit)
  weakEquivalence_π := by
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ?_
    exact ⟨fun _ => ⟨PUnit.unit⟩, fun _ => ⟨true⟩⟩

/-- The inclusion `𝟙_ ⨿ 𝟙_ ⟶ Bool` of both ends of the cylinder is monic; in fact it is
bijective. -/
theorem boolCylinder_mono_i :
    Mono boolCylinder.i := by
  -- Replace the abstract coproduct by a sum type, where injectivity is a finite check.
  let ends : (𝟙_ Type ⊕ 𝟙_ Type) ⟶ boolCylinder.I := TypeCat.ofHom
    (Sum.elim (fun _ => false) (fun _ => true))
  have monoEnds : Mono ends := by
    refine (mono_iff_injective ends).2 ?_
    rintro (⟨⟨⟩⟩ | ⟨⟨⟩⟩) (⟨⟨⟩⟩ | ⟨⟨⟩⟩) agree <;>
      first | rfl | exact Bool.noConfusion agree
  have split : boolCylinder.i = (Types.binaryCoproductIso _ _).hom ≫ ends := by
    apply coprod.hom_ext
    · rw [Precylinder.inl_i, ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
      rfl
    · rw [Precylinder.inr_i, ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
      rfl
  rw [split]
  infer_instance

/-- For `Type` as a closed module over itself, with the (−1)-truncated model structure, the
cylinder `Bool` is classical in the sense of Addendum 16.4.10. -/
theorem boolCylinder_isClassical : boolCylinder.IsClassical (selfClosedModule Type) where
  isGood := by
    refine ⟨(cofibration_iff _).2 ?_⟩
    exact boolCylinder_mono_i
  weakEquivalence_action _ _ := by
    have : Nonempty boolCylinder.I := ⟨true⟩
    exact trunc_weakEquivalence_snd _
  weakEquivalence_cotensor Z _ := by
    rw [weakEquivalence_iff]
    refine (trunc_weakEquivalences_iff _).2 ?_
    let constPath := ((selfClosedModule Type).cotensor.map boolCylinder.π.op).app Z
    refine ⟨fun ⟨z⟩ => ⟨constPath z⟩, fun ⟨z⟩ => ?_⟩
    let path : Bool ⟶ Z := z
    exact ⟨show 𝟙_ Type ⟶ Z from TypeCat.ofHom fun _ => path true⟩

end TruncatedSet

section Spaces

/-- `TopCat` with the homotopy equivalences as its weak equivalences, as in Strøm's model
structure. -/
abbrev homotopyEquivalences :
    CategoryWithWeakEquivalences TopCat.{0} := ⟨fun A B φ =>
      ∃ η : ContinuousMap.HomotopyEquiv A B, ⇑η.toFun = ⇑φ.hom⟩

attribute [local instance]
  homotopyEquivalences

/-- `TopCat.I`, the unit interval, is a contractible space. -/
theorem contractibleSpace_I : ContractibleSpace TopCat.I.{0} := by
  have hI : ContractibleSpace unitInterval :=
    (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨1, unitInterval.one_mem⟩
  exact TopCat.I.homeomorph.contractibleSpace

/-- The cylinder on the point of `TopCat` given by the unit interval: its ends are `0` and `1`,
and its projection to the point is a homotopy equivalence. -/
def unitIntervalCylinder :
    Cylinder (𝟙_ TopCat.{0}) where
  I := TopCat.I
  i₀ := TopCat.const 0
  i₁ := TopCat.const 1
  π := CartesianMonoidalCategory.toUnit TopCat.I.{0}
  i₀_π := by apply CartesianMonoidalCategory.toUnit_unique
  i₁_π := by apply CartesianMonoidalCategory.toUnit_unique
  weakEquivalence_π := by
    have hI := contractibleSpace_I
    have hpt : ContractibleSpace (𝟙_ TopCat.{0}) := inferInstanceAs (ContractibleSpace PUnit)
    have hne := ContractibleSpace.hequiv TopCat.I.{0} (𝟙_ TopCat.{0})
    exact ⟨⟨hne.some, funext fun _ => rfl⟩⟩

/-- `ℝ` with its usual topology, viewed in `TopCat`. -/
abbrev realLine :
    TopCat.{0} := .of ℝ

/-- The real line contracts to `0` along `(t, x) ↦ (1 - t) x`. This is a classical homotopy, with
respect to the unit interval, starting at the identity of `ℝ` and ending at the constant
map `0`. -/
def realContraction : ClassicalHomotopy (M := TopCat.{0})
    unitIntervalCylinder (𝟙 realLine) (TopCat.const 0) where
  h := TopCat.ofHom
    ⟨fun z : ↑(TopCat.I ⊗ realLine) => (1 - (z.1.down : ℝ)) * z.2,
      (continuous_const.sub
        (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_fst))).mul
          continuous_snd⟩
  h₀ := by
    ext z
    change (1 - ((0 : unitInterval) : ℝ)) * z.2 = z.2
    simp
  h₁ := by
    ext z
    change (1 - ((1 : unitInterval) : ℝ)) * z.2 = 0
    simp

end Spaces

end HT.Witnesses.AlgebraicTopology.ModelCategory.Enriched
