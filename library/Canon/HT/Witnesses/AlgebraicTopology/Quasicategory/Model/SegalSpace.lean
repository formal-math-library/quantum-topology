import Canon.AlgebraicTopology.Quasicategory.Model.SegalSpace
import Mathlib.AlgebraicTopology.ModelCategory.Instances
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.PUnit

open CategoryTheory Limits HomotopicalAlgebra
open MorphismProperty Opposite

noncomputable section

namespace HT.Witnesses.AlgebraicTopology.Quasicategory.Model.SegalSpace

section TruncatedSet

/-- Every injection of types lifts on the left against every surjection. -/
theorem types_hasLiftingProperty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    (hj : Function.Injective j) (hq : Function.Surjective q) :
    HasLiftingProperty j q := by
  refine ⟨fun {u v} sq ↦ ?_⟩
  -- Extend `u` along `j`, using a section of `q` away from the image of `j`.
  obtain ⟨d, hd₁, hd₂⟩ : ∃ d : T → U, (∀ a, d (j a) = u a) ∧ ∀ b, q (d b) = v b := by
    refine ⟨Function.extend j u fun b ↦ Function.surjInv hq (v b),
      fun a ↦ hj.extend_apply _ _ a, fun b ↦ ?_⟩
    by_cases hb : ∃ a, j a = b
    · obtain ⟨a, rfl⟩ := hb
      rw [hj.extend_apply]
      exact ConcreteCategory.congr_hom sq.w a
    · rw [Function.extend_apply' _ _ _ hb]
      exact Function.surjInv_eq hq (v b)
  exact ⟨⟨⟨TypeCat.ofHom d, by ext a; exact hd₁ a, by ext b; exact hd₂ b⟩⟩⟩

/-- If the target of a map is empty, the map lifts on the left against anything. -/
theorem types_hasLiftingProperty_of_isEmpty {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [IsEmpty T] : HasLiftingProperty j q := by
  constructor
  intro _ _ _
  exact ⟨⟨⟨TypeCat.ofHom fun t ↦ isEmptyElim t,
    by ext s; exact isEmptyElim (j s), by ext t; exact isEmptyElim t⟩⟩⟩

/-- The (−1)-truncated weak equivalences on `Type`. A map `X ⟶ Y` is one exactly when
`X` and `Y` are both inhabited or both empty. -/
abbrev truncWeakEquivalences :
    CategoryWithWeakEquivalences Type :=
  ⟨fun S T _ ↦ Nonempty S ↔ Nonempty T⟩

/-- The (−1)-truncated fibrations on `Type`: all surjections, together with all maps
whose source is empty. -/
abbrev truncFibrations :
    CategoryWithFibrations Type :=
  ⟨fun S _ g ↦ IsEmpty S ∨ Function.Surjective g⟩

/-- The (−1)-truncated cofibrations on `Type`, namely the monomorphisms (injections). -/
abbrev truncCofibrations :
    CategoryWithCofibrations Type :=
  ⟨.monomorphisms Type⟩

attribute [local instance] truncCofibrations truncFibrations truncWeakEquivalences

/-- What it means to be a (−1)-truncated weak equivalence. -/
theorem trunc_weakEquivalences_iff {S T : Type} (g : S ⟶ T) :
    weakEquivalences Type g ↔ (Nonempty S ↔ Nonempty T) :=
  Iff.rfl

/-- What it means to be a (−1)-truncated fibration. -/
theorem trunc_fibrations_iff {S T : Type} (g : S ⟶ T) :
    fibrations Type g ↔ IsEmpty S ∨ Function.Surjective g :=
  Iff.rfl

/-- Being a (−1)-truncated cofibration amounts to being injective. -/
theorem trunc_cofibrations_iff {S T : Type} (g : S ⟶ T) :
    cofibrations Type g ↔ Function.Injective g :=
  mono_iff_injective g

/-- (−1)-truncated trivial fibrations are surjective. -/
theorem trunc_surjective_of_trivialFibration {S T : Type} (g : S ⟶ T)
    (hg : trivialFibrations Type g) :
    Function.Surjective g := by
  obtain ⟨hfib, hweq⟩ := hg
  intro t
  obtain ⟨s⟩ := ((trunc_weakEquivalences_iff g).1 hweq).2 ⟨t⟩
  exact ((trunc_fibrations_iff g).1 hfib).elim (fun hS ↦ (hS.false s).elim) fun h ↦ h t

/-- The (−1)-truncated trivial fibrations are precisely the surjective maps. -/
theorem trunc_trivialFibrations_iff {S T : Type} (g : S ⟶ T) :
    trivialFibrations Type g ↔ Function.Surjective g := by
  constructor
  · exact trunc_surjective_of_trivialFibration g
  · intro hg
    have hne : Nonempty S ↔ Nonempty T :=
      ⟨fun ⟨s⟩ ↦ ⟨g s⟩, fun ⟨t⟩ ↦ ⟨(hg t).choose⟩⟩
    exact ⟨(trunc_fibrations_iff g).2 (Or.inr hg), (trunc_weakEquivalences_iff g).2 hne⟩

/-- Two-out-of-three for the (−1)-truncated weak equivalences. -/
instance trunc_twoOutOfThree :
    MorphismProperty.HasTwoOutOfThreeProperty (weakEquivalences Type) where
  comp_mem _ _ h₁ h₂ :=
    ⟨fun s ↦ Iff.mp h₂ (Iff.mp h₁ s), fun t ↦ Iff.mpr h₁ (Iff.mpr h₂ t)⟩
  of_postcomp _ _ h₂ h₁₂ :=
    ⟨fun s ↦ Iff.mpr h₂ (Iff.mp h₁₂ s), fun t ↦ Iff.mpr h₁₂ (Iff.mp h₂ t)⟩
  of_precomp _ _ h₁ h₁₂ :=
    ⟨fun s ↦ Iff.mp h₁₂ (Iff.mpr h₁ s), fun t ↦ Iff.mp h₁ (Iff.mpr h₁₂ t)⟩

/-- A retract of a (−1)-truncated weak equivalence is again one. -/
instance trunc_weakEquivalences_retracts :
    MorphismProperty.IsStableUnderRetracts (weakEquivalences Type) :=
  ⟨fun {_ _ _ _ f k} ρ hk ↦ by
    have e := (trunc_weakEquivalences_iff k).1 hk
    refine (trunc_weakEquivalences_iff f).2 ⟨fun ⟨s⟩ ↦ ?_, fun ⟨t⟩ ↦ ?_⟩
    · exact (e.1 ⟨ρ.i.left s⟩).elim fun z ↦ ⟨ρ.r.right z⟩
    · exact (e.2 ⟨ρ.i.right t⟩).elim fun z ↦ ⟨ρ.r.left z⟩⟩

/-- A retract of a (−1)-truncated fibration is again one. -/
instance trunc_fibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (fibrations Type) :=
  ⟨fun {_ _ _ _ f k} ρ hk ↦ by
    refine (trunc_fibrations_iff f).2 ?_
    obtain hE | hk' := (trunc_fibrations_iff k).1 hk
    · exact Or.inl ⟨fun s ↦ hE.false (ρ.i.left s)⟩
    · refine Or.inr fun t ↦ ?_
      obtain ⟨z, hz⟩ := hk' (ρ.i.right t)
      have h₁ : f (ρ.r.left z) = ρ.r.right (k z) := ConcreteCategory.congr_hom ρ.r.w z
      have h₂ : ρ.r.right (k z) = ρ.r.right (ρ.i.right t) :=
        congrArg (fun w ↦ ρ.r.right w) hz
      have h₃ : ρ.r.right (ρ.i.right t) = t :=
        ConcreteCategory.congr_hom ρ.retract_right t
      exact ⟨ρ.r.left z, h₁.trans (h₂.trans h₃)⟩⟩

/-- A retract of a (−1)-truncated cofibration is again one. -/
instance trunc_cofibrations_retracts :
    MorphismProperty.IsStableUnderRetracts (cofibrations Type) := by
  change MorphismProperty.IsStableUnderRetracts (MorphismProperty.monomorphisms Type)
  infer_instance

/-- Axiom CM4a, the lifting of trivial cofibrations against fibrations. -/
theorem trunc_cm4a {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [WeakEquivalence j] [Fibration q] :
    HasLiftingProperty j q := by
  obtain hU | hq := (trunc_fibrations_iff q).1 (mem_fibrations q)
  · -- Any square forces `S`, and hence `T`, to be empty.
    refine ⟨fun {u _} sq ↦ ?_⟩
    have e := (trunc_weakEquivalences_iff j).1 (mem_weakEquivalences j)
    have hT : IsEmpty T := ⟨fun t ↦ (e.2 ⟨t⟩).elim fun s ↦ hU.false (u s)⟩
    have lifts := types_hasLiftingProperty_of_isEmpty j q
    exact lifts.sq_hasLift sq
  · have hj := (trunc_cofibrations_iff j).1 (mem_cofibrations j)
    exact types_hasLiftingProperty j q hj hq

/-- Axiom CM4b, the lifting of cofibrations against trivial fibrations. -/
theorem trunc_cm4b {S T U V : Type} (j : S ⟶ T) (q : U ⟶ V)
    [Cofibration j] [Fibration q] [WeakEquivalence q] :
    HasLiftingProperty j q :=
  types_hasLiftingProperty j q ((trunc_cofibrations_iff j).1 (mem_cofibrations j))
    (trunc_surjective_of_trivialFibration q ⟨mem_fibrations q, mem_weakEquivalences q⟩)

/-- Axiom CM5a. Each map `X ⟶ Y` factors through `X ⊕ (X × Y)` as a trivial cofibration
and then a fibration. -/
instance trunc_cm5a :
    MorphismProperty.HasFactorization (trivialCofibrations Type) (fibrations Type) := by
  refine ⟨fun {S T} g ↦ ⟨⟨S ⊕ (S × T), TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s ↦ g s) (fun w ↦ w.2)),
    by ext; rfl, ⟨(trunc_cofibrations_iff _).2 Sum.inl_injective, ?_⟩, ?_⟩⟩⟩
  · exact ⟨fun ⟨s⟩ ↦ ⟨Sum.inl s⟩, fun ⟨w⟩ ↦ ⟨Sum.elim id Prod.fst w⟩⟩
  · by_cases hS : Nonempty S
    · exact Or.inr fun t ↦ ⟨Sum.inr (hS.some, t), rfl⟩
    · exact Or.inl ⟨fun w ↦ hS ⟨Sum.elim id Prod.fst w⟩⟩

/-- Axiom CM5b. Each map `X ⟶ Y` factors through `X ⊕ Y` as a cofibration and then a
trivial fibration. -/
instance trunc_cm5b :
    MorphismProperty.HasFactorization (cofibrations Type) (trivialFibrations Type) := by
  refine ⟨fun {S T} g ↦ ⟨⟨S ⊕ T, TypeCat.ofHom Sum.inl,
    TypeCat.ofHom (Sum.elim (fun s ↦ g s) id), by ext; rfl, ?_, ?_⟩⟩⟩
  · exact (trunc_cofibrations_iff _).2 Sum.inl_injective
  · exact (trunc_trivialFibrations_iff _).2 fun t ↦ ⟨Sum.inr t, rfl⟩

/-- The (−1)-truncated model structure on `Type`. Its cofibrations are the injections, its weak
equivalences the maps `f : X ⟶ Y` for which `Nonempty X ↔ Nonempty Y`, and its fibrations the
surjections along with the maps from the empty type. -/
abbrev truncModelCategory :
    ModelCategory Type where
  cm4a := trunc_cm4a
  cm4b := trunc_cm4b

attribute [local instance]
  truncModelCategory

/-- The single map `∅ ⟶ 1`, which generates the cofibrations. -/
def truncI :
    MorphismProperty Type :=
  .ofHoms fun _ : Unit ↦
    (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)

/-- The single map `1 ⟶ 2` with value `false`, which generates the trivial
cofibrations. -/
def truncJ :
    MorphismProperty Type :=
  .ofHoms fun _ : Unit ↦
    (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)

/-- Right lifting against `∅ ⟶ 1` characterizes the surjections, that is, the trivial
fibrations. -/
theorem truncI_rlp :
    truncI.rlp = trivialFibrations Type := by
  ext S T q
  rw [trunc_trivialFibrations_iff, truncI, rlp_ofHoms_iff_hasLiftingProperty]
  refine ⟨fun hlift t ↦ ?_, fun hq ↦ types_hasLiftingProperty _ q (fun e ↦ e.elim) hq⟩
  have box : CommSq
      (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ S) (TypeCat.ofHom PEmpty.elim : PEmpty ⟶ PUnit)
      q (TypeCat.ofHom fun _ ↦ t) :=
    ⟨by ext e; exact e.elim⟩
  have hbox := ConcreteCategory.congr_hom box.fac_right PUnit.unit
  exact ⟨box.lift PUnit.unit, hbox⟩

/-- Right lifting against `1 ⟶ 2` characterizes the fibrations. -/
theorem truncJ_rlp :
    truncJ.rlp = fibrations Type := by
  ext S T q
  rw [trunc_fibrations_iff, truncJ, rlp_ofHoms_iff_hasLiftingProperty]
  refine ⟨fun hlift ↦ ?_, fun h ↦ ?_⟩
  · refine (isEmpty_or_nonempty S).imp_right ?_
    rintro ⟨s⟩
    intro t
    have box : CommSq
        (TypeCat.ofHom fun _ ↦ s : PUnit ⟶ S) (TypeCat.ofHom fun _ ↦ false : PUnit ⟶ Bool)
        q (TypeCat.ofHom fun c ↦ bif c then t else q s) :=
      ⟨by ext; rfl⟩
    have hbox := ConcreteCategory.congr_hom box.fac_right true
    exact ⟨box.lift true, hbox⟩
  · obtain hS | hq := h
    · exact ⟨fun {u _} _ ↦ (hS.false (u PUnit.unit)).elim⟩
    · exact types_hasLiftingProperty _ q (fun _ _ _ ↦ rfl) hq

attribute [local instance] Cardinal.orderBotAleph0OrdToType Cardinal.fact_isRegular_aleph0

/-- The small object argument applies to `∅ ⟶ 1`, as the empty type is finite. -/
instance truncI_hasSmallObjectArgument :
    HasSmallObjectArgument.{0} truncI := by
  have hE : IsFinitelyPresentable.{0} PEmpty.{1} :=
    ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable
  have hκ : IsCardinalForSmallObjectArgument truncI Cardinal.aleph0.{0} :=
    { isSmall := by
        unfold truncI
        infer_instance
      preservesColimit := fun {_ _ _ _} _ hgen _ _ ↦ by
        rcases hgen with ⟨_⟩
        infer_instance }
  exact ⟨⟨Cardinal.aleph0, inferInstance, inferInstance, hκ⟩⟩

/-- The small object argument applies to `1 ⟶ 2`, as the one-point type is finite. -/
instance truncJ_hasSmallObjectArgument :
    HasSmallObjectArgument.{0} truncJ := by
  have hP : IsFinitelyPresentable.{0} PUnit.{1} :=
    ((hasCardinalLT_aleph0_iff _).2 inferInstance).isCardinalPresentable
  have hκ : IsCardinalForSmallObjectArgument truncJ Cardinal.aleph0.{0} :=
    { isSmall := by
        unfold truncJ
        infer_instance
      preservesColimit := fun {_ _ _ _} _ hgen _ _ ↦ by
        rcases hgen with ⟨_⟩
        infer_instance }
  exact ⟨⟨Cardinal.aleph0, inferInstance, inferInstance, hκ⟩⟩

/-- Combinatoriality of the (−1)-truncated model structure on `Type`, with generators
`∅ ⟶ 1` and `1 ⟶ 2`. -/
theorem trunc_isCombinatorial :
    ModelCategory.IsCombinatorial.{0} Type where
  isLocallyPresentable := by infer_instance
  isCofibrantlyGenerated_cofibrations := by
    refine ⟨truncI, inferInstance, ?_, truncI_rlp⟩
    rw [truncI_rlp, trivialFibrations_llp]
  isCofibrantlyGenerated_trivialCofibrations := by
    refine ⟨truncJ, inferInstance, ?_, truncJ_rlp⟩
    rw [truncJ_rlp, fibrations_llp]

/-- The identification of `Type` with sheaves on a point, for the trivial topology. -/
def typeEquivSheafPoint : Type ≌
    Sheaf (⊥ : GrothendieckTopology (Discrete PUnit.{1})) Type :=
  Equivalence.congrLeft (Discrete.opposite PUnit.{1})
    |>.trans Functor.equiv
    |>.symm
    |>.trans (sheafBotEquivalence Type).symm

/-- `Type` with its (−1)-truncated model structure is an example of a Cisinski model structure:
the underlying category is the Grothendieck topos `Type ≌ Sh(*)`, the model structure is
combinatorial, and the cofibrations are the monomorphisms (here, the injections) and nothing else.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Proposition E.3.7.
See more: Shulman, All (∞,1)-toposes have strict univalent universes, arXiv:1904.07004, §5, paragraph
before Proposition 5.18 (for the definition); Nguyen, Covariant & Contravariant Homotopy Theories,
arXiv:1908.06879, §1.1; Shulman, Univalence for inverse diagrams and homotopy canonicity,
arXiv:1203.3253. -/
theorem isCisinski_truncType :
    ModelCategory.IsCisinski Type where
  isGrothendieckTopos :=
    ⟨Discrete PUnit.{1}, inferInstance, ⊥, ⟨typeEquivSheafPoint⟩⟩
  isCombinatorial :=
    trunc_isCombinatorial
  cofibrations_eq := rfl

end TruncatedSet

end HT.Witnesses.AlgebraicTopology.Quasicategory.Model.SegalSpace
