import Canon.AlgebraicTopology.Quasicategory.Presentable.Foundations.Sanity
import Canon.Lemmas.InfinityCat.CardinalFilteredCocone
import Canon.Lemmas.SSet.CompactIso
import Canon.Lemmas.SSet.CountableTypeColimit
import Canon.Lemmas.SSet.NerveSmall
import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Countable types as generators of the category of types

For an uncountable cardinal `κ` a diagram with countably many nondegenerate simplices in a
`κ`-filtered quasi-category is null homotopic, so countable types are `κ`-compact in the nerve
of the category of types.  Every type is the colimit of the `ℵ₁`-filtered diagram of its
countable subsets, each replaced by a set of natural numbers in bijection with it, so a small set
of `ℵ₁`-compact objects generates.  The last section compares the two ways to say that the nerve
of a functor preserves small colimits.

## Main results

* `InfinityCat.CountableTypes.isCardinalCompact`: countable types are `κ`-compact.
* `InfinityCat.CountableTypes.exists_generators`: the generation of the category of types.
* `InfinityCat.CountableTypes.preservesSmallColimits_iso_comp_iso_iff`: colimit cocones in the
  two senses.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open scoped Cardinal

namespace InfinityCat.CountableTypes

/-- In a `κ`-filtered quasi-category, `κ` uncountable, a diagram with countably many
nondegenerate simplices is homotopic to a constant map. -/
theorem exists_nullhomotopy {κ : Cardinal.{w}} (hκ : ℵ₀ < κ) {K : SSet.{u}}
    (hK : SSet.IsCardinalFiltered.{w} κ K) (S : SSet.{u}) [Countable S.N] (s : S ⟶ K) :
    ∃ (a : K _⦋0⦌) (H : S ⊗ Δ[1] ⟶ K), ι₀ ≫ H = s ∧ ι₁ ≫ H = const a := by
  have hg : Function.Surjective fun t : S.N =>
      (⟨t.dim, t.simplex, t.nonDegenerate⟩ : Σ n : ℕ, S.nonDegenerate n) :=
    fun x => ⟨SSet.N.mk x.2.1 x.2.2, rfl⟩
  have := hg.countable
  obtain ⟨c⟩ := hK.2 S s (lt_of_le_of_lt (Cardinal.lift_le_aleph0.2 Cardinal.mk_le_aleph0)
    (Cardinal.aleph0_lt_lift.2 hκ))
  refine ⟨coconeApex c, (β_ _ _).hom ≫ coconeHomotopy c, ?_, ?_⟩
  · have e : (lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm 0)) : S ⟶ S ⊗ Δ[1]) ≫
        (β_ _ _).hom = lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coconeHomotopy c) e).trans
      (SSet.FoundationsSanity.coconeHomotopy_zero c))
  · have e : (lift (𝟙 S) (const (stdSimplex.obj₀Equiv.symm 1)) : S ⟶ S ⊗ Δ[1]) ≫
        (β_ _ _).hom = lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 S) :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coconeHomotopy c) e).trans
      (SSet.FoundationsSanity.coconeHomotopy_one c))

/-- In the nerve of the category of types countable types are `κ`-compact for every uncountable
`κ`. -/
theorem isCardinalCompact {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (A : Type u) [Countable A] :
    IsCardinalCompact.{u} κ (X := nerve (Type u)) (nerveEquiv.symm A) := by
  refine SSet.FoundationsSanity.isCardinalCompact_nerve_of_factor.{u, u, u + 1} A hκ.le
    fun K hK p c hfil hcol a α ha hα hcomp => ?_
  have : Small.{u} (K _⦋0⦌) := hK _
  have hc := (isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c).1 hcol
  rw [ha] at hc
  have hu := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} (coconeCylinder c)
    (ι₀_coconeCylinder c) ((ι₁_coconeCylinder c).trans (congrArg const ha)) hα).1 hc
  have hnull := exists_nullhomotopy hκ hfil
  exact ⟨fun f => CountableTypeColimit.exists_factor hnull p α hu hcomp f,
    fun k g g' h => CountableTypeColimit.exists_edge_eq hnull p α hu k g g' h⟩

section CountableSubsets

variable (X : Type u)

/-- The countable subsets of a type. -/
abbrev Part : Type (u + 1) :=
  ULift.{u + 1} {s : Set X // s.Countable}

/-- An injection of a countable subset into the natural numbers. -/
noncomputable def code (F : Part X) : F.down.1 ↪ ULift.{u} ℕ :=
  haveI : Countable F.down.1 := F.down.2.to_subtype
  (nonempty_embedding_nat F.down.1).some.trans Equiv.ulift.symm.toEmbedding

/-- A countable subset as a type of natural numbers. -/
noncomputable def numbering (F : Part X) : (Set.range (code X F) : Type u) ≃ F.down.1 :=
  (Equiv.ofInjective _ (code X F).injective).symm

/-- The inclusion of countable subsets, on numberings. -/
noncomputable def numberingMap {F G : Part X} (h : F.down.1 ⊆ G.down.1) :
    (Set.range (code X F) : Type u) ⟶ (Set.range (code X G) : Type u) :=
  ↾fun y => (numbering X G).symm ⟨(numbering X F y).1, h (numbering X F y).2⟩

/-- The inclusion on numberings keeps the element. -/
theorem numbering_numberingMap {F G : Part X} (h : F.down.1 ⊆ G.down.1)
    (y : (Set.range (code X F) : Type u)) :
    (numbering X G (numberingMap X h y)).1 = (numbering X F y).1 :=
  congrArg Subtype.val ((numbering X G).apply_symm_apply _)

/-- An edge between countable subsets is an inclusion. -/
theorem subset_of_edge {k k' : (nerve (Part X)) _⦋0⦌} (ε : Edge k k') :
    (nerveEquiv k).down.1 ⊆ (nerveEquiv k').down.1 :=
  leOfHom (x := nerveEquiv k) (y := nerveEquiv k') (nerve.homEquiv ε)

/-- The inclusions on numberings compose. -/
theorem numberingMap_comp {F G H : Part X} (h : F.down.1 ⊆ G.down.1) (h' : G.down.1 ⊆ H.down.1)
    (h'' : F.down.1 ⊆ H.down.1) :
    numberingMap X h ≫ numberingMap X h' = numberingMap X h'' :=
  ConcreteCategory.hom_ext _ _ fun y => (numbering X H).injective (Subtype.ext
    (((numbering_numberingMap X h' _).trans (numbering_numberingMap X h y)).trans
      (numbering_numberingMap X h'' y).symm))

/-- The diagram of the numbered countable subsets of a type. -/
noncomputable def diagram : nerve (Part X) ⟶ nerve (Type u) :=
  InfinityCat.nerveLift (A := nerve (Part X)) (E := Type u)
    (fun k => (Set.range (code X (nerveEquiv k)) : Type u))
    (fun ε => numberingMap X (subset_of_edge X ε))
    (fun _ => ConcreteCategory.hom_ext _ _ fun y => (numbering X _).symm_apply_apply y)
    (fun _ => numberingMap_comp X _ _ _)

/-- The diagram sends an inclusion to the inclusion on numberings. -/
theorem homEquiv_map_diagram {k k' : (nerve (Part X)) _⦋0⦌} (ε : Edge k k') :
    nerve.homEquiv (ε.map (diagram X)) = numberingMap X (subset_of_edge X ε) :=
  InfinityCat.mk₁_injective ((InfinityCat.mk₁_homEquiv_map _ ε).trans
    (InfinityCat.nerveLift_app_edge (A := nerve (Part X)) (E := Type u)
      (fun k => (Set.range (code X (nerveEquiv k)) : Type u))
      (fun ε => numberingMap X (subset_of_edge X ε)) _
      (fun _ => numberingMap_comp X _ _ _) ε))

/-- Every type is a colimit of the diagram of its numbered countable subsets. -/
theorem exists_isColimitCocone_diagram :
    ∃ c : (coconeSpace (diagram X)) _⦋0⦌,
      SSet.IsColimitCocone c ∧ coconeApex c = nerveEquiv.symm X := by
  let α : ∀ k, nerveEquiv ((diagram X).app (op ⦋0⦌) k) ⟶ X := fun k =>
    ↾fun y => (numbering X (nerveEquiv k) y).1
  have hedge := @homEquiv_map_diagram X
  have hα : ∀ {k k' : (nerve (Part X)) _⦋0⦌} (ε : Edge k k'),
      nerve.homEquiv (ε.map (diagram X)) ≫ α k' = α k := fun {k k'} ε => by
    rw [hedge ε]
    exact ConcreteCategory.hom_ext _ _ fun y =>
      numbering_numberingMap X (subset_of_edge X ε) y
  obtain ⟨H, h₀, h₁, hl⟩ := InfinityCat.exists_cocone_of_legs.{u, u + 1} (diagram X) X α hα
  obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq H (nerveEquiv.symm X) h₀ h₁
  refine ⟨c, ?_, hx⟩
  rw [isColimitCocone_nerve_iff_infinityCat.{u, u + 1}, hc, hx,
    InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} H h₀ h₁ hl]
  intro b β hβ
  let single : X → (nerve (Part X)) _⦋0⦌ := fun z =>
    nerveEquiv.symm (ULift.up ⟨{z}, Set.countable_singleton z⟩)
  have sing : ∀ z : X, (nerveEquiv (single z)).down.1 = {z} := fun z =>
    congrArg (fun F : Part X => F.down.1) (Equiv.apply_symm_apply nerveEquiv _)
  let el : ∀ z : X, (Set.range (code X (nerveEquiv (single z))) : Type u) := fun z =>
    (numbering X _).symm ⟨z, (sing z).symm ▸ Set.mem_singleton z⟩
  have hel : ∀ z, (numbering X _ (el z)).1 = z := fun z =>
    congrArg Subtype.val ((numbering X _).apply_symm_apply _)
  refine ⟨↾fun z => β (single z) (el z), fun k => ?_, fun g hg => ?_⟩
  · refine ConcreteCategory.hom_ext _ _ fun y => ?_
    change β (single (α k y)) (el (α k y)) = β k y
    have hsub : (nerveEquiv (single (α k y))).down.1 ⊆ (nerveEquiv k).down.1 :=
      (sing _).symm ▸ Set.singleton_subset_iff.2 (numbering X (nerveEquiv k) y).2
    let ε : Edge (single (α k y)) k := nerve.homEquiv.symm (homOfLE hsub)
    have h0 := hβ ε
    rw [hedge ε] at h0
    refine (ConcreteCategory.congr_hom h0 (el _)).symm.trans (congrArg (β k) ?_)
    exact (numbering X _).injective
      (Subtype.ext ((numbering_numberingMap X _ _).trans (hel _)))
  · refine ConcreteCategory.hom_ext _ _ fun z => ?_
    exact (congrArg g (hel z)).symm.trans (ConcreteCategory.congr_hom (hg (single z)) (el z))

/-- The countable subsets of a type are `ℵ₁`-filtered. -/
theorem isCardinalFiltered_part : SSet.IsCardinalFiltered.{u} ℵ₁ (nerve (Part X)) :=
  (isCardinalFiltered_nerve_iff_bddAbove _).2 fun S hS => by
    have : Countable S := Cardinal.mk_le_aleph0_iff.1 (Cardinal.lt_aleph_one_iff.1 (by
      simpa [HasCardinalLT] using hS))
    exact ⟨ULift.up ⟨⋃ F : S, F.1.down.1, Set.countable_iUnion fun F => F.1.down.2⟩,
      fun F hF => Set.subset_iUnion (fun F : S => F.1.down.1) ⟨F, hF⟩⟩

end CountableSubsets

/-- The types given by sets of natural numbers are `ℵ₁`-compact and generate the category of
types under `ℵ₁`-filtered colimits. -/
theorem exists_generators :
    ∃ S : Set ((nerve (Type u)) _⦋0⦌), Small.{u} S ∧
      (∀ s ∈ S, IsCardinalCompact.{u} ℵ₁ s) ∧
      ∀ x : (nerve (Type u)) _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : ∀ n, Small.{u} (K.obj n))
        (p : K ⟶ nerve (Type u)) (c : (coconeSpace p) _⦋0⦌), SSet.IsCardinalFiltered.{u} ℵ₁ K ∧
          (∀ k : K _⦋0⦌, p.app _ k ∈ S) ∧ SSet.IsColimitCocone c ∧ coconeApex c = x := by
  refine ⟨Set.range fun s : Set (ULift.{u} ℕ) => nerveEquiv.symm (s : Type u), small_range _, ?_,
    fun x => ?_⟩
  · rintro _ ⟨s, rfl⟩
    exact isCardinalCompact Cardinal.aleph0_lt_aleph_one _
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨c, hc, hx⟩ := exists_isColimitCocone_diagram X
  exact ⟨_, fun n => small_nerve_obj _ n, diagram X, c, isCardinalFiltered_part X,
    fun k => ⟨_, nerveEquiv.injective ((Equiv.apply_symm_apply _ _).trans rfl)⟩, hc, hx⟩

/-- The nerve of a functor between types, composed with isomorphisms on both sides, preserves
small colimits exactly when it preserves the colimits indexed by every small simplicial set. -/
theorem preservesSmallColimits_iso_comp_iso_iff {C D : SSet.{u + 1}} (e : C ≅ nerve (Type u))
    (e' : nerve (Type u) ≅ D) (Γ : Type u ⥤ Type u) :
    SSet.PreservesSmallColimits.{u} (e.hom ≫ nerveMap Γ ≫ e'.hom) ↔
      ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
        InfinityCat.PreservesColimitsOfShape K (nerveMap Γ) := by
  have hiso : ∀ {A B : SSet.{u + 1}} (F : A ≅ B), SSet.PreservesSmallColimits.{u} F.hom :=
    fun F K _ p c hc => mapsToColimit_of_isIso F.hom hc
  have key : SSet.PreservesSmallColimits.{u} (nerveMap Γ) ↔
      ∀ K : SSet.{u + 1}, (∀ n, Small.{u} (K.obj n)) →
        InfinityCat.PreservesColimitsOfShape K (nerveMap Γ) := by
    constructor
    · intro H K hK h x hh
      obtain ⟨c, hc, hx⟩ := exists_coconeCylinder_eq (p := ι₀ ≫ h) h x rfl hh.1
      have h1 := (mapsToColimit_iff (nerveMap Γ) c).1
        (H K hK _ c ((isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c).2 (by rwa [hc, hx])))
      rw [isColimitCocone_nerve_iff_infinityCat.{u, u + 1}, coconeCylinder_coconeSpaceMap,
        coconeApex_coconeSpaceMap, hc, hx] at h1
      exact h1
    · intro H K hK p c hc
      rw [mapsToColimit_iff, isColimitCocone_nerve_iff_infinityCat.{u, u + 1},
        coconeCylinder_coconeSpaceMap, coconeApex_coconeSpaceMap]
      exact H K hK _ _ ((isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c).1 hc)
  rw [← key]
  constructor
  · intro h
    have := SSet.FoundationsSanity.PreservesSmallColimits.comp
      (SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso e.symm) h) (hiso e'.symm)
    simpa using this
  · intro h
    exact SSet.FoundationsSanity.PreservesSmallColimits.comp (hiso e)
      (SSet.FoundationsSanity.PreservesSmallColimits.comp h (hiso e'))

end InfinityCat.CountableTypes
