import Canon.Lemmas.FurtherTheory.AugmentedCechNerve.ConerveExistence
import Canon.Lemmas.InfinityCat.AdjunctionConerve
import Canon.Lemmas.InfinityCat.DiscreteNerveProducts
import Canon.Lemmas.InfinityCat.NerveCechConerve
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.Quasicategory.LeftExactCone
import Mathlib.CategoryTheory.Category.GaloisConnection
import Mathlib.Data.Part

/-!
# Čech conerves from pushouts

Over a quasicategory with pushouts a left fibration with an initial object has all finite colimits.
In particular the slice under an object has them, so every morphism of a quasicategory with
pushouts has an augmented Čech conerve.  The converse fails: where every morphism is an
epimorphism the conerves are constant, and there need not be an object above two objects.

## Main results

* `Checks.ConerveOfPushouts.hasColimitsOfShape_of_leftFibration`: finite colimits.
* `Checks.ConerveOfPushouts.exists_isAugmentedCechConerve`: conerves.
* `Checks.ConerveOfPushouts.exists_conerves_without_pushouts`: conerves without pushouts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace Checks.ConerveOfPushouts

variable {C U : SSet.{u}} [Quasicategory C]

/-- Over a quasicategory with pushouts a left fibration with an initial object has all finite
colimits. -/
theorem hasColimitsOfShape_of_leftFibration
    (hC : InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {π : U ⟶ C}
    (hπ : leftFibrations π) {x : U _⦋0⦌} (hx : IsStronglyInitial x) (K : SSet.{u}) [K.Finite] :
    InfinityCat.HasColimitsOfShape K U := by
  have := hπ.innerFibration
  have : Quasicategory U := quasicategory_of_innerFibration π
  have hP : IsPushout intervalZero.{u} intervalZero.{u} horn₂₀.ι₀₁ horn₂₀.ι₀₂ := by
    simpa only [stdSimplex.δ_one_eq_const] using horn₂₀.isPushout.{u}
  have hC' := hasColimitsOfShape_iff_altSlice.1
    (hasColimitsOfShape_of_iso_shape hP.isoPushout.symm hC)
  have hlf : ∀ {M : SSet.{u}} (q : M ⟶ U), leftFibrations (altSlice.forget q ≫ π) :=
    fun q => leftHornInclusions.{u}.rlp.comp_mem _ _ (altSlice.leftFibrations_forget q) hπ
  refine hasColimitsOfShape_iff_altSlice.2 ?_
  induction K using SSet.finite_cell_induction with
  | hempty K hK =>
    have := FiniteColimit.isEmpty_vertices_of_isEmpty_N (K := K)
    exact fun p => (FiniteColimit.exists_of_isEmpty (𝟙 U) hx hx p).imp fun _ => And.left
  | hcell K A n t b sq hA hB =>
    intro p
    obtain ⟨a, ha⟩ := hA (A.ι ≫ p)
    obtain ⟨c, hc⟩ := hB (t ≫ A.ι ≫ p)
    obtain ⟨d, hd, -⟩ := FiniteColimit.exists_of_stdSimplex (𝟙 U) n (b ≫ p)
    have e : ∂Δ[n].ι ≫ b ≫ p = t ≫ A.ι ≫ p := by rw [← sq.w_assoc]
    exact exists_isStronglyInitial_of_isPullback hC' (hlf (A.ι ≫ p)) (hlf (t ≫ A.ι ≫ p))
      (hlf (b ≫ p)) (by rw [← Category.assoc, altSlice.restrictTo_forget])
      (by rw [← Category.assoc, altSlice.restrictTo_forget])
      (altSlice.leftFibrations_restrictTo _ e) ha hc hd
      (altSlice.isPullback_restrictTo sq rfl rfl rfl e)

/-- **In a quasicategory with pushouts every morphism has an augmented Čech conerve.** -/
theorem exists_isAugmentedCechConerve
    (hC : InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{u}) C) {a b : C _⦋0⦌}
    (f : SSet.Edge a b) : ∃ X, IsAugmentedCechConerve f X := by
  refine FurtherTheory.AugmentedCechNerve.exists_isAugmentedCechConerve f fun n => ?_
  have : (DiscreteDiagram.sset (ULift.{u} (Fin n))).Finite := LeftExactCone.finite_discrete _
  exact hasColimitsOfShape_of_iso_shape (DiscreteDiagram.discreteNerveIso _).symm
    (hasColimitsOfShape_of_leftFibration hC (altSlice.leftFibrations_forget _)
      (HomInitial.isStronglyInitial_identity a) _)

/-- Partial truth values with a given value where they are defined, and the test of having this
value, form a Galois connection. -/
theorem galoisConnection (c : Bool) :
    GaloisConnection (fun p : Prop => (⟨p, fun _ => c⟩ : Part Bool)) fun y => c ∈ y := fun _ _ =>
  ⟨fun h hp => h c ⟨hp, rfl⟩, fun h _ ⟨hp, hc⟩ => hc ▸ h hp⟩

/-- The arrow from the undefined truth value to a defined one has an augmented Čech conerve. -/
theorem exists_isAugmentedCechConerve_bot (c : Bool) :
    ∃ X, IsAugmentedCechConerve (D := nerve (Part Bool))
      (nerve.edgeMk (homOfLE (bot_le : ⊥ ≤ Part.some c))) X := by
  let a := (galoisConnection c).adjunction
  let adj : InfinityCat.Adjunction (nerveQCatMap (galoisConnection c).monotone_l.functor)
      (nerveQCatMap (galoisConnection c).monotone_u.functor) :=
    { unit := nerveHomotopy a.unit
      counit := nerveHomotopy a.counit
      ι₀_unit := ι₀_nerveHomotopy _
      ι₁_unit := ι₁_nerveHomotopy _
      ι₀_counit := ι₀_nerveHomotopy _
      ι₁_counit := ι₁_nerveHomotopy _
      left_triangle := (exists_prisms_of_adjunction a).1
      right_triangle := (exists_prisms_of_adjunction a).2 }
  obtain ⟨X, hX⟩ := exists_isAugmentedCechConerve (C := nerve Prop)
    ((hasColimitsOfShape_nerve_iff _).2 fun _ => ⟨_, isLUB_sSup _⟩)
    (nerve.edgeMk (homOfLE (bot_le : ⊥ ≤ (⊤ : Prop))))
  have h₀ : (⟨False, fun _ => c⟩ : Part Bool) = ⊥ := Part.ext' Iff.rfl fun h _ => h.elim
  have h₁ : (⟨True, fun _ => c⟩ : Part Bool) = Part.some c := Part.ext' Iff.rfl fun _ _ => rfl
  exact ⟨_, isAugmentedCechConerve_of_edge_eq
    (ComposableArrows.ext₁ h₀ h₁ (Subsingleton.elim _ _)) (adj.isAugmentedCechConerve_comp hX)⟩

/-- **Conerves without pushouts.**  In the nerve of the partial truth values every morphism has an
augmented Čech conerve, and the two truth values have no pushout under the undefined one. -/
theorem exists_conerves_without_pushouts :
    (∀ {a b : (nerve (Part Bool)) _⦋0⦌} (f : SSet.Edge a b), ∃ X, IsAugmentedCechConerve f X) ∧
      ¬ InfinityCat.HasColimitsOfShape (Λ[2, 0] : SSet.{0}) (nerve (Part Bool)) := by
  have hid : ∀ {x : Part Bool} (φ : x ⟶ x),
      ∃ X, IsAugmentedCechConerve (D := nerve (Part Bool)) (nerve.edgeMk φ) X := fun {x} φ => by
    rw [Subsingleton.elim φ (𝟙 x), nerve.edgeMk_id]
    exact ⟨_, isAugmentedCechConerve_const _⟩
  refine ⟨fun {a b} f => ?_, fun h => ?_⟩
  · obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective a
    obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective b
    obtain ⟨φ, rfl⟩ := nerve.edgeMk_surjective f
    rcases x.eq_none_or_eq_some with rfl | ⟨c, rfl⟩
    · rcases y.eq_none_or_eq_some with rfl | ⟨c, rfl⟩
      exacts [hid φ, exists_isAugmentedCechConerve_bot c]
    · obtain rfl := Part.eq_some_iff.2 (leOfHom φ c (Part.mem_some c))
      exact hid φ
  · let e : Bool → ((Δ[1] : SSet.{0}) ⟶ nerve (Part Bool)) := fun c =>
      SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (bot_le : ⊥ ≤ Part.some c)))
    have he : SSet.stdSimplex.δ (1 : Fin 2) ≫ e false = SSet.stdSimplex.δ (1 : Fin 2) ≫ e true :=
      SSet.yonedaEquiv.injective (ComposableArrows.ext₀ rfl)
    obtain ⟨x, hx⟩ := (hasColimitsOfShape_nerve_iff _).1 h (horn₂₀.isPushout.desc _ _ he)
    have hmem : ∀ c {i : (Δ[1] : SSet.{0}) ⟶ Λ[2, 0]},
        i ≫ horn₂₀.isPushout.desc _ _ he = e c → c ∈ x := fun c i hi =>
      hx.1 ⟨i.app _ (stdSimplex.obj₀Equiv.symm 1), congrArg (fun φ : (Δ[1] : SSet.{0}) ⟶ _ =>
        nerveEquiv (φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) hi⟩ c (Part.mem_some c)
    exact Bool.false_ne_true (Part.mem_unique (hmem false (horn₂₀.isPushout.inl_desc _ _ he))
      (hmem true (horn₂₀.isPushout.inr_desc _ _ he)))

end Checks.ConerveOfPushouts
