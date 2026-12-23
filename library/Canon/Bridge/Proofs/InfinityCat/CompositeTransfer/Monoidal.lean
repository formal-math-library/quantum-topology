import Canon.Bridge.Proofs.InfinityCat.CompositeTransfer.TrivialFibration
import Canon.InfinityCat.RelativeTensor
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ProductColimits

/-!
# Compatible tensor products along trivial fibrations

For a trivial fibration `φ : C' ⟶ C` the map `φ ≫ p` has `n` compatible tensor products exactly
when `p` has, and their underlying monoidal infinity-categories are joined by trivial fibrations
over the base.

## Main results

* `InfinityCat.isDeltaMonoidal_comp_iff_of_rlp`
* `InfinityCat.IsUnderlyingMonoidal.exists_lift_of_rlp`
* `InfinityCat.IsUnderlyingMonoidal.exists_push_of_rlp`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {n : ℕ} {C C' : SSet.{u}} {φ : C' ⟶ C}
  (hφ : (MorphismProperty.monomorphisms SSet.{u}).rlp φ)
include hφ

/-- Compatible tensor products correspond along a trivial fibration. -/
theorem isDeltaMonoidal_comp_iff_of_rlp (p : C ⟶ NDelta.{u} n) :
    IsDeltaMonoidal n (φ ≫ p) ↔ IsDeltaMonoidal n p := by
  have qpi : ∀ {X : SSet.{u}} (q : X ⟶ NDelta.{u} n) (_ : InnerFibration q)
      (I : Fin n → SimplexCategory), Quasicategory
        (∏ᶜ fun _ : DeltaN.Cell I => (fibre q (NDelta.corolla n) : SSet.{u})) :=
    fun q _ I => quasicategory_of_bijective (bijective_of_isLimit_fan (productIsProduct _))
      fun _ => inferInstance
  have hb : InnerFibration p → ∀ I : Fin n → SimplexCategory, IsCategoricalEquivalence_o
      (Limits.Pi.map fun _ : DeltaN.Cell I => fibreComp φ p (NDelta.corolla n)) := fun _ I => by
    have := (innerFibration_comp_iff_of_rlp hφ p).2 ‹_›
    exact IsCategoricalEquivalence_o.piMap
      (fun _ => quasicategory_fibre (φ ≫ p) (NDelta.corolla n)) (fun _ => inferInstance) _
      fun _ => isCategoricalEquivalence_of_rlp (rlp_fibreComp hφ p _)
  constructor
  · rintro ⟨h, hs⟩
    have hp := (isCoCartesianFibration_comp_iff_of_rlp hφ p).1 h
    refine ⟨hp, fun I => ?_⟩
    have := h.1
    have := hp.1
    have := qpi p hp.1 I
    have := qpi (φ ≫ p) h.1 I
    obtain ⟨F', hF', hE⟩ := hs I
    let a := fibreComp φ p (NDelta.pt I)
    let b := fibreComp φ p (NDelta.corolla n)
    have : Quasicategory (fibre (φ ≫ p) (NDelta.pt I) : SSet.{u}) := inferInstance
    have ha : IsCategoricalEquivalence_o a :=
      isCategoricalEquivalence_of_rlp (rlp_fibreComp hφ p _)
    obtain ⟨r, hr⟩ := exists_hom_of_rlp (rlp_fibreComp hφ p (NDelta.pt I)) (𝟙 _)
    refine ⟨fun c => r ≫ F' c ≫ b, fun c => (hF' c).push hφ hr, ?_⟩
    have e : Pi.lift (fun c => r ≫ F' c ≫ b) = r ≫ Pi.lift F' ≫ Limits.Pi.map fun _ => b := by
      refine Pi.hom_ext _ _ fun c => ?_
      simp
    have hr' : IsCategoricalEquivalence_o r :=
      ha.of_comp (by rw [hr]; exact isCategoricalEquivalence_of_isIso _)
    rw [e, isEquivalence_iff_isCategoricalEquivalence]
    exact hr'.comp (((isEquivalence_iff_isCategoricalEquivalence _).1 hE).comp (hb hp.1 I))
  · rintro ⟨hp, hs⟩
    have h := (isCoCartesianFibration_comp_iff_of_rlp hφ p).2 hp
    refine ⟨h, fun I => ?_⟩
    have := h.1
    have := hp.1
    have := qpi p hp.1 I
    have := qpi (φ ≫ p) h.1 I
    obtain ⟨F, hF, hE⟩ := hs I
    choose F' hF' hw using fun c => (hF c).exists_lift_of_rlp hφ
    refine ⟨F', hF', ?_⟩
    rw [isEquivalence_iff_isCategoricalEquivalence] at hE ⊢
    have e : Pi.lift F' ≫ (Limits.Pi.map fun _ => fibreComp φ p (NDelta.corolla n)) =
        fibreComp φ p (NDelta.pt I) ≫ Pi.lift F := by
      refine Pi.hom_ext _ _ fun c => ?_
      simp [hw c]
    refine (hb hp.1 I).of_comp ?_
    rw [e]
    exact (isCategoricalEquivalence_of_rlp (rlp_fibreComp hφ p _)).comp hE

/-- An underlying monoidal infinity-category of `p` lifts to one of `φ ≫ p` along a trivial
fibration. -/
theorem IsUnderlyingMonoidal.exists_lift_of_rlp {p : C ⟶ NDelta.{u} n} {k : Fin n}
    {D : SSet.{u}} {r : D ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal p k r) :
    ∃ (D' : SSet.{u}) (ψ : D' ⟶ D), (MorphismProperty.monomorphisms SSet.{u}).rlp ψ ∧
      IsUnderlyingMonoidal (φ ≫ p) k (ψ ≫ r) := by
  obtain ⟨hp, t, sq⟩ := hr
  exact ⟨pullback t φ, pullback.fst t φ,
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback t φ).flip hφ,
    (isDeltaMonoidal_comp_iff_of_rlp hφ p).2 hp, pullback.snd t φ,
    (IsPullback.of_hasPullback t φ).flip.paste_vert sq⟩

/-- An underlying monoidal infinity-category of `φ ≫ p` is one of `p` up to a trivial
fibration. -/
theorem IsUnderlyingMonoidal.exists_push_of_rlp {p : C ⟶ NDelta.{u} n} {k : Fin n}
    {D' : SSet.{u}} {r' : D' ⟶ NDelta.{u} 1} (hr : IsUnderlyingMonoidal (φ ≫ p) k r') :
    ∃ (D : SSet.{u}) (r : D ⟶ NDelta.{u} 1) (ψ : D' ⟶ D),
      (MorphismProperty.monomorphisms SSet.{u}).rlp ψ ∧ ψ ≫ r = r' ∧
        IsUnderlyingMonoidal p k r := by
  obtain ⟨hp, t', sq'⟩ := hr
  have sq := IsPullback.of_hasPullback p (NDelta.incl.{u} k)
  have w : (t' ≫ φ) ≫ p = r' ≫ NDelta.incl.{u} k := by rw [Category.assoc, sq'.w]
  refine ⟨_, pullback.snd p (NDelta.incl.{u} k), pullback.lift (t' ≫ φ) r' w, ?_,
    pullback.lift_snd _ _ _, (isDeltaMonoidal_comp_iff_of_rlp hφ p).1 hp,
    pullback.fst p (NDelta.incl.{u} k), sq⟩
  refine MorphismProperty.of_isPullback (IsPullback.of_bot (h₁₁ := t') ?_ ?_ sq) hφ
  · rwa [pullback.lift_snd]
  · exact (pullback.lift_fst _ _ _).symm

end InfinityCat
