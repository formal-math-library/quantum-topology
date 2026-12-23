import Canon.Lemmas.DerivedGeometry.SupportConditions.SmoothPointsPairing
import Canon.Lemmas.InfinityCat.PairingRestriction

/-!
# Restriction of sections over the smooth points to a diagram

A cone on a diagram `j` of smooth points whose base consists of coproducts of its apex with the
values of `j` is, on affines, the base change of the diagram to the apex.  When the arrows
between any two coCartesian sections of a family have descent along these cones, restriction of
sections along `j` is fully faithful.

## Main results

* `DerivedGeometry.Prestack.exists_pairing_cones_smoothPoints`: the cones of a pairing of smooth
  points have coproducts of the apex with the values of the diagram as base.
* `DerivedGeometry.Prestack.isFullyFaithful_coCartesianSectionsRestrict_smoothPoints`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open Limits (pushout)
open SSet (edgeClass)

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- **The cones of a pairing on a diagram of smooth points.**  A property of the cones on `j` that
have coproducts of the apex with the values of `j` as base holds of all cones of some pairing. -/
theorem exists_pairing_cones_smoothPoints
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (hdiag : HasAffineDiagonal Y.proj) {K : SSet.{u + 1}}
    (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    (Q : (cylinderCone K ⟶ (smoothPoints Y : SSet.{u + 1})) → Prop)
    (hQ : ∀ (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
      (c : cylinderCone K ⟶ (smoothPoints Y : SSet.{u + 1}))
      (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
      (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base K ≫ c)
      (δ : K ⊗ Δ[1] ⟶ (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = j)
      (δ₁ : ι₁ ≫ δ = cylinderCone.base K ≫ c),
      (∀ (x : K _⦋0⦌) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (p₁ : hoObj ((smoothPoints Y).ι.app _
          ((SSet.const l : K ⟶ (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
        (p₂ : hoObj ((smoothPoints Y).ι.app _ (j.app _ x)) ⟶ hoObj z),
        ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base K ≫ c).app _ x)) ⟶ hoObj z,
          edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map (smoothPoints Y).ι) ≫
              t = p₁ ∧
            edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂) → Q c) :
    let L : SSet.{u + 1} := (smoothPoints Y : SSet.{u + 1})
    ∃ (μ : L ⊗ L ⟶ L) (α β : (L ⊗ L) ⊗ Δ[1] ⟶ L) (α₀ : ι₀ ≫ α = fst L L) (_α₁ : ι₁ ≫ α = μ)
      (β₀ : ι₀ ≫ β = snd L L) (_β₁ : ι₁ ≫ β = μ),
      (∀ l, Q (pairingConeRight β β₀ j l)) ∧ ∀ x, Q (pairingConeLeft α α₀ j (j.app _ x)) := by
  intro L
  have := quasicategory_smoothPoints Y
  obtain ⟨μ, α, β, α₀, α₁, β₀, β₁, hμ⟩ := exists_pairing_smoothPoints hT hdiag
  refine ⟨μ, α, β, α₀, α₁, β₀, β₁, fun l => ?_, fun x₀ => ?_⟩
  · let F := lift j (SSet.const l : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    have hb : cylinderCone.base K ≫ pairingConeRight β β₀ j l = F ≫ μ := by
      rw [cylinderCone.base, Category.assoc, pairingConeRight, Limits.pushout.inr_desc,
        ι₁_comp_assoc, β₁]
    refine hQ l _ ?_ ?_ (F ▷ Δ[1] ≫ α) ?_ ?_ ?_
    · rw [pairingConeRight, Limits.pushout.inr_desc, ι₀_comp_assoc, β₀, lift_snd]
    · exact (Category.assoc _ _ _).symm
    · rw [ι₀_comp_assoc, α₀, lift_fst]
    · rw [ι₁_comp_assoc, α₁, hb]
    · intro x
      refine existsUnique_of_edge_eq _ _ _ _ (congrArg ((smoothPoints Y).ι.app _) ?_)
        (congrArg ((smoothPoints Y).ι.app _) ?_) fun z p₁ p₂ =>
          (existsUnique_congr fun t => and_comm).1 (hμ (F.app _ x).1 (F.app _ x).2 z p₂ p₁)
      · exact (MapEdge.component_whiskerRight F β β₀ β₁ rfl rfl x).symm.trans
          (MapEdge.component_congr (Limits.pushout.inr_desc _ _ _).symm _ _ _ _ x)
      · exact (MapEdge.component_whiskerRight F α α₀ α₁ _ _ x).symm
  · let F := lift (SSet.const (j.app _ x₀) : K ⟶ (smoothPoints Y : SSet.{u + 1})) j
    have hb : cylinderCone.base K ≫ pairingConeLeft α α₀ j (j.app _ x₀) = F ≫ μ := by
      rw [cylinderCone.base, Category.assoc, pairingConeLeft, Limits.pushout.inr_desc,
        ι₁_comp_assoc, α₁]
    refine hQ (j.app _ x₀) _ ?_ ?_ (F ▷ Δ[1] ≫ β) ?_ ?_ ?_
    · rw [pairingConeLeft, Limits.pushout.inr_desc, ι₀_comp_assoc, α₀, lift_fst]
    · exact (Category.assoc _ _ _).symm
    · rw [ι₀_comp_assoc, β₀, lift_snd]
    · rw [ι₁_comp_assoc, β₁, hb]
    · intro x
      refine existsUnique_of_edge_eq _ _ _ _ (congrArg ((smoothPoints Y).ι.app _) ?_)
        (congrArg ((smoothPoints Y).ι.app _) ?_) fun z p₁ p₂ =>
          hμ (F.app _ x).1 (F.app _ x).2 z p₁ p₂
      · exact (MapEdge.component_whiskerRight F α α₀ α₁ rfl rfl x).symm.trans
          (MapEdge.component_congr (Limits.pushout.inr_desc _ _ _).symm _ _ _ _ x)
      · exact (MapEdge.component_whiskerRight F β β₀ β₁ _ _ x).symm

/-- **Restriction of sections over the smooth points is fully faithful** along a diagram with
descent of the arrows between sections along every base change of it to a smooth point. -/
theorem isFullyFaithful_coCartesianSectionsRestrict_smoothPoints
    (hT : InfinityCat.IsEquivalence (toAnimated k)) {Y : Prestack k}
    (hdiag : HasAffineDiagonal Y.proj) {Z K : SSet.{u + 1}}
    {q : Z ⟶ (smoothPoints Y : SSet.{u + 1})} (hq : IsCoCartesianFibration q)
    (j : K ⟶ (smoothPoints Y : SSet.{u + 1}))
    (hdesc : ∀ (l : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌)
      (c : cylinderCone K ⟶ (smoothPoints Y : SSet.{u + 1}))
      (γ₀ : ι₀ ≫ pushout.inr _ _ ≫ c = SSet.const l)
      (γ₁ : ι₁ ≫ pushout.inr _ _ ≫ c = cylinderCone.base K ≫ c)
      (δ : K ⊗ Δ[1] ⟶ (smoothPoints Y : SSet.{u + 1})) (δ₀ : ι₀ ≫ δ = j)
      (δ₁ : ι₁ ≫ δ = cylinderCone.base K ≫ c),
      (∀ (x : K _⦋0⦌) (z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (p₁ : hoObj ((smoothPoints Y).ι.app _
          ((SSet.const l : K ⟶ (smoothPoints Y : SSet.{u + 1})).app _ x)) ⟶ hoObj z)
        (p₂ : hoObj ((smoothPoints Y).ι.app _ (j.app _ x)) ⟶ hoObj z),
        ∃! t : hoObj ((smoothPoints Y).ι.app _ ((cylinderCone.base K ≫ c).app _ x)) ⟶ hoObj z,
          edgeClass ((MapEdge.component (pushout.inr _ _ ≫ c) γ₀ γ₁ x).map (smoothPoints Y).ι) ≫
              t = p₁ ∧
            edgeClass ((MapEdge.component δ δ₀ δ₁ x).map (smoothPoints Y).ι) ≫ t = p₂) →
      ∀ A A' : (smoothPoints Y : SSet.{u + 1}) ⟶ Z, A ≫ q = 𝟙 _ → A' ≫ q = 𝟙 _ →
        (∀ e, IsCoCartesianEdge q (A.app _ e)) → (∀ e, IsCoCartesianEdge q (A'.app _ e)) →
          IsLocalAlong (Over.homMk (cylinderCone.base K) rfl :
              Over.mk (cylinderCone.base K ≫ c) ⟶ Over.mk c)
            (Over.mk (sectionArrows.proj q A A'))) :
    InfinityCat.IsFullyFaithful (coCartesianSectionsRestrict q
      (fst (smoothPoints Y : SSet.{u + 1}) (Δ[0] : SSet.{u + 1})) j) := by
  have := quasicategory_smoothPoints Y
  obtain ⟨μ, α, β, α₀, α₁, β₀, β₁, hright, hleft⟩ :=
    exists_pairing_cones_smoothPoints hT hdiag j _ hdesc
  exact isFullyFaithful_coCartesianSectionsRestrict_of_pairing hq μ α β α₀ α₁ β₀ β₁ j _
    fun A A' hA hA' hc hc' =>
      ⟨fun l => hright l A A' (hA.trans (lift_fst _ _)) (hA'.trans (lift_fst _ _)) hc hc',
        fun x => hleft x A A' (hA.trans (lift_fst _ _)) (hA'.trans (lift_fst _ _)) hc hc'⟩

end DerivedGeometry.Prestack

end
