/-
The action of the mapping classes of any surface from that of one model.
-/
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Action
import Canon.Lemmas.Surface.CrossOnce
import Canon.Lemmas.Surface.Curve
import Canon.Lemmas.Surface.DiscType
import Canon.Surface.HandleCurves

/-!
# The action on any surface from the action on one model

Closed oriented surfaces of one genus are diffeomorphic, and a diffeomorphism carries handle
curves to handle curves and the projective action through mapping cylinders to itself.  So the
images of the Dehn twists about handle curves are known on every surface without marked points
once they are known on one of the same genus, whatever the two Lagrangian subspaces are.

## Main results

* `Surface.IsHandleCurves.image`: homeomorphisms carry handle curves to handle curves.
* `DGGPR.IsAdmissibleTQFT.exists_handleAction_of_model`.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory BordismB Set

noncomputable section

universe v u

/-- Homeomorphisms carry handle curves to handle curves. -/
theorem Surface.IsHandleCurves.image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} {a b : Fin (n + 1) → Set X} {c : Fin n → Set X} {e : Fin (n + 1) → Set X}
    (h : Surface.IsHandleCurves a b c e) (f : X ≃ₜ Y) :
    Surface.IsHandleCurves (fun j => f '' a j) (fun j => f '' b j) (fun j => f '' c j)
      (fun j => f '' e j) := by
  have hd : ∀ {P Q : Set X}, Disjoint P Q → Disjoint (f '' P) (f '' Q) :=
    fun h => (disjoint_image_iff f.injective).2 h
  have hp : ∀ {P Q R U : Set X}, (∃ x ∉ P ∪ Q ∪ R,
      Disjoint (connectedComponentIn (P ∪ Q ∪ R)ᶜ x) U) → ∃ y ∉ f '' P ∪ f '' Q ∪ f '' R,
      Disjoint (connectedComponentIn (f '' P ∪ f '' Q ∪ f '' R)ᶜ y) (f '' U) := by
    rintro P Q R U ⟨x, hx, hU⟩
    simp only [← image_union]
    refine ⟨f x, f.injective.mem_set_image.not.2 hx, ?_⟩
    rw [← image_compl_eq f.bijective, ← f.image_connectedComponentIn hx]
    exact hd hU
  refine ⟨h.isOfType.of_homeomorph f,
    fun j => ⟨(h.isSimpleClosedCurve_ab j).1.image f.isEmbedding,
      (h.isSimpleClosedCurve_ab j).2.image f.isEmbedding⟩,
    fun j => (h.isSimpleClosedCurve_c j).image f.isEmbedding,
    fun j => (h.isSimpleClosedCurve_e j).image f.isEmbedding, by rw [h.e_zero],
    fun j => (Surface.crossOnce_image_homeomorph f).2 (h.crossOnce_ab j),
    fun j => (Surface.crossOnce_image_homeomorph f).2 (h.crossOnce_eb j),
    fun j => ⟨(Surface.crossOnce_image_homeomorph f).2 (h.crossOnce_cb j).1,
      (Surface.crossOnce_image_homeomorph f).2 (h.crossOnce_cb j).2⟩,
    fun j j' hj => ?_, fun j hj => hd (h.disjoint_ae j hj),
    fun j => ⟨fun j' => ⟨hd ((h.disjoint_c j).1 j').1, hd ((h.disjoint_c j).1 j').2⟩,
      fun j' h1 h2 => hd ((h.disjoint_c j).2 j' h1 h2)⟩,
    fun j j' hj => hd (h.disjoint_cc j j' hj), fun j => ?_, fun j => ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.disjoint_handles j j' hj
    exact ⟨hd h1, hd h2, hd h3, hd h4, hd h5, hd h6⟩
  · simpa only [image_union, image_iUnion] using hp (h.pants_a j)
  · simpa only [image_union, image_iUnion] using hp (h.pants_e j)

namespace DGGPR

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → FGModuleCat.{v} k}
  {map : ∀ {S T : DecoratedSurface C} (M : DecoratedCobordism S T),
    M.IsAdmissible → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {u : 𝟙_ (FGModuleCat.{v} k) ≅ obj DecoratedSurface.empty}
  {W : Type v} [AddCommGroup W] [Module k W]

/-- There are twists about the curve `γ`, and all of them act as the class of `A`. -/
def TwistActsAs {S : DecoratedSurface C}
    (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
      (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W))
    (γ : Set S.surface.carrier) (A : W ≃ₗ[k] W) : Prop :=
  (∃ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s) ∧
    ∀ s, Surface.IsDehnTwist S.surface.orientation ∅ γ s → ρ s = QuotientGroup.mk A

/-- **Handle twists on every surface from one model.** If on one surface of genus `g` without
marked points the twists about handle curves act as `A`, `B` and `J` through mapping cylinders,
they do so on every other. -/
theorem IsAdmissibleTQFT.exists_handleAction_of_model (htq : IsAdmissibleTQFT obj map μ u)
    {g n : ℕ} {S₀ S : DecoratedSurface C} (hS₀ : S₀.marks = ∅)
    (ht₀ : Surface.IsOfType S₀.surface.carrier g 0 0) (hS : S.marks = ∅)
    (ht : Surface.IsOfType S.surface.carrier g 0 0) {φ₀ : Module.Dual k (obj S₀) ≃ₗ[k] W}
    {ρ₀ : Surface.Mod S₀.surface.orientation (∅ : Set S₀.surface.carrier) →*
      (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W)}
    (hρ₀ : IsCylinderAction map S₀ φ₀ ρ₀) {a b : Fin (n + 1) → Set S₀.surface.carrier}
    {c : Fin n → Set S₀.surface.carrier} {e : Fin (n + 1) → Set S₀.surface.carrier}
    (hc : Surface.IsHandleCurves a b c e)
    {A B : Fin (n + 1) → (W ≃ₗ[k] W)} {J : Fin n → (W ≃ₗ[k] W)}
    (hA : ∀ j, TwistActsAs ρ₀ (a j) (A j)) (hB : ∀ j, TwistActsAs ρ₀ (b j) (B j))
    (hJ : ∀ j, TwistActsAs ρ₀ (c j) (J j)) :
    ∃ (ρ : Surface.Mod S.surface.orientation (∅ : Set S.surface.carrier) →*
        (W ≃ₗ[k] W) ⧸ Subgroup.center (W ≃ₗ[k] W))
      (a' b' : Fin (n + 1) → Set S.surface.carrier) (c' : Fin n → Set S.surface.carrier)
      (e' : Fin (n + 1) → Set S.surface.carrier)
      (φ : Module.Dual k (obj S) ≃ₗ[k] W),
      IsCylinderAction map S φ ρ ∧ Surface.IsHandleCurves a' b' c' e' ∧
        (∀ j, TwistActsAs ρ (a' j) (A j) ∧ TwistActsAs ρ (b' j) (B j)) ∧
        ∀ j, TwistActsAs ρ (c' j) (J j) := by
  obtain ⟨D, hD⟩ := Surface.ClosedOriented.exists_diffeomorph_preserves
    ⟨S₀.surface.orientation, ht₀⟩ ⟨S.surface.orientation, ht⟩
  obtain ⟨φ, ρ, hρ, htw⟩ := htq.exists_isCylinderAction_transport hS₀ hS D hD hρ₀
  have key : ∀ {γ : Set S₀.surface.carrier} {X : W ≃ₗ[k] W}, TwistActsAs ρ₀ γ X →
      TwistActsAs ρ (D '' γ) X := fun h => htw _ _ h.1 h.2
  exact ⟨ρ, _, _, _, _, φ, hρ, hc.image D.toHomeomorph, fun j => ⟨key (hA j), key (hB j)⟩,
    fun j => key (hJ j)⟩

end DGGPR

end
