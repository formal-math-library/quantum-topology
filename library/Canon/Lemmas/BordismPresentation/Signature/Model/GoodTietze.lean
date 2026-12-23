/-
Representatives into a bounding 3-manifold with the extension property are good at their target.
-/
import Canon.Lemmas.BordismPresentation.Signature.Model.MappingCylinderMap
import Canon.Lemmas.BordismPresentation.Signature.Model.Meets
import Mathlib.Analysis.Complex.Tietze

/-!
# Goodness from the extension property

When the bounding 3-manifold of an end has the property of Tietze extension, as a ball does, or
several balls glued along discs, every representative is good at that end.

## Main results

* `isTargetGood_of_tietzeExtension`, `isSourceGood_of_tietzeExtension`.
* `tietzeExtension_of_union`: a union of two spaces with the extension property along one.
* `tietzeExtension_closedBall`.
-/

open scoped Manifold ContDiff Topology
open Set Function Topology BordismB BordismB.CSig

noncomputable section

namespace BordismPresentation.Signature

universe u

/-- Three maps of closed pieces into a space with the extension property which agree where the
pieces meet extend to the whole space. -/
theorem exists_extension_three {X P Q R T : Type} [TopologicalSpace X] [NormalSpace X]
    [TopologicalSpace P] [TopologicalSpace Q] [TopologicalSpace R] [TopologicalSpace T]
    [TietzeExtension.{0, 0} T] {eP : P → X} {eQ : Q → X} {eR : R → X} (hP : IsClosedEmbedding eP)
    (hQ : IsClosedEmbedding eQ) (hR : IsClosedEmbedding eR) {φ : P → T} {ψ : Q → T} {χ : R → T}
    (hφ : Continuous φ) (hψ : Continuous ψ) (hχ : Continuous χ)
    (hPQ : ∀ p q, eP p = eQ q → φ p = ψ q) (hPR : ∀ p r, eP p = eR r → φ p = χ r)
    (hQR : ∀ q r, eQ q = eR r → ψ q = χ r) :
    ∃ r : X → T, Continuous r ∧ (∀ p, r (eP p) = φ p) ∧ (∀ q, r (eQ q) = ψ q) ∧
      ∀ s, r (eR s) = χ s := by
  set S : Set X := range eP ∪ range eQ
  have hS : IsClosed S := hP.isClosed_range.union hQ.isClosed_range
  obtain ⟨w, hw, hwP, hwQ⟩ := exists_continuous_of_images (X := S) hP hQ
    continuous_subtype_val (fun s => s.2) hφ hψ hPQ
  obtain ⟨v, hv, hvS, hvR⟩ := exists_continuous_of_images (X := ↥(S ∪ range eR))
    hS.isClosedEmbedding_subtypeVal hR continuous_subtype_val
    (fun s => s.2.imp (fun h => ⟨⟨_, h⟩, rfl⟩) id) hw hχ fun s r h => by
      obtain ⟨⟨p, hp⟩ | ⟨q, hq⟩, hs⟩ := And.intro s.2 h
      · rw [hwP s p hp.symm]
        exact hPR p r (hp.trans hs)
      · rw [hwQ s q hq.symm]
        exact hQR q r (hq.trans hs)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq (hS.union hR.isClosed_range)
    (⟨v, hv⟩ : C(↥(S ∪ range eR), T))
  have hgv : ∀ s : ↥(S ∪ range eR), g (s : X) = v s := fun s =>
    congrArg (fun k : C(↥(S ∪ range eR), T) => k s) hg
  refine ⟨g, g.continuous, fun p => ?_, fun q => ?_, fun r => ?_⟩
  · exact (hgv ⟨eP p, Or.inl (Or.inl ⟨p, rfl⟩)⟩).trans
      ((hvS _ ⟨eP p, Or.inl ⟨p, rfl⟩⟩ rfl).trans (hwP _ p rfl))
  · exact (hgv ⟨eQ q, Or.inl (Or.inr ⟨q, rfl⟩)⟩).trans
      ((hvS _ ⟨eQ q, Or.inr ⟨q, rfl⟩⟩ rfl).trans (hwQ _ q rfl))
  · exact (hgv ⟨eR r, Or.inr ⟨r, rfl⟩⟩).trans (hvR _ r rfl)

variable {A B : Obj} {f g : Hom A B}

/-- When the bounding 3-manifold of the target has the extension property, every representative
is good at its target. -/
theorem isTargetGood_of_tietzeExtension (x : TwoHom f g)
    [TietzeExtension.{0, 0} g.bounding.carrier] : IsTargetGood x := by
  obtain ⟨⟨-, hI, hO⟩, hc⟩ := Hom.continuous_incl g
  obtain ⟨r, hr, hT, hI', hO'⟩ := exists_extension_three x.isRetractiblePiece_inclTarget.1
    x.isRetractiblePiece_inclIn.1 x.isRetractiblePiece_inclOut.1
    (φ := id) (ψ := fun q => g.boundaryIncl (g.inclIn q.2))
    (χ := fun q => g.boundaryIncl (g.inclOut q.2)) continuous_id
    ((hc.comp hI).comp continuous_snd) ((hc.comp hO).comp continuous_snd)
    (fun w ⟨t, p⟩ h => x.eq_of_inclTarget_eq_inclIn h)
    (fun w ⟨t, p⟩ h => x.eq_of_inclTarget_eq_inclOut h)
    fun q q' h => (x.inclIn_ne_inclOut q q' h).elim
  exact ⟨r, hr, hT, fun u p => hI' (u, p), fun u p => hO' (u, p)⟩

/-- When the bounding 3-manifold of the source has the extension property, every representative
is good at its source. -/
theorem isSourceGood_of_tietzeExtension (x : TwoHom f g)
    [TietzeExtension.{0, 0} f.bounding.carrier] : IsSourceGood x := by
  obtain ⟨⟨-, hI, hO⟩, hc⟩ := Hom.continuous_incl f
  obtain ⟨r, hr, hT, hI', hO'⟩ := exists_extension_three x.isRetractiblePiece_inclSource.1
    x.isRetractiblePiece_inclIn.1 x.isRetractiblePiece_inclOut.1
    (φ := id) (ψ := fun q => f.boundaryIncl (f.inclIn q.2))
    (χ := fun q => f.boundaryIncl (f.inclOut q.2)) continuous_id
    ((hc.comp hI).comp continuous_snd) ((hc.comp hO).comp continuous_snd)
    (fun w ⟨t, p⟩ h => x.eq_of_inclSource_eq_inclIn h)
    (fun w ⟨t, p⟩ h => x.eq_of_inclSource_eq_inclOut h)
    fun q q' h => (x.inclIn_ne_inclOut q q' h).elim
  exact ⟨r, hr, hT, fun u p => hI' (u, p), fun u p => hO' (u, p)⟩

/-- A space which is the union of two closed parts with the extension property, cut by a
function which is non-positive exactly on one and non-negative exactly on the other, has the
extension property when their common part has it. -/
theorem tietzeExtension_of_union {Y : Type} [TopologicalSpace Y] {P Q : Set Y} (d : C(Y, ℝ))
    (hP : P = {y | d y ≤ 0}) (hQ : Q = {y | 0 ≤ d y}) [TietzeExtension.{u, 0} P]
    [TietzeExtension.{u, 0} Q] [TietzeExtension.{u, 0} ↥(P ∩ Q)] : TietzeExtension.{u, 0} Y := by
  refine ⟨fun {X} _ _ s hs f => ?_⟩
  obtain ⟨δ, hδ⟩ := ContinuousMap.exists_restrict_eq hs (d.comp f)
  have hδs : ∀ x : s, δ x.1 = d (f x) := fun x => congrArg (fun k : C(s, ℝ) => k x) hδ
  have hN : IsClosed {x : X | δ x ≤ 0} := isClosed_le δ.continuous continuous_const
  have hM : IsClosed {x : X | 0 ≤ δ x} := isClosed_le continuous_const δ.continuous
  obtain ⟨g₀, hg₀⟩ := ContinuousMap.exists_restrict_eq
    (hs.inter (hN.inter hM) : IsClosed (s ∩ ({x : X | δ x ≤ 0} ∩ {x : X | 0 ≤ δ x})))
    (⟨fun x => ⟨f ⟨x.1, x.2.1⟩,
        hP.ge ((hδs ⟨x.1, x.2.1⟩).symm.trans_le x.2.2.1 : d (f ⟨x.1, x.2.1⟩) ≤ 0),
        hQ.ge (x.2.2.2.trans_eq (hδs ⟨x.1, x.2.1⟩) : 0 ≤ d (f ⟨x.1, x.2.1⟩))⟩,
      by fun_prop⟩ : C(↥(s ∩ ({x : X | δ x ≤ 0} ∩ {x : X | 0 ≤ δ x})), ↥(P ∩ Q)))
  have hg₀s : ∀ (x : X) (hx : x ∈ s), δ x = 0 → (g₀ x : Y) = f ⟨x, hx⟩ := fun x hx h =>
    congrArg (fun k : C(↥(s ∩ ({x : X | δ x ≤ 0} ∩ {x : X | 0 ≤ δ x})), ↥(P ∩ Q)) =>
      (k ⟨x, hx, h.le, h.ge⟩ : Y)) hg₀
  -- on each side extend the map together with its extension over the common part
  have side : ∀ (R : Set Y) [TietzeExtension.{u, 0} R] (L : Set X), IsClosed L → P ∩ Q ⊆ R →
      (∀ (x : X) (hx : x ∈ s), x ∈ L → f ⟨x, hx⟩ ∈ R) →
      ∃ g : C(X, Y), (∀ (x : X) (hx : x ∈ s), x ∈ L → g x = f ⟨x, hx⟩) ∧
        ∀ x, δ x = 0 → x ∈ L → g x = g₀ x := by
    intro R _ L hL hsub hfR
    have hZ : IsClosed {x : X | δ x = 0} := isClosed_eq δ.continuous continuous_const
    obtain ⟨w, hw, hws, hw0⟩ := exists_continuous_of_images
      (X := ↥(L ∩ (s ∪ {x : X | δ x = 0})))
      (hL.inter hs).isClosedEmbedding_subtypeVal (hL.inter hZ).isClosedEmbedding_subtypeVal
      continuous_subtype_val
      (fun x => x.2.2.imp (fun h => ⟨⟨x.1, x.2.1, h⟩, rfl⟩) fun h => ⟨⟨x.1, x.2.1, h⟩, rfl⟩)
      (u := fun x : ↥(L ∩ s) => (⟨f ⟨x.1, x.2.2⟩, hfR _ _ x.2.1⟩ : R))
      (v := fun x : ↥(L ∩ {x : X | δ x = 0}) => (⟨g₀ x.1, hsub (g₀ x.1).2⟩ : R))
      (by fun_prop) (by fun_prop) fun p q h => Subtype.ext (by
        obtain ⟨q, hq⟩ := q
        obtain rfl : p.1 = q := h
        exact (hg₀s _ p.2.2 hq.2).symm)
    obtain ⟨g, hgR, hg⟩ := ContinuousMap.exists_forall_mem_restrict_eq
      (hL.inter (hs.union hZ)) (⟨fun x => (w x : Y), continuous_subtype_val.comp hw⟩ :
        C(↥(L ∩ (s ∪ {x : X | δ x = 0})), Y)) (t := R) fun x => (w x).2
    refine ⟨g, fun x hx hxL => ?_, fun x h0 hxL => ?_⟩
    · have h := congrArg (fun k : C(↥(L ∩ (s ∪ {x : X | δ x = 0})), Y) =>
        k ⟨x, hxL, Or.inl hx⟩) hg
      exact h.trans (congrArg Subtype.val (hws ⟨x, hxL, Or.inl hx⟩ ⟨x, hxL, hx⟩ rfl))
    · have h := congrArg (fun k : C(↥(L ∩ (s ∪ {x : X | δ x = 0})), Y) =>
        k ⟨x, hxL, Or.inr h0⟩) hg
      exact h.trans (congrArg Subtype.val (hw0 ⟨x, hxL, Or.inr h0⟩ ⟨x, hxL, h0⟩ rfl))
  obtain ⟨g₁, hg₁, hg₁0⟩ := side P _ hN inter_subset_left fun x hx h =>
    hP.ge ((hδs ⟨x, hx⟩).symm.trans_le h : d (f ⟨x, hx⟩) ≤ 0)
  obtain ⟨g₂, hg₂, hg₂0⟩ := side Q _ hM inter_subset_right fun x hx h =>
    hQ.ge (h.trans_eq (hδs ⟨x, hx⟩) : 0 ≤ d (f ⟨x, hx⟩))
  obtain ⟨g, hg, hgN, hgM⟩ := exists_continuous_of_images (X := X) hN.isClosedEmbedding_subtypeVal
    hM.isClosedEmbedding_subtypeVal continuous_id
    (fun x => (le_total (δ x) 0).imp (fun h => ⟨⟨x, h⟩, rfl⟩) fun h => ⟨⟨x, h⟩, rfl⟩)
    (g₁.continuous.comp continuous_subtype_val) (g₂.continuous.comp continuous_subtype_val)
    fun p q h => by
      have h0 : δ p.1 = 0 := le_antisymm p.2 ((congrArg δ h).symm ▸ q.2)
      show g₁ p.1 = g₂ q.1
      rw [hg₁0 _ h0 p.2, ← h, hg₂0 _ h0 h0.ge]
  refine ⟨⟨g, hg⟩, ?_⟩
  ext x
  rcases le_total (δ x.1) 0 with hx | hx
  exacts [(hgN _ ⟨x.1, hx⟩ rfl).trans (hg₁ _ x.2 hx), (hgM _ ⟨x.1, hx⟩ rfl).trans (hg₂ _ x.2 hx)]

/-- Closed balls have the extension property. -/
theorem tietzeExtension_closedBall {n : ℕ} :
    TietzeExtension.{u, 0} (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  Metric.instTietzeExtensionClosedBall ℝ _ one_pos

end BordismPresentation.Signature
