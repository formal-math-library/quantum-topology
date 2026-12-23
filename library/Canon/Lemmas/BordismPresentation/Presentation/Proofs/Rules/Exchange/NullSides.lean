/-
Sides with a sphere under each handle and null-homotopic circles are translates.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Patterns

/-!
# Translations of null sides

When the first handle joins two components, one of them a sphere, and the second joins the merged
component with a sphere which the first does not meet, all belts are null-homotopic.  So two such
sides over the same components are translates.

## Main results

* `BordismPresentation.Surgery.Side.nullhomotopic_of_sphere`: the null circles.
* `BordismPresentation.Surgery.Side.exists_isTranslate_of_nullhomotopic`: the translation.
* `BordismPresentation.Surgery.Side.exists_isTranslate_of_sphere`: the case of spheres.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

variable {K L M M' : ClosedOrientedManifold 2}

/-- A sphere away from the feet of a handle is linked to a sphere. -/
theorem IsBelt.isOfType_zero_of_linked {x : K ⟶ L} {a : C(Circle, L.carrier)} (hx : IsBelt x a)
    {z : K.carrier} {w : L.carrier} (hz : ¬Linked x z (a 1)) (hzw : Linked x z w)
    (hs : Surface.IsOfType (connectedComponent z) 0 0 0) :
    Surface.IsOfType (connectedComponent w) 0 0 0 := by
  obtain ⟨W, d, e, k, rfl, H, hγ, hd⟩ := hx.exists_feet_standsOn
  exact H.isOfType_zero_of_linked rfl (fun i hi =>
    hz ((hd z).2 ⟨i, mem_connectedComponent_symm hi⟩)) hzw hs

namespace Side

variable {X : K ⟶ M} {X₀ : K ⟶ M'} {a b : C(Circle, M.carrier)} {u v : C(Circle, M'.carrier)}
  {p r : Bool → K.carrier}

/-- The second handle has its feet on the images of the pair. -/
def HasFeetOver (Q : Side X a b) (r : Bool → K.carrier) : Prop :=
  ∀ l, Linked Q.snd l (Q.belt₂ 1) ↔ ∃ i, Linked Q.fst (r i) l

/-- A point of the pair which the first handle does not meet has an image apart from the others. -/
theorem HasFeetOver.exists_images {Q : Side X a b} (hr : Q.HasFeetOver r)
    (hp : StandsOn Q.fst Q.belt₁ p) {i₀ : Bool} (h₁ : ¬OnPair p (r i₀))
    (h₀ : OnPair p (r (!i₀))) :
    ∃ l : Bool → Q.middle.carrier, (∀ i, Linked Q.fst (r i) (l i)) ∧
      StandsOn Q.snd Q.belt₂ l ∧ l true ∉ connectedComponent (l false) := by
  choose l hl using fun i => Q.isBelt_fst.exists_linked (r i)
  have hne : l (!i₀) ∉ connectedComponent (l i₀) := fun hm => by
    rcases hp.mem_or_onPair Q.isBelt_fst ((hl i₀).congr mem_connectedComponent hm) (hl (!i₀))
      with h | h
    exacts [h₁ (h₀.congr (mem_connectedComponent_symm h)), h₁ h.1]
  have hne' : l true ∉ connectedComponent (l false) := by
    cases i₀
    exacts [hne, fun hm => hne (mem_connectedComponent_symm hm)]
  exact ⟨l, hl, StandsOn.of_linked Q.isBelt_snd (fun i => (hr (l i)).2 ⟨i, hl i⟩) hne', hne'⟩

/-- **The circles are null-homotopic.** -/
theorem nullhomotopic_of_sphere (Q : Side X a b) (hab : Apart (some a) (some b))
    (hp : StandsOn Q.fst Q.belt₁ p) (hr : Q.HasFeetOver r)
    (hne : p true ∉ connectedComponent (p false)) {j : Bool}
    (hs : Surface.IsOfType (connectedComponent (p j)) 0 0 0) {i₀ : Bool}
    (h₁ : ¬OnPair p (r i₀)) (h₀ : OnPair p (r (!i₀)))
    (ht : Surface.IsOfType (connectedComponent (r i₀)) 0 0 0) :
    Q.belt₁.Nullhomotopic ∧ b.Nullhomotopic := by
  have hne' : p (!j) ∉ connectedComponent (p j) := by
    cases j
    exacts [hne, fun hm => hne (mem_connectedComponent_symm hm)]
  have hc := hp.nullhomotopic Q.isBelt_fst hs hne'
  obtain ⟨l, hl, hst, hlne⟩ := hr.exists_images hp h₁ h₀
  have hl₀ : l (!i₀) ∉ connectedComponent (l i₀) := by
    cases i₀
    exacts [hlne, fun hm => hlne (mem_connectedComponent_symm hm)]
  have hlink : Linked Q.snd (Q.belt₁ 1) (Q.belt₂ 1) :=
    (hst.linked (!i₀)).congr ((hl (!i₀)).mem Q.isBelt_fst.separated ((hp _).2 h₀))
      mem_connectedComponent
  have ha : Q.belt₂.Nullhomotopic := hst.nullhomotopic Q.isBelt_snd
    (Q.isBelt_fst.isOfType_zero_of_linked (fun h => h₁ ((hp _).1 h)) (hl i₀) ht) hl₀
  rcases Q.nullhomotopic_or_sameCircle hab hc hlink hst hlne with h | h
  exacts [⟨hc, h⟩, ⟨hc, (h.trans Q.sameCircle).symm.nullhomotopic ha⟩]

/-- **Two sides with null first belts are translates** when they stand over the same components,
by a diffeomorphism which keeps the components which the first handle does not meet; the second
circles lie in corresponding components. -/
theorem exists_isTranslate_of_nullhomotopic (Q : Side X a b) (A : Side X₀ u v)
    (hpQ : StandsOn Q.fst Q.belt₁ p) (hpA : StandsOn A.fst A.belt₁ p) (hQ : Q.HasFeetOver r)
    (hA : A.HasFeetOver r) (hcQ : Q.belt₁.Nullhomotopic) (hcA : A.belt₁.Nullhomotopic) :
    ∃ (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (hf : K.orientation.Preserves K.orientation f)
      (g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier)
      (hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁)
      (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g),
      (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f hf g₁ hg₁ (.one A.belt₁ A.isBelt_fst) ∧
        (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g hg (.one A.belt₂ A.isBelt_snd) ∧
        v 1 ∈ connectedComponent (g (b 1)) ∧
        ∀ z, ¬OnPair p z → f z ∈ connectedComponent z := by
  -- the first handles from the feet
  obtain ⟨f', hf', g₁, hg₁, e₁, hf'c⟩ := Q.isBelt_fst.exists_isTranslate_bottom A.isBelt_fst
    (Diffeomorph.refl (𝓡 2) K.carrier ∞) (preserves_refl K) fun z => (hpQ z).trans (hpA z).symm
  have himg : ∀ {z l}, Linked Q.fst z l ↔ Linked A.fst z (g₁ l) := fun {z l} => by
    refine (linked_iff_of_comm e₁.comm z l).symm.trans ⟨fun h => ?_, fun h => ?_⟩
    · exact h.congr (mem_connectedComponent_symm (hf'c z)) mem_connectedComponent
    · exact h.congr (hf'c z) mem_connectedComponent
  -- the second handles along it
  obtain ⟨g₁', hg₁', g, hg, e₂, hg₁c⟩ := Q.isBelt_snd.exists_isTranslate_bottom A.isBelt_snd g₁
    hg₁ fun l => (hQ l).trans ((exists_congr fun i => himg).trans (hA (g₁ l)).symm)
  have hc : SameCircle ((g₁'.toHomeomorph : C(Q.middle.carrier, A.middle.carrier)).comp Q.belt₁)
      A.belt₁ := by
    refine sameCircle_of_nullhomotopic (hcQ.comp_right _) hcA ?_
    refine mem_connectedComponent_trans (mem_connectedComponent_symm (hg₁c _)) ?_
    exact ((hpA.linked false)).mem A.isBelt_fst.separated (himg.1 (hpQ.linked false)) |>
      mem_connectedComponent_symm
  obtain ⟨f, hf, e₁'⟩ := exists_isTranslate_one_of_sameCircle Q.isBelt_fst A.isBelt_fst g₁'
    hg₁' hc
  refine ⟨f, hf, g₁', hg₁', g, hg, e₁', e₂, ?_, fun z hz => ?_⟩
  · have h := ((Q.linked_belt₁.translate e₂.comm).congr
      (mem_connectedComponent_of_sameCircle hc) mem_connectedComponent)
    exact h.mem A.isBelt_snd.separated A.linked_belt₁
  · obtain ⟨w, hw⟩ := Q.isBelt_fst.exists_linked z
    have h' : Linked A.fst (f z) (g₁ w) :=
      ((linked_iff_of_comm e₁'.comm z w).2 hw).congr mem_connectedComponent
        (mem_connectedComponent_symm (hg₁c w))
    exact (hpA.mem_or_onPair A.isBelt_fst (himg.1 hw) h').resolve_right fun h => hz h.1

/-- **Two such sides are translates**, by a diffeomorphism which keeps the components which the
first handle does not meet. -/
theorem exists_isTranslate_of_sphere (Q : Side X a b) (A : Side X₀ u v)
    (hab : Apart (some a) (some b)) (huv : Apart (some u) (some v))
    (hpQ : StandsOn Q.fst Q.belt₁ p) (hpA : StandsOn A.fst A.belt₁ p) (hQ : Q.HasFeetOver r)
    (hA : A.HasFeetOver r) (hne : p true ∉ connectedComponent (p false)) {j : Bool}
    (hs : Surface.IsOfType (connectedComponent (p j)) 0 0 0) {i₀ : Bool}
    (h₁ : ¬OnPair p (r i₀)) (h₀ : OnPair p (r (!i₀)))
    (ht : Surface.IsOfType (connectedComponent (r i₀)) 0 0 0) :
    ∃ (f : K.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.carrier) (hf : K.orientation.Preserves K.orientation f)
      (g₁ : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ A.middle.carrier)
      (hg₁ : Q.middle.orientation.Preserves A.middle.orientation g₁)
      (g : M.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ M'.carrier) (hg : M.orientation.Preserves M'.orientation g),
      (Piece.one Q.belt₁ Q.isBelt_fst).IsTranslate f hf g₁ hg₁ (.one A.belt₁ A.isBelt_fst) ∧
        (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate g₁ hg₁ g hg (.one A.belt₂ A.isBelt_snd) ∧
        SameCircle ((g.toHomeomorph : C(M.carrier, M'.carrier)).comp b) v ∧
        ∀ z, ¬OnPair p z → f z ∈ connectedComponent z := by
  obtain ⟨hcQ, hbQ⟩ := Q.nullhomotopic_of_sphere hab hpQ hQ hne hs h₁ h₀ ht
  obtain ⟨hcA, hvA⟩ := A.nullhomotopic_of_sphere huv hpA hA hne hs h₁ h₀ ht
  obtain ⟨f, hf, g₁, hg₁, g, hg, e₁, e₂, hv, hfix⟩ :=
    Q.exists_isTranslate_of_nullhomotopic A hpQ hpA hQ hA hcQ hcA
  exact ⟨f, hf, g₁, hg₁, g, hg, e₁, e₂,
    sameCircle_of_nullhomotopic (hbQ.comp_right _) hvA hv, hfix⟩

end Side

end BordismPresentation.Surgery
