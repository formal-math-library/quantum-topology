/-
The value of a side of an exchange square depends only on the composite and the circles.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Invariance
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.Matching
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Exchange.NullSides

/-!
# Uniqueness of the values of sides

The middle translation of two sides with one composite and circles carries the first belt to the
first belt, or to another null-homotopic circle beside the second handle.  In the first case the
sides differ by a diffeomorphism which fixes the value.  In the other the components of the feet of
the second handle are exchanged when both are spheres, and otherwise an opposite side stands over
the one which is no sphere and so agrees with both sides.

## Main results

* `BordismPresentation.Surgery.Side.sameCircle_or_standsOn`: the two cases.
* `BordismPresentation.Surgery.Side.value_eq`: the value is unique.
-/

open scoped Manifold ContDiff unitInterval Topology
open Set Function Metric Topology CategoryTheory BordismB
open BordismPresentation.Generation BordismPresentation.Handle

noncomputable section

namespace BordismPresentation.Surgery

universe w v u

variable {D : Type u} [Category.{v} D] {ι : Type w} {Z : ι → ClosedOrientedManifold 2}
  {S : StandardPieces D Z} {K M : ClosedOrientedManifold 2} {X : K ⟶ M}
  {a b : C(Circle, M.carrier)}

namespace Side

/-- **The two cases for a carried circle.**  It is the same as the first belt, or both are
null-homotopic and in the two components of the feet of the second handle. -/
theorem sameCircle_or_standsOn (Q : Side X a b) {c : C(Circle, Q.middle.carrier)}
    (h : Carried Q.snd (some c) (some b)) :
    SameCircle c Q.belt₁ ∨ c.Nullhomotopic ∧ Q.belt₁.Nullhomotopic ∧
      c 1 ∉ connectedComponent (Q.belt₁ 1) ∧
      StandsOn Q.snd Q.belt₂ fun i => bif i then c 1 else Q.belt₁ 1 := by
  rcases Q.sameCircle_or_nullhomotopic h with hc | ⟨hn, hn'⟩
  · exact .inl hc
  by_cases hm : c 1 ∈ connectedComponent (Q.belt₁ 1)
  · exact .inl (sameCircle_of_nullhomotopic hn hn' (mem_connectedComponent_symm hm))
  refine .inr ⟨hn, hn', hm, StandsOn.of_linked Q.isBelt_snd (fun i => ?_) hm⟩
  by_contra hl
  cases i
  · exact hm (Q.isBelt_snd.mem_of_linked Q.linked_belt₁ h.linked hl)
  · exact hm (mem_connectedComponent_symm (Q.isBelt_snd.mem_of_linked h.linked Q.linked_belt₁ hl))

variable (hsq : ∀ (K : ClosedOrientedManifold 2) (p q : Bool → K.carrier), HasSquareOver S p q)
include hsq

/-- Sides of which a middle translation carries the first belt to the first belt have one
value. -/
theorem value_eq_of_sameCircle (Q Q' : Side X a b) (hab : Apart (some a) (some b))
    {k : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q'.middle.carrier}
    {hk : Q.middle.orientation.Preserves Q'.middle.orientation k}
    (h : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate k hk (Diffeomorph.refl (𝓡 2) M.carrier ∞)
      (preserves_refl M) (.one Q'.belt₂ Q'.isBelt_snd))
    (hc : SameCircle ((k.toHomeomorph : C(Q.middle.carrier, Q'.middle.carrier)).comp Q.belt₁)
      Q'.belt₁) : Q.value S = Q'.value S := by
  obtain ⟨f, hf, hX, -, hv⟩ := Q.exists_lift S Q' h hc
  exact hv.trans (mapOf_comp_value hsq Q' hab hX)

/-- The value, when the component of a foot of the second handle off the null first belt is no
sphere. -/
theorem value_eq_of_not_sphere (Q Q' : Side X a b) (hab : Apart (some a) (some b))
    {k : Q.middle.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ Q'.middle.carrier}
    {hk : Q.middle.orientation.Preserves Q'.middle.orientation k}
    (h : (Piece.one Q.belt₂ Q.isBelt_snd).IsTranslate k hk (Diffeomorph.refl (𝓡 2) M.carrier ∞)
      (preserves_refl M) (.one Q'.belt₂ Q'.isBelt_snd))
    (hn : Q.belt₁.Nullhomotopic) (hn' : Q'.belt₁.Nullhomotopic) {l : Q.middle.carrier}
    (hst : StandsOn Q.snd Q.belt₂ fun i => bif i then l else Q.belt₁ 1)
    (hne : l ∉ connectedComponent (Q.belt₁ 1)) (hkl : k l ∈ connectedComponent (Q'.belt₁ 1))
    (hsph : ¬Surface.IsOfType (connectedComponent l) 0 0 0) : Q.value S = Q'.value S := by
  -- the one component over `l` is no sphere and off the feet of the first handle
  obtain ⟨t, htl⟩ := Q.isBelt_fst.exists_linked_out l
  have htc : ¬Linked Q.fst t (Q.belt₁ 1) := fun hl => hne (hl.mem Q.isBelt_fst.separated htl)
  have huniq : ∀ t', Linked Q.fst t' l → t' ∈ connectedComponent t := fun t' ht' =>
    Q.isBelt_fst.mem_of_linked htl ht' htc
  have ht : ¬Surface.IsOfType (connectedComponent t) 0 0 0 := fun hs =>
    hsph (Q.isBelt_fst.isOfType_zero_of_linked htc htl hs)
  obtain ⟨N, hNv, -, -, hNt⟩ := Q.exists_opposite hsq hab (.inr (.inl hn))
  have hNl : Linked N.fst t (N.belt₁ 1) := hNt t l htl (hst.linked true) huniq
  by_cases hsab : SameCircle a b
  · -- the opposite side with the circles read the other way
    let N' : Side X a b := { N with
      sameCircle := hsab.trans N.sameCircle
      carried := N.carried.congr (SameCircle.refl _) hsab }
    obtain ⟨j, hj, hjh, hjc⟩ := N'.exists_middle Q
    have hoff : ¬SameCircle
        ((j.toHomeomorph : C(N'.middle.carrier, Q.middle.carrier)).comp N'.belt₁) Q.belt₁ := by
      intro hs
      obtain ⟨f, hf, hX, hfl, -⟩ := N'.exists_lift S Q hjh hs
      exact htc (((hfl t (N.belt₁ 1)).1 hNl).congr
        (mem_connectedComponent_symm (Q.mem_connectedComponent_of_comp_eq hX ht))
        (mem_connectedComponent_of_sameCircle hs))
    obtain ⟨hjn, -, hjne, hjst⟩ := (Q.sameCircle_or_standsOn hjc).resolve_left hoff
    have hjl : j (N.belt₁ 1) ∈ connectedComponent l := by
      obtain ⟨i, hi⟩ := (hst _).1 (hjst.linked true)
      cases i
      · exact absurd hi hjne
      · exact hi
    refine hNv.symm.trans (value_eq_of_sameCircle hsq N' Q' hab (k := j.trans k)
      (hk := preserves_trans hj hk) (hjh.trans h) ?_)
    have hkn := ContinuousMap.Nullhomotopic.comp_right hjn
      (k.toHomeomorph : C(Q.middle.carrier, Q'.middle.carrier))
    refine sameCircle_of_nullhomotopic hkn hn'
      (mem_connectedComponent_symm (mem_connectedComponent_trans hkl ?_))
    exact k.continuous.image_connectedComponent_subset l ⟨_, hjl, rfl⟩
  · -- then `b` is null-homotopic, so `a` is not, as they lie in one component
    have hb : b.Nullhomotopic :=
      (Q.nullhomotopic_or_sameCircle hab hn (hst.linked false) hst hne).resolve_right
        fun hs => hsab hs.symm
    obtain ⟨N', hN'v, -, -, -⟩ := Q'.exists_opposite hsq hab (.inr (.inl hn'))
    obtain ⟨j, hj, hjh, hjc⟩ := N.exists_middle N'
    rcases N'.sameCircle_or_standsOn hjc with hs | ⟨-, hN'n, hjne, hjst⟩
    · exact hNv.symm.trans ((value_eq_of_sameCircle hsq N N' hab.symm hjh hs).trans hN'v)
    · have ha : a.Nullhomotopic :=
        (N'.nullhomotopic_or_sameCircle hab.symm hN'n (hjst.linked false) hjst hjne).resolve_right
          hsab
      refine absurd (sameCircle_of_nullhomotopic ha hb (mem_connectedComponent_trans
        (mem_connectedComponent_of_sameCircle Q.sameCircle.symm |> mem_connectedComponent_symm)
        ?_)) hsab
      exact (hst.linked false).mem Q.isBelt_snd.separated Q.linked_belt₁

/-- **The value of a side depends only on the composite and the circles.** -/
theorem value_eq (Q Q' : Side X a b) (hab : Apart (some a) (some b)) :
    Q.value S = Q'.value S := by
  obtain ⟨k, hk, h, hc⟩ := Q.exists_middle Q'
  rcases Q'.sameCircle_or_standsOn hc with hs | ⟨hn, hn', hne, hst⟩
  · exact value_eq_of_sameCircle hsq Q Q' hab h hs
  have hn₁ : Q.belt₁.Nullhomotopic := by
    have := ContinuousMap.Nullhomotopic.comp_right hn
      (k.symm.toHomeomorph : C(Q'.middle.carrier, Q.middle.carrier))
    convert this using 1
    exact ContinuousMap.ext fun u => (k.symm_apply_apply _).symm
  have hlink : ∀ y z, Linked Q'.snd (k y) z ↔ Linked Q.snd y z := fun y z =>
    linked_iff_of_comm h.comm y z
  have hb₂ : Q'.belt₂ 1 ∈ connectedComponent (Q.belt₂ 1) :=
    mem_connectedComponent_of_sameCircle (Q.sameCircle.symm.trans Q'.sameCircle)
  by_cases hE : Surface.IsOfType (connectedComponent (k (Q.belt₁ 1))) 0 0 0
  swap
  · exact (value_eq_of_not_sphere hsq Q' Q hab (k := k.symm) (hk := preserves_symm k hk)
      h.symm hn' hn₁ (l := k (Q.belt₁ 1)) hst hne
      (by rw [k.symm_apply_apply]; exact mem_connectedComponent) hE).symm
  by_cases hF : Surface.IsOfType (connectedComponent (Q'.belt₁ 1)) 0 0 0
  · -- the exchange of the two spheres
    obtain ⟨τ, hτ, hτc, -, -, hτx⟩ := Q'.isBelt_snd.exists_exchange (hst.linked true)
      (hst.linked false) (fun hm => hne (mem_connectedComponent_symm hm)) hE hF
    have hτt : (Piece.one Q'.belt₂ Q'.isBelt_snd).IsTranslate τ hτ
        (Diffeomorph.refl (𝓡 2) M.carrier ∞) (preserves_refl M)
        (.one Q'.belt₂ Q'.isBelt_snd) := by
      refine ⟨?_, rfl, .none, .some (SameCircle.refl _)⟩
      rw [hτx]
      exact (Category.comp_id _)
    have hτn := ContinuousMap.Nullhomotopic.comp_right hn
      (τ.toHomeomorph : C(Q'.middle.carrier, Q'.middle.carrier))
    exact value_eq_of_sameCircle hsq Q Q' hab (k := k.trans τ) (hk := preserves_trans hk hτ)
      (h.trans hτt) (sameCircle_of_nullhomotopic hτn hn' (mem_connectedComponent_symm hτc))
  · refine value_eq_of_not_sphere hsq Q Q' hab h hn₁ hn' (l := k.symm (Q'.belt₁ 1))
      (StandsOn.of_linked Q.isBelt_snd (fun i => (hlink _ _).1 ?_) fun hm => ?_) (fun hm => ?_)
      (by rw [k.apply_symm_apply]; exact mem_connectedComponent)
      fun hs => hF (k.apply_symm_apply (Q'.belt₁ 1) ▸ isOfType_zero_apply k hs)
    · refine Linked.congr ?_ mem_connectedComponent (mem_connectedComponent_symm hb₂)
      cases i
      · exact hst.linked true
      · change Linked Q'.snd (k (k.symm (Q'.belt₁ 1))) _
        rw [k.apply_symm_apply]
        exact hst.linked false
    all_goals
      have hm' : k (k.symm (Q'.belt₁ 1)) ∈ connectedComponent (k (Q.belt₁ 1)) :=
        k.continuous.image_connectedComponent_subset _ ⟨_, hm, rfl⟩
      rw [k.apply_symm_apply] at hm'
      exact hne (mem_connectedComponent_symm hm')

end Side

end BordismPresentation.Surgery
