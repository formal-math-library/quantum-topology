/-
The writhe of a component of a code placed on a plane diagram is the self-linking number of the
blackboard framing.
-/
import Canon.Diagram.Linking
import Canon.Lemmas.Diagram.BlackboardWrithe
import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Knot.FramedSelfLinking
import Canon.Lemmas.Knot.LinkingNumber

/-!
# The writhe of a component and the blackboard framing

Let a code be placed on a plane diagram `D`, the vertical projection of a link in `ℝ³`.  The
crossings of the code whose two strands lie on one curve of `D` are the self-crossings of that
curve, so the writhe of a component of the code, `Diagram.PD.linking o a a`, is the signed number
of the self-crossings of its curve.  If the link carries a normal field parallel to the plane of
the diagram, this is the linking number of the component with its push-off along the field: the
diagram alone gives the framing.

* `Diagram.PD.IsMarking.mem_overCrossings_self_iff`, `Diagram.PD.IsMarking.sum_sign_self`: the
  crossings of the code with both strands on the curve `i` and the self-crossings of that curve.
* `Diagram.PD.IsMarking.linking_self_eq_finsum`: the writhe of a component of the code is the
  sum of the local writhes of the self-crossings of its curve.
* `Diagram.PlaneDiagram.IsProjectionOf.exists_pos_linkingNumber_pushoff_eq`: for a link with a
  horizontal normal field, the linking number of a component with its small push-offs along the
  field is the signed number of the self-crossings of its curve.
-/

open Set

open scoped Manifold ContDiff

namespace Diagram

namespace PD

variable {k : ℕ} {P : PD} {o : P.Orientation} {D : PlaneDiagram k} {comp : P.Dart → Fin k}
  {par : P.Dart → ℝ}

/-- The crossing of the plane diagram marked by a crossing `c` of its code is a self-crossing of
the curve `i` exactly when both strands of `c` are marked on this curve. -/
theorem IsMarking.mem_overCrossings_self_iff (h : P.IsMarking o D comp par) (c : P.Crossing)
    (i : Fin k) :
    D (comp (c, 0)) (par (c, 0)) ∈ D.overCrossings i i ↔ comp (c, 0) = i ∧ comp (c, 1) = i := by
  have heq := h.apply_eq c
  have hne := h.not_sameParam c
  have hxor := D.isOver_xor heq hne
  constructor
  · rintro ⟨s, t, hs, ht, ho, hu⟩
    rcases D.sameParam_or_sameParam heq hs hne with h1 | h1 <;>
      rcases D.sameParam_or_sameParam heq ht hne with h2 | h2
    · exact absurd ((D.over_iff_of_sameParam h2).2 ((D.over_iff_of_sameParam h1).1 ho)) hu
    · exact ⟨h1.1.symm, h2.1.symm⟩
    · exact ⟨h2.1.symm, h1.1.symm⟩
    · exact absurd ((D.over_iff_of_sameParam h2).2 ((D.over_iff_of_sameParam h1).1 ho)) hu
  · rintro ⟨h1, h2⟩
    by_cases hov : D.IsOver (comp (c, 1)) (par (c, 1))
    · refine ⟨par (c, 1), par (c, 0), ?_, ?_, ?_, ?_⟩
      · rw [← h2, heq]
      · rw [← h1]
      · rw [← h2]
        exact hov
      · rw [← h1]
        exact fun h0 => hxor.1 h0 hov
    · refine ⟨par (c, 0), par (c, 1), ?_, ?_, ?_, ?_⟩
      · rw [← h1]
      · rw [← h2, heq]
      · rw [← h1]
        exact hxor.2 hov
      · rw [← h2]
        exact hov

/-- The signs of the crossings of the code whose two strands are marked on the curve `i` add up
to the sum of the local writhes of the self-crossings of this curve. -/
theorem IsMarking.sum_sign_self (h : P.IsMarking o D comp par) (i : Fin k) :
    (∑ c with comp (c, 0) = i ∧ comp (c, 1) = i, P.sign o c) =
      ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  classical
  have hbij : Set.BijOn (fun c => D (comp (c, 0)) (par (c, 0)))
      ↑(Finset.univ.filter fun c : P.Crossing => comp (c, 0) = i ∧ comp (c, 1) = i)
      (D.overCrossings i i) := by
    refine ⟨fun c hc => ?_, fun c _ c' _ hcc => h.bijOn.injOn (mem_univ _) (mem_univ _) hcc,
      fun p hp => ?_⟩
    · exact (h.mem_overCrossings_self_iff c i).2 (Finset.mem_filter.1 (Finset.mem_coe.1 hc)).2
    · obtain ⟨c, -, rfl⟩ := h.bijOn.surjOn (D.overCrossings_subset i i hp)
      exact ⟨c, Finset.mem_coe.2 (Finset.mem_filter.2
        ⟨Finset.mem_univ _, (h.mem_overCrossings_self_iff c i).1 hp⟩), rfl⟩
  rw [← finsum_mem_eq_of_bijOn _ hbij (fun c _ => (h.localWrithe_eq c).symm), finsum_mem_coe_finset]

/-- **The writhe of a component of a code.**  If a code is placed on a plane diagram, the writhe
`Diagram.PD.linking o a a` of the component `a` through a dart is the sum of the local writhes
of the self-crossings of the curve on which the dart is marked. -/
theorem IsMarking.linking_self_eq_finsum (h : P.IsMarking o D comp par) (d : P.Dart) :
    P.linking o (P.componentOf d) (P.componentOf d) =
      ∑ᶠ p ∈ D.overCrossings (comp d) (comp d), D.localWrithe p := by
  classical
  have hcomp : ∀ x y : P.Dart, P.componentOf x = P.componentOf y ↔ comp x = comp y := fun x y =>
    ⟨fun hc => h.comp_eq_of_rel (Quotient.exact (Sum.inl_injective hc)),
      fun hc => congrArg Sum.inl (Quotient.sound (h.rel_of_comp_eq hc))⟩
  rw [← h.sum_sign_self (comp d)]
  unfold linking overComponent underComponent
  refine Finset.sum_congr (Finset.filter_congr fun c _ => ?_) fun _ _ => rfl
  rw [hcomp, hcomp]
  by_cases hc : P.oddOver c = true
  · rw [if_pos hc, if_pos hc]
    exact and_comm
  · rw [if_neg hc, if_neg hc]

end PD

namespace PlaneDiagram

variable {k : ℕ} {D : PlaneDiagram k}

/-- **The self-linking numbers of the blackboard framing.**  Let the plane diagram `D` be the
vertical projection of the link of a framed link `K` in `ℝ³` whose field is horizontal, that is
parallel to the plane of the diagram, and perpendicular to the link.  Then for every small
`ε > 0` each component of `K` and its push-off by `ε` along the field are the two components of a
link, and their linking number is the sum of the local writhes of the self-crossings of the curve
of the component. -/
theorem IsProjectionOf.exists_pos_linkingNumber_pushoff_eq
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) k} (hD : D.IsProjectionOf K.toLink)
    (hK : ∀ i t, K.framing i t 2 = 0 ∧ inner ℝ (K.framing i t) (deriv (K.toFun i) t) = 0) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ i : Fin k,
      ∃ Q : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
        Q 0 = K.toFun i ∧ Q 1 = K.pushoff i ε ∧
          Q.linkingNumber 0 1 = ∑ᶠ p ∈ D.overCrossings i i, D.localWrithe p := by
  obtain ⟨m, ε₁, hε₁, hm⟩ := K.exists_int_forall_linkingIntegral_pushoff
  choose ε₂ hε₂ hint using fun i => hD.exists_pos_linkingIntegral_pushoff_eq hK i
  obtain ⟨ε₃, hε₃, hle⟩ : ∃ ε₃ : ℝ, 0 < ε₃ ∧ ∀ i, ε₃ ≤ ε₂ i := by
    rcases isEmpty_or_nonempty (Fin k) with hk | hk
    · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min ε₂
      exact ⟨ε₂ i₀, hε₂ i₀, hi₀⟩
  refine ⟨min ε₁ ε₃, lt_min hε₁ hε₃, fun ε hε hε' i => ?_⟩
  obtain ⟨-, Q, hQ0, hQ1⟩ := hm ε hε (hε'.trans (min_le_left _ _)) i
  refine ⟨Q, hQ0, hQ1, Q.linkingNumber_eq_of_linkingIntegral_eq (by decide) ?_⟩
  rw [hQ0, hQ1]
  exact hint i ε hε ((hε'.trans (min_le_right _ _)).trans (hle i))

end PlaneDiagram

end Diagram
