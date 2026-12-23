/-
The tree part of the logarithm of the Kontsevich integral and Milnor's invariants, proved.
-/
import Canon.Kontsevich.IntegralTreePart.Statements
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists
import Canon.Lemmas.FurtherNotions.TreeLogarithm

/-!
# The tree part of the logarithm and Milnor's invariants: proof

The first trees of `log Z` of a string link appear in the degree given by the length of its first
Milnor invariants.
-/

open Jacobi FurtherNotions

namespace Kontsevich

/-- **The tree part and the Milnor invariants carry the same information**, proved.

Route: the published proof is not followed, which deduces the equivalence from a formula for the
Magnus expansions of the longitudes in terms of the integral. Departure: a chord from a strand to
one more strand `*` that lies below a diagram of the string link is a series of such chords above
it, modulo diagrams with a cycle or a component with two legs on `*`
(`FurtherNotions.BracketedIntegral.exists_isMarked`). These series are the values, at the meridians of
the bottom ends, of a representation of the group of the string link. If the Milnor invariants of
length at most `k` vanish, then it follows that the trees of the integral begin in the degree `k`,
with the value of the Milnor map (`FurtherNotions.BracketedIntegral.treeMap_component_diagramIntegral`).
If the integral has no trees below the degree `k`, then this value is zero in one degree after the
other, so that the Milnor invariants vanish
(`FurtherNotions.BracketedIntegral.forall_component_diagramIntegral_mem_cyclePart_iff`). The diagrams
with a cycle are an ideal for stacking, so the integral and its logarithm have no trees in the same
degrees (`FurtherNotions.forall_treeReduction_log_eq_zero_iff`).

The Poincaré–Birkhoff–Witt isomorphism is `Jacobi.Forest.strandSymm`. The integral is group-like, so
its logarithm is a series of connected diagrams (`FurtherNotions.exists_connected_eq_component_log`). A
rational associator comes from a complex one
(`Associator.exists_isDrinfeldAssociator_one_of_algebra`). Longitudes have words by
`TangleB.IsStringLink.exists_isZeroFramedLongitudeWord`, and Milnor invariants one value by
`TangleB.IsStringLink.IsMilnorInvariant.eq`. Stallings' isomorphisms are
`Checks.StringLinkMeridians.bijective_map_meridianHom`, proved by holonomy. -/
theorem treeReduction_log_eq_zero_iff_proved {m : ℕ} (_hm : 1 ≤ m) {p : Fin m → ℝ} {T : TangleB m 0}
    (hT : T.IsStringLink p) :
    (∀ j : Fin m, (∀ q, ∃ w, hT.IsZeroFramedLongitudeWord q j w) ∧
      ∀ I : List (Fin m), I ≠ [] → ∃! μ : ℤ, hT.IsMilnorInvariant I j μ) ∧
    (∃ φ, Associator.IsDrinfeldAssociator (1 : ℚ) φ) ∧
    ∀ {φ} (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit}
      (hb : b.length = m),
      (let χ := symmetrization ℚ (List.finRange m) (fun _ : Fin m => SiteKind.asterisk)
          (fun _ : Fin m => SiteKind.interval) (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
          (fun t ht => absurd (List.mem_finRange t) ht)
       ∀ n, Set.BijOn χ (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk) n)
          (TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.interval) n) ∧
        ∃ x ∈ TangleSpace.degreePart ℚ (fun _ : Fin m => SiteKind.asterisk) n,
          χ x = GradedCompletion.component _ n
            (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) ∧
            x ∈ FurtherTheory.connectedPart ℚ (fun _ : Fin m => SiteKind.asterisk) ∧
            χ x ∈ FurtherTheory.connectedPart ℚ (fun _ : Fin m => SiteKind.interval)) ∧
      ∀ k, 1 ≤ k →
        ((∀ d, 1 ≤ d → d < k →
            treeReduction (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) d = 0) ↔
          ∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
            hT.IsMilnorInvariant I j 0) := by
  refine ⟨fun j => ⟨fun q => hT.exists_isZeroFramedLongitudeWord q j, fun I hI => ?_⟩,
    Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ, fun {φ} hφ {b} hb =>
      ⟨fun n => ⟨⟨fun x hx => ?_, (Forest.strandSymm ℚ m).injective.injOn, fun y hy =>
        ⟨_, BracketedIntegral.strandSymm_symm_mem_degreePart hy,
          (Forest.strandSymm ℚ m).apply_symm_apply y⟩⟩,
        exists_connected_eq_component_log hφ hT hb 0 n⟩,
      fun k _ => forall_treeReduction_log_eq_zero_iff hφ hT hb⟩⟩
  · obtain ⟨w, hw⟩ := hT.exists_isZeroFramedLongitudeWord I.length j
    have hμ : hT.IsMilnorInvariant I j _ := ⟨hI, I.length, w, le_rfl, hw, rfl⟩
    exact ⟨_, hμ, fun _ h => h.eq hμ⟩
  · exact TangleSpace.symmetrization_mem_degreePart (List.nodup_finRange m) (fun _ _ => ⟨rfl, rfl⟩)
      (fun t ht => absurd (List.mem_finRange t) ht) hx

end Kontsevich
