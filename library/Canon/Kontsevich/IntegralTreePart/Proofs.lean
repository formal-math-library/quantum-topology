/-
The tree part of the Kontsevich integral in low degrees and Milnor's invariants, proved.
-/
import Canon.Kontsevich.IntegralTreePart.Statements
import Canon.Lemmas.Supplements.Kontsevich.TreePartVanishing
import Canon.Lemmas.Kontsevich.MilnorFiniteType.IsotopyInvariance
import Canon.Lemmas.Kontsevich.MilnorFiniteType.WordExists
import Canon.Lemmas.Tangle.StringLinkMorse

/-!
# The tree part of the Kontsevich integral in low degrees: proof

The first trees of the integral of a string link appear in the degree given by the length of the
first Milnor invariants.
-/

open Jacobi

namespace Kontsevich

/-- **Habegger–Masbaum: the tree part vanishes in low degrees**, proved.

Route: the published proof is not followed. Departure: the source deduces the vanishing from a
formula for the Magnus expansions of the longitudes in terms of the integral, with a doubled strand
and a change between two expansions of the free group. Here a Morse string link is compared with the
vertical strands: up to a degree the integrals of two string links agree modulo the diagrams with a
cycle exactly when the Magnus expansions of their longitudes do
(`Kontsevich.Milnor.forall_unframedTerm_sub_mem_cyclePart_iff_magnus`). A flat connection on the
complement of the string link stands between the two: its series at the bottom ends determine the
integral modulo these diagrams (`Kontsevich.Milnor.forall_sub_mem_cyclePart_iff`) and the expansions
of the longitudes (`Kontsevich.Milnor.StringPicture.IsHolonomy.bottomValue_sub_mem_degreeGE_iff`),
and conversely. The vertical strands have the integral `1` and trivial longitudes, so the integral
of the string link has only diagrams with a cycle in the degrees from `1` to `K` exactly when its
Milnor invariants of length at most `K + 1` vanish. These diagrams are an ideal for disjoint union,
so the logarithm has its first trees in the same degree
(`Supplements.forall_isMilnorInvariant_zero_iff`). The series `χ⁻¹ Z` exists by the
Poincaré–Birkhoff–Witt isomorphism `Jacobi.symmetrizationEquiv`
(`Kontsevich.exists_isIntegralTreePart`).

Every string link is isotopic with fixed end points to a Morse string link
(`TangleB.IsStringLink.exists_fixedEndIsotopic_isMorse`), its longitudes have words in the meridians
of every level, by Stallings' theorem
(`TangleB.IsStringLink.exists_isZeroFramedLongitudeWord`), and isotopies keep the Milnor invariants
(`TangleB.IsStringLink.IsMilnorInvariant.eq_of_fixedEndIsotopic`). -/
theorem component_log_integralTreePart_mem_cyclePart_proved {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k)
    {p : Fin m → ℝ} {T : TangleB m 0} (hT : T.IsStringLink p) :
    (∃ S : TangleB m 0, S.IsStringLink p ∧ S.IsMorse ∧ T.FixedEndIsotopic S) ∧
    ∀ S : TangleB m 0, S.IsStringLink p → S.IsMorse → T.FixedEndIsotopic S →
      (∃ z : GradedCompletion
          (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
        ∀ n, IsIntegralTreePart S n (GradedCompletion.component _ n z)) ∧
      ∀ z : GradedCompletion (TangleSpace.degreePart ℂ (fun _ : Fin m => SiteKind.asterisk)),
        (∀ n, IsIntegralTreePart S n (GradedCompletion.component _ n z)) →
        GradedCompletion.component _ 0 z = 1 ∧
          ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k →
              hT.IsMilnorInvariant I j 0) ↔
            ∀ d, 1 ≤ d → d < k →
              GradedCompletion.component _ d (GradedCompletion.log z) ∈
                TangleSpace.cyclePart ℂ (fun _ : Fin m => SiteKind.asterisk)) := by
  refine ⟨hT.exists_fixedEndIsotopic_isMorse, fun S hS hM hTS => ⟨exists_isIntegralTreePart S,
    fun z hz => ⟨Supplements.component_zero_eq_one_of_isIntegralTreePart (hz 0), ?_⟩⟩⟩
  obtain ⟨K, rfl⟩ := Nat.exists_eq_add_of_le' hk
  -- every string link has a value, which isotopies keep
  have hex {L : TangleB m 0} (hL : L.IsStringLink p) {I : List (Fin m)} (hI : I ≠ []) (j : Fin m) :
      ∃ μ, hL.IsMilnorInvariant I j μ := by
    obtain ⟨w, hw⟩ := hL.exists_isZeroFramedLongitudeWord I.length j
    exact ⟨_, hw.isMilnorInvariant_wordCoeff hI le_rfl⟩
  have hμ {I : List (Fin m)} (hI : I ≠ []) (j : Fin m) :
      hT.IsMilnorInvariant I j 0 ↔ hS.IsMilnorInvariant I j 0 := by
    obtain ⟨μ, h⟩ := hex hT hI j
    obtain ⟨μ', h'⟩ := hex hS hI j
    obtain rfl := h.eq_of_fixedEndIsotopic h'
      (fun _ hL => hL.exists_isZeroFramedLongitudeWord I.length j) hTS
    exact ⟨fun h0 => h0.eq h ▸ h', fun h0 => h0.eq h' ▸ h⟩
  have key := Supplements.forall_isMilnorInvariant_zero_iff hS hM
    (fun j => hS.exists_isZeroFramedLongitudeWord K j) hz
  simp only [Nat.lt_succ_iff, Nat.add_le_add_iff_right]
  refine Iff.trans ?_ key
  exact forall₂_congr fun I j => forall_congr' fun hI => forall_congr' fun _ => hμ hI j

end Kontsevich
