/-
The tree part of the Kontsevich integral of a string link is its Milnor map
(Habegger–Masbaum), proved.
-/
import Canon.Kontsevich.MilnorMap.Statements
import Canon.Lemmas.Associator.Descent
import Canon.Lemmas.Kontsevich.Bracketed.FirstTree
import Canon.Lemmas.FurtherNotions.BracketedIntegral
import Canon.Lemmas.Tangle.Parenthesized

/-!
# The tree part of the Kontsevich integral and the Milnor map: proof

The proof of the Habegger–Masbaum theorem, for every string link and every rational associator.
-/

open Jacobi FurtherNotions FurtherNotions.BracketedIntegral

namespace Kontsevich

/-- **Habegger–Masbaum theorem** (the tree part of the Kontsevich integral of a string link is
its Milnor map), proved.

Route: Habegger and Masbaum add a strand to the string link and compare the integral of the larger
tangle with the action of the string link on the nilpotent quotients of the free group. Departure:
the strand is added to the diagrams, not to the string link, and the longitudes are compared in the
group of the string link itself, so that neither this action nor the theorem of Stallings is used.
A chord from a string to one more strand `*` below a diagram of the string link is a series of such
chords above it, modulo diagrams with a cycle or a component with two legs on `*`
(`FurtherNotions.BracketedIntegral.exists_isMarked`). The series are the values, at the meridians of the
bottom ends, of a representation of the group of the string link. A bottom meridian is the conjugate
of the top one by the longitude, so the two values differ, up to the degree `k + 1`, by the bracket
of `a_j` with the class `ℓ_j` of the longitude
(`FurtherNotions.BracketedIntegral.component_bottom`). Hence the trees of the integral begin with
`∑_j a_j ⊗ ℓ_j` in the degree `k`, and the logarithm begins with the same trees
(`FurtherNotions.BracketedIntegral.treeMap_component_log_diagramIntegral`).

The further parts: trees are `D_k(H)` (`FurtherNotions.BracketedIntegral.exists_linearEquiv_treeMap`);
the logarithm of the group-like integral is a series of connected diagrams
(`FurtherNotions.exists_connected_eq_component_log`); the Poincaré–Birkhoff–Witt isomorphism is
`Jacobi.Forest.strandSymm`; a rational associator comes from a complex one
(`Associator.exists_isDrinfeldAssociator_one_of_algebra`); longitudes have words
(`TangleB.IsStringLink.exists_isZeroFramedLongitudeWord`), which lie in the `k`-th term of the lower
central series exactly when the Milnor invariants of length at most `k` vanish
(`FurtherNotions.BracketedIntegral.mem_lowerCentralSeries_iff_isMilnorInvariant`). -/
theorem treeMap_log_stringLinkIntegral_proved {m k : ℕ} (_hm : 1 ≤ m) (hk : 1 ≤ k) {p : Fin m → ℝ}
    {T : TangleB m 0} (hT : T.IsStringLink p) :
    ∃ η : treeSpace ℚ m (k - 1) ≃ₗ[ℚ] FreeLieAlgebra.bracketKernelB ℚ (Fin m) k,
      (∀ x, (η x).1 = treeMap ℚ m x.1) ∧
      (∀ j, ∃ w, hT.IsZeroFramedLongitudeWord k j w) ∧
      ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k → hT.IsMilnorInvariant I j 0) ↔
        ∀ j w, hT.IsZeroFramedLongitudeWord k j w →
          w ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries (k - 1)) ∧
      (∃ φ, Associator.IsDrinfeldAssociator (1 : ℚ) φ) ∧
      ((∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k → hT.IsMilnorInvariant I j 0) →
        ∃ μ : FreeLieAlgebra.bracketKernelB ℚ (Fin m) k,
          (∀ w : Fin m → FreeGroup (Fin m), (∀ j, hT.IsZeroFramedLongitudeWord k j (w j)) →
            FreeGroup.milnorMap ℚ k w = μ) ∧
          ∀ {φ} (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit}
            (hb : b.length = m),
            (∀ n < k,
              treeReduction (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) n = 0) ∧
              treeReduction (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) k =
                Submodule.Quotient.mk (η.symm μ).1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  choose v hv using fun j => hT.exists_isZeroFramedLongitudeWord (k + 1) j
  obtain ⟨η, hη⟩ := exists_linearEquiv_treeMap ℚ m k
  have hψ := Associator.exists_isDrinfeldAssociator_one_of_algebra ℚ
  -- the Milnor invariants vanish exactly when all words lie in the lower central series
  have hlcs : (∀ (I : List (Fin m)) (j : Fin m), I ≠ [] → I.length + 1 ≤ k + 1 →
      hT.IsMilnorInvariant I j 0) ↔ ∀ j w, hT.IsZeroFramedLongitudeWord (k + 1) j w →
        w ∈ (⊤ : Subgroup (FreeGroup (Fin m))).lowerCentralSeries k := by
    simp only [Nat.add_le_add_iff_right]
    rw [forall_comm]
    exact forall_congr' fun j => ⟨fun h w hw => (mem_lowerCentralSeries_iff_isMilnorInvariant
      k.le_succ hw).2 h, fun h => (mem_lowerCentralSeries_iff_isMilnorInvariant k.le_succ
        (hv j)).1 (h _ (hv j))⟩
  refine ⟨η, hη, fun j => ⟨_, hv j⟩, hlcs, hψ, fun hμ => ?_⟩
  -- the terms of the logarithm for an associator, read with any words for the longitudes
  have key {φ} (hφ : Associator.IsDrinfeldAssociator (1 : ℚ) φ) {b : NonAssocWord Unit}
      (hb : b.length = m) {w : Fin m → FreeGroup (Fin m)}
      (hw : ∀ j, hT.IsZeroFramedLongitudeWord (k + 1) j (w j)) :
      (∀ n < k + 1, GradedCompletion.component _ n
          (GradedCompletion.log (bracketedIntegral hφ hT hb 0)) ∈
            TangleSpace.cyclePart ℚ _) ∧
        treeMap ℚ m ((Forest.strandSymm ℚ m).symm (GradedCompletion.component _ (k + 1)
          (GradedCompletion.log (bracketedIntegral hφ hT hb 0)))) =
            FreeGroup.milnorMap ℚ (k + 1) w := by
    obtain ⟨D, hD⟩ := exists_isStringLinkDiagram hT hb 0
    have e : bracketedIntegral hφ hT hb 0 = _ :=
      bracketedIntegral_eq_diagramIntegral hφ hT hb hD
    rw [e]
    exact treeMap_component_log_diagramIntegral hφ hT hD hk hw fun j => hlcs.1 hμ j _ (hw j)
  obtain ⟨ψ, hψ⟩ := hψ
  obtain ⟨c, hc⟩ := NonAssocWord.exists_length_eq m
  have hvμ := (key hψ hc hv).2 ▸ treeMap_mem_bracketKernelB_of_mem_degreePart
    (strandSymm_symm_mem_degreePart (GradedCompletion.component_mem _ _))
  refine ⟨⟨_, hvμ⟩, fun w hw => (key hψ hc hw).2.symm.trans (key hψ hc hv).2, fun {φ} hφ {b} hb =>
    ⟨fun n hn => treeReduction_eq_zero_iff.2 ((key hφ hb hv).1 n hn), ?_⟩⟩
  obtain ⟨x, -, hx, hxc, -⟩ := exists_connected_eq_component_log hφ hT hb 0 (k + 1)
  have hxμ := (key hφ hb hv).2
  rw [← hx, LinearEquiv.symm_apply_apply] at hxμ
  rw [treeReduction_eq_mkQ, Submodule.mkQ_apply, Submodule.Quotient.eq, ← hx,
    LinearEquiv.symm_apply_apply]
  refine mem_cyclePart_of_treeMap_eq_zero
    (sub_mem hxc (Submodule.span_mono ?_ (η.symm ⟨_, hvμ⟩).2)) ?_
  · rintro _ ⟨D, hD, -, rfl⟩
    exact ⟨D, hD.1, rfl⟩
  · rw [map_sub, hxμ, ← hη, LinearEquiv.apply_symm_apply, sub_self]

end Kontsevich
