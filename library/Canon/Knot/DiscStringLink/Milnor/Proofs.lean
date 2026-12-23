/-
Non-repeating Milnor invariants classify string links up to link homotopy: proof.
-/
import Canon.Knot.DiscStringLink.Milnor.Statements
import Canon.Lemmas.LinkHomotopy.Milnor.Classify

/-!
# The link-homotopy classification of string links: proof

Proof of `DiscStringLink.linkHomotopic_iff_milnorInvariant_eq`.
-/

open unitInterval

namespace DiscStringLink

-- the instance that the statement sees
attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

/-- Non-repeating Milnor invariants are well defined and classify string links up to link
homotopy.

Route: a string link is link-homotopic to a pure braid,
`LinkHomotopy.Config.exists_isMonotone_homotopic`.  An invariant has a value,
`LinkHomotopy.exists_isMilnorInvariant`, read from a word of a longitude,
`LinkHomotopy.isLongitudeWord_of_isParallel`.  Link-homotopic strings have the same longitude words
in the reduced free group of the other punctures, `LinkHomotopy.mk_deleteWord_eq_of_homotopic`,
hence the same invariants, `LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic`.  Milnor's theorem
that coefficients without repeated letters separate the reduced free group is
`ReducedFreeGroup.mk_eq_mk_iff`.  Conversely, forgetting a strand, links with the same words differ
by a loop of the last strand, `LinkHomotopy.homotopic_of_longitudeWords`, whose class is detected in
the reduced free group, `LinkHomotopy.loopConfigClass_eq_one_of_value`; hence
`LinkHomotopy.linkHomotopic_of_milnorInvariant_eq`.
Departures: colourings of the planes of a configuration by the reduced free group replace the
representation of the group of string links in automorphisms of reduced free groups.  Stallings'
theorem is not used: meridians generate modulo each term of the lower central series,
`LinkHomotopy.exists_inv_mul_mem_lowerCentralSeries_complement`, and values are unique by
invariance. -/
theorem linkHomotopic_iff_milnorInvariant_eq_proved {n : ℕ} (_hn : 1 ≤ n) (p : Fin n ↪ openDisc)
    (b : puncturedDisc fun i => (p i : ℂ)) (hb : ‖(b : ℂ)‖ = 1) (a : Fin n → C(I, ℂ))
    (ha : IsArcSystem (fun i => (p i : ℂ)) b a) :
    (∀ L : Fin n → ℝ → ℂ × ℝ, IsSmoothStringLink (fun i => (p i : ℂ)) L →
      ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup →
        ∃! μ : ℤ, IsMilnorInvariant (fun i => (p i : ℂ)) b a L J j μ) ∧
    ∀ L L' : Fin n → ℝ → ℂ × ℝ, IsSmoothStringLink (fun i => (p i : ℂ)) L →
      IsSmoothStringLink (fun i => (p i : ℂ)) L' →
      (LinkHomotopic (fun i => (p i : ℂ)) L L' ↔
        ∀ (J : List (Fin n)) (j : Fin n), J ≠ [] → (J ++ [j]).Nodup → ∀ μ μ' : ℤ,
          IsMilnorInvariant (fun i => (p i : ℂ)) b a L J j μ →
          IsMilnorInvariant (fun i => (p i : ℂ)) b a L' J j μ' → μ = μ') := by
  refine ⟨fun L hL J j hJ hnd => ?_, fun L L' hL hL' => ⟨fun h J j _ hnd μ μ' hμ hμ' =>
    LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic hb ha hL hL' h hnd hμ hμ',
    LinkHomotopy.linkHomotopic_of_milnorInvariant_eq hb ha hL hL'⟩⟩
  obtain ⟨μ, hμ⟩ := LinkHomotopy.exists_isMilnorInvariant b hb ha hL hJ j
  have hp : ∀ i, ‖(p i : ℂ)‖ < 1 := fun i =>
    mem_ball_zero_iff.1 (p i).2
  exact ⟨μ, hμ, fun μ' hμ' =>
    LinkHomotopy.isMilnorInvariant_eq_of_linkHomotopic hb ha hL hL
      ((LinkHomotopy.homotopic_ofSmooth_iff hL hL hp).1 (LinkHomotopy.Config.Homotopic.refl _))
      hnd hμ' hμ⟩

end DiscStringLink
