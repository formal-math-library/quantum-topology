import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Reductive

/-!
# The grading of the functions on the unipotent radical by the height

## Main results

* `HopfAlgebra.BorelTorus.exists_isPositiveGrading_height`
* `HopfAlgebra.BorelTorus.bijOn_degree`
-/

noncomputable section

universe u v

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [DecidableEq X] (P : BorelTorus k H X) [P.radical.IsHopfIdeal k]

/-- **The functions on the unipotent radical are graded by twice the height.** -/
theorem exists_isPositiveGrading_height (hH : IsReductive k H) : ∃ deg : X →+ ℤ,
    IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading ∧
      (∀ x ∈ P.positiveRoots, 0 < deg x ∧ 2 ∣ deg x) ∧
        ∀ x ∈ P.positiveRoots, deg x = 2 ↔ x ∈ P.simpleRoots := by
  obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH.exists_rootDecomposition P.torus_surjective fun _ hξ ↦
    IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus
      hH hξ
  obtain ⟨b, hb⟩ := F.exists_base_borel_eq
  let deg : X →+ ℤ := (R.toLinearMap.flip (∑ᶠ (i) (_ : b.IsPos i), R.coroot i)).toAddMonoidHom
  have hdeg (i) : deg (R.root i) = 2 * b.height i := b.toLinearMap_root_sum_posCoroot i
  have hpos : ∀ x ∈ P.positiveRoots, 0 < deg x ∧ 2 ∣ deg x := by
    rw [F.positiveRoots_eq hb]
    rintro _ ⟨i, hi, rfl⟩
    have hi : 0 < b.height i := hi
    rw [hdeg]
    exact ⟨by omega, Dvd.intro _ rfl⟩
  refine ⟨deg, P.isPositiveGrading_radical fun x hx ↦ P.degreeDerivations_eq_bot F hb
    fun i hi e ↦ ?_, hpos, fun x hx ↦ ⟨fun h ↦ ⟨hx, fun y hy z hz e ↦ ?_⟩, fun h ↦ ?_⟩⟩
  · subst e
    have hi : 0 < b.height i := hi
    rw [hdeg] at hx
    omega
  · have := hpos y hy
    have := hpos z hz
    rw [← e, map_add] at h
    omega
  · obtain ⟨i, hi, rfl⟩ := F.simpleRoots_eq hb ▸ h
    rw [hdeg, b.height_one_of_mem_support hi, mul_one]

/-- **The generators of the functions on the unipotent radical are the positive roots.** -/
theorem bijOn_degree (hH : IsReductive k H) {deg : X →+ ℤ}
    (hA : IsPositiveGrading deg (CharacterAction.conjugation P.isNormalised_radical).grading)
    {I : Type v} [Finite I]
    (G : Generators (k := k) (CharacterAction.conjugation P.isNormalised_radical).grading I) :
    Set.BijOn G.degree Set.univ P.positiveRoots := by
  obtain ⟨-, -, -, h₁, h₀⟩ := P.exists_isPositiveGrading_radical hH
  have hcard (x) := G.finrank_degreeDerivations hA x
  have hmem (i) : G.degree i ∈ P.positiveRoots := by_contra fun hi ↦ by
    have h := hcard (G.degree i)
    rw [h₀ _ hi, finrank_bot] at h
    have : Nonempty {j // G.degree j = G.degree i} := ⟨⟨i, rfl⟩⟩
    exact Nat.card_pos.ne h
  have hone {x} (hx : x ∈ P.positiveRoots) :=
    Nat.card_eq_one_iff_unique.1 ((hcard x).symm.trans (h₁ _ hx))
  refine ⟨fun i _ ↦ hmem i, fun i _ j _ hij ↦ ?_, fun x hx ↦ ?_⟩
  · have := (hone (hmem i)).1
    exact congrArg Subtype.val
      (Subsingleton.elim (⟨i, rfl⟩ : {j // G.degree j = G.degree i}) ⟨j, hij.symm⟩)
  · obtain ⟨⟨i, hi⟩⟩ := (hone hx).2
    exact ⟨i, trivial, hi⟩

end HopfAlgebra.BorelTorus
