/-
Linear maps that are triangular for an acyclic relation between basis vectors.
-/
import Canon.Lemmas.FloerAnalysis.ALG.EnergyFiltration
import Mathlib.Data.Finsupp.Fintype
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

/-!
# Maps with an acyclic off-diagonal part

A map between two based free modules whose bases correspond by a bijection `e`, with entry `1` on
the diagonal and off-diagonal part without cycles, is an isomorphism, by the energy filtration
lemma with the sets of descendants as weights.  Over a finite ring its inverse keeps what it keeps,
so it keeps a filtration and a grading for which `e` respects the levels.

## Main results

* `FloerAnalysis.HS.supported_le_map_of_triangular`: triangular maps on the module of a lower set.
* `FloerAnalysis.HS.bijective_of_acyclic`: the triangular map is bijective.
* `FloerAnalysis.HS.mem_of_bijective`: its inverse respects corresponding submodules.
-/

namespace FloerAnalysis.HS

variable {R : Type*} [Ring R] {G G' : Type*}

/-- For an endomorphism of a free module that takes each basis vector to a multiple of it by a unit
plus smaller ones, the module of a lower set lies in its own image. -/
theorem supported_le_map_of_triangular {r : G → G → Prop} (hr : WellFounded r)
    {T : (G →₀ R) →ₗ[R] (G →₀ R)} (diag : ∀ x, IsUnit (T (Finsupp.single x 1) x))
    (lower : ∀ x y, y ≠ x → T (Finsupp.single x 1) y ≠ 0 → r y x) {s : Set G}
    (hs : ∀ x y, r y x → x ∈ s → y ∈ s) :
    Finsupp.supported R R s ≤ (Finsupp.supported R R s).map T := by
  conv_lhs => rw [Finsupp.supported_eq_span_single]
  rw [Submodule.span_le]
  rintro _ ⟨x, hx, rfl⟩
  induction x using hr.induction with
  | _ x ih =>
    obtain ⟨u, hu⟩ := diag x
    have hle : Finsupp.supported R R {y | r y x} ≤ (Finsupp.supported R R s).map T := by
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨y, hy, rfl⟩
      exact ih y hy (hs x y hy hx)
    have hmem : T (Finsupp.single x 1) - (u : R) • Finsupp.single x 1 ∈
        Finsupp.supported R R {y | r y x} := by
      rw [Finsupp.mem_supported']
      intro y hy
      rcases eq_or_ne y x with rfl | hne
      · simp [hu]
      · simpa [Finsupp.single_eq_of_ne hne] using by_contra fun h => hy (lower x y hne h)
    have h := sub_mem (Submodule.mem_map_of_mem (f := T)
      (Finsupp.single_mem_supported R (1 : R) hx)) (hle hmem)
    rw [sub_sub_cancel] at h
    simpa [smul_smul] using Submodule.smul_mem _ (↑u⁻¹ : R) h

variable [Finite G]

/-- A map whose entries relative to a bijection `e` of bases are `1` on the diagonal, and have no
cycle off it, is bijective. -/
theorem bijective_of_acyclic (e : G ≃ G') (F : (G →₀ R) →ₗ[R] (G' →₀ R))
    (diagonal : ∀ x, F (Finsupp.single x 1) (e x) = 1)
    (acyclic : ∀ x,
      ¬ Relation.TransGen (fun x y => x ≠ y ∧ F (Finsupp.single x 1) (e y) ≠ 0) x x) :
    Function.Bijective F := by
  have : Finite G' := Finite.of_equiv G e
  set r : G → G → Prop := fun x y => x ≠ y ∧ F (Finsupp.single x 1) (e y) ≠ 0
  refine EnergyFiltration.bijective_of_upperTriangular_of_finite
    (fun b : G' => {z | Relation.TransGen r (e.symm b) z}) e F fun x => ?_
  rw [Finsupp.mem_supported']
  intro b hb
  obtain ⟨y, rfl⟩ := e.surjective b
  rcases eq_or_ne x y with rfl | hne
  · simp [diagonal]
  · have hne' : e y ≠ e x := fun h => hne (e.injective h).symm
    rw [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne', sub_zero]
    by_contra h0
    apply hb
    have hxy : r x y := ⟨hne, h0⟩
    simp only [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ssubset_iff_subset_not_subset.2
      ⟨fun z hz => hz.head hxy, fun hsub => acyclic y (hsub (.single hxy))⟩

/-- If a bijective map of finitely generated free modules over a finite ring sends the submodule
`S` into the one corresponding to it under a bijection of bases, it sends it onto that one. -/
theorem mem_of_bijective [Finite R] (e : G ≃ G') (F : (G →₀ R) →ₗ[R] (G' →₀ R))
    (hF : Function.Bijective F) {S : Submodule R (G →₀ R)} {S' : Submodule R (G' →₀ R)}
    (hS : S' = S.map (Finsupp.domLCongr e : (G →₀ R) ≃ₗ[R] G' →₀ R).toLinearMap)
    (hFS : ∀ a ∈ S, F a ∈ S') {a : G →₀ R} (ha : F a ∈ S') : a ∈ S := by
  have : Finite G' := Finite.of_equiv G e
  have : Finite (G →₀ R) := Finite.of_equiv (G → R) Finsupp.equivFunOnFinite.symm
  have : Finite (G' →₀ R) := Finite.of_equiv (G' → R) Finsupp.equivFunOnFinite.symm
  have inj : Function.Injective fun s : S => (⟨F s, hFS s s.2⟩ : S') := fun s t h =>
    Subtype.ext (hF.1 (congr_arg Subtype.val h))
  obtain ⟨equiv⟩ : Nonempty (S ≃ S') :=
    ⟨((LinearEquiv.submoduleMap _ S).trans (LinearEquiv.ofEq _ _ hS.symm)).toEquiv⟩
  obtain ⟨s, hs⟩ := (inj.bijective_of_nat_card_le (Nat.card_congr equiv).ge).2 ⟨F a, ha⟩
  exact hF.1 (congr_arg Subtype.val hs) ▸ s.2

end FloerAnalysis.HS
