/-
Concordance of links is an equivalence relation, coarser than isotopy.
-/
import Canon.Knot.LinkConcordance
import Canon.Lemmas.Knot.ConcordanceRelation

/-!
# Concordance of links as a relation

A concordance of links is a family of concordances of the components whose annuli are pairwise
disjoint.  For the components the constructions are those of knots; here they are applied to
whole links, where the annuli have to stay disjoint.

## Main results

* `Checks.LinkConcordance.concordant_iff`: concordance through the components.
* `Checks.LinkConcordance.of_isotopic`: isotopic links are concordant.
* `Checks.LinkConcordance.equivalence`: concordance is an equivalence relation on the links with a
  given number of components.
-/

open Knot
open scoped Manifold ContDiff

namespace Checks.LinkConcordance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
  {L L' L'' : Link I M n}

/-- Two links are concordant exactly when their components are concordant by pairwise disjoint
annuli. -/
theorem concordant_iff : L.Concordant L' ↔ ∃ F : Fin n → ℝ × ℝ → M × ℝ,
    (∀ i, IsConcordance (L.component i) (L'.component i) (F i)) ∧
      ∀ i j p q, F i p = F j q → i = j := by
  constructor
  · rintro ⟨F, hs, hp, h0, h1, hm, hi, hd⟩
    exact ⟨F, fun i => ⟨hs i, hp i, h0 i, h1 i, hm i, fun s t u v h => (hi i i s t u v h).2, hd i⟩,
      fun i j p q h => (hi i j p.1 q.1 p.2 q.2 h).1⟩
  · rintro ⟨F, hF, hij⟩
    refine ⟨F, fun i => (hF i).1, fun i => (hF i).2.1, fun i => (hF i).2.2.1,
      fun i => (hF i).2.2.2.1, fun i => (hF i).2.2.2.2.1, fun i j s t u v h => ?_,
      fun i => (hF i).2.2.2.2.2.2⟩
    obtain rfl := hij i j _ _ h
    exact ⟨rfl, (hF i).2.2.2.2.2.1 s t u v h⟩

/-- Isotopic links are concordant, by the tracks of their components. -/
theorem of_isotopic (h : L.IsotopicB L') : L.Concordant L' := by
  obtain ⟨Φ, hΦ, rfl, rfl⟩ := h
  have hφ : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (3 * u - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  refine concordant_iff.2 ⟨fun i => Annulus.track (fun u => (Φ u).component i)
    fun u => Real.smoothTransition (3 * u - 1), fun i => isConcordance_track (hΦ i) hφ
      (ε := 1 / 3) (by norm_num) (fun u hu => Real.smoothTransition.zero_of_nonpos (by linarith))
      fun u hu => Real.smoothTransition.one_of_one_le (by linarith), ?_⟩
  rintro i j ⟨s, u⟩ ⟨t, v⟩ h
  obtain ⟨h1, rfl⟩ := Prod.mk.inj h
  exact ((Φ _).injective h1).1

/-- Concordance of links is symmetric: turn the annuli upside down. -/
theorem symm (h : L.Concordant L') : L'.Concordant L := by
  obtain ⟨F, hF, hij⟩ := concordant_iff.1 h
  refine concordant_iff.2 ⟨_, fun i => (hF i).symm, ?_⟩
  rintro i j ⟨s, u⟩ ⟨t, v⟩ h
  rw [Annulus.rescale_apply, Annulus.rescale_apply] at h
  exact hij i j _ _ (Prod.ext (Prod.mk.inj h).1 (by linarith [(Prod.mk.inj h).2]))

/-- Concordance of links is transitive: stack the annuli. -/
theorem trans (h : L.Concordant L') (h' : L'.Concordant L'') : L.Concordant L'' := by
  obtain ⟨F, hF, hij⟩ := concordant_iff.1 h
  obtain ⟨G, hG, hij'⟩ := concordant_iff.1 h'
  refine concordant_iff.2 ⟨_, fun i => (hF i).trans (hG i), ?_⟩
  have hlow (i : Fin n) (t u : ℝ) (hu : u < 1 / 2) :
      (Annulus.stack (F i) (G i) (t, u)).2 < 1 / 2 := by
    obtain ⟨-, -, ⟨ε, hε, h0⟩, -, hm, -⟩ := hF i
    exact Annulus.stack_snd_lt hε h0 hm hu
  have hhigh (i : Fin n) (t u : ℝ) (hu : 1 / 2 ≤ u) :
      1 / 2 ≤ (Annulus.stack (F i) (G i) (t, u)).2 := by
    obtain ⟨-, -, ⟨ε, hε, h0⟩, ⟨δ, hδ, h1⟩, hm, -⟩ := hG i
    exact Annulus.stack_snd_ge hε hδ h0 h1 hm hu
  rintro i j ⟨s, u⟩ ⟨t, v⟩ h
  have hsnd := congrArg Prod.snd h
  rcases lt_or_ge u (1 / 2) with hu | hu <;> rcases lt_or_ge v (1 / 2) with hv | hv
  · rw [Annulus.stack_of_lt _ _ (p := (s, u)) hu, Annulus.stack_of_lt _ _ (p := (t, v)) hv,
      Annulus.rescale_apply, Annulus.rescale_apply] at h
    exact hij i j _ _ (Prod.ext (Prod.mk.inj h).1 (by linarith [(Prod.mk.inj h).2]))
  · linarith [hlow i s u hu, hhigh j t v hv]
  · linarith [hlow j t v hv, hhigh i s u hu]
  · rw [Annulus.stack_of_le _ _ (p := (s, u)) hu, Annulus.stack_of_le _ _ (p := (t, v)) hv,
      Annulus.rescale_apply, Annulus.rescale_apply] at h
    exact hij' i j _ _ (Prod.ext (Prod.mk.inj h).1 (by linarith [(Prod.mk.inj h).2]))

/-- Concordance is an equivalence relation on the links with `n` components in a manifold. -/
theorem equivalence : Equivalence (Link.Concordant (I := I) (M := M) (n := n)) :=
  ⟨fun L => of_isotopic (Link.IsotopicB.refl L), symm, trans⟩

end Checks.LinkConcordance
