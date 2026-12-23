/-
Cocycles supported in one level of a circle map that read the cocycles of a band around it.
-/
import Canon.Lemmas.Duality.CocycleExtension
import Canon.Lemmas.Duality.Oriented.EndPages

/-!
# The cocycle of a step

A cochain `x` that is a cocycle on a band of levels of a circle map is cut off at a level in the
band.  The coboundary of the cut-off cochain is a cocycle supported in that level; on a chain of the
band that joins two levels on either side it has the value of `x` on the end of the chain.

## Main results

* `AlgebraicTopology.exists_stepCocycle`.
-/

open Set

universe v w

noncomputable section

namespace AlgebraicTopology

variable {X : Type} [TopologicalSpace X] {R : Type w} [CommRing R] {A : Type v} [AddCommGroup A]
  [Module R A]

open Classical in
/-- **The cocycle of a step.**  For a cochain `x` which is a cocycle on a band of levels and a level
`c` in the band there is a cocycle of one degree more, supported in the level `c`, whose value on a
chain of the band that joins a level below `c` to a level above it is the value of `x` on the upper
end. -/
theorem exists_stepCocycle (f : C(X, Circle)) {a b c : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1)
    (hc : c ∈ Ioo a b) {k : ℕ} {x : singularCochain X A k}
    (hx : IsVanishingOn (singularCoboundary R X A k x) (levelBand f a b)) :
    ∃ ω : singularCochain X A (k + 1), singularCoboundary R X A (k + 1) ω = 0 ∧
      IsVanishingOn ω (f ⁻¹' {Circle.exp c})ᶜ ∧
      ∀ s ∈ Ioo a c, ∀ t ∈ Ioo c b, ∀ g ∈ singularChainsIn X (f ⁻¹' {Circle.exp s}) k,
        ∀ g' ∈ singularChainsIn X (f ⁻¹' {Circle.exp t}) k,
          ∀ w ∈ singularChainsIn X (levelBand f a b) (k + 1),
            singularChainBoundary X (k + 1) w = g' - g →
              Finsupp.linearCombination ℤ ω w = Finsupp.linearCombination ℤ x g' := by
  have hdis : Disjoint (levelBand f a c) (levelBand f c b) :=
    disjoint_levelBand (by linarith [Real.pi_gt_three]) f ha le_rfl hb
  -- the cochain cut off at the level `c`
  set ξ : singularCochain X A k := fun σ =>
    if SingularSimplex.toMap σ (stdSimplex.vertex 0) ∈ levelBand f c b then x σ else 0
  have hξ : IsVanishingOn ξ (levelBand f a c) := fun σ hσ =>
    if_neg (Set.disjoint_left.1 hdis (hσ _))
  have hξx : IsVanishingOn (ξ - x) (levelBand f c b) := fun σ hσ =>
    sub_eq_zero.2 (if_pos (hσ _))
  have hcb : levelBand f c b ⊆ levelBand f a b := levelBand_mono f hc.1.le le_rfl
  obtain ⟨ω, hω, hωC, hωξ⟩ := exists_singularCoboundary_eq_zero (R := R)
    (isOpen_levelBand f a b) (isClosed_singleton.preimage f.continuous)
    (fun y hy => ⟨c, hc, (mem_singleton_iff.1 hy).symm⟩)
    (φ := singularCoboundary R X A k ξ) (by
      rw [singularCoboundary_sq_apply]
      exact isVanishingOn_zero _ _) (fun σ hσ => by
      have hsub : range (SingularSimplex.toMap σ) ⊆ levelBand f a c ∪ levelBand f c b := by
        rintro _ ⟨t, rfl⟩
        obtain ⟨⟨s, hs, he⟩, hsC⟩ := hσ t
        rcases lt_trichotomy s c with h | rfl | h
        · exact Or.inl ⟨s, ⟨hs.1, h⟩, he⟩
        · exact (hsC he.symm).elim
        · exact Or.inr ⟨s, ⟨h, hs.2⟩, he⟩
      have : PreconnectedSpace (stdSimplex ℝ (Fin (k + 1 + 1))) :=
        Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1 + 1))).isPreconnected
      rcases (isPreconnected_range (SingularSimplex.toMap σ).continuous).subset_or_subset
        (isOpen_levelBand f a c) (isOpen_levelBand f c b) hdis hsub with h | h
      · exact hξ.singularCoboundary R σ fun t => h ⟨t, rfl⟩
      · have h₁ := (hξx.singularCoboundary R).add (hx.mono hcb) σ fun t => h ⟨t, rfl⟩
        rwa [map_sub, sub_add_cancel] at h₁)
  refine ⟨ω, hω, hωC, fun s hs t ht g hg g' hg' w hw hwd => ?_⟩
  have hlev : ∀ {u p q : ℝ}, u ∈ Ioo p q → f ⁻¹' {Circle.exp u} ⊆ levelBand f p q :=
    fun hu y hy => ⟨_, hu, (mem_singleton_iff.1 hy).symm⟩
  have h₀ := hωξ.linearCombination_eq_zero hw
  have h₁ := hξx.linearCombination_eq_zero (singularChainsIn_mono (hlev ht) k hg')
  rw [linearCombination_sub_cochain, sub_eq_zero] at h₀ h₁
  rw [h₀, linearCombination_singularCoboundary_eq, hwd, map_sub,
    hξ.linearCombination_eq_zero (singularChainsIn_mono (hlev hs) k hg), sub_zero, h₁]

end AlgebraicTopology

end
