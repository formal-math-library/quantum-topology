/-
Walker's corrected count changes its sign with the orientation of the manifold.
-/
import Canon.Casson.Walker.CorrectedCount.Witnesses.GenusZero
import Canon.Lemmas.Casson.PolygonLoop
import Canon.Lemmas.Casson.ReversedMarking
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Walker.Frames.Symmetry

/-!
# The corrected count of the manifold with the opposite orientation

A marking of a Heegaard splitting becomes one for the opposite orientation of the manifold when the
chart is reflected, the basis of the punctured surface is listed in the reverse order, and the basis
of the first handlebody is replaced by the inverses.  This changes the signs of the intersection
number and of the correction terms.

## Main results

* `ComparisonTheorems.Walker.isCorrectedCount_neg_iff`
-/

open Casson Casson.IsCassonOrientation Matrix Set SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

/-- The corrected intersection number changes its sign when the basis of the punctured surface is
listed in the reverse order and the basis of the first free group is replaced by the inverses. -/
theorem IsCorrectedIntersection.rev {g : ℕ} {F Γ G₁ G₂ : Type*} [Group F] [Group Γ] [Group G₁]
    [Group G₂] [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₂ (3 * g - 3)]
    [HasTraceCharts Γ (6 * g - 6)] {c : FreeGroupBasis (Fin (2 * g)) F} {p : F →* Γ} {j₁ : Γ →* G₁}
    {j₂ : Γ →* G₂} {x₁ x₁' : FreeGroupBasis (Fin g) G₁} {x₂ : FreeGroupBasis (Fin g) G₂}
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {w : ℝ}
    (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w) (hx : ∀ i, x₁' i = (x₁ i)⁻¹) :
    IsCorrectedIntersection (c.reindex Fin.revPerm) p j₁ j₂ x₁' x₂ Φ (-w) := by
  rcases g.eq_zero_or_pos with rfl | hg
  · obtain ⟨_, _, _, _, _, _, _, _, hoS, -⟩ := id h
    have : Subsingleton Γ := hoS.1.1.subsingleton
    rw [isCorrectedIntersection_zero_iff.1 h, neg_zero]
    exact isCorrectedIntersection_zero_iff.2 rfl
  obtain ⟨o₁, o₂, oS, r₁, r₂, J, ho₁, ho₂, hoS, hr₁, hr₂, ht, hJ, rfl⟩ := h
  have ha : (fun i => p (evenTerms (c.reindex Fin.revPerm) i)) =
      (fun i => p (oddTerms c i)) ∘ Fin.rev :=
    funext fun i => congrArg p (congrFun (evenTerms_rev c) i)
  have hb : (fun i => p (oddTerms (c.reindex Fin.revPerm) i)) =
      (fun i => p (evenTerms c i)) ∘ Fin.rev :=
    funext fun i => congrArg p (congrFun (oddTerms_rev c) i)
  have h₁ := isPresentationOrientation_basisChange x₁ x₁' ho₁
  have hS := HeegaardSign.isSymplecticOrientation_rev (by omega) hoS
  rw [det_basisMatrix_inv hx] at h₁
  rw [← ha, ← hb] at hS
  obtain ⟨o₁', oS', ho₁', hoS', hn⟩ : ∃ o₁' oS',
      IsPresentationOrientation x₁' (fun i : Fin 0 => i.elim0) (MonoidHom.id _) o₁' ∧
      IsSymplecticOrientation (fun i => p (evenTerms (c.reindex Fin.revPerm) i))
        (fun i => p (oddTerms (c.reindex Fin.revPerm) i)) oS' ∧
      Manifold.intersectionNumber o₁' o₂ oS' r₁ r₂ =
        -Manifold.intersectionNumber o₁ o₂ oS r₁ r₂ := by
    rcases g.even_or_odd with hg | hg
    · exact ⟨o₁, -oS, h₁.1 (by simp [hg.neg_one_pow]), hS.2 hg,
        Manifold.intersectionNumber_neg_target _ _ _ _ _⟩
    · exact ⟨-o₁, oS, h₁.2 (by simp [hg.neg_one_pow]), hS.1 hg,
        Manifold.intersectionNumber_neg_left _ _ _ _ _⟩
  refine ⟨o₁', o₂, oS', r₁, r₂, fun χ => -J χ, ho₁', ho₂, hoS', hr₁, hr₂, ht,
    fun χ hχ => ⟨(hJ χ hχ).1, (hJ χ hχ).2.rev⟩, ?_⟩
  simp only [hn, finsum_neg_distrib]
  push_cast
  ring

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {g : ℕ} {W₁ W₂ : Set M}
  {hs : Manifold3.IsHeegaardSplitting g W₁ W₂} {v : ℝ}

/-- A value gives the opposite value for the opposite orientation. -/
theorem IsCorrectedCount.neg (h : IsCorrectedCount o hs v) : IsCorrectedCount (-o) hs (-v) := by
  obtain ⟨x₀, hx₀, ψ, hψ, ℓ, c, x₁, x₂, Φ, hm, hΦ, hw⟩ := h
  obtain ⟨s, hs₁, hs₂⟩ := exists_reflection
  obtain ⟨x₁', hx₁'⟩ := exists_basis_inv x₁
  have := hs.hasTraceCharts_fst hx₀.1
  have := hs.hasTraceCharts_snd hx₀.2
  have := hs.hasTraceCharts_inter hx₀
  have key : ∀ (P : Set M) (_ : P = puncturedSurface W₁ W₂ ψ) (hx : x₀ ∈ P) (hP : P ⊆ W₁ ∩ W₂),
      ∃ (ℓ' : C(Circle, ↥P)) (c' : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup ↥P ⟨x₀, hx⟩)),
        (∀ z, (ℓ' z : M) = boundaryLoop ψ z⁻¹) ∧
        FundamentalGroup.RepresentsLoop (FundamentalGroup.fromPath (polygonLoop c').symm) ℓ' ∧
        IsPositiveBasis c' x₁' x₂ (inclusionHom (hP.trans inter_subset_left) hx)
          (inclusionHom (hP.trans inter_subset_right) hx) ∧
        IsCorrectedIntersection c' (inclusionHom hP hx)
          (inclusionHom inter_subset_left hx₀) (inclusionHom inter_subset_right hx₀)
          x₁' x₂ Φ (Manifold3.firstHomologyOrder M * (-v)) := by
    rintro _ rfl hx hP
    refine ⟨ℓ.comp ⟨fun z => z⁻¹, continuous_inv⟩, c.reindex Fin.revPerm, fun z => hm.2.1 _, ?_,
      ?_, ?_⟩
    · rw [fromPath_symm_polygonLoop]
      exact (commutatorWord_rev c).symm ▸ hm.representsLoop_commutatorWord.inv fun z => rfl
    · have := isPositiveBasis_rev hx₁' hm.2.2.2
      exact this
    · rw [mul_neg]
      exact hw.rev hx₁'
  have hP := puncturedSurface_reflection (H₁ := W₁) (H₂ := W₂) (ψ := ψ) hs₁
  obtain ⟨ℓ', c', hℓ, hc, hpos, hw'⟩ := key _ hP (hP ▸ hψ) sdiff_subset
  exact ⟨x₀, hx₀, ψ ∘ s, hP ▸ hψ, ℓ', c', x₁', x₂, Φ, ⟨isDiscChart_reflection hs₁ hs₂ hm.1,
    fun z => (hℓ z).trans (boundaryLoop_reflection hs₁ z).symm, hc, hpos⟩, hΦ, hw'⟩

/-- **The invariant changes its sign with the orientation of the manifold.** -/
theorem isCorrectedCount_neg_iff : IsCorrectedCount (-o) hs (-v) ↔ IsCorrectedCount o hs v :=
  ⟨fun h => by simpa only [Manifold.Orientation.neg_neg, neg_neg] using h.neg, IsCorrectedCount.neg⟩

end ComparisonTheorems.Walker

end
