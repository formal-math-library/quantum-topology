/-
A circle of a complete system replaced by a parallel, and systems made transverse.
-/
import Canon.Bridge.Proofs.Sutured.Moves.Slides.ShiftedArc
import Canon.Lemmas.Sutured.Slides.SystemTransport
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Parallels
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.SameRange

/-!
# Parallels in complete systems

A circle of a complete system may be pushed to a parallel in a band that misses the other circles:
an isotopy of the surface inside the band does it.  Almost every parallel is transverse to
finitely many given curves, so every complete system is joined to one that is transverse to the
circles of a capping, and each kills the other.

## Main results

* `Sutured.Slides.parallel_replace`: the replaced circle.
* `Sutured.Slides.Capping.exists_transverse`: the transverse system.
-/

open Set Topology Function Canon FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace Sutured.Slides

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
  {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] (d : X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F) (o : ManifoldOrientation (𝓡 2) F)

include o in
/-- A circle of a complete system replaced by a parallel in a band that misses the others gives
a system joined to the old one, and each of the two circles is killed by the other system. -/
theorem parallel_replace {m : ℕ} {δ : Fin m → Circle → X} (hδ : IsCompleteSystem δ) {k : Fin m}
    {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (hcore : (he.parallel 0).range = d '' range (δ k))
    (hdisj : ∀ l, l ≠ k → Disjoint (range e) (d '' range (δ l))) {r : ℝ} {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c)
    (hcr : d '' range c = (he.parallel r).range) :
    IsCompleteSystem (update δ k c) ∧ SystemsJoined δ (update δ k c) ∧
      IsKilledBy (fun l => range (δ l)) (range c) ∧
      IsKilledBy (fun l => range (update δ k c l)) (range (δ k)) := by
  obtain ⟨h, hh, hmove⟩ := exists_isIsotopicToIdIn_parallel o he.isOpen_range he Subset.rfl 0 r
  have hfix : ∀ x ∉ range e, h x = x := fun x hx => hh.apply_of_notMem hx
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh
  set A : ℝ → X ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ X := fun t => (d.trans (Φ t)).trans d.symm with hA
  have hsmooth : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (update δ k c l) := by
    intro l
    rcases eq_or_ne l k with rfl | hl
    · rwa [update_self]
    · rw [update_of_ne hl]
      exact hδ.isSmoothEmbedding l
  have hrange : ∀ l, range (update δ k c l) = A 1 '' range (δ l) := by
    intro l
    refine (show Injective (d : X → F) from d.injective).image_injective ?_
    rw [image_image]
    simp only [hA, Diffeomorph.coe_trans, comp_apply, Diffeomorph.apply_symm_apply]
    rcases eq_or_ne l k with rfl | hl
    · rw [update_self, hcr, ← image_image (Φ 1) d, ← hcore]
      unfold SimpleClosedCurve.range
      rw [← range_comp]
      exact congrArg range (funext fun t => (hmove t).symm)
    · rw [update_of_ne hl]
      exact image_congr fun x hx =>
        (hfix _ fun h' => disjoint_left.1 (hdisj l hl) h' (mem_image_of_mem d hx)).symm
  obtain ⟨hc', hstep, hk, hk'⟩ := hδ.isotoped A
    (d.symm.contMDiff.comp (hΦ.comp (contMDiff_fst.prodMk (d.contMDiff.comp contMDiff_snd))))
    (fun x => by simp [hA, hΦ0]) hsmooth hrange
  exact ⟨hc', hstep.systemsJoined, by simpa using hk k, hk' k⟩

namespace Capping

variable [T2Space X] {n : ℕ} {γ : Fin n → Circle → X} (C : Capping γ)

include o in
/-- **Transversality.**  A complete system is joined to one whose circles are transverse to the
circles of a capping, and the two systems kill each other's circles. -/
theorem exists_transverse {m : ℕ} {δ : Fin m → Circle → X} (hδ : IsCompleteSystem δ) :
    ∃ δ' : Fin m → Circle → X, IsCompleteSystem δ' ∧ SystemsJoined δ δ' ∧
      (∀ j, IsKilledBy (fun l => range (δ l)) (range (δ' j))) ∧
      (∀ j, IsKilledBy (fun l => range (δ' l)) (range (δ j))) ∧
      ∀ l j (z : SimpleClosedCurve (𝓡 2) F), z.range = d '' range (δ' j) →
        (C.core d l).IsTransverse z := by
  classical
  suffices key : ∀ s : Finset (Fin m), ∃ δ' : Fin m → Circle → X, IsCompleteSystem δ' ∧
      SystemsJoined δ δ' ∧ (∀ j, IsKilledBy (fun l => range (δ l)) (range (δ' j))) ∧
      (∀ j, IsKilledBy (fun l => range (δ' l)) (range (δ j))) ∧
      ∀ l, ∀ j ∈ s, ∀ z : SimpleClosedCurve (𝓡 2) F, z.range = d '' range (δ' j) →
        (C.core d l).IsTransverse z by
    obtain ⟨δ', h₁, h₂, h₃, h₄, h₅⟩ := key Finset.univ
    exact ⟨δ', h₁, h₂, h₃, h₄, fun l j => h₅ l j (Finset.mem_univ j)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨δ, hδ, .refl δ, isKilledBy_self _, isKilledBy_self _, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨δ', hδ', hj, hk, hk', ht⟩ := ih
    -- a band about the circle that misses the others
    set U := (⋃ l ∈ {l | l ≠ k}, d '' range (δ' l))ᶜ
    have hU : IsOpen U := ((toFinite _).isClosed_biUnion fun l _ => (((isCompact_range
      (hδ'.isSmoothEmbedding l).contMDiff.continuous).image d.contMDiff.continuous)).isClosed
      ).isOpen_compl
    obtain ⟨z, hz⟩ := exists_curve d (hδ'.isSmoothEmbedding k)
    obtain ⟨e, he, hez, heU⟩ := exists_annularBand_subset o hU (γ := z) fun y hy => by
      simp only [U, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
      intro l hl hyl
      rw [hz] at hy
      exact disjoint_left.1 ((disjoint_image_iff d.injective).2 (hδ'.disjoint hl)) hyl hy
    have hdisj : ∀ l, l ≠ k → Disjoint (range e) (d '' range (δ' l)) := fun l hl =>
      disjoint_left.2 fun y hy hy' => heU hy (mem_biUnion hl hy')
    obtain ⟨r, -, -, hr⟩ := he.exists_isTransverse_parallel (C.core d) zero_lt_one finite_empty
    obtain ⟨c, hc, hcr⟩ := exists_circle_of_curve d (he.parallel r)
    obtain ⟨hnew, hjoin, hkc, hkk⟩ :=
      parallel_replace d o hδ' he (by rw [hez, hz]) hdisj hc hcr
    refine ⟨update δ' k c, hnew, hj.trans hjoin, fun j => ?_, fun j => (hk' j).trans fun l => ?_,
      fun l j hjs w hw => ?_⟩
    · rcases eq_or_ne j k with rfl | hjk
      · rw [update_self]
        exact hkc.trans hk
      · rw [update_of_ne hjk]
        exact hk j
    · rcases eq_or_ne l k with rfl | hlk
      · exact hkk
      · have := isKilledBy_self (fun i => range (update δ' k c i)) l
        rwa [update_of_ne hlk] at this
    · rcases eq_or_ne j k with rfl | hjk
      · rw [update_self, hcr] at hw
        exact ((hr l).symm).of_range_eq rfl hw
      · rw [update_of_ne hjk] at hw
        exact ht l j ((Finset.mem_insert.1 hjs).resolve_left hjk) w hw

end Capping

end Sutured.Slides

end
