/-
Polygons inscribed in a curve that an isotopy of the annulus carries along.
-/
import Canon.Lemmas.AnnularIsotopy.AnnulusSegments
import Canon.Lemmas.AnnularIsotopy.LocalArc

/-!
# Inscribed polygons along an isotopy of the annulus

A smooth isotopy of the annulus that fixes the boundary carries along a curve that meets the
boundary transversally in the marked points.  Finitely many points of the curve are the vertices of
polygons that are embedded in the annulus at all times.

## Main results

* `ComparisonTheorems.AnnularIsotopy.exists_movingPolygon_annulus`: these vertices.
-/

open Set Filter Topology Metric Complex PlanarAlgebra
open scoped ContDiff

namespace ComparisonTheorems.AnnularIsotopy

/-- A map of a region with a differentiable left inverse has an injective derivative on convex parts
of the region. -/
theorem exists_injective_hasFDerivWithinAt {A C : Set ℂ} (hCA : C ⊆ A) (hC : Convex ℝ C)
    (hC' : (interior C).Nonempty) {f K : ℂ → ℂ} {p : ℂ} (hp : p ∈ C)
    (hf : DifferentiableWithinAt ℝ f C p) (hK : DifferentiableWithinAt ℝ K A (f p))
    (hfA : MapsTo f A A) (hinv : LeftInvOn K f A) :
    ∃ M : ℂ →L[ℝ] ℂ, HasFDerivWithinAt f M C p ∧ Function.Injective M := by
  refine ⟨fderivWithin ℝ f C p, hf.hasFDerivWithinAt, ?_⟩
  have h1 := hK.hasFDerivWithinAt.comp p hf.hasFDerivWithinAt fun q hq => hfA (hCA hq)
  have h2 : HasFDerivWithinAt (K ∘ f) (ContinuousLinearMap.id ℝ ℂ) C p :=
    (hasFDerivWithinAt_id p C).congr (fun q hq => hinv (hCA hq)) (hinv (hCA hp))
  have h3 := (uniqueDiffOn_convex hC hC' p hp).eq h1 h2
  exact Function.LeftInverse.injective (g := fderivWithin ℝ K A (f p)) fun v =>
    congrArg (fun M : ℂ →L[ℝ] ℂ => M v) h3

/-- **Inscribed polygons along an isotopy of the annulus.**  On a curve that meets the boundary of
the annulus transversally in the marked points there are finitely many vertices, among them given
points and the marked points, such that at all times of an isotopy that fixes the boundary the
segments between neighbours meet only in common vertices, stay in the annulus, and meet its boundary
only in their ends. -/
theorem exists_movingPolygon_annulus {j k : ℕ} {T : Set ℂ} (hTc : IsCompact T)
    (hTA : T ⊆ annulus j k)
    (hT : ∀ p ∈ T, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ annulus j k ∧ g q = 0)
    (hTf : T ∩ frontier (annulus j k) = annulusMarks j k)
    (hTm : ∀ p ∈ annulusMarks j k, ∃ g : ℂ → ℝ, ContDiff ℝ ∞ g ∧ fderiv ℝ g p 1 ≠ 0 ∧
      ∀ᶠ q in 𝓝 p, q ∈ T ↔ q ∈ annulus j k ∧ g q = 0) {H : ℝ → ℂ → ℂ}
    (hH : ContDiffOn ℝ ∞ (Function.uncurry H) (Icc 0 1 ×ˢ annulus j k))
    (hHb : ∀ t ∈ Icc (0 : ℝ) 1, BijOn (H t) (annulus j k) (annulus j k) ∧
      (∃ K, ContDiffOn ℝ ∞ K (annulus j k) ∧ LeftInvOn K (H t) (annulus j k)) ∧
      EqOn (H t) id (frontier (annulus j k))) {S : Set T} (hS : S.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∃ V : Set T, V.Finite ∧ S ⊆ V ∧ (∀ v : T, (v : ℂ) ∈ annulusMarks j k → v ∈ V) ∧
      (∀ v ∈ V, (v : ℂ) ∉ annulusMarks j k →
        ∃ u w, u ≠ w ∧ ∀ x, Adjacent V v x ↔ x = u ∨ x = w) ∧
      (∀ v : T, (v : ℂ) ∈ annulusMarks j k → ∃ u, ∀ x, Adjacent V v x ↔ x = u) ∧
      (∀ v w, Adjacent V v w →
        IsShortPiece (fun (t : Icc (0 : ℝ) 1) (p : T) => H t p) δ V v w) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ a b c d : T, Adjacent V a b → Adjacent V c d →
        ∀ x ∈ segment ℝ (H t a) (H t b), x ∈ segment ℝ (H t c) (H t d) →
          ({a, b} : Set T) = {c, d} ∨ ∃ v ∈ ({a, b} ∩ {c, d} : Set T), x = H t v) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b : T, Adjacent V a b → ∀ x ∈ segment ℝ (H t a) (H t b),
        x ∈ annulus j k ∧ (x ∈ frontier (annulus j k) → x = H t a ∨ x = H t b) := by
  have : CompactSpace T := isCompact_iff_compactSpace.1 hTc
  let h : Icc (0 : ℝ) 1 → T → ℂ := fun t p => H t p
  have hh : Continuous (Function.uncurry h) := by
    have h1 := hH.continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at h1
    exact h1.comp (f := fun x : Icc (0 : ℝ) 1 × T =>
      (⟨((x.1 : ℝ), (x.2 : ℂ)), x.1.2, hTA x.2.2⟩ : (Icc (0 : ℝ) 1 ×ˢ annulus j k : Set (ℝ × ℂ))))
      (by fun_prop)
  have hi : ∀ t, Function.Injective (h t) := fun t p q e =>
    Subtype.ext ((hHb t t.2).1.injOn (hTA p.2) (hTA q.2) e)
  have hA : ∀ t p, h t p ∈ annulus j k := fun t p => (hHb t t.2).1.mapsTo (hTA p.2)
  have hf : ∀ t p, h t p ∈ frontier (annulus j k) → h t p ∈ annulusMarks j k := by
    intro t p hp
    have h1 : H t (h t p) = H t p := (hHb t t.2).2.2 hp
    have h2 : h t p = p := (hHb t t.2).1.injOn (hA t p) (hTA p.2) h1
    rw [← hTf]
    exact ⟨h2 ▸ p.2, hp⟩
  have hT' : ∀ p ∈ T, p ∈ frontier (annulus j k) → p ∈ annulusMarks j k := fun p hp hpf =>
    hTf.subset ⟨hp, hpf⟩
  obtain ⟨ρ, hρ, hseg⟩ := exists_forall_segment_annulus hh hA hf
  have hE : {v : T | (v : ℂ) ∈ annulusMarks j k}.Finite :=
    (finite_annulusMarks j k).preimage Subtype.val_injective.injOn
  have hinner : ∀ p ∉ {v : T | (v : ℂ) ∈ annulusMarks j k},
      ∃ (γ : ℝ → T) (a b s : ℝ), IsArc γ a b ∧ s ∈ Ioo a b ∧ γ s = p := by
    intro p hp
    obtain ⟨g, hg, hg', hgT⟩ := hT p p.2
    refine exists_isArc_of_equation hg hg' p.2 hgT ?_
    rw [← mem_interior_iff_mem_nhds]
    by_contra h
    exact hp (hT' p p.2 ⟨subset_closure (hTA p.2), h⟩)
  have hend : ∀ p ∈ {v : T | (v : ℂ) ∈ annulusMarks j k},
      ∃ (γ : ℝ → T) (a b : ℝ), a < b ∧ IsEndArc γ a b ∧ γ a = p := by
    intro p hp
    obtain ⟨g, hg, hg', hgT⟩ := hTm p hp
    obtain ⟨L, hL, hLA⟩ := eventually_mem_annulus_iff hp
    refine exists_isEndArc_of_equation hg p.2 hgT (L := L) (fun v hv hLv => ?_) hLA
    have h3 : v.im = 0 := by
      rcases hL with rfl | rfl <;> simpa using hLv
    have h4 : v = v.re • (1 : ℂ) := by
      apply Complex.ext <;> simp [h3]
    rw [h4, map_smul, smul_eq_mul] at hv
    rw [h4, (mul_eq_zero.1 hv).resolve_right hg', zero_smul]
  have hloc : ∀ t₀ p₀, ∃ l : ℂ →L[ℝ] ℝ, ∃ W ∈ 𝓝 t₀, ∃ U ∈ 𝓝 p₀, ∀ t ∈ W,
      InjOn (fun q => l (h t q)) U := by
    intro t₀ p₀
    obtain ⟨g, hg, hg', hgT⟩ := hT p₀ p₀.2
    obtain ⟨r, hr, hc, hc', -⟩ := exists_ball_annulus (hTA p₀.2) (hT' p₀ p₀.2)
    obtain ⟨⟨hHm, -, -⟩, ⟨K, hK, hKi⟩, -⟩ := hHb t₀ t₀.2
    have hp₀ : (p₀ : ℂ) ∈ annulus j k ∩ ball (p₀ : ℂ) r := ⟨hTA p₀.2, mem_ball_self hr⟩
    have hHC : ContDiffOn ℝ 1 (Function.uncurry H) (Icc 0 1 ×ˢ (annulus j k ∩ ball (p₀ : ℂ) r)) :=
      (hH.mono (prod_mono_right inter_subset_left)).of_le (by simp)
    have hHd : DifferentiableWithinAt ℝ (H t₀) (annulus j k ∩ ball (p₀ : ℂ) r) p₀ := by
      have h3 := (hHC.differentiableOn one_ne_zero) (t₀, p₀) ⟨t₀.2, hp₀⟩
      exact h3.comp (p₀ : ℂ) (f := fun q : ℂ => ((t₀ : ℝ), q))
        (by fun_prop : DifferentiableWithinAt ℝ (fun q : ℂ => ((t₀ : ℝ), q)) _ _)
        fun q hq => ⟨t₀.2, hq⟩
    obtain ⟨M, hM, hMi⟩ := exists_injective_hasFDerivWithinAt inter_subset_left hc hc' hp₀ hHd
      ((hK.differentiableOn (by simp)) _ (hA t₀ p₀)) hHm hKi
    obtain ⟨l, ε, hε, hl⟩ := exists_functional_near hc hc' hHC t₀.2 hp₀ hM hMi (hg.of_le (by simp))
      hg'
    refine ⟨l, ball t₀ ε, ball_mem_nhds t₀ hε, {q | (q : ℂ) ∈ ball (p₀ : ℂ) r ∩ ball (p₀ : ℂ) ε ∧
      g q = 0}, ?_, fun t ht q hq q' hq' e => ?_⟩
    · filter_upwards [(continuous_subtype_val.tendsto p₀).eventually hgT,
        (continuous_subtype_val.tendsto p₀).eventually (ball_mem_nhds (p₀ : ℂ) hr),
        (continuous_subtype_val.tendsto p₀).eventually (ball_mem_nhds (p₀ : ℂ) hε)] with q h3 h4 h5
      exact ⟨⟨h4, h5⟩, (h3.1 q.2).2⟩
    · exact Subtype.ext (hl t t.2 ht q ⟨⟨hTA q.2, hq.1.1⟩, hq.1.2⟩ q' ⟨⟨hTA q'.2, hq'.1.1⟩, hq'.1.2⟩
        hq.2 hq'.2 e)
  obtain ⟨V, hV, hSV, hEV, h2, h1, hP, he⟩ := exists_movingPolygon hE hS hinner hend hh hi
    hloc (lt_min hδ hρ)
  refine ⟨V, hV, hSV, hEV, h2, h1, fun v w hvw => ?_, fun t ht => he ⟨t, ht⟩,
    fun t ht a b hab x hx => ?_⟩
  · obtain ⟨γ, a, b, hab, hγ, hv, hw, hγV, hs⟩ := hP v w hvw
    exact ⟨γ, a, b, hab, hγ, hv, hw, hγV, fun t x hx y hy =>
      (hs t x hx y hy).trans_le (min_le_left _ _)⟩
  · obtain ⟨γ, r, s, hrs, hγ, rfl, rfl, hγV, hs⟩ := hP a b hab
    exact hseg ⟨t, ht⟩ _ _ ((hs ⟨t, ht⟩ s ⟨hrs.le, le_rfl⟩ r ⟨le_rfl, hrs.le⟩).trans_le
      (min_le_right _ _)) x hx

end ComparisonTheorems.AnnularIsotopy
