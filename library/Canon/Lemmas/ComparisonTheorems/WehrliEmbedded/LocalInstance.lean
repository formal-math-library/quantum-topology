/-
The decorated cobordisms between two curves are a local theory.
-/
import Canon.Khovanov.Mutation.Embedded
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.LocalTheory
import Canon.Lemmas.Manifold.GermExtension

/-!
# The local theory of decorated cobordisms

The decorated cobordisms from a curve to another one in the solid cylinder may be changed at will
inside compact parts of the open cylinder, and their classes in Wehrli's category respect isotopies
and the sphere, the dot and the neck-cutting relation.  So they form a local theory on the open
cylinder, and what holds in every local theory holds for them.

## Main results

* `ComparisonTheorems.WehrliEmbedded.isSurfaceAt_of_isNeatSurface` and
  `ComparisonTheorems.WehrliEmbedded.exists_equation_of_isSurfaceAt`: inside the cylinder neat surfaces
  are smooth surfaces.
* `ComparisonTheorems.WehrliEmbedded.DecoratedCobordism.exists_change`: changing a surface inside.
* `ComparisonTheorems.WehrliEmbedded.localTheory O O'`: the local theory.
-/

open Set Metric Function Manifold Filter CategoryTheory BarNatan
open scoped ContDiff Topology

noncomputable section

namespace ComparisonTheorems.WehrliEmbedded

open BarNatan.CylinderCobordism BarNatan.EmbeddedCob3 FurtherNotions.AnnularCobordism

/-- At a point inside the cylinder a neat surface is a smooth surface. -/
theorem isSurfaceAt_of_isNeatSurface {C : Set (ℂ × ℝ)} (hC : IsNeatSurface C) {p : ℂ × ℝ}
    (hp : p ∈ C) (hp' : p ∈ interior solidCylinder) : IsSurfaceAt C p := by
  obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hC p hp
  refine ⟨U ∩ interior solidCylinder, g, hU.inter isOpen_interior, ⟨hpU, hp'⟩, hg.contDiffOn,
    fun q hq => ?_, fun h0 => ?_⟩
  · have h := Set.ext_iff.1 heq q
    simp only [mem_inter_iff, mem_ofPred_eq, hq.1, and_true, true_and, interior_subset hq.2] at h
    exact h
  · obtain ⟨v, -, hne⟩ := hv p hpU
    rw [h0] at hne
    exact hne rfl

/-- A smooth surface satisfies, at a point inside the cylinder, the condition of a neat surface. -/
theorem exists_equation_of_isSurfaceAt {F : Set (ℂ × ℝ)} {p : ℂ × ℝ} (hF : IsSurfaceAt F p)
    (hp : p ∈ interior solidCylinder) :
    ∃ (U : Set (ℂ × ℝ)) (g : ℂ × ℝ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiff ℝ ∞ g ∧
      (∀ q ∈ U, ∃ v, IsTangentToCylinder q v ∧ fderiv ℝ g q v ≠ 0) ∧
      F ∩ U = {q | q ∈ U ∧ q ∈ solidCylinder ∧ g q = 0} := by
  obtain ⟨U, f, hU, hpU, hf, hFU, hfp⟩ := hF
  obtain ⟨χ, hχ, -, hχ1, K, hK, hKU, hχ0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := p)) hU (singleton_subset_iff.2 hpU)
  rw [nhdsSet_singleton] at hχ1
  have hg : ContDiff ℝ ∞ fun q => χ q * f q := by
    rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q ∈ U
    · exact hχ.contDiffAt.mul (hf.contDiffAt (hU.mem_nhds hq))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hq (hKU h)] with x hx
      rw [hχ0 x hx, zero_mul]
  have hev : (fun q => χ q * f q) =ᶠ[𝓝 p] f := by
    filter_upwards [hχ1] with q hq
    rw [hq, one_mul]
  have hd : fderiv ℝ (fun q => χ q * f q) p ≠ 0 := by
    rwa [hev.fderiv_eq]
  obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun q => χ q * f q) p v ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  have hc : Continuous fun q => fderiv ℝ (fun q => χ q * f q) q v :=
    (hg.continuous_fderiv (by simp)).clm_apply continuous_const
  obtain ⟨V, hVs, hV, hpV⟩ := _root_.mem_nhds_iff.1 hχ1
  refine ⟨U ∩ V ∩ interior solidCylinder ∩ {q | fderiv ℝ (fun q => χ q * f q) q v ≠ 0},
    fun q => χ q * f q, ((hU.inter hV).inter isOpen_interior).inter
      (isOpen_ne_fun hc continuous_const), ⟨⟨⟨hpU, hpV⟩, hp⟩, hv⟩, hg,
    fun q hq => ⟨v, ?_, hq.2⟩, ?_⟩
  · have h := hq.1.2
    rw [interior_solidCylinder] at h
    exact ⟨fun h1 => absurd h1 (mem_ball_zero_iff.1 h.1).ne, fun h1 =>
      absurd h1 (not_or.2 ⟨h.2.1.ne', h.2.2.ne⟩)⟩
  · ext q
    have hq1 : q ∈ V → χ q = 1 := fun h => hVs h
    constructor
    · rintro ⟨hqF, hq⟩
      refine ⟨hq, interior_subset hq.1.2, ?_⟩
      show χ q * f q = 0
      rw [(hFU q hq.1.1.1).1 hqF, mul_zero]
    · rintro ⟨hq, -, h0⟩
      have h0' : χ q * f q = 0 := h0
      rw [hq1 hq.1.1.2, one_mul] at h0'
      exact ⟨(hFU q hq.1.1.1).2 h0', hq⟩

variable {P : Set ℂ}

/-- **Changing a decorated cobordism inside.**  A smooth surface that agrees with a decorated
cobordism outside a compact part of the open cylinder is a decorated cobordism between the same two
curves, with any finite set of dots inside. -/
theorem DecoratedCobordism.exists_change {O₁ O₂ : Set ℂ} (W : DecoratedCobordism P O₁ O₂)
    {F D K : Set (ℂ × ℝ)} (hF : IsClosed F)
    (hFs : ∀ p ∈ F, p ∈ interior solidCylinder → IsSurfaceAt F p) (hK : IsCompact K)
    (hKΩ : K ⊆ interior solidCylinder) (hFW : ∀ p ∉ K, p ∈ F ↔ p ∈ W.surface) (hD : D.Finite)
    (hDF : D ⊆ F ∩ interior solidCylinder) :
    ∃ W' : DecoratedCobordism P O₁ O₂, W'.surface = F ∧ W'.dots = D := by
  obtain ⟨h1, h2, hc, hsub, hneat, h0', h1', hw⟩ := W.isCobordism
  have hsub' : F ⊆ solidCylinder := fun p hp => by
    by_cases hpK : p ∈ K
    · exact interior_subset (hKΩ hpK)
    · exact hsub ((hFW p hpK).1 hp)
  have hout : ∀ {p : ℂ × ℝ}, ‖p.1‖ = 1 ∨ p.2 = 0 ∨ p.2 = 1 → p ∉ K := fun {p} hp hpK => by
    have h := hKΩ hpK
    rw [interior_solidCylinder] at h
    rcases hp with hp | hp | hp
    exacts [(mem_ball_zero_iff.1 h.1).ne hp, h.2.1.ne' hp, h.2.2.ne hp]
  refine ⟨⟨F, D, ⟨h1, h2, ?_, hsub', fun p hp => ?_, fun z => ?_, fun z => ?_, fun z t hz => ?_⟩,
    ?_, hD, hDF⟩, rfl, rfl⟩
  · exact isCompact_solidCylinder.of_isClosed_subset hF hsub'
  · by_cases hpΩ : p ∈ interior solidCylinder
    · exact exists_equation_of_isSurfaceAt (hFs p hp hpΩ) hpΩ
    · have hpK : p ∉ K := fun h => hpΩ (hKΩ h)
      obtain ⟨U, g, hU, hpU, hg, hv, heq⟩ := hneat p ((hFW p hpK).1 hp)
      refine ⟨U ∩ Kᶜ, g, hU.inter hK.isClosed.isOpen_compl, ⟨hpU, hpK⟩, hg,
        fun q hq => hv q hq.1, ?_⟩
      ext q
      have h := Set.ext_iff.1 heq q
      simp only [mem_inter_iff, mem_ofPred_eq, mem_compl_iff] at h ⊢
      constructor
      · rintro ⟨hq, hqU, hqK⟩
        exact ⟨⟨hqU, hqK⟩, (h.1 ⟨(hFW q hqK).1 hq, hqU⟩).2⟩
      · rintro ⟨⟨hqU, hqK⟩, hq⟩
        exact ⟨(hFW q hqK).2 (h.2 ⟨hqU, hq⟩).1, hqU, hqK⟩
  · exact (hFW _ (hout (Or.inr (Or.inl rfl)))).trans (h0' z)
  · exact (hFW _ (hout (Or.inr (Or.inr rfl)))).trans (h1' z)
  · exact (hFW _ (hout (Or.inl hz))).trans (hw z t hz)
  · obtain ⟨ε, hε, hv⟩ := W.isVertical
    obtain ⟨δ, hδ, hδK⟩ := hK.exists_forall_le' (f := fun p : ℂ × ℝ => min p.2 (1 - p.2))
      (by fun_prop) (a := 0) fun p hp => by
        have h := hKΩ hp
        rw [interior_solidCylinder] at h
        exact lt_min h.2.1 (sub_pos.2 h.2.2)
    have hlow : ∀ {z : ℂ} {t : ℝ}, t < min ε δ → (z, t) ∉ K := fun {z t} ht h =>
      absurd ((hδK _ h).trans (min_le_left _ _)) (not_le.2 (ht.trans_le (min_le_right _ _)))
    have hupp : ∀ {z : ℂ} {t : ℝ}, 1 - min ε δ < t → (z, t) ∉ K := fun {z t} ht h => by
      have h1 : δ ≤ 1 - t := (hδK _ h).trans (min_le_right _ _)
      linarith [min_le_right ε δ]
    refine ⟨min ε δ, lt_min hε hδ, fun z t => ⟨fun h h' => ?_, fun h h' => ?_⟩⟩
    · exact (hFW _ (hlow h')).trans (((hv z t).1 h (h'.trans_le (min_le_left _ _))).trans
        (hFW _ (hout (Or.inr (Or.inl rfl)))).symm)
    · exact (hFW _ (hupp h)).trans (((hv z t).2 (by linarith [min_le_left ε δ]) h').trans
        (hFW _ (hout (Or.inr (Or.inr rfl)))).symm)

/-- **The local theory of decorated cobordisms.**  Its surfaces are the decorated cobordisms from
the curve `O` to the curve `O'`, and its classes are the morphisms of Wehrli's category. -/
def localTheory (O O' : EmbeddedCobEll P) :
    LocalTheory (interior solidCylinder) (DecoratedCobordism P O.curve O'.curve) (O ⟶ O') where
  carrier := DecoratedCobordism.surface
  dots := DecoratedCobordism.dots
  cls := EmbeddedCobEll.homMk
  isOpen := isOpen_interior
  ext := DecoratedCobordism.ext
  isClosed W := W.isCobordism.2.2.1.isClosed
  isSurfaceAt W p hp hp' := isSurfaceAt_of_isNeatSurface W.isCobordism.2.2.2.2.1 hp hp'
  finite_dots := DecoratedCobordism.finite_dots
  dots_subset := DecoratedCobordism.dots_subset
  exists_change := DecoratedCobordism.exists_change
  cls_eq_of_isotopy {W W' Θ} hΘ hW hD := by
    refine EmbeddedCobEll.homMk_eq_of_isotopic ⟨Θ, hΘ.1.continuous.continuousOn, fun s _ => ⟨?_,
      fun p hp hp' => hΘ.eq_of_notMem s fun h => ?_⟩, fun p _ => hΘ.2.1 p, hW, hD⟩
    · have hm : ∀ p, Θ s p ∈ solidCylinder ↔ p ∈ solidCylinder := fun p => by
        by_cases hp : p ∈ interior solidCylinder
        · exact iff_of_true (interior_subset (hΘ.mapsTo s hp)) (interior_subset hp)
        · rw [hΘ.eq_of_notMem s hp]
      refine ⟨fun p hp => (hm p).2 hp, (hΘ.bijective s).1.injOn, fun q hq => ?_⟩
      obtain ⟨p, rfl⟩ := (hΘ.bijective s).2 q
      exact ⟨p, (hm p).1 hq, rfl⟩
    · rw [interior_solidCylinder] at h
      rcases hp' with h' | h' | h'
      exacts [(mem_ball_zero_iff.1 h.1).ne h', h.2.1.ne' h', h.2.2.ne h']
  cls_eq_add_of_neck {W W₁ W₂ e p q} he hp hq h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 :=
    EmbeddedCobEll.homMk_eq_add ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ hp
      hq ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩ ⟨h7, h8⟩ ⟨h9, h10⟩
  cls_eq_zero_of_sphere {W e} he h1 h2 :=
    EmbeddedCobEll.homMk_eq_zero ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩
      ⟨h1, h2⟩
  cls_eq_of_dottedSphere {W W' e p} he h1 h2 h3 h4 h5 h6 :=
    EmbeddedCobEll.homMk_eq_of_sphere
      ⟨he.contDiff, he.injective, he.bijective_fderiv, he.range_subset⟩ ⟨h1, h2⟩ ⟨h3, h4⟩ ⟨h5, h6⟩

end ComparisonTheorems.WehrliEmbedded
