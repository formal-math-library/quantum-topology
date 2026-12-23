/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.MullerPosition.EndZone
import Canon.Lemmas.Skein.Wall.ThinIsotopic
import Canon.Other.Proofs.Lemmas.Skein.TangleGeneralPosition.GeneralPosition

/-!
# Germs of tangles in general position over the surface

A germ of a tangle with transverse ends, vertical near them, is moved by diffeomorphisms of the
surface which depend quadratically on the height and fix a neighbourhood of the end points and
the boundary.  The cores are immersed, so the height moves where a shadow stands still, and two
different points over one point have different heights; hence almost all coefficients make the
shadows generic.

## Main results

* `Skein.KRel.IsTangleGerm.isTangleGermFamily_layerMap`: germs moved by layered diffeomorphisms.
* `Skein.KRel.IsTangleGerm.exists_thinIsotopic_genericShadows`: general position.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory
open Canon.Skein (layerMap contMDiff_layerMap injective_layerMap injective_mfderiv_layerMap
  heightPath heightPath_apply contDiff_heightPath surjective_heightPath_velocity
  surjective_heightPath_two surjective_heightPath_three exists_pushFamily parameterCurve
  IsPathTime null_setOf_singular null_setOf_tangent null_setOf_threefold exists_mem_notMem_of_null
  mfderivWithin_family_ne_zero)
open Canon (curveVelocity)

noncomputable section

namespace Skein.KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n m : ℕ} {X : Set S} {c : Fin n → ℝ × ℝ → S × ℝ}
  {a : Fin m → ℝ × ℝ → S × ℝ}

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A germ of a tangle composed with an injective immersion of the thickened surface which fixes
the points over the boundary and maps no other point over it is a germ of a tangle. -/
theorem IsTangleGerm.comp_injective (hg : IsTangleGerm (𝓡∂ 2) X c a) {Θ : S × ℝ → S × ℝ}
    (hΘ : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ Θ) (hinj : Injective Θ)
    (hd : ∀ z, Injective (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) Θ z))
    (hb : ∀ z : S × ℝ, (Θ z).1 ∈ (𝓡∂ 2).boundary S ↔ z.1 ∈ (𝓡∂ 2).boundary S)
    (hfix : ∀ z : S × ℝ, z.1 ∈ (𝓡∂ 2).boundary S → Θ z = z) :
    IsTangleGerm (𝓡∂ 2) X (fun i q => Θ (c i q)) fun j q => Θ (a j q) := by
  have hbd : ∀ z : S × ℝ, Θ z ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) ↔
      z ∈ ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)).boundary (S × ℝ) := fun z => by
    rw [TangleStack.mem_boundary_prod_real_iff, TangleStack.mem_boundary_prod_real_iff, hb]
  have hend : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ), ∀ s, Θ (a j (t, s)) = a j (t, s) := by
    intro j t ht s
    have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact hfix _ (TangleStack.mem_boundary_prod_real_iff.1 ((hg.mem_boundary_iff j t ht' s).2 ht))
  obtain ⟨g1, g2, g3, g4, g5⟩ := hg.closed
  refine ⟨⟨fun i => hΘ.comp (g1 i), fun i s t => congrArg Θ (g2 i s t), fun i s => ?_,
    fun i i' s s' h => g4 i i' s s' (hinj h), fun i s => ?_⟩,
    fun j => hΘ.comp_contMDiffOn (hg.contMDiffOn j), fun j t ht => ?_,
    fun j j' t ht t' ht' h => hg.arc_injective j j' t ht t' ht' (hinj h),
    fun i s j t ht h => hg.closed_ne_arc i s j t ht (hinj h),
    fun j t ht s => (hbd _).trans (hg.mem_boundary_iff j t ht s), fun j t ht s => ?_,
    fun j t ht => ?_, fun j j' t ht t' ht' => ?_⟩
  · show Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Θ ∘ c i) (s, 0))
    rw [mfderiv_comp (s, 0) (hΘ.mdifferentiableAt (by simp)) ((g1 i).mdifferentiableAt (by simp))]
    exact (hd _).comp (g3 i s)
  · exact ((ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h =>
      (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 (g5 i s) ((hbd _).1 h))
  · have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (t, 0) :=
      (((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ) (t, 0)
        ⟨ht, mem_univ _⟩).uniqueMDiffWithinAt
    rw [show (fun q => Θ (a j q)) = Θ ∘ a j from rfl,
      mfderiv_comp_mfderivWithin (t, 0) (hΘ.mdifferentiableAt (by simp))
        ((hg.contMDiffOn j (t, 0) ⟨ht, mem_univ _⟩).mdifferentiableWithinAt (by simp)) hu]
    exact (hd _).comp (hg.injective_mfderivWithin j t ht)
  · rw [hend j t ht s, hend j t ht 0]
    exact hg.end_vertical j t ht s
  · rw [show (fun s => (Θ (a j (t, s))).2) = fun s => (a j (t, s)).2 from
      funext fun s => by rw [hend j t ht s]]
    exact hg.end_upward j t ht
  · rw [hend j t ht 0, hend j' t' ht' 0]
    exact hg.end_height j j' t ht t' ht'

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The family of germs of tangles obtained by diffeomorphisms of the surface which depend on
the height and fix the boundary. -/
theorem IsTangleGerm.isTangleGermFamily_layerMap (hg : IsTangleGerm (𝓡∂ 2) X c a) {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {Φ : P → S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S}
    (hΦ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : P × S => Φ p.1 p.2) {ρ : ℝ → P}
    (hρ : ContDiff ℝ ∞ ρ) (hfix : ∀ v, ∀ x ∈ (𝓡∂ 2).boundary S, Φ v x = x) :
    IsTangleGermFamily (𝓡∂ 2) X (fun u i q => layerMap Φ (fun h => u • ρ h) (c i q))
      fun u j q => layerMap Φ (fun h => u • ρ h) (a j q) := by
  have hjoint : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      fun p : ℝ × S × ℝ => layerMap Φ (fun h => p.1 • ρ h) p.2 :=
    (hΦ.comp ((((contDiff_fst.smul (hρ.comp contDiff_snd)).contMDiff (n := ∞)).comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  refine ⟨fun i => hjoint.comp (contDiff_fst.contMDiff.prodMk
      ((hg.closed.1 i).comp contDiff_snd.contMDiff)),
    fun j => hjoint.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hg.contMDiffOn j).comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2)),
    fun u _ => hg.comp_injective (contMDiff_layerMap hΦ (hρ.const_smul u)) injective_layerMap
      (injective_mfderiv_layerMap hΦ (hρ.const_smul u)) (fun z => ?_) fun z hz => ?_⟩
  · refine ⟨fun h => ?_, fun h => by rw [layerMap, hfix _ _ h]; exact h⟩
    have e : Φ (u • ρ z.2) z.1 = z.1 := (Φ (u • ρ z.2)).injective (hfix _ _ h)
    simpa [layerMap, e] using h
  · exact Prod.ext (hfix _ _ hz) rfl

variable [T2Space S] [SigmaCompactSpace S]

/-- **General position.**  A germ of a tangle which is vertical near the ends of its arcs and
whose shadows leave the boundary transversally along different rays has thin bands isotopic to
those of a germ with the same properties whose shadows are generic. -/
theorem IsTangleGerm.exists_thinIsotopic_genericShadows (hg : IsTangleGerm (𝓡∂ 2) X c a)
    (ht : IsTransverseEnds a) {w : ℝ} (hw : 0 < w)
    (hvert : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w ∨ 1 - w ≤ t → ∀ s,
      a j (t, s) = ((a j (t, 0)).1, (a j (t, 0)).2 + s)) (L : Type*) :
    ∃ (c' : Fin n → ℝ × ℝ → S × ℝ) (a' : Fin m → ℝ × ℝ → S × ℝ) (w' : ℝ),
      IsTangleGerm (𝓡∂ 2) X c' a' ∧ 0 < w' ∧ w' ≤ 1 / 4 ∧
      (∀ j, ∀ t ∈ Icc (0 : ℝ) 1, t ≤ w' ∨ 1 - w' ≤ t → ∀ s,
        a' j (t, s) = ((a' j (t, 0)).1, (a' j (t, 0)).2 + s)) ∧
      IsTransverseEnds a' ∧ IsGenericShadows c' a' ∧ ThinIsotopic (𝓡∂ 2) X L c c' a a' := by
  classical
  obtain ⟨Z, hZc, hZn, hZloop, hZimm, hZinj⟩ := hg.exists_endZone ht
  -- over the zone and the boundary there are only pieces of arcs over the zone
  set Z' : Set S := Z ∪ (𝓡∂ 2).boundary S with hZ'
  have hZ'c : IsClosed Z' := hZc.union (ModelWithCorners.isClosed_boundary (n := ∞) (by simp))
  have hbdry : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      coreShadow c a k s ∈ (𝓡∂ 2).boundary S →
        ∃ j b, k = Sum.inr j ∧ s = fromEnd b 0 := fun k s hs hb =>
    (mem_innerDom_or_exists hs).resolve_left fun h => hg.notMem_boundary_of_mem_innerDom h hb
  have hZmem : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, coreShadow c a k s ∈ Z' →
      ∃ j, k = Sum.inr j ∧ coreShadow c a k s ∈ Z := by
    intro k s hs hmem
    rcases hmem with h | h
    · cases k with
      | inl i => exact absurd h (hZloop i s)
      | inr j => exact ⟨j, rfl, h⟩
    · obtain ⟨j, b, rfl, rfl⟩ := hbdry k s hs h
      exact ⟨j, rfl, mem_of_mem_nhds (hZn j b)⟩
  -- a bound for the heights and the compact set of the shadows
  set K : Set S := ⋃ k : Fin n ⊕ Fin m, coreShadow c a k '' Icc 0 1 with hK
  have hIcc : ∀ k : Fin n ⊕ Fin m, Icc (0 : ℝ) 1 ⊆ coreDom (n := n) (m := m) k := fun k => by
    cases k with
    | inl i => exact subset_univ _
    | inr j => exact subset_rfl
  have hKc : IsCompact K := isCompact_iUnion fun k => isCompact_Icc.image_of_continuousOn
    ((hg.contMDiffOn_coreShadow k).continuousOn.mono (hIcc k))
  obtain ⟨B, hB⟩ := (isCompact_iUnion fun k : Fin n ⊕ Fin m =>
    isCompact_Icc.image_of_continuousOn
      ((hg.contDiffOn_coreHeight k).continuousOn.mono (hIcc k))).isBounded.exists_norm_le
  have hred : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, ∃ s₀ ∈ Icc (0 : ℝ) 1,
      core c a k s = core c a k s₀ := fun k s hs => by
    obtain ⟨s₀, hs₀, h⟩ := exists_mem_Icc_sameParam (n := n) (m := m) k hs
    exact ⟨s₀, hs₀, h.core_eq hg⟩
  have hmemK : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, coreShadow c a k s ∈ K := fun k s hs => by
    obtain ⟨s₀, hs₀, e⟩ := hred k s hs
    exact mem_iUnion.2 ⟨k, s₀, hs₀, (congrArg Prod.fst e).symm⟩
  have hheight : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, |(core c a k s).2| ≤ B := fun k s hs => by
    obtain ⟨s₀, hs₀, e⟩ := hred k s hs
    rw [e, ← Real.norm_eq_abs]
    exact hB _ (mem_iUnion.2 ⟨k, s₀, hs₀, rfl⟩)
  -- diffeomorphisms that fix the zone and move the other shadows in every direction
  obtain ⟨N, Ψ, hΨ, hΨ0, hΨZ, hΨs⟩ := exists_pushFamily (I := 𝓡∂ 2) (by simp) hKc hZ'c
    fun x hx hb => by
      have hb' : x ∈ (𝓡∂ 2).boundary S :=
        not_not.1 fun h => hb (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2 h)
      obtain ⟨k, s, hs, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨j, b, rfl, rfl⟩ := hbdry k s (hIcc k hs) hb'
      exact interior_mono subset_union_left (mem_interior_iff_mem_nhds.2 (hZn j b))
  obtain ⟨O, hOsub, hO, hO0⟩ := mem_nhds_iff.1 hΨs
  set A : Fin n ⊕ Fin m → ℝ → ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ)) →L[ℝ] (Fin N → ℂ) :=
    fun k t => heightPath ((core c a k t).2) with hA
  set q : Fin n ⊕ Fin m → ℝ × (Fin N → ℂ) → S :=
    fun k r => Ψ r.2 (coreShadow c a k r.1) with hq
  set J : Fin n ⊕ Fin m → Set ℝ := fun k => innerDom k ∩ coreShadow c a k ⁻¹' Z'ᶜ with hJ
  have hJo : ∀ k, IsOpen (J k) := fun k =>
    ((hg.contMDiffOn_coreShadow k).continuousOn.mono (innerDom_subset k)).isOpen_inter_preimage
      (isOpen_innerDom k) hZ'c.isOpen_compl
  have hJsub : ∀ k, J k ⊆ coreDom (n := n) (m := m) k := fun k t h => innerDom_subset k h.1
  have hAs : ∀ k, ContDiffOn ℝ ∞ (A k) (J k) := fun k =>
    contDiff_heightPath.comp_contDiffOn ((hg.contDiffOn_coreHeight k).mono (hJsub k))
  have hqs : ∀ k, ContMDiffOn 𝓘(ℝ, ℝ × (Fin N → ℂ)) (𝓡∂ 2) ∞ (q k) (J k ×ˢ O) := fun k =>
    hΨ.comp_contMDiffOn (contDiff_snd.contMDiff.contMDiffOn.prodMk
      (((hg.contMDiffOn_coreShadow k).mono (hJsub k)).comp contDiff_fst.contMDiff.contMDiffOn
        fun r hr => hr.1))
  have hsub : ∀ k, ∀ t ∈ J k, ∀ v ∈ O,
      Surjective (mfderiv 𝓘(ℝ, Fin N → ℂ) (𝓡∂ 2) (fun v => q k (t, v)) v) := fun k t htJ v hv =>
    hOsub hv _ (hmemK k t (hJsub k htJ)) htJ.2
  -- small coefficients outside the three null sets
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO 0 hO0
  set Bd : ℝ := 1 + |B| + |B| ^ 2 with hBd
  have hBd0 : 0 < Bd := by positivity
  borelize ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ))
  set μ : Measure ((Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ)) := Measure.addHaar
  obtain ⟨θ, hθ, hgen⟩ := exists_mem_notMem_of_null μ
    (Metric.isOpen_ball (x := (0 : (Fin N → ℂ) × (Fin N → ℂ) × (Fin N → ℂ))) (ε := ε / Bd))
    ⟨0, Metric.mem_ball_self (by positivity)⟩
    (measure_union_null (null_setOf_singular hJo hO hAs hqs hsub μ (by simp))
      (measure_union_null (null_setOf_tangent hJo hO hAs hqs hsub μ (by simp))
        (null_setOf_threefold hJo hO hAs hqs hsub μ (by simp))))
  simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_and] at hgen
  obtain ⟨hsing, htan, htri⟩ := hgen
  have hpath : ∀ k, ∀ t ∈ J k, IsPathTime A J O θ k t := fun k t htJ => by
    refine ⟨htJ, hεO (mem_ball_zero_iff.2 ?_)⟩
    rw [mem_ball_zero_iff, lt_div_iff₀ hBd0] at hθ
    have h1 : ‖θ.1‖ ≤ ‖θ‖ := norm_fst_le θ
    have h2 : ‖θ.2.1‖ ≤ ‖θ‖ := (norm_fst_le θ.2).trans (norm_snd_le θ)
    have h3 : ‖θ.2.2‖ ≤ ‖θ‖ := (norm_snd_le θ.2).trans (norm_snd_le θ)
    have hh : |(core c a k t).2| ≤ |B| := (hheight k t (hJsub k htJ)).trans (le_abs_self B)
    show ‖heightPath ((core c a k t).2) θ‖ < ε
    rw [heightPath_apply]
    refine (norm_add₃_le).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
    calc ‖θ.1‖ + |(core c a k t).2| * ‖θ.2.1‖ + |(core c a k t).2| ^ 2 * ‖θ.2.2‖
        ≤ ‖θ‖ + |B| * ‖θ‖ + |B| ^ 2 * ‖θ‖ := by gcongr
      _ = ‖θ‖ * Bd := by rw [hBd]; ring
      _ < ε := hθ
  -- the moved germ
  set ρ : ℝ → Fin N → ℂ := fun h => heightPath h θ with hρdef
  have hρ : ContDiff ℝ ∞ ρ := contDiff_heightPath.clm_apply contDiff_const
  have hΨb : ∀ v, ∀ x ∈ (𝓡∂ 2).boundary S, Ψ v x = x := fun v x hx => hΨZ v x (Or.inr hx)
  have hfam := hg.isTangleGermFamily_layerMap hΨ hρ hΨb
  set c' : Fin n → ℝ × ℝ → S × ℝ := fun i q => layerMap Ψ ρ (c i q) with hc'
  set a' : Fin m → ℝ × ℝ → S × ℝ := fun j q => layerMap Ψ ρ (a j q) with ha'
  have hg' : IsTangleGerm (𝓡∂ 2) X c' a' := by
    have h := hfam.2.2 1 ⟨zero_le_one, le_rfl⟩
    simpa only [one_smul] using h
  have hshadow : ∀ k, coreShadow c' a' k = parameterCurve q A θ k := fun k => funext fun t => by
    cases k <;> rfl
  -- a point over the zone stays
  have hstay : ∀ z : S × ℝ, z.1 ∈ Z' → layerMap Ψ ρ z = z := fun z hz =>
    Prod.ext (hΨZ _ _ hz) rfl
  have hzero : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, coreShadow c a k s ∈ Z' →
      coreShadow c' a' k s = coreShadow c a k s := fun k s _ hmem => by
    rw [hshadow]
    exact hΨZ _ _ hmem
  -- double points lie off the zone and their heights differ
  have hfix : ∀ k k', ∀ s ∈ innerDom k, ∀ s' ∈ innerDom k',
      coreShadow c' a' k s = coreShadow c' a' k' s' → ¬SameParam k k' s s' →
        s ∈ J k ∧ (core c a k s).2 ≠ (core c a k' s').2 := by
    intro k k' s hs s' hs' he hne
    rw [hshadow, hshadow] at he
    have he' : Ψ (ρ (core c a k s).2) (coreShadow c a k s) =
        Ψ (ρ (core c a k' s').2) (coreShadow c a k' s') := he
    refine ⟨⟨hs, fun hZs => ?_⟩, fun h => hne (hg.sameParam_of_core_eq (innerDom_subset k hs)
      (innerDom_subset k' hs') ?_)⟩
    · rw [hΨZ _ _ hZs] at he'
      have he'' : coreShadow c a k s = coreShadow c a k' s' :=
        (Ψ (ρ (core c a k' s').2)).injective ((hΨZ _ _ hZs).trans he')
      obtain ⟨j, rfl, hjZ⟩ := hZmem k s (innerDom_subset k hs) hZs
      obtain ⟨j', rfl, -⟩ := hZmem k' s' (innerDom_subset k' hs') (he'' ▸ hZs)
      rcases hZinj j j' s (innerDom_subset _ hs) s' (innerDom_subset _ hs') hjZ he'' with
        ⟨rfl, rfl⟩ | ⟨h0, -⟩
      · exact hne SameParam.rfl
      · rcases h0 with rfl | rfl
        · exact lt_irrefl _ hs.1
        · exact lt_irrefl _ hs.2
    · rw [h] at he'
      exact Prod.ext ((Ψ _).injective he') h
  have hderiv : ∀ k, ∀ s ∈ J k,
      shadowDeriv c' a' k s = curveVelocity (𝓡∂ 2) (parameterCurve q A θ k) s := fun k s hs => by
    rw [shadowDeriv, hshadow, mfderivWithin_of_mem_nhds
      (mem_of_superset ((hJo k).mem_nhds hs) (hJsub k))]
    rfl
  -- the shadows are immersed
  have himm : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, shadowDeriv c' a' k s ≠ 0 := by
    intro k s hs
    have hh : DifferentiableWithinAt ℝ (fun s => (core c a k s).2)
        (coreDom (n := n) (m := m) k) s :=
      (hg.contDiffOn_coreHeight k).differentiableOn (by simp) s hs
    have hd : HasDerivWithinAt (fun u => ρ (core c a k u).2)
        (derivWithin (fun u => (core c a k u).2) (coreDom (n := n) (m := m) k) s •
          deriv ρ (core c a k s).2) (coreDom (n := n) (m := m) k) s :=
      (hρ.differentiable (by simp) _).hasDerivAt.scomp_hasDerivWithinAt s hh.hasDerivWithinAt
    have hkey : mfderiv 𝓘(ℝ, Fin N → ℂ) (𝓡∂ 2) (fun u => Ψ u (coreShadow c a k s))
        (ρ (core c a k s).2)
        (derivWithin (fun u => ρ (core c a k u).2) (coreDom (n := n) (m := m) k) s) = 0 →
        shadowDeriv c a k s ≠ 0 → shadowDeriv c' a' k s ≠ 0 := fun h0 hne => by
      rw [shadowDeriv, hshadow]
      exact mfderivWithin_family_ne_zero (v := fun u => ρ (core c a k u).2)
        (x := coreShadow c a k) hΨ (uniqueDiffOn_coreDom k s hs) hd.differentiableWithinAt
        ((hg.contMDiffOn_coreShadow k s hs).mdifferentiableWithinAt (by simp)) h0 hne
    by_cases hZs : coreShadow c a k s ∈ Z'
    · obtain ⟨j, rfl, hjZ⟩ := hZmem k s hs hZs
      refine hkey ?_ (hZimm j s hs hjZ)
      rw [show (fun u => Ψ u (coreShadow c a (Sum.inr j) s)) =
        fun _ => coreShadow c a (Sum.inr j) s from funext fun u => hΨZ u _ hZs, mfderiv_const]
      rfl
    · have hsJ : s ∈ J k := by
        refine ⟨(mem_innerDom_or_exists hs).resolve_right ?_, hZs⟩
        rintro ⟨j, b, rfl, rfl⟩
        exact hZs (Or.inl (mem_of_mem_nhds (hZn j b)))
      by_cases h1 : derivWithin (fun u => (core c a k u).2) (coreDom (n := n) (m := m) k) s = 0
      · refine hkey ?_ fun h0 => hg.deriv_coreHeight_ne_zero hs h0 h1
        have h2 := hd.derivWithin (uniqueDiffOn_coreDom k s hs)
        rw [h1, zero_smul] at h2
        exact (congrArg _ h2).trans (map_zero _)
      · rw [hderiv k s hsJ]
        have hnh : coreDom (n := n) (m := m) k ∈ 𝓝 s :=
          mem_of_superset ((hJo k).mem_nhds hsJ) (hJsub k)
        have hsur := surjective_heightPath_velocity (V := Fin N → ℂ)
          (g := fun u => (core c a k u).2) (hh.hasDerivWithinAt.hasDerivAt hnh) h1
        exact hsing k s (hpath k s hsJ) hsur
  have hgen : IsGenericShadows c' a' := by
    refine ⟨himm, fun k k' s hs s' hs' he hne => ?_, fun k k' k'' s hs s' hs' s'' hs'' e e' => ?_⟩
    · obtain ⟨hsJ, hh⟩ := hfix k k' s hs s' hs' he hne
      obtain ⟨hsJ', -⟩ := hfix k' k s' hs' s hs he.symm fun h => hne h.symm
      rw [hderiv k s hsJ, hderiv k' s' hsJ']
      rw [hshadow, hshadow] at he
      by_contra hli
      exact htan k k' s s' (hpath k s hsJ) (hpath k' s' hsJ') (surjective_heightPath_two hh) he hli
    · by_contra hc
      simp only [not_or] at hc
      obtain ⟨hsJ, h1⟩ := hfix k k' s hs s' hs' e hc.1
      obtain ⟨hsJ', h2⟩ := hfix k' k'' s' hs' s'' hs'' e' hc.2.1
      obtain ⟨hsJ'', h3⟩ := hfix k'' k s'' hs'' s hs (e.trans e').symm fun h => hc.2.2 h.symm
      rw [hshadow, hshadow] at e e'
      exact htri k k' k'' s s' s'' (hpath k s hsJ) (hpath k' s' hsJ') (hpath k'' s'' hsJ'')
        (surjective_heightPath_three h1 (Ne.symm h3) h2) e (e.trans e')
  -- windows over the zone
  have hwin : ∀ p : Fin m × Bool, ∃ v : ℝ, 0 < v ∧ v ≤ min w (1 / 4) ∧
      ∀ τ ∈ Icc (0 : ℝ) v, endShadow a p.1 p.2 τ ∈ Z := by
    intro p
    have hev := ((hg.contMDiffOn_endShadow p.1 p.2).continuousOn 0 ⟨le_rfl, zero_le_one⟩).eventually
      (hZn p.1 p.2)
    obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 hev)
    refine ⟨min (e / 2) (min w (1 / 4)), lt_min (half_pos he) (lt_min hw (by norm_num)),
      min_le_right _ _, fun τ hτ => hball ?_ ⟨hτ.1, ?_⟩⟩
    · rw [Real.dist_eq, sub_zero, abs_of_nonneg hτ.1]
      exact (hτ.2.trans (min_le_left _ _)).trans_lt (half_lt_self he)
    · linarith [(hτ.2.trans (min_le_right _ _)).trans (min_le_right w (1 / 4))]
  choose V hV hVw hVZ using hwin
  obtain ⟨w', hw', hw'w, hw'V⟩ : ∃ w' : ℝ, 0 < w' ∧ w' ≤ min w (1 / 4) ∧ ∀ p, w' ≤ V p := by
    rcases isEmpty_or_nonempty (Fin m × Bool) with he | he
    · exact ⟨min w (1 / 4), lt_min hw (by norm_num), le_rfl, fun p => (he.false p).elim⟩
    · obtain ⟨p₀, hp₀⟩ := Finite.exists_min V
      exact ⟨V p₀, hV p₀, hVw p₀, hp₀⟩
  have hsame : ∀ j b, ∀ τ ∈ Icc (0 : ℝ) w', endShadow a' j b τ = endShadow a j b τ :=
    fun j b τ hτ => congrArg Prod.fst
      (hstay (a j (fromEnd b τ, 0)) (Or.inl (hVZ (j, b) τ ⟨hτ.1, hτ.2.trans (hw'V _)⟩)))
  refine ⟨c', a', w', hg', hw', hw'w.trans (min_le_right _ _), fun j t ht' hn s => ?_, ?_, hgen,
    ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b, fromEnd b t ≤ w' := by
      rcases hn with h | h
      · exact ⟨false, by rw [fromEnd_false]; exact h⟩
      · exact ⟨true, by rw [fromEnd_true]; linarith⟩
    have hv := hvert j t ht' (hn.imp (fun h => h.trans (hw'w.trans (min_le_left _ _)))
      fun h => le_trans (by linarith [hw'w.trans (min_le_left _ _)]) h) s
    have hmem : (a j (t, 0)).1 ∈ Z' := Or.inl <| by
      have h := hVZ (j, b) (fromEnd b t) ⟨(fromEnd_mem_Icc b ht').1, hb.trans (hw'V _)⟩
      rwa [endShadow, fromEnd_fromEnd] at h
    show layerMap Ψ ρ (a j (t, s)) =
      ((layerMap Ψ ρ (a j (t, 0))).1, (layerMap Ψ ρ (a j (t, 0))).2 + s)
    rw [hstay (a j (t, 0)) hmem, hstay (a j (t, s)) (by rw [hv]; exact hmem), hv]
  · have hvel : ∀ j b, endVelocity a' j b = endVelocity a j b := fun j b => by
      have heq : endShadow a' j b =ᶠ[𝓝[Icc (0 : ℝ) 1] 0] endShadow a j b := by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hw')] with τ hτ hτ'
        exact hsame j b τ ⟨hτ.1, le_of_lt hτ'⟩
      rw [endVelocity, endVelocity, heq.mfderivWithin_eq (hsame j b 0 ⟨le_rfl, hw'.le⟩)]
      rfl
    refine ⟨fun j b => by rw [hvel]; exact ht.transverse j b, fun j j' b b' he hne r hr => ?_⟩
    rw [hsame j b 0 ⟨le_rfl, hw'.le⟩, hsame j' b' 0 ⟨le_rfl, hw'.le⟩] at he
    rw [hvel, hvel]
    exact ht.rays j j' b b' he hne r hr
  · have h := hfam.thinIsotopic (L := L)
    have e0 : ∀ z, layerMap Ψ (fun h => (0 : ℝ) • ρ h) z = z := fun z => by
      simp [layerMap, hΨ0]
    simp only [one_smul, e0] at h
    exact h

end Skein.KRel
