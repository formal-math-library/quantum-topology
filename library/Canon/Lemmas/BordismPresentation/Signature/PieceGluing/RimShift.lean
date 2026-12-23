/-
Parts of a rim patch over the same points of the rim, and compact covers of the rim.
-/
import Canon.Lemmas.BordismPresentation.Signature.PieceGluing.RimData
import Mathlib.Geometry.Manifold.ChartedSpace

/-!
# Shifts of a rim patch

A shift carries a neighbourhood in a rim patch to another by a local diffeomorphism which
commutes with the two sides.  When every point of a patch is shifted into a set of representatives
on which the points of the rim are met once, the patch is compatible over all of the rim; when it
meets every point of a compact rim, a compact part of it does, in its interior.

## Main definitions

* `BordismPresentation.Signature.IsRimShift`.

## Main results

* `IsRimShift.refl`, `IsRimShift.symm`, `IsRimShift.trans`, `IsRimShift.of_parts`.
* `isRimOverlap_of_shift`, `exists_compact_cover_rim`.
-/

open Set Function Filter Topology
open Manifold (halfLineMk halfLineCoord halfLineCoord_mk_of_nonneg)
open scoped Manifold ContDiff

noncomputable section

namespace BordismPresentation.Signature

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {PA : Type} [TopologicalSpace PA] [ChartedSpace H' PA]
  {PB : Type} [TopologicalSpace PB] [ChartedSpace H' PB]
  {P : Type}
  {EY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
  {HY : Type} [TopologicalSpace HY]
  {Z : Type} [TopologicalSpace Z] [ChartedSpace HY Z]

/-- A local diffeomorphism `σ` near `z`, with `σ z = z'`, commuting with the two sides near the
rim. -/
def IsRimShift (K : ModelWithCorners ℝ EY HY)
    (ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA)
    (ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB) (z z' : Z) : Prop :=
  ∃ σ : Z → Z, IsLocalDiffeomorphAt K K ∞ σ z ∧ σ z = z' ∧
    ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), z)),
      ΞA (p.1, (p.2.1, σ p.2.2)) = ΞA p ∧ ΞB (p.1, (p.2.1, σ p.2.2)) = ΞB p

variable {K : ModelWithCorners ℝ EY HY}
  {ΞA : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PA}
  {ΞB : EuclideanHalfSpace 1 × (ℝ × Z) → EuclideanHalfSpace 1 × PB}

omit [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace H' PA] [ChartedSpace H' PB] in
/-- A map of patches continuous at `z` moves neighbourhoods of the rim along. -/
theorem tendsto_shift {M : Type} [TopologicalSpace M] {σ : M → Z} {z : M} (hσ : ContinuousAt σ z) :
    Tendsto (fun p : EuclideanHalfSpace 1 × (ℝ × M) => (p.1, (p.2.1, σ p.2.2)))
      (𝓝 (halfLineMk 0, ((0 : ℝ), z))) (𝓝 (halfLineMk 0, ((0 : ℝ), σ z))) :=
  continuous_fst.continuousAt.prodMk (continuous_snd.fst.continuousAt.prodMk
    (ContinuousAt.comp (g := σ) hσ continuous_snd.snd.continuousAt))

omit [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace H' PA] [ChartedSpace H' PB] in
/-- Every point is shifted to itself. -/
theorem IsRimShift.refl (z : Z) : IsRimShift K ΞA ΞB z z :=
  ⟨id, (Diffeomorph.refl K Z ∞).isLocalDiffeomorph z, rfl, Eventually.of_forall fun _ => ⟨rfl, rfl⟩⟩

omit [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace H' PA] [ChartedSpace H' PB] in
/-- Shifts compose. -/
theorem IsRimShift.trans {z z' z'' : Z} (h : IsRimShift K ΞA ΞB z z')
    (h' : IsRimShift K ΞA ΞB z' z'') : IsRimShift K ΞA ΞB z z'' := by
  obtain ⟨σ, hσ, rfl, he⟩ := h
  obtain ⟨τ, hτ, rfl, he'⟩ := h'
  refine ⟨τ ∘ σ, hσ.comp _ _ hτ, rfl, ?_⟩
  filter_upwards [he, (tendsto_shift hσ.contMDiffAt.continuousAt).eventually he'] with p h1 h2
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

omit [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace H' PA] [ChartedSpace H' PB] in
/-- Shifts can be inverted. -/
theorem IsRimShift.symm {z z' : Z} (h : IsRimShift K ΞA ΞB z z') :
    IsRimShift K ΞA ΞB z' z := by
  obtain ⟨σ, hσ, rfl, he⟩ := h
  have hc := hσ.localInverse_isLocalDiffeomorphAt
  have hz : hσ.localInverse (σ z) = z := hσ.localInverse_left_inv hσ.localInverse_mem_target
  refine ⟨hσ.localInverse, hc, hz, ?_⟩
  have ht := tendsto_shift hc.contMDiffAt.continuousAt
  rw [hz] at ht
  filter_upwards [ht.eventually he,
    ((continuous_snd.snd (Y := ℝ)).tendsto' ((halfLineMk 0 : EuclideanHalfSpace 1),
      ((0 : ℝ), σ z)) (σ z) rfl).eventually hσ.localInverse_eventuallyEq_right] with p hp hr
  have hr' : σ (hσ.localInverse p.2.2) = p.2.2 := hr
  rw [hr'] at hp
  exact ⟨hp.1.symm, hp.2.symm⟩

variable {M N : Type} [TopologicalSpace M] [ChartedSpace HY M] [TopologicalSpace N]
  [ChartedSpace HY N]

omit [TopologicalSpace PA] [TopologicalSpace PB] [ChartedSpace H' PA] [ChartedSpace H' PB] in
/-- A map between two parts of a patch which commutes with the sides gives a shift. -/
theorem IsRimShift.of_parts {i : M → Z} {k : N → Z} {g : M → N} {x : M}
    (hi : IsLocalDiffeomorphAt K K ∞ i x) (hg : IsLocalDiffeomorphAt K K ∞ g x)
    (hk : IsLocalDiffeomorphAt K K ∞ k (g x))
    (he : ∀ᶠ p in 𝓝 ((halfLineMk 0 : EuclideanHalfSpace 1), ((0 : ℝ), x)),
      ΞA (p.1, (p.2.1, k (g p.2.2))) = ΞA (p.1, (p.2.1, i p.2.2)) ∧
        ΞB (p.1, (p.2.1, k (g p.2.2))) = ΞB (p.1, (p.2.1, i p.2.2))) :
    IsRimShift K ΞA ΞB (i x) (k (g x)) := by
  have hc := hi.localInverse_isLocalDiffeomorphAt
  have hx : hi.localInverse (i x) = x := hi.localInverse_left_inv hi.localInverse_mem_target
  refine ⟨k ∘ g ∘ hi.localInverse, hc.comp _ _ (g := k ∘ g) ?_, by simp [hx], ?_⟩
  · rw [hx]
    exact hg.comp _ _ hk
  have ht := tendsto_shift hc.contMDiffAt.continuousAt
  rw [hx] at ht
  filter_upwards [ht.eventually he,
    ((continuous_snd.snd (Y := ℝ)).tendsto' ((halfLineMk 0 : EuclideanHalfSpace 1),
      ((0 : ℝ), i x)) (i x) rfl).eventually hi.localInverse_eventuallyEq_right] with p hp hr
  have hr' : i (hi.localInverse p.2.2) = p.2.2 := hr
  rw [hr'] at hp
  exact hp

variable {D : Set (EuclideanHalfSpace 1 × (ℝ × Z))} {ιA : F → PA} {ιB : F → PB} {β : PA → P}
  {γ : PB → P} {χ : ℝ × Z → P} {q : ℝ × Z → F}

/-- **Compatibility over the rim.**  If every point is shifted into a set `R` on which the points
of the rim are met once, two points over one point of the rim are compatible. -/
theorem isRimOverlap_of_shift (hA : IsRimSide (J := J) K D ιA β χ ΞA q)
    {D' : Set (EuclideanHalfSpace 1 × (ℝ × Z))}
    (hB : IsRimSide (J := J) K D' ιB γ (fun p => χ (-p.1, p.2)) ΞB q) (hι : Injective ιA)
    {R : Set Z}
    (hR : ∀ z, ∃ z₀ ∈ R, IsRimShift K ΞA ΞB z z₀) (hinj : InjOn (fun z => q (0, z)) R)
    {z z' : Z} (hq : q (0, z) = q (0, z')) : IsRimOverlap χ ΞA ΞB z z' := by
  have hsh : ∀ {w w'}, IsRimShift K ΞA ΞB w w' → q (0, w) = q (0, w') := by
    rintro w _ ⟨σ, -, rfl, he⟩
    have e := congrArg Prod.snd he.self_of_nhds.1
    have hc0 : halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    rw [hA.piece _ (hA.mem_zero _) hc0 le_rfl, hA.piece _ (hA.mem_zero w) hc0 le_rfl] at e
    exact (hι e).symm
  obtain ⟨z₀, hz₀, h₁⟩ := hR z
  obtain ⟨z₁, hz₁, h₂⟩ := hR z'
  obtain rfl : z₀ = z₁ := hinj hz₀ hz₁ ((hsh h₁).symm.trans (hq.trans (hsh h₂)))
  obtain ⟨σ, hσ, hzσ, he⟩ := h₁.trans h₂.symm
  exact isRimOverlap_of_eventually (hA.mono (hA.isOpen.inter hB.isOpen) inter_subset_left
    fun w => ⟨hA.mem_zero w, hB.mem_zero w⟩) (hB.mono (hA.isOpen.inter hB.isOpen)
    inter_subset_right fun w => ⟨hA.mem_zero w, hB.mem_zero w⟩) hσ.contMDiffAt.continuousAt
    hzσ he

/-- **A compact part of a patch covers a compact rim in its interior.** -/
theorem exists_compact_cover_rim [LocallyCompactSpace Z]
    (hA : IsRimSide (J := J) K D ιA β χ ΞA q) (hι : Continuous ιA) (hinj : Injective ιA)
    (hrim : IsCompact (J.boundary F)) (hsurj : ∀ y ∈ J.boundary F, ∃ z, q (0, z) = y) :
    ∃ Z₀ : Set Z, IsCompact Z₀ ∧ ∀ y ∈ J.boundary F, ∃ z ∈ interior Z₀, q (0, z) = y := by
  let N : Z → Set Z := fun z => (exists_compact_mem_nhds z).choose
  have hN : ∀ z, IsCompact (N z) ∧ N z ∈ 𝓝 z := fun z => (exists_compact_mem_nhds z).choose_spec
  let bot : F → EuclideanHalfSpace 1 × PA := fun y => (halfLineMk 0, ιA y)
  let O : Z → Set F := fun z => bot ⁻¹' (ΞA '' (D ∩ {p | p.2.2 ∈ interior (N z)}))
  have hO : ∀ z, IsOpen (O z) := fun z => (hA.isOpen_image _ inter_subset_left (hA.isOpen.inter
    (isOpen_interior.preimage continuous_snd.snd))).preimage (continuous_const.prodMk hι)
  have hcover : J.boundary F ⊆ ⋃ z, O z := fun y hy => by
    obtain ⟨z, rfl⟩ := hsurj y hy
    refine mem_iUnion.2 ⟨z, (halfLineMk 0, ((0 : ℝ), z)),
      ⟨hA.mem_zero z, mem_interior_iff_mem_nhds.2 (hN z).2⟩, ?_⟩
    have hc0 : halfLineCoord (halfLineMk 0 : EuclideanHalfSpace 1) = 0 :=
      halfLineCoord_mk_of_nonneg le_rfl
    refine Prod.ext (Manifold.halfLine_ext ?_) (hA.piece _ (hA.mem_zero z) hc0 le_rfl)
    rw [(hA.height_eq_zero_iff _ (hA.mem_zero z)).2 hc0]
    exact hc0.symm
  obtain ⟨T, hT⟩ := hrim.elim_finite_subcover O hO hcover
  refine ⟨⋃ z ∈ T, N z, T.finite_toSet.isCompact_biUnion fun z _ => (hN z).1, fun y hy => ?_⟩
  obtain ⟨z, hzT, p, ⟨hpD, hpN⟩, hpe⟩ : ∃ z ∈ T, y ∈ O z := by simpa using hT hy
  have hp0 : halfLineCoord p.1 = 0 := (hA.height_eq_zero_iff p hpD).1
    (by rw [hpe]; exact halfLineCoord_mk_of_nonneg le_rfl)
  have hw : 0 ≤ p.2.1 := (hA.mem_range_iff p hpD hp0).1 ⟨y, (congrArg Prod.snd hpe).symm⟩
  have hqy : q p.2 = y := hinj ((hA.piece p hpD hp0 hw).symm.trans (congrArg Prod.snd hpe))
  rcases hw.eq_or_lt with h0 | h0
  · refine ⟨p.2.2, interior_mono (subset_biUnion_of_mem (u := N) hzT) hpN, ?_⟩
    rw [← hqy]
    exact congrArg q (Prod.ext h0 rfl)
  · exact absurd (hqy.symm ▸ hy) (hA.inner p hpD hp0 h0).1

end BordismPresentation.Signature

end
