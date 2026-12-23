/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.MullerBasisProof.Bigon.Position
import Canon.Lemmas.Skein.BadArcEmbedding
import Canon.Lemmas.Skein.CornerPair
import Canon.Lemmas.Skein.PuncturedInversion

/-!
# Simple diagrams and bad arcs of the bigon

A finite disjoint family of arcs that join the two edges is a simple diagram.  The curve of a bad
arc is such an arc, so a bad arc is a single arc of the strip with different states on the two
edges; both of the two possible arcs occur, at the origin and at the point at infinity.

## Main statements

* `Skein.MullerBigon.isSimpleDiagram_iUnion`: arcs between the two edges.
* `Skein.MullerBigon.exists_mk_eq_of_isCornerArc`: the bad arcs.
-/

open scoped Manifold ContDiff Topology
open Set Complex

noncomputable section

namespace Skein.MullerBigon

open PuncturedHalfPlane

/-- A finite disjoint family of arcs that join the two edges of the bigon is a simple diagram. -/
theorem isSimpleDiagram_iUnion {n : ℕ} {γ : Fin n → ℝ → puncturedHalfPlane}
    (hγ : ∀ j, ContinuousOn (γ j) (Icc 0 1)) (hi : ∀ j, InjOn (γ j) (Icc 0 1))
    (hd : Pairwise (Function.onFun Disjoint fun j => γ j '' Icc 0 1))
    (hb : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1,
      γ j t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1)
    (hside : ∀ j, ¬((coord (γ j 0)).re < 0 ↔ (coord (γ j 1)).re < 0)) :
    IsSimpleDiagram (𝓡∂ 2) (⋃ j, γ j '' Icc 0 1) := by
  have := t2Space_halfPlane
  let g : Fin n → unitInterval → puncturedHalfPlane := fun j => (Icc 0 1).domRestrict (γ j)
  have hrange : ∀ j, range (g j) = γ j '' Icc 0 1 := fun j => range_domRestrict _ _
  have hg : ∀ j, Topology.IsEmbedding (g j) := fun j =>
    ((continuousOn_iff_continuous_domRestrict.1 (hγ j)).isClosedEmbedding
      (injOn_iff_injective.1 (hi j))).isEmbedding
  refine ⟨⟨0, n, Fin.elim0, g, fun i => i.elim0, fun j => ⟨hg j, fun t => ?_⟩,
    fun i => i.elim0, ?_, fun i => i.elim0, ?_, ?_⟩, fun x htriv => ?_⟩
  · exact (hb j t t.2).trans (or_congr Set.Icc.coe_eq_zero Set.Icc.coe_eq_one)
  · simpa only [hrange] using hd
  · simp [hrange]
  · ext x
    simp only [mem_inter_iff, mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨j, t, ht, rfl⟩, hx⟩
      rcases (hb j t ht).1 hx with rfl | rfl
      exacts [⟨j, Or.inl rfl⟩, ⟨j, Or.inr rfl⟩]
    · rintro ⟨j, h | h⟩ <;> subst h
      · exact ⟨⟨j, 0, left_mem_Icc.2 zero_le_one, rfl⟩,
          (hb j 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl)⟩
      · exact ⟨⟨j, 1, right_mem_Icc.2 zero_le_one, rfl⟩,
          (hb j 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)⟩
  · by_cases hx : x ∈ ⋃ j, γ j '' Icc 0 1
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      rw [connectedComponentIn_iUnion_eq_of_pairwise_disjoint
        (fun j => (isConnected_Icc zero_le_one).image _ (hγ j))
        (fun j => (isCompact_Icc.image_of_continuousOn (hγ j)).isClosed) hd hj] at htriv
      exact hside j (re_neg_iff_of_isTrivialArc htriv
        (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one))
        (mem_image_of_mem _ (right_mem_Icc.2 zero_le_one))
        ((hb j 0 (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
        ((hb j 1 (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl)))
    · rw [connectedComponentIn_eq_empty hx] at htriv
      obtain ⟨ψ, -, -, -, hψ⟩ := htriv
      have h : ψ (bd 1) ∈ ψ '' cornerCurve := mem_image_of_mem _ (by simp [cornerCurve, bd])
      rw [hψ] at h
      exact notMem_empty _ h

/-- A single arc of the strip has the same bands in both height orders. -/
theorem arcs_tangle_neg_one_fin_one (η μ : Fin 1 → ℤˣ) :
    Bigon.arcs.tangle (-1) η μ = Bigon.arcs.tangle 1 η μ := by
  have h : (fun j : Fin 1 => (((-1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) =
      fun j : Fin 1 => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ) :=
    funext fun j => by simp [Subsingleton.elim j 0]
  refine Subtype.ext ?_
  simp only [Bigon.arcs.tangle, h]

/-- **The bad arcs of the bigon.**  A corner arc with the states `-`, `+` is isotopic to an arc
of the strip with different states on the two edges, the state on the left being a state of the
corner arc over the negative half-line. -/
theorem exists_mk_eq_of_isCornerArc {T : StatedSurfaceTangle (𝓡∂ 2) puncturedHalfPlane}
    (hT : T.IsCornerArc (halfPlaneOrientation.restrictOpens puncturedHalfPlane) (-1) 1) :
    ∃ η : ℤˣ, Quot.mk StatedTangle.IsotopicB T = Quot.mk StatedTangle.IsotopicB
        ((Bigon.arcs.tangle 1 ![η] ![-η]).mapEmbedding isMarkedEmbedding_toPunctured) ∧
      ∃ p ∈ T.1.2 η, (coord p.1).re < 0 := by
  obtain ⟨ψ, f, ⟨hψs, -, hψe, hψb, -⟩, hf, hB, hE⟩ := hT
  let c : ℝ → EuclideanHalfSpace 2 := arch fun t => 2 * t - 1
  let γ : ℝ → puncturedHalfPlane := fun t => ψ (c t)
  have hc0 : c 0 = bd (-1) := ext_val (by simp [c, arch_val_zero, bd])
    (by simp [c, arch_val_one, bd])
  have hc1 : c 1 = bd 1 := ext_val (by simp [c, arch_val_zero, bd])
    (by norm_num [c, arch_val_one, bd])
  have himg : c '' Icc 0 1 = cornerCurve := by
    refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨t, ht, rfl⟩
      change 4 * (c t).1 0 = 1 - (c t).1 1 ^ 2
      simp only [c, arch_val_zero, arch_val_one]
      rw [max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))]
      ring
    · have h0 : 0 ≤ x.1 0 := x.2
      have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
      have hb := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
        (by nlinarith : x.1 1 * x.1 1 ≤ 1))
      refine ⟨(x.1 1 + 1) / 2, ⟨by linarith [hb.1], by linarith [hb.2]⟩, ext_val ?_ ?_⟩
      · simp only [c, arch_val_zero]
        rw [max_eq_left (by nlinarith)]
        linarith
      · simp only [c, arch_val_one]
        ring
  have hcD : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ standardHalfDisc \ {0} := fun t ht => by
    refine ⟨fun i => ?_, arch_ne_zero t⟩
    fin_cases i
    · change |(c t).1 0| ≤ 3
      simp only [c, arch_val_zero]
      rw [max_eq_left (mul_nonneg ht.1 (by linarith [ht.2])), abs_le]
      constructor <;> nlinarith [ht.1, ht.2]
    · change |(c t).1 1| ≤ 3
      simp only [c, arch_val_one]
      rw [abs_le]
      constructor <;> linarith [ht.1, ht.2]
  have hinjψ : InjOn ψ (standardHalfDisc \ {0}) := injOn_iff_injective.2 hψe.injective
  have hinj : InjOn γ (Icc 0 1) := fun s hs t ht h => by
    have e := congrArg (fun x : EuclideanHalfSpace 2 => x.1 1)
      (hinjψ (hcD s hs) (hcD t ht) h)
    simp only [c, arch_val_one] at e
    linarith
  have hcont : ContinuousOn γ (Icc 0 1) :=
    hψs.continuousOn.comp (contMDiffOn_arch (by fun_prop)).continuousOn
      fun t _ => arch_ne_zero t
  have hb : ∀ t ∈ Icc (0 : ℝ) 1,
      γ t ∈ (𝓡∂ 2).boundary puncturedHalfPlane ↔ t = 0 ∨ t = 1 := fun t ht => by
    rw [hψb _ (arch_ne_zero t), ← Manifold.mem_boundary_euclideanHalfSpace_iff]
    exact arch_mem_boundary_iff _ ht
  have hside : ¬((coord (γ 0)).re < 0 ↔ (coord (γ 1)).re < 0) := by
    simp only [γ, hc0, hc1, coord_re, neg_lt_zero]
    exact fun h => not_pos_iff_pos_of_isClosedEmbedding hψe hψb h.symm
  have hproj : Prod.fst '' T.1.1 = γ '' Icc 0 1 := by
    rw [hB, image_image, show γ '' Icc 0 1 = ψ '' cornerCurve by rw [← himg, image_image]]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨p.1, hp, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨(x, (1 + x.1 1) / 2), ⟨hx, by simp⟩, rfl⟩
  have hD : IsSimpleDiagram (𝓡∂ 2) (Prod.fst '' T.1.1) := by
    have h := isSimpleDiagram_iUnion (γ := fun _ : Fin 1 => γ) (fun _ => hcont) (fun _ => hinj)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hb) fun _ => hside
    rwa [iUnion_const, ← hproj] at h
  have hfib : ∀ z, {h : ℝ | (z, h) ∈ T.1.1}.OrdConnected := by
    intro z
    by_cases hz : z ∈ γ '' Icc 0 1
    · obtain ⟨t, ht, rfl⟩ := hz
      have hset : {h : ℝ | (γ t, h) ∈ T.1.1} =
          f '' Icc ((1 + (c t).1 1) / 2 - 1 / 4) ((1 + (c t).1 1) / 2 + 1 / 4) := by
        ext h
        rw [mem_ofPred_eq, hB]
        constructor
        · rintro ⟨p, ⟨hp, hh⟩, e⟩
          obtain ⟨t', ht', hp'⟩ := himg.ge (show p.1 ∈ cornerCurve from hp)
          have e1 : ψ (c t') = ψ (c t) := by rw [hp']; exact congrArg Prod.fst e
          rw [← hp', hinjψ (hcD t' ht') (hcD t ht) e1, abs_le] at hh
          exact ⟨p.2, ⟨by linarith [hh.1], by linarith [hh.2]⟩, congrArg Prod.snd e⟩
        · rintro ⟨s, hs, rfl⟩
          exact ⟨(c t, s), ⟨himg.le ⟨t, ht, rfl⟩,
            abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩, rfl⟩
      rw [hset]
      exact (isPreconnected_Icc.image f hf.1.continuous.continuousOn).ordConnected
    · have hset : {h : ℝ | (z, h) ∈ T.1.1} = ∅ := eq_empty_of_forall_notMem fun h hh => by
        exact hz (hproj.subset (mem_image_of_mem Prod.fst hh))
      rw [hset]
      exact ordConnected_empty
  have hpos : T.IsPositivelyOrdered (halfPlaneOrientation.restrictOpens puncturedHalfPlane) := by
    rintro p hp q hq hpq
    have hbd : p.1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane ∧
        q.1 ∈ (𝓡∂ 2).boundary puncturedHalfPlane := by
      obtain ⟨χ, hχ, x, -, y, -, hx, hy, -, hpx, hqy⟩ := hpq
      exact ⟨hpx ▸ (hχ.2.2.2 x).2 hx, hqy ▸ (hχ.2.2.2 y).2 hy⟩
    obtain ⟨hiff, hlt⟩ := (boundaryPrecedes_iff hbd.1 hbd.2).1 hpq
    obtain ⟨s, hs, es⟩ := hproj.subset (mem_image_of_mem Prod.fst hp)
    obtain ⟨t, ht, et⟩ := hproj.subset (mem_image_of_mem Prod.fst hq)
    rcases (hb s hs).1 (es.symm ▸ hbd.1) with rfl | rfl <;>
      rcases (hb t ht).1 (et.symm ▸ hbd.2) with rfl | rfl <;> rw [← es, ← et] at hiff hlt
    · exact absurd hlt (lt_irrefl _)
    · exact absurd hiff hside
    · exact absurd hiff.symm hside
    · exact absurd hlt (lt_irrefl _)
  obtain ⟨n, ηs, μs, hq, hη, hμ, hn⟩ := exists_mk_eq_standard T hD hfib hpos
  obtain rfl := hn (hproj ▸ (isConnected_Icc zero_le_one).image _ hcont)
  have hlab : ∀ l, ∀ p ∈ T.1.2 l, p.1 = if l = 1 then γ 1 else γ 0 := by
    intro l p hp
    rw [hE] at hp
    rcases hp with (hp | ⟨hp, rfl⟩) | ⟨hp, rfl⟩
    · exact absurd hp (notMem_empty _)
    · obtain ⟨q, ⟨h0, h1, -⟩, rfl⟩ := hp
      rw [if_neg (by decide)]
      change ψ q.1 = ψ (c 0)
      rw [hc0, show q.1 = bd (-1) from ext_val (by simp [bd, h0]) (by simp [bd, h1])]
    · obtain ⟨q, ⟨h0, h1, -⟩, rfl⟩ := hp
      rw [if_pos rfl]
      change ψ q.1 = ψ (c 1)
      rw [hc1, show q.1 = bd 1 from ext_val (by simp [bd, h0]) (by simp [bd, h1])]
  obtain ⟨p, hp, hp'⟩ := hη 0
  obtain ⟨q, hq1, hq'⟩ := hμ 0
  have hne : μs 0 = -ηs 0 := Int.units_ne_iff_eq_neg.1 fun h => by
    have e : q.1 = p.1 := by rw [hlab _ p hp, hlab _ q hq1, h]
    rw [e] at hq'
    linarith
  refine ⟨ηs 0, ?_, p, hp, hp'⟩
  rw [hq, arcs_tangle_neg_one_fin_one, ← hne,
    show ηs = ![ηs 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl,
    show μs = ![μs 0] from funext fun i => by rw [Subsingleton.elim i 0]; rfl]
  rfl

end Skein.MullerBigon
