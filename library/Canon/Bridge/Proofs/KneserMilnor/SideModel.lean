/-
Smooth side models of compact topological three-manifolds.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.SideModel

/-!
# Side models of compact three-manifolds

A compact topological three-manifold, possibly with boundary, is homeomorphic to the side `0 ≤ h`
of a smooth function with compact regular side on a smooth manifold without boundary, the boundary
going to the edge `h = 0`; if the manifold is orientable so is that manifold.  The construction is
that of `Canon.IsIrreducible.exists_sideModel`, which does not need irreducibility for this much.

* `KneserMilnor.exists_compactSideModel`
-/

noncomputable section

open Set Metric Filter Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace KneserMilnor

open Canon Canon.OpenCollarExtension

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A compact three-manifold is, up to homeomorphism, a compact side in a smooth manifold without
boundary, with its boundary as the edge. -/
theorem exists_compactSideModel {M : Type*} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifoldWithBoundary 3 M) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace E3 P) (_ : IsManifold (𝓡 3) ∞ P)
      (_ : T2Space P) (_ : SigmaCompactSpace P) (h : P → ℝ), Chartwise.IsCompactSide h ∧
      (IsOrientableManifold 3 M → Nonempty M → Nonempty (ManifoldOrientation (𝓡 3) P)) ∧
        ∃ e : M ≃ₜ {x | 0 ≤ h x}, ∀ x, h (e x) = 0 ↔ x ∈ manifoldBoundary 3 M := by
  obtain ⟨X, _, ⟨η⟩⟩ := hM.exists_homeomorph_type
  have := η.compactSpace
  have hX := hM.of_homeomorph η
  have := hX.t2Space
  have := hX.secondCountable
  let E := OpenCollarExtension 3 X
  let _ : ChartedSpace E3 E := chartedSpace hX
  let B := manifoldBoundary 3 X
  have : CompactSpace B := isCompact_iff_compactSpace.1 isClosed_manifoldBoundary.isCompact
  -- the bicollar of a level of the attached collar
  let c : B × Ioo (-1 : ℝ) 1 → E := fun p =>
    ⟨(p.1.1, 3 / 2 - p.2), .inr ⟨p.1.2, by linarith [p.2.2.2]⟩⟩
  have hce : IsEmbedding c := .of_comp (by fun_prop) continuous_subtype_val
    (IsEmbedding.subtypeVal.prodMap
      ((Homeomorph.subLeft (3 / 2 : ℝ)).isEmbedding.comp IsEmbedding.subtypeVal))
  have hlevel : ∀ z : E, 0 < z.1.2 → z.1.2 ∈ Ioo (1 / 2 : ℝ) (5 / 2) →
      ∃ p, c p = z ∧ (p.2 : ℝ) = 3 / 2 - z.1.2 := fun z h0 hz =>
    ⟨(⟨z.1.1, (z.2.resolve_left h0.ne').1⟩,
      ⟨3 / 2 - z.1.2, by linarith [hz.2], by linarith [hz.1]⟩),
      Subtype.ext (Prod.ext rfl (by simp [c])), rfl⟩
  have hc : IsOpenEmbedding c := ⟨hce, by
    rw [show range c = (fun z : E => z.1.2) ⁻¹' Ioo (1 / 2 : ℝ) (5 / 2) from ext fun z => ⟨by
      rintro ⟨p, rfl⟩
      show 3 / 2 - (p.2 : ℝ) ∈ Ioo (1 / 2 : ℝ) (5 / 2)
      constructor <;> linarith [p.2.2.1, p.2.2.2],
      fun hz => (hlevel z (by linarith [hz.1]) hz).imp fun _ hp => hp.1⟩]
    exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)⟩
  have hT : CompactSpace B := inferInstance
  have hcl : IsClosed (c '' {p | |(p.2 : ℝ)| ≤ 3 / 4}) := by
    have hs : IsCompact ((univ : Set B) ×ˢ (Subtype.val ⁻¹' Icc (-(3 / 4) : ℝ) (3 / 4) :
        Set (Ioo (-1 : ℝ) 1))) := isCompact_univ.prod
      (IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc (by
        rw [Subtype.range_coe]
        exact Icc_subset_Ioo (by norm_num) (by norm_num)))
    convert (hs.image hc.continuous).isClosed using 3
    ext p
    simp [abs_le]
  have hclosed : IsClosed {q : X × ℝ | q.2 = 0 ∨ q.1 ∈ B ∧ 0 ≤ q.2} :=
    (isClosed_eq continuous_snd continuous_const).union
      ((isClosed_manifoldBoundary.preimage continuous_fst).inter
        (isClosed_le continuous_const continuous_snd))
  have hbelow : ∀ a : ℝ, IsCompact {z : E | z.1.2 ≤ a} := fun a => by
    refine (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := a)))).of_isClosed_subset
        (isClosed_le (continuous_snd.comp continuous_subtype_val) continuous_const)
        fun z hz => ⟨mem_univ _, ?_, hz⟩
    rcases z.2 with h0 | ⟨-, h0⟩
    · exact h0.ge
    · exact h0
  have hplane : HasPlaneCharts B :=
    hasPlaneCharts_of_manifoldInterior_eq_univ
      (hX.manifoldInterior_boundary_eq_univ (m := 1))
  obtain ⟨g, hg0, hgn, W, _, O, _, hO, hCO, hgs, hgr⟩ :=
    exists_smooth_slabHeight Smoothing.handleStraightens
      (fun x : E => ⟨chartAt E3 x, mem_chart_source _ x⟩) hplane hc hcl (hbelow 2)
  let P : Opens W := ⟨O ∩ {w | (w : E).1.2 < 2}, hO.inter
    (isOpen_lt (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
      continuous_const)⟩
  let val : P → E := fun w => ((w : W) : E)
  have hval : IsEmbedding val := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hvr : range val = {z : E | z.1.2 < 2} := by
    ext z
    refine ⟨fun ⟨w, hw⟩ => hw ▸ w.2.2, fun hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hCO (le_of_lt (mem_ofPred.1 hz) : z.1.2 ≤ 2)
    exact ⟨⟨w, hw, hz⟩, rfl⟩
  let h : P → ℝ := fun w => g (val w)
  have hside : ∀ w, 0 ≤ h w ↔ (val w).1.2 ≤ 1 := fun w => by
    rw [show h w = g (val w) from rfl, hgn]
    refine ⟨fun hw => not_lt.1 fun h1 => ?_, fun h1 ⟨p, hp, hpw⟩ => ?_⟩
    · have h2 : (val w).1.2 < 2 := w.2.2
      obtain ⟨p, hp, hp2⟩ := hlevel (val w) (by linarith) ⟨by linarith, by linarith⟩
      exact hw ⟨p, by rw [mem_ofPred, hp2, abs_lt]; constructor <;> linarith, hp⟩
    · have hp' : |(p.2 : ℝ)| < 1 / 2 := hp
      rw [← hpw, show (c p).1.2 = 3 / 2 - p.2 from rfl] at h1
      linarith [(abs_lt.1 hp').2]
  have hedge : ∀ w, h w = 0 ↔ (val w).1.2 = 1 := fun w => by
    have h2 : (val w).1.2 < 2 := w.2.2
    rw [show h w = g (val w) from rfl, hg0]
    refine ⟨fun ⟨p, hpw, hp⟩ => ?_, fun h1 => ?_⟩
    · rw [← hpw, show (c p).1.2 = 3 / 2 - p.2 from rfl] at h2 ⊢
      rcases eq_or_eq_neg_of_abs_eq hp with e | e <;> linarith
    · obtain ⟨p, hp, hp2⟩ := hlevel (val w) (by linarith) ⟨by linarith, by linarith⟩
      exact ⟨p, hp, by rw [hp2, h1]; norm_num⟩
  have hpos : ∀ w, 0 < h w ↔ (val w).1.2 < 1 := fun w => by
    rw [lt_iff_le_and_ne, hside, lt_iff_le_and_ne, ne_comm, Ne, hedge]
  obtain ⟨θ⟩ := nonempty_homeomorph_lt hX two_pos
  let θP : P ≃ₜ manifoldInterior 3 X := (hval.toHomeomorph.trans (Homeomorph.setCongr hvr)).trans θ
  have hint : IsOpenEmbedding (Subtype.val : manifoldInterior 3 X → X) :=
    isOpen_manifoldInterior.isOpenEmbedding_subtypeVal
  have : SecondCountableTopology E :=
    (IsEmbedding.subtypeVal (p := fun q : X × ℝ => q.2 = 0 ∨ q.1 ∈ B ∧ 0 ≤ q.2)
      ).isInducing.secondCountableTopology
  have : SecondCountableTopology P := hval.isInducing.secondCountableTopology
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace E3 P
  have hcpt : IsCompact {w : P | 0 ≤ h w} := by
    have : {w : P | 0 ≤ h w} = val ⁻¹' {z | z.1.2 ≤ 1} := ext fun w => hside w
    rw [this]
    exact hval.isInducing.isCompact_preimage' (hbelow 1) fun z hz =>
      hvr.superset (show z.1.2 < 2 from lt_of_le_of_lt hz one_lt_two)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    h, ⟨?_, ?_, hcpt⟩, fun hor hne => ?_, ?_⟩
  · exact fun w => (hgs.contMDiffAt (hO.mem_nhds w.2.1)).comp w
      contMDiff_subtype_val.contMDiffAt
  · exact fun w hw => Chartwise.mfderiv_comp_val_ne_zero
      ((hgs.contMDiffAt (hO.mem_nhds w.2.1)).mdifferentiableAt (by simp)) (hgr _ w.2.1 hw)
  · obtain ⟨x⟩ := hne
    have : Nonempty P := by
      obtain ⟨w, -⟩ := hvr.superset (show ((incl 3 X (η x)) : E).1.2 < 2 from two_pos)
      exact ⟨w⟩
    exact ((hor.of_homeomorph η).of_isOpenEmbedding
      (hint.comp θP.isOpenEmbedding)).isSmoothlyOrientable
  · obtain ⟨e, he⟩ := exists_homeomorph_below hX one_pos
    have hr : range (val ∘ (Subtype.val : {w : P | 0 ≤ h w} → P)) = {z : E | z.1.2 ≤ 1} := by
      rw [range_comp, Subtype.range_coe]
      ext z
      refine ⟨?_, fun hz => ?_⟩
      · rintro ⟨w, hw, rfl⟩
        exact (hside w).1 hw
      · obtain ⟨w, rfl⟩ := hvr.superset (lt_of_le_of_lt (mem_ofPred.1 hz) one_lt_two : z.1.2 < 2)
        exact ⟨w, (hside w).2 hz, rfl⟩
    let κ := (hval.comp IsEmbedding.subtypeVal).toHomeomorph.trans (Homeomorph.setCongr hr)
    refine ⟨(η.trans e).trans κ.symm, fun x => ?_⟩
    have hk : (e (η x) : E) = val (κ.symm (e (η x))).1 :=
      (congrArg Subtype.val (κ.apply_symm_apply (e (η x)))).symm
    refine (hedge _).trans ?_
    simp only [Homeomorph.trans_apply, ← hk, he]
    rw [← image_manifoldBoundary η, η.injective.mem_set_image]


end KneserMilnor
