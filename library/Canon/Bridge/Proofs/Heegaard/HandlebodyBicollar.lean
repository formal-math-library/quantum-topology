/-
The bicollar of a smooth handlebody.
-/
import Canon.Bridge.Proofs.Heegaard.SideBicollar
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.DoubledDomain.LevelCollar

/-!
# The bicollar of a smooth handlebody

A smooth handlebody has a smooth bicollar, carried from the collar of the standard surface in
space: `Bridge.exists_isSideBicollar_of_isSmoothHandlebody`.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Bridge

open Canon Manifold3 Surface.StandardModel

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The function cutting out the standard smooth handlebody, with its regular zero set. -/
def defectFunction (g : ℕ) : RegularFunction where
  toFun := defect g
  contDiff := by
    unfold defect profile
    have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    have h0 := h 0; have h1 := h 1; have h2 := h 2
    fun_prop
  fderiv_ne_zero _ h := fderiv_defect_ne_zero ((carrier_eq_zeroSet g).ge h)

instance (g : ℕ) : CompactSpace (defectFunction g).ZeroSet :=
  RegularFunction.compactSpace_zeroSet ((carrier_eq_zeroSet g) ▸ (isCompact_carrier g).isBounded)

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ}
  {H H₁ H₂ : Set M}

/-- A smooth handlebody has a smooth bicollar. -/
theorem exists_isSideBicollar_of_isSmoothHandlebody (h : IsSmoothHandlebody g H) :
    ∃ u : (defectFunction g).ZeroSet × ℝ → M, IsSideBicollar H u := by
  obtain ⟨f, hf, hinj, rfl⟩ := h
  have hat : ∀ q ∈ smoothHandlebody g, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q :=
    fun q hq => hf ⟨q, hq⟩
  obtain ⟨U, hU, hUinj⟩ := hinj.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun q hq => (hat q hq).contMDiffAt.continuousAt) fun q hq => by
      obtain ⟨Φ, hqΦ, he⟩ := hat q hq
      exact ⟨Φ.source, Φ.open_source.mem_nhds hqΦ,
        fun a ha b hb e => Φ.toPartialEquiv.injOn ha hb (by rwa [← he ha, ← he hb])⟩
  obtain ⟨W, hWo, hsW, hWU⟩ := mem_nhdsSet_iff_exists.1 hU
  set R : Set E3 := {q | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f q}
  have hR : IsOpen R := isOpen_iff_mem_nhds.2 fun q ⟨Φ, hqΦ, he⟩ =>
    Filter.mem_of_superset (Φ.open_source.mem_nhds hqΦ) fun a ha => ⟨Φ, ha, he⟩
  have hsub : smoothHandlebody g ⊆ W ∩ R := fun q hq => ⟨hsW hq, hat q hq⟩
  have hcar : carrier g ⊆ smoothHandlebody g :=
    frontier_smoothHandlebody g ▸ (isClosed_smoothHandlebody g).frontier_subset
  obtain ⟨c⟩ := (defectFunction g).nonempty_levelCollar
    ((carrier_eq_zeroSet g) ▸ (isCompact_carrier g).isBounded)
  obtain ⟨δ, hδ, hband⟩ := exists_band_subset c.isLocalDiffeomorph.contMDiff.continuous
    (hWo.inter hR) fun p => hsub (hcar ((carrier_eq_zeroSet g).ge
      (by rw [c.apply_zero]; exact RegularFunction.toFun_incl p)))
  obtain ⟨q, hq, hqi, hq0, hqδ, hqs⟩ := exists_squash hδ
  have hmemW : ∀ z : (defectFunction g).ZeroSet × ℝ, c.toFun (Prod.map id q z) ∈ W ∩ R :=
    fun z => hband _ _ (hqδ z.2)
  refine ⟨f ∘ c.toFun ∘ Prod.map id q, ⟨?_, fun z => ?_, fun z w e => ?_, fun p t => ?_, ?_⟩⟩
  · exact ((isCompact_smoothHandlebody g).image_of_continuousOn
      hf.contMDiffOn.continuousOn).isClosed
  · exact ((((IsLocalDiffeomorph.prodMap
      (Diffeomorph.refl (𝓡 2) (defectFunction g).ZeroSet ∞).isLocalDiffeomorph hq) z).comp _ _
        (c.isLocalDiffeomorph _))).comp _ _ (hmemW z).2
  · have h1 := c.injective (hUinj (hWU (hmemW z).1) (hWU (hmemW w).1) e)
    simp only [Prod.map_apply', id_eq, Prod.mk.injEq] at h1
    exact Prod.ext h1.1 (hqi h1.2)
  · show f (c.toFun (p, q t)) ∈ f '' smoothHandlebody g ↔ t ≤ 0
    rw [(hUinj.mem_image_iff (hsW.trans hWU) (hWU (hmemW (p, t)).1 : c.toFun (p, q t) ∈ U)),
      smoothHandlebody_eq,
      mem_ofPred_eq, ← not_lt, show (0 < defect g (c.toFun (p, q t))) ↔ 0 < q t from c.pos_iff _ _,
      not_lt]
    exact hqs t
  · rw [IsSmoothHandlebody.frontier_eq hf hinj, carrier_eq_zeroSet]
    ext x
    simp only [comp_apply, Prod.map_apply, id_eq, hq0, c.apply_zero, mem_image, mem_range]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨⟨y, hy⟩, e⟩, fun ⟨p, e⟩ => ⟨p.1, p.2, e⟩⟩

end Bridge

end
