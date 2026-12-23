/-
The systems of solid tori of a graph clasper differ by a push and a renumbering.
-/
import Canon.Lemmas.Clasper.AtlasUnique.Squeeze

/-!
# Uniqueness of the solid tori of a graph clasper

The framed link associated with a graph clasper is determined up to isotopy.  Two systems of solid
tori around it, built from two atlases of star charts, differ by a push inside the union of the
neighbourhoods which the two atlases cover, by a renumbering of the components and by turning some
of the solid tori over.

The push is the composite of four: the second atlas is aligned with the first one, the first is
straightened in the plane of the surface under the tubes, then near that plane, and squeezing
brings the tubes into the region where the two atlases agree.

## Main results

* `Clasper.IsAtlas.exists_push_tubes`: aligned atlases agree on the tubes after a push.
* `Clasper.GraphClasper.IsSurgeryTube.exists_push`: two systems of solid tori of one clasper.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M}

section Atlas

variable {γ γ' : Set M} {nl nd nn ne : ℕ} {leaf : Fin nl → Set M} {diskLeaf : Fin nd → Set M}
  {node : Fin nn → Set M} {edge : Fin ne → Set M}
  {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool} {twist : Fin ne → Bool}
  {χ χ' : Fin nl ⊕ Fin nd ⊕ Fin nn → ℝ × ℂ → M}

/-- Two aligned atlases with the same incidences and twists agree on the heights up to `3/10` over
the plane under the tubes, after a push inside the union of the sets which they cover. -/
theorem IsAtlas.exists_push_tubes (h : IsAtlas o γ leaf diskLeaf node edge ends twist χ)
    (h' : IsAtlas o γ' leaf diskLeaf node edge ends twist χ') (hal : ∀ c, Aligned χ χ' c) :
    ∃ Ψ : M ≃ₘ⟮I, I⟯ M,
      Manifold.IsPush o ((⋃ c, χ c '' chartDomain c) ∪ ⋃ c, χ' c '' chartDomain c) Ψ ∧
      ∀ c, ∀ a ∈ Icc (-(3 / 10) : ℝ) (3 / 10), ∀ z ∈ tubePlane c,
        Ψ (χ c (a, z)) = χ' c (a, z) := by
  obtain ⟨Φ₁, hΦ₁, hpl⟩ := h.exists_push_straight h' hal
  obtain ⟨h₁, hN⟩ := h.map_push hΦ₁
  obtain ⟨Φ₂, hΦ₂, hev⟩ := h₁.exists_push_germ h' hpl
  -- a height below which the two atlases agree over the plane under the tubes
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ c, ∀ p ∈ Icc (-(3 / 10) : ℝ) (3 / 10) ×ˢ tubePlane c,
        Φ₂ (Φ₁ (χ c (ε * p.1, p.2))) = χ' c (ε * p.1, p.2) := by
    refine eventually_all.2 fun c => (isCompact_Icc.prod (isCompact_tubePlane c))
      |>.eventually_forall_of_forall_eventually fun p hp => ?_
    have hcont : Continuous fun q : ℝ × (ℝ × ℂ) => (q.1 * q.2.1, q.2.2) := by fun_prop
    have h0 : ((0 : ℝ), p.2) ∈ (fun z => ((0 : ℝ), z)) '' tubePlane c := ⟨p.2, hp.2, rfl⟩
    have ht := hcont.tendsto ((0 : ℝ), p)
    rw [zero_mul] at ht
    exact ht.eventually (nhds_le_nhdsSet h0 (hev c))
  obtain ⟨ε, hε, hε0, hε1⟩ : ∃ ε : ℝ, (∀ c, ∀ p ∈ Icc (-(3 / 10) : ℝ) (3 / 10) ×ˢ tubePlane c,
      Φ₂ (Φ₁ (χ c (ε * p.1, p.2))) = χ' c (ε * p.1, p.2)) ∧ 0 < ε ∧ ε ≤ 1 :=
    ((hsmall.filter_mono nhdsWithin_le_nhds).and
      (eventually_nhdsWithin_of_forall (s := Ioi (0 : ℝ)) fun ε (hε : 0 < ε) => hε) |>.and
        ((eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds)).exists.imp
      fun ε hε => ⟨hε.1.1, hε.1.2, hε.2⟩
  obtain ⟨S, hS, hSv⟩ := h.exists_push_squeeze hε0 hε1
  obtain ⟨S', hS', hSv'⟩ := h'.exists_push_squeeze hε0 hε1
  refine ⟨(S.trans (Φ₁.trans Φ₂)).trans S'.symm,
    ((hS.trans (hΦ₁.trans (hN ▸ hΦ₂))).mono subset_union_left).trans
      (hS'.symm.mono subset_union_right),
    fun c a ha z hz => ?_⟩
  simp only [Diffeomorph.coe_trans, comp_apply]
  rw [hSv c a ha z hz, hε c (a, z) ⟨ha, hz⟩, ← hSv' c a ha z hz, S'.symm_apply_apply]

end Atlas

/-- **Uniqueness of the solid tori of a graph clasper.**  Two systems of solid tori of the graph
clasper `G`, in the neighbourhoods `N` and `N'`, are carried to one another, on the solid tori
`‖w‖ ≤ 1`, by the end of a compactly supported isotopy inside `N ∪ N'`, after a renumbering and
after turning some of the solid tori over. -/
theorem GraphClasper.IsSurgeryTube.exists_push {γ : Set M} {G : GraphClasper o γ} {N N' : Set M}
    {κ κ' : Fin G.numEdges × Bool → ℝ × ℂ → M}
    (h : G.IsSurgeryTube N κ) (h' : G.IsSurgeryTube N' κ') :
    ∃ (Ψ : M ≃ₘ⟮I, I⟯ M) (e : Fin G.numEdges × Bool ≃ Fin G.numEdges × Bool)
      (S : Fin G.numEdges × Bool → Bool),
      Manifold.IsPush o (N ∪ N') Ψ ∧
      ∀ z t (w : ℂ), ‖w‖ ≤ 1 → Ψ (κ z (t, w)) = κ' (e z) (turn (S z) (t, w)) := by
  obtain ⟨ends, twist, χ, hA, rfl, hκ⟩ := h
  obtain ⟨ends', twist', χ', hA', rfl, hκ'⟩ := h'
  obtain ⟨χ'', π, S, hA'', hal, hN, hπ⟩ := hA.exists_aligned hA'
  obtain ⟨Ψ, hΨ, hval⟩ := hA.exists_push_tubes hA'' hal
  refine ⟨Ψ, ends.symm.trans (π.trans ends'), fun z => S (endConstituent (ends.symm z)),
    hN ▸ hΨ, fun z t w hw => ?_⟩
  obtain ⟨x, rfl⟩ := ends.surjective z
  obtain ⟨hπc, -, hπv⟩ := hπ x
  obtain ⟨ha, hz⟩ := stdTube_mem_tubePlane x t hw
  rw [hκ x t w hw]
  refine ((hval (endConstituent x) _ (abs_le.1 ha) _ hz).trans (hπv (t, w))).trans ?_
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rw [hκ' (π x) _ _ (by rw [norm_turn_snd]; exact hw), hπc, Prod.mk.eta]

end Clasper
