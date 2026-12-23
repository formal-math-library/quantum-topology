/-
Embedded surfaces with the decomposition of a clasper.
-/
import Canon.Lemmas.Checks.Clasper.ClasperSurface.Star
import Canon.Lemmas.Checks.Clasper.FlatCharts.Main

/-!
# Embedded surfaces with the decomposition of a clasper

A clasper without boxes is a compact surface in a three-manifold, decomposed into annuli, discs and
bands.  The graph claspers of the library are given by star charts.  Here the surfaces are described
as such, and star charts are constructed for them.

## Main definitions and results

* `Clasper.IsClasperSurface`: surfaces in a three-manifold with the decomposition of a clasper.
* `Clasper.IsClasperSurface.exists_isPlaneAtlas`: they have plane charts.
* `Clasper.IsClasperSurface.exists_graphClasper`: they are graph claspers, but for small notches at
  the corners.
-/

open Set Function Filter Metric Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace Clasper

variable {nl nd nn ne : ℕ} {F : Type*} [TopologicalSpace F] [ChartedSpace ℂ F]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Surfaces with the decomposition of a clasper.**  The surface `F`, embedded in the interior of
`M` by `j`, contains disjoint annuli, discs and rectangles: the leaves `ψ (inl l)`, the disk-leaves
`ψ (inr (inl d))`, the nodes `ψ (inr (inr v))` and the edges `β e`.  The edges are attached along
their short sides, one end of an edge to each leaf and disk-leaf and three to each node
(`Clasper.IsRoundSurface`).  The set `γ` is disjoint from the leaves, the nodes and the edges, and
crosses the disk-leaves transversally, at interior points. -/
structure IsClasperSurface (γ : Set M) (ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool)
    (ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F) (β : Fin ne → ℂ → F) (j : F → M) : Prop
    extends IsRoundSurface ends ψ β where
  /-- The surface is mapped smoothly. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) I ∞ j
  /-- The surface does not meet itself. -/
  injective : Injective j
  /-- The surface is immersed. -/
  injective_mfderiv : ∀ y, Injective (mfderiv 𝓘(ℝ, ℂ) I j y)
  /-- The surface lies in the interior of the manifold. -/
  mem_interior : ∀ y, j y ∈ I.interior M
  /-- The leaves are disjoint from `γ`. -/
  leaf_notMem : ∀ l, ∀ ζ : ℂ, 1 / 2 ≤ ‖ζ‖ → ‖ζ‖ ≤ 1 → j (ψ (Sum.inl l) ζ) ∉ γ
  /-- The nodes are disjoint from `γ`. -/
  node_notMem : ∀ v, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → j (ψ (Sum.inr (Sum.inr v)) ζ) ∉ γ
  /-- The edges are disjoint from `γ`. -/
  edge_notMem : ∀ e, ∀ w ∈ roundBand, j (β e w) ∉ γ
  /-- The disk-leaves cross `γ` transversally, at interior points. -/
  crossesAt : ∀ d, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → j (ψ (Sum.inr (Sum.inl d)) ζ) ∈ γ →
    ‖ζ‖ < 1 ∧ CrossesAt I γ (fun z => j (ψ (Sum.inr (Sum.inl d)) z)) ζ

/-- The constituent `c` of a decomposed surface. -/
def roundImage (ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F) (j : F → M)
    (c : Fin nl ⊕ Fin nd ⊕ Fin nn) : Set M := (fun ζ => j (ψ c ζ)) '' roundPiece c

variable {I} {γ : Set M} {ends : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool}
  {ψ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → F} {β : Fin ne → ℂ → F} {j : F → M}

/-- **Decomposed surfaces have plane charts**, after small notches have been cut into the
constituents at the corners. -/
theorem IsClasperSurface.exists_isPlaneAtlas [T2Space F] (h : IsClasperSurface I γ ends ψ β j)
    (hγ : IsClosed γ) {U : Set M} (hU : IsOpen U)
    (hUβ : ∀ e, ∀ w ∈ roundBand, w.re = 0 ∨ w.re = 1 → |w.im| = 1 → j (β e w) ∈ U) :
    ∃ (ends' : Fin nl ⊕ Fin nd ⊕ Fin nn × Fin 3 ≃ Fin ne × Bool) (twist : Fin ne → Bool)
      (φ : Fin nl ⊕ Fin nd ⊕ Fin nn → ℂ → M) (piece : Fin nl ⊕ Fin nd ⊕ Fin nn → Set M),
      IsPlaneAtlas I γ (fun l => piece (Sum.inl l)) (fun d => piece (Sum.inr (Sum.inl d)))
        (fun v => piece (Sum.inr (Sum.inr v))) (fun e => (fun w => j (β e w)) '' roundBand)
        ends' twist φ ∧
      ∀ c, piece c ⊆ roundImage ψ j c ∧ roundImage ψ j c \ U ⊆ piece c := by
  obtain ⟨ends', twist, φ, hφ, hφψ⟩ := h.toIsRoundSurface.exists_isPlaneAtlas
    (U := j ⁻¹' (U \ γ)) ((hU.sdiff hγ).preimage h.contMDiff.continuous)
    fun e w hw h1 h2 => ⟨hUβ e w hw h1 h2, h.edge_notMem e w hw⟩
  have hmd : ∀ c z, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ c) z →
      mfderiv 𝓘(ℝ, ℂ) I (fun z => j (φ c z)) z =
        (mfderiv 𝓘(ℝ, ℂ) I j (φ c z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ c) z) := fun c z hz =>
    mfderiv_comp z (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hz
  have hdisc : {ζ : ℂ | ((0 : ℝ), ζ) ∈ stdDisc} = discPlane := by
    ext ζ
    simp [stdDisc, discPlane, slotCoord]
  refine ⟨ends', twist, fun c z => j (φ c z), fun c => (fun z => j (φ c z)) '' piecePlane c,
    ⟨fun c p hp => ?_, fun c p hp => ?_, fun c p hp => h.mem_interior _, fun l => ?_, fun d => ?_,
    fun v => ?_, fun x => ?_, fun x y hxy he q hq => ?_, fun c c' p hp p' hp' e => ?_, fun l => ?_,
    fun v => ?_, fun e => ?_, fun d ζ hζ hζγ => ?_⟩, fun c => ⟨?_, ?_⟩⟩
  · filter_upwards [hφ.contMDiffAt c p hp] with ζ hζ using h.contMDiff.contMDiffAt.comp ζ hζ
  · rw [hmd c _ ((hφ.contMDiffAt c p hp).self_of_nhds.mdifferentiableAt (by simp))]
    exact (h.injective_mfderiv _).comp (hφ.injective_mfderiv c p hp)
  · have h1 := congrArg (image j) (hφ.leaf_eq l)
    rwa [image_image, image_image] at h1
  · have h1 := congrArg (image j) (hφ.diskLeaf_eq d)
    rwa [image_image, image_image] at h1
  · have h1 := congrArg (image j) (hφ.node_eq v)
    rwa [image_image, image_image] at h1
  · have h1 := congrArg (image j) (hφ.edge_eq x)
    rwa [image_image, image_image] at h1
  · filter_upwards [hφ.eventually_eq x y hxy he q hq] with ζ hζ using congrArg j hζ
  · exact hφ.eq_or_exists c c' p hp p' hp' (h.injective e)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ, e⟩ := (hφψ (Sum.inl l)).1 hz
    show j (φ (Sum.inl l) z) ∉ γ
    rw [← e]
    exact h.leaf_notMem l ζ (not_lt.1 fun h' => hζ.2 (mem_ball_zero_iff.2 h'))
      (mem_closedBall_zero_iff.1 hζ.1)
  · rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ, e⟩ := (hφψ (Sum.inr (Sum.inr v))).1 hz
    show j (φ (Sum.inr (Sum.inr v)) z) ∉ γ
    rw [← e]
    exact h.node_notMem v ζ (mem_closedBall_zero_iff.1 hζ)
  · rw [disjoint_left]
    rintro _ ⟨w, hw, rfl⟩
    exact h.edge_notMem e w hw
  · set c : Fin nl ⊕ Fin nd ⊕ Fin nn := Sum.inr (Sum.inl d) with hc
    have hζ' : ζ ∈ discPlane := hdisc ▸ hζ
    obtain ⟨ξ, hξ, e⟩ := (hφψ c).1 hζ'
    have hξγ : j (ψ c ξ) ∈ γ := by
      rw [e]
      exact hζγ
    obtain ⟨h1, a, ha, ha0, hmap, hv⟩ := h.crossesAt d ξ (mem_closedBall_zero_iff.1 hξ) hξγ
    obtain ⟨z, hz, hze, hzi⟩ := (hφψ c).2 ξ hξ fun h' => h'.2 hξγ
    have hstar : ∀ w ∈ discPlane, ((0 : ℝ), w) ∈ stdStar c := fun w hw =>
      Or.inl ((mem_stdPiece_iff _ _).2 ⟨rfl, hw⟩)
    have hzζ : z = ζ := by
      rcases hφ.eq_or_exists _ _ _ (hstar z hz) _ (hstar ζ hζ') (hze.trans e) with
        h2 | ⟨x, y, hxy, -, hx, hy, -⟩
      · exact congrArg Prod.snd h2.2
      · have hslot : ∀ x, endConstituent x = c → endSlot x = 0 := by
          rintro (x | x | x) hx
          exacts [rfl, rfl, by simp [hc, endConstituent] at hx]
        exact absurd (eq_of_endConstituent_eq_of_endSlot_eq (hx.trans hy.symm)
          ((hslot x hx).trans (hslot y hy).symm)) hxy
    subst hzζ
    refine ⟨by rw [hdisc]; exact hzi h1, a, ha, ha0.trans (congrArg j e), ?_, fun h2 => hv ?_⟩
    · show _ = 𝓝[γ] (j (φ c z))
      rw [← e]
      exact hmap
    · obtain ⟨v, hv'⟩ := h2
      have hl := h.piece_diffeo c ξ hξ
      obtain ⟨v', hv''⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ c) z v)
      have h3 : mfderiv 𝓘(ℝ, ℂ) I (fun z => j (ψ c z)) ξ =
          (mfderiv 𝓘(ℝ, ℂ) I j (ψ c ξ)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (ψ c) ξ) :=
        mfderiv_comp ξ (h.contMDiff.contMDiffAt.mdifferentiableAt (by simp))
          (hl.contMDiffAt.mdifferentiableAt (by simp))
      have h4 := hmd c z
        ((hφ.contMDiffAt c _ (hstar z hz)).self_of_nhds.mdifferentiableAt (by simp))
      let D : F → ℂ →L[ℝ] E := fun y => mfderiv 𝓘(ℝ, ℂ) I j y
      have h5 : D (ψ c ξ) = D (φ c z) := congrArg D e
      refine ⟨v', ?_⟩
      rw [← hv', h3]
      exact (congrArg (D (ψ c ξ)) hv'').trans ((congrArg (fun L : ℂ →L[ℝ] E => L _) h5).trans
        (congrArg (fun L : ℂ →L[ℝ] E => L v) h4).symm)
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨ζ, hζ, e⟩ := (hφψ c).1 hz
    exact ⟨ζ, hζ, congrArg j e⟩
  · rintro _ ⟨⟨ζ, hζ, rfl⟩, h2⟩
    obtain ⟨z, hz, e, -⟩ := (hφψ c).2 ζ hζ fun h3 => h2 h3.1
    exact ⟨z, hz, congrArg j e⟩

/-- **Decomposed surfaces are graph claspers.**  A compact surface in a three-manifold with the
decomposition of a clasper is a graph clasper, after small notches have been cut into its leaves,
disk-leaves and nodes at the corners: the edges are kept, and every other constituent keeps its
points outside the given open set `U` around the corners. -/
theorem IsClasperSurface.exists_graphClasper [IsManifold I ∞ M] [T2Space M] [T2Space F]
    (hE : Module.finrank ℝ E = 3) (o : Manifold.Orientation I M)
    (h : IsClasperSurface I γ ends ψ β j) (hγ : IsClosed γ) {U : Set M} (hU : IsOpen U)
    (hUβ : ∀ e, ∀ w ∈ roundBand, w.re = 0 ∨ w.re = 1 → |w.im| = 1 → j (β e w) ∈ U) :
    ∃ (G : GraphClasper o γ) (hl : G.numLeaves = nl) (hd : G.numDiskLeaves = nd)
      (hn : G.numNodes = nn) (he : G.numEdges = ne),
      (∀ e, G.edge e = (fun w => j (β (e.cast he) w)) '' roundBand) ∧
      (∀ l, G.leaf l ⊆ roundImage ψ j (Sum.inl (l.cast hl)) ∧
        roundImage ψ j (Sum.inl (l.cast hl)) \ U ⊆ G.leaf l) ∧
      (∀ d, G.diskLeaf d ⊆ roundImage ψ j (Sum.inr (Sum.inl (d.cast hd))) ∧
        roundImage ψ j (Sum.inr (Sum.inl (d.cast hd))) \ U ⊆ G.diskLeaf d) ∧
      ∀ v, G.node v ⊆ roundImage ψ j (Sum.inr (Sum.inr (v.cast hn))) ∧
        roundImage ψ j (Sum.inr (Sum.inr (v.cast hn))) \ U ⊆ G.node v := by
  obtain ⟨ends', twist, φ, piece, hφ, hp⟩ := h.exists_isPlaneAtlas hγ hU hUβ
  obtain ⟨χ, hχ⟩ := hφ.exists_isAtlas hE o hγ
  exact ⟨⟨nl, nd, nn, ne, _, _, _, _, ends', twist, χ, hχ⟩, rfl, rfl, rfl, rfl, fun e => rfl,
    fun l => hp _, fun d => hp _, fun v => hp _⟩

end Clasper
