/-
Pushing a connected set out of one half of a chart of the total space of a quotient covering
map, equivariantly.
-/
import Canon.Lemmas.Covering.EquivariantChart
import Canon.Lemmas.Jordan.PushAcross

/-!
# Equivariant pushes in a chart of a covering space

Let `p : E → S` be a quotient covering map for a group `G` between Hausdorff spaces, and let
`c : U ≃ₜ ℂ` be a chart of an open subset of `E` in which a set `Δ` is the closed upper half
plane and a set `Δ₂` the closed lower half plane.  Let `α` be a closed connected subset of `E`
whose translates are pairwise disjoint and locally finite, and suppose that `α ∩ Δ` is a compact
subset of `U`.  Then a homeomorphism of `E` that commutes with `G`, covers a homeomorphism of
`S` isotopic to the identity, and moves only points of the translates of a compact subset of
`U`, carries `α` off `Δ`; what it does to the other points of `α` is described precisely
(`IsQuotientCoveringMap.exists_homeomorph_push_out`).

This is the step by which an arc in the universal cover of a triangulated surface is pushed out
of a lifted face that it enters and leaves through one side (`U` the open square of that side),
or into a collar of a side inside one face (`U` the open face).  The proof reads the situation
in the chart and applies `Jordan.exists_isotopy_push_across`; the two connectedness hypotheses
of that theorem come from the boundary bumping lemma
`IsPreconnected.exists_isPreconnected_subset_of_isCompact`.
-/

open Set Metric Topology

open scoped unitInterval

/-- **Boundary bumping.**  Let `α` be a connected subset of a Hausdorff space and `P` a compact
subset of `α`, not all of `α`, which contains the trace on `α` of an open set `O`.  Then every
point of `P` is joined inside `P` to a point outside `O`: its connected component in `P` is not
contained in `O`. -/
theorem IsPreconnected.exists_isPreconnected_subset_of_isCompact {X : Type*} [TopologicalSpace X]
    [T2Space X] {α P O : Set X} (hα : IsPreconnected α) (hP : IsCompact P) (hPα : P ⊆ α)
    (hO : IsOpen O) (hOP : α ∩ O ⊆ P) (hne : ¬ α ⊆ P) {z : X} (hz : z ∈ P) :
    ∃ C ⊆ P, IsPreconnected C ∧ z ∈ C ∧ ∃ w ∈ C, w ∉ O := by
  by_contra hcon
  have hsub : _root_.connectedComponentIn P z ⊆ O := by
    intro w hw
    by_contra hwO
    exact hcon ⟨_root_.connectedComponentIn P z, _root_.connectedComponentIn_subset P z,
      _root_.isPreconnected_connectedComponentIn, _root_.mem_connectedComponentIn hz, w, hw, hwO⟩
  have : CompactSpace P := isCompact_iff_compactSpace.1 hP
  -- a clopen neighbourhood of the component inside `O`
  have hcomp : ((↑) : P → X) '' connectedComponent (⟨z, hz⟩ : P) =
      _root_.connectedComponentIn P z := by
    rw [_root_.connectedComponentIn_eq_image hz]
  obtain ⟨V, hV⟩ : ∃ V : {s : Set P // IsClopen s ∧ (⟨z, hz⟩ : P) ∈ s},
      (V : Set P) ⊆ (↑) ⁻¹' O := by
    have : Nonempty {s : Set P // IsClopen s ∧ (⟨z, hz⟩ : P) ∈ s} :=
      ⟨⟨univ, isClopen_univ, mem_univ _⟩⟩
    refine exists_subset_nhds_of_compactSpace (V := fun V :
      {s : Set P // IsClopen s ∧ (⟨z, hz⟩ : P) ∈ s} => (V : Set P)) ?_ (fun V => V.2.1.1) ?_
    · intro V₁ V₂
      exact ⟨⟨V₁ ∩ V₂, V₁.2.1.inter V₂.2.1, V₁.2.2, V₂.2.2⟩, inter_subset_left,
        inter_subset_right⟩
    · intro x hx
      rw [← connectedComponent_eq_iInter_isClopen] at hx
      refine (hO.preimage continuous_subtype_val).mem_nhds (hsub ?_)
      rw [← hcomp]
      exact mem_image_of_mem _ hx
  obtain ⟨⟨hVc, hVo⟩, hzV⟩ := V.2
  obtain ⟨W, hW, hWV⟩ := isOpen_induced_iff.1 hVo
  have hVX : IsClosed (((↑) : P → X) '' (V : Set P)) :=
    (hVc.isCompact.image continuous_subtype_val).isClosed
  have himg : ((↑) : P → X) '' (V : Set P) = α ∩ (O ∩ W) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨hPα y.2, hV hy, ?_⟩
      have : y ∈ ((↑) : P → X) ⁻¹' W := by rw [hWV]; exact hy
      exact this
    · rintro ⟨hxα, hxO, hxW⟩
      have hxP : x ∈ P := hOP ⟨hxα, hxO⟩
      refine ⟨⟨x, hxP⟩, ?_, rfl⟩
      have : (⟨x, hxP⟩ : P) ∈ ((↑) : P → X) ⁻¹' W := hxW
      rwa [hWV] at this
  obtain ⟨a, haα, haP⟩ := not_subset.1 hne
  have hzimg : z ∈ ((↑) : P → X) '' (V : Set P) := ⟨⟨z, hz⟩, hzV, rfl⟩
  obtain ⟨x, hxα, hx1, hx2⟩ := hα (O ∩ W) (((↑) : P → X) '' (V : Set P))ᶜ (hO.inter hW)
    hVX.isOpen_compl (fun x hx => by
      by_cases h : x ∈ ((↑) : P → X) '' (V : Set P)
      · rw [himg] at h
        exact Or.inl h.2
      · exact Or.inr h)
    ⟨z, hPα hz, (himg ▸ hzimg : z ∈ α ∩ (O ∩ W)).2⟩
    ⟨a, haα, fun h => haP (by obtain ⟨y, -, rfl⟩ := h; exact y.2)⟩
  exact hx2 (himg ▸ ⟨hxα, hx1⟩)

/-- A finite family of positive numbers has a positive strict lower bound. -/
theorem Set.Finite.exists_pos_forall_lt {ι : Type*} {s : Set ι} (hs : s.Finite) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 < f i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ < f i := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun i hi => absurd hi (notMem_empty i)⟩
  | @insert a s _ _ ih =>
    obtain ⟨δ, hδ, h⟩ := ih fun i hi => hf i (mem_insert_of_mem a hi)
    have ha := hf a (mem_insert a s)
    refine ⟨min δ (f a / 2), lt_min hδ (by positivity), ?_⟩
    rintro i (rfl | hi)
    · exact (min_le_right _ _).trans_lt (by linarith)
    · exact (min_le_left _ _).trans_lt (h i hi)

namespace IsQuotientCoveringMap

variable {E S : Type*} [TopologicalSpace E] [TopologicalSpace S] {p : E → S} {G : Type*} [Group G]
  [MulAction G E]

/-- **Pushing a connected set out of one half of a chart, equivariantly.**  Let `p : E → S` be a
quotient covering map for `G` between Hausdorff spaces and `c : U ≃ₜ ℂ` a chart of an open subset
of `E` in which `Δ` is the closed upper half plane and `Δ₂` the closed lower half plane.  Suppose
that no translation other than the identity maps a point of `U ∩ Δ` to a point of `U ∩ Δ`, nor
a point of `U ∩ Δ₂` to a point of `U ∩ Δ₂`, and that a translation other than the identity which
maps some point of `U` into `Δ` maps `Δ₂` into `Δ`.  Let `α` be a closed connected set with
pairwise disjoint, locally finite translates, none of them a compact subset of `U`, such that
`α ∩ Δ` is a compact subset of `U`.

Then there are a homeomorphism `Φ` of `E` commuting with `G`, covering a homeomorphism of `S`
isotopic to the identity and fixing every point outside the translates of a compact subset of
`U`, such that `Φ` maps `α` off `Δ`.  Moreover a point `x` of `α` that is moved by `Φ` lies,
with its image, in one translate `g⁻¹ • U`, and either `g = 1` and the image is off `Δ`, or the
translate `g • α` crosses the common part of `Δ` and `Δ₂` in `U`, or `g • x` and the image of
`g • x` are both off `Δ`. -/
theorem exists_homeomorph_push_out [T2Space E] [T2Space S] (hp : IsQuotientCoveringMap p G)
    {U Δ Δ₂ α : Set E} (hU : IsOpen U) (c : U ≃ₜ ℂ)
    (hΔ : ∀ u : U, 0 ≤ (c u).im ↔ (u : E) ∈ Δ) (hΔ₂ : ∀ u : U, (c u).im ≤ 0 ↔ (u : E) ∈ Δ₂)
    (hΔG : ∀ g : G, g ≠ 1 → ∀ x ∈ U, x ∈ Δ → g • x ∈ U → g • x ∉ Δ)
    (hΔ₂G : ∀ g : G, g ≠ 1 → ∀ x ∈ U, x ∈ Δ₂ → g • x ∈ U → g • x ∉ Δ₂)
    (hswap : ∀ g : G, g ≠ 1 → ∀ x ∈ U, g • x ∈ Δ → ∀ y ∈ Δ₂, g • y ∈ Δ)
    (hα : IsPreconnected α) (hαc : IsClosed α)
    (hαG : ∀ g : G, g ≠ 1 → Disjoint ((g • ·) '' α) α)
    (hαlf : LocallyFinite fun g : G => (g • ·) '' α)
    (hαU : ∀ g : G, (g • ·) '' α ⊆ U → ¬ IsCompact α)
    (hK : IsCompact (α ∩ Δ)) (hKU : α ∩ Δ ⊆ U) :
    ∃ (Φ : E ≃ₜ E) (φ : S ≃ₜ S) (C₀ : Set E),
      (∀ (g : G) (e : E), Φ (g • e) = g • Φ e) ∧ (∀ e, φ (p e) = p (Φ e)) ∧
      (Homeomorph.refl S).IsotopicB φ ∧ IsCompact C₀ ∧ C₀ ⊆ U ∧
      (∀ x, (∀ g : G, g • x ∉ C₀) → Φ x = x) ∧ (∀ x ∈ α, Φ x ∉ Δ) ∧
      ∀ x ∈ α, Φ x = x ∨ ∃ g : G, g • x ∈ U ∧ g • Φ x ∈ U ∧
        ((g = 1 ∧ g • Φ x ∉ Δ) ∨ (∃ x' ∈ α, g • x' ∈ U ∧ g • x' ∈ Δ ∧ g • x' ∈ Δ₂) ∨
          (g • x ∉ Δ ∧ g • Φ x ∉ Δ)) := by
  classical
  have := hp.toContinuousConstSMul
  -- the chart, read as a map from the plane
  obtain ⟨j, hj⟩ : ∃ j : ℂ → E, ∀ z, j z = (c.symm z : E) := ⟨fun z => (c.symm z : E), fun _ => rfl⟩
  have hjc : Continuous j := by
    have h : j = fun z => (c.symm z : E) := funext hj
    rw [h]
    exact continuous_subtype_val.comp c.symm.continuous
  have hjU : ∀ z, j z ∈ U := fun z => by rw [hj]; exact (c.symm z).2
  have hjinj : Function.Injective j := fun z w h => by
    rw [hj, hj] at h
    exact c.symm.injective (Subtype.ext h)
  have hjc' : ∀ u : U, j (c u) = u := fun u => by rw [hj, c.symm_apply_apply]
  have hcj : ∀ z, c ⟨j z, hjU z⟩ = z := fun z => by
    have h : (⟨j z, hjU z⟩ : U) = c.symm z := Subtype.ext (hj z)
    rw [h, c.apply_symm_apply]
  have hjopen : IsOpenMap j := by
    have h : j = fun z => (c.symm z : E) := funext hj
    rw [h]
    exact hU.isOpenMap_subtype_val.comp c.symm.isOpenMap
  have hjΔ : ∀ z, 0 ≤ z.im ↔ j z ∈ Δ := fun z => by
    have h := hΔ ⟨j z, hjU z⟩
    rwa [hcj] at h
  have hjΔ₂ : ∀ z, z.im ≤ 0 ↔ j z ∈ Δ₂ := fun z => by
    have h := hΔ₂ ⟨j z, hjU z⟩
    rwa [hcj] at h
  have hjex : ∀ x ∈ U, ∃ z, j z = x := fun x hx => ⟨c ⟨x, hx⟩, hjc' ⟨x, hx⟩⟩
  have hjpre : ∀ {C : Set E}, C ⊆ U → IsPreconnected C → IsPreconnected (j ⁻¹' C) := by
    intro C hCU hC
    have h1 : IsPreconnected (((↑) : U → E) ⁻¹' C) := by
      rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,
        image_preimage_eq_of_subset (by simpa using hCU)]
      exact hC
    have h2 : j ⁻¹' C = c '' (((↑) : U → E) ⁻¹' C) := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨j z, hjU z⟩, hz, hcj z⟩
      · rintro ⟨u, hu, rfl⟩
        show j (c u) ∈ C
        rw [hjc']
        exact hu
    rw [h2]
    exact h1.image c c.continuous.continuousOn
  have hjcomp : ∀ {C : Set ℂ}, IsCompact C → IsCompact (j '' C) := fun hC => hC.image hjc
  -- translates
  have hsmulc : ∀ (g : G) {C : Set E}, IsClosed C → IsClosed ((g • ·) '' C) := fun g C hC =>
    (Homeomorph.smul g).isClosed_image.2 hC
  -- the compact set, in the chart
  have hK' : IsCompact (j ⁻¹' (α ∩ Δ)) := by
    have h1 : IsCompact (((↑) : U → E) ⁻¹' (α ∩ Δ)) :=
      (Topology.IsInducing.subtypeVal.isCompact_preimage_iff (by simpa using hKU)).2 hK
    have h2 : j ⁻¹' (α ∩ Δ) = c '' (((↑) : U → E) ⁻¹' (α ∩ Δ)) := by
      ext z
      constructor
      · intro hz
        exact ⟨⟨j z, hjU z⟩, hz, hcj z⟩
      · rintro ⟨u, hu, rfl⟩
        show j (c u) ∈ α ∩ Δ
        rw [hjc']
        exact hu
    rw [h2]
    exact h1.image c.continuous
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_ball (0 : ℂ)
  -- the protected set: the translates of `α` that do not cross the axis
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Set G, ∀ g, g ∈ Γ ↔
      g ≠ 1 ∧ ∀ x' ∈ α, ¬ (g • x' ∈ U ∧ g • x' ∈ Δ ∧ g • x' ∈ Δ₂) := ⟨_, fun _ => Iff.rfl⟩
  have hZ : IsClosed (⋃ g : Γ, ((g : G) • ·) '' α) :=
    (hαlf.comp_injective Subtype.val_injective).isClosed_iUnion fun g => hsmulc g hαc
  have hAcl : IsClosed ({z : ℂ | 0 ≤ z.im} ∩ j ⁻¹' (⋃ g : Γ, ((g : G) • ·) '' α)) :=
    (isClosed_le continuous_const Complex.continuous_im).inter (hZ.preimage hjc)
  have hA0 : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ j ⁻¹' (⋃ g : Γ, ((g : G) • ·) '' α), 0 < z.im := by
    rintro z ⟨hz0, hz⟩
    obtain ⟨g, x', hx', hx'z⟩ := mem_iUnion.1 hz
    refine lt_of_le_of_ne hz0 fun h0 => ((hΓ g).1 g.2).2 x' hx' ?_
    have hx'z' : (g : G) • x' = j z := hx'z
    rw [hx'z']
    exact ⟨hjU z, (hjΔ z).1 h0.le, (hjΔ₂ z).1 h0.ge⟩
  have hKA : Disjoint (j ⁻¹' (α ∩ Δ))
      ({z : ℂ | 0 ≤ z.im} ∩ j ⁻¹' (⋃ g : Γ, ((g : G) • ·) '' α)) := by
    rw [disjoint_left]
    rintro z hzK ⟨-, hz⟩
    obtain ⟨g, hg⟩ := mem_iUnion.1 hz
    exact (hαG g ((hΓ g).1 g.2).1).le_bot ⟨hg, hzK.1⟩
  have hK0 : ∀ z ∈ j ⁻¹' (α ∩ Δ), 0 ≤ z.im := fun z hz => (hjΔ z).2 hz.2
  -- the open upper half of the chart
  have hOopen : ∀ ρ : ℝ, IsOpen (j '' (ball 0 ρ ∩ {z : ℂ | 0 < z.im})) := fun ρ =>
    hjopen _ (isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im))
  have hKc : ∀ z ∈ j ⁻¹' (α ∩ Δ), ∃ C ⊆ j ⁻¹' (α ∩ Δ), IsPreconnected C ∧ z ∈ C ∧
      ∃ w ∈ C, w.im = 0 := by
    intro z hz
    have hO : IsOpen (j '' {z : ℂ | 0 < z.im}) :=
      hjopen _ (isOpen_lt continuous_const Complex.continuous_im)
    obtain ⟨C, hCP, hC, hzC, w, hwC, hwO⟩ :=
      hα.exists_isPreconnected_subset_of_isCompact hK inter_subset_left hO
        (by
          rintro x ⟨hxα, z', hz', rfl⟩
          exact ⟨hxα, (hjΔ z').1 (le_of_lt hz')⟩)
        (fun h => hαU 1 (by simpa using h.trans hKU)
          (by rwa [inter_eq_left.2 fun x hx => (h hx).2] at hK)) hz
    obtain ⟨w', rfl⟩ := hjex w (hKU (hCP hwC))
    refine ⟨j ⁻¹' C, preimage_mono hCP, hjpre (hCP.trans hKU) hC, hzC, w', hwC, ?_⟩
    have h1 : 0 ≤ w'.im := (hjΔ w').2 (hCP hwC).2
    have h2 : ¬ 0 < w'.im := fun h => hwO ⟨w', h, rfl⟩
    linarith
  have hAc : ∀ z ∈ {z : ℂ | 0 ≤ z.im} ∩ j ⁻¹' (⋃ g : Γ, ((g : G) • ·) '' α), ∀ ρ : ℝ,
      ∃ C ⊆ {z : ℂ | 0 ≤ z.im} ∩ j ⁻¹' (⋃ g : Γ, ((g : G) • ·) '' α), IsPreconnected C ∧ z ∈ C ∧
        ∃ w ∈ C, ρ < ‖w‖ := by
    rintro z ⟨hz0, hz⟩ ρ
    obtain ⟨g, hg⟩ := mem_iUnion.1 hz
    obtain ⟨ρ', hρ', hzρ'⟩ : ∃ ρ' : ℝ, ρ < ρ' ∧ ‖z‖ < ρ' :=
      ⟨max ρ ‖z‖ + 1, by linarith [le_max_left ρ ‖z‖], by linarith [le_max_right ρ ‖z‖]⟩
    have hPc : IsCompact (((g : G) • ·) '' α ∩ j '' (closedBall 0 ρ' ∩ {z : ℂ | 0 ≤ z.im})) :=
      (hjcomp ((isCompact_closedBall 0 ρ').inter_right
        (isClosed_le continuous_const Complex.continuous_im))).inter_left (hsmulc g hαc)
    have hPU : ((g : G) • ·) '' α ∩ j '' (closedBall 0 ρ' ∩ {z : ℂ | 0 ≤ z.im}) ⊆ U := by
      rintro x ⟨-, z', -, rfl⟩
      exact hjU z'
    obtain ⟨C, hCP, hC, hzC, w, hwC, hwO⟩ :=
      (hα.image _ (continuous_const_smul (g : G)).continuousOn
        ).exists_isPreconnected_subset_of_isCompact hPc inter_subset_left (hOopen ρ')
        (by
          rintro x ⟨hxα, z', hz', rfl⟩
          exact ⟨hxα, z', ⟨ball_subset_closedBall hz'.1, (le_of_lt hz'.2 : 0 ≤ z'.im)⟩, rfl⟩)
        (fun h => hαU g (h.trans hPU) (by
          have h1 : IsCompact (((g : G) • ·) '' α) := by
            rwa [inter_eq_left.2 fun x hx => (h hx).2] at hPc
          have h2 : α = (((g : G)⁻¹ • ·) '' (((g : G) • ·) '' α)) := by
            rw [image_image]
            simp
          rw [h2]
          exact h1.image (continuous_const_smul _)))
        (z := j z) ⟨hg, z, ⟨mem_closedBall_zero_iff.2 hzρ'.le, hz0⟩, rfl⟩
    obtain ⟨hwα, w', ⟨hw'ρ, hw'0⟩, rfl⟩ := hCP hwC
    refine ⟨j ⁻¹' C, ?_, hjpre (hCP.trans hPU) hC, hzC, w', hwC, ?_⟩
    · intro v hv
      obtain ⟨hvα, v', ⟨-, hv'0⟩, hv'⟩ := hCP hv
      rw [hjinj hv'] at hv'0
      exact ⟨hv'0, mem_iUnion.2 ⟨g, hvα⟩⟩
    · by_contra hcon
      have h0 : w'.im = 0 := by
        by_contra h0
        exact hwO ⟨w', ⟨mem_ball_zero_iff.2 (by
          rcases lt_or_eq_of_le (mem_closedBall_zero_iff.1 hw'ρ) with h | h
          · exact h
          · exact absurd (h ▸ hρ') hcon), lt_of_le_of_ne hw'0 (Ne.symm h0)⟩, rfl⟩
      obtain ⟨x', hx', hx'w⟩ := hwα
      refine ((hΓ g).1 g.2).2 x' hx' ?_
      have hx'w' : (g : G) • x' = j w' := hx'w
      rw [hx'w']
      exact ⟨hjU w', (hjΔ w').1 h0.ge, (hjΔ₂ w').1 h0.le⟩
  -- the ball of the chart, and the translations that bring it back onto itself
  have hBc : IsCompact (j '' closedBall 0 (R + 2)) := hjcomp (isCompact_closedBall 0 (R + 2))
  have hfin : {g : G | g ≠ 1 ∧ ((g • ·) '' (j '' closedBall 0 (R + 2)) ∩
      j '' closedBall 0 (R + 2)).Nonempty}.Finite :=
    ((hp.locallyFinite_smul_of_isCompact hBc).finite_nonempty_inter_compact hBc).subset
      fun g hg => hg.2
  -- a translate of the upper half of the ball meets the ball below the axis only
  have hM : ∀ g : G, g ≠ 1 → ∃ d : ℝ, 0 < d ∧ ∀ z z' : ℂ, ‖z‖ ≤ R + 2 → ‖z'‖ ≤ R + 2 →
      0 ≤ z'.im → j z = g • j z' → z.im ≤ -d := by
    intro g hg
    have hMc : IsCompact (closedBall (0 : ℂ) (R + 2) ∩
        j ⁻¹' ((g • ·) '' (j '' (closedBall 0 (R + 2) ∩ {z : ℂ | 0 ≤ z.im})))) :=
      (isCompact_closedBall 0 (R + 2)).inter_right
        ((hsmulc g (hjcomp ((isCompact_closedBall 0 (R + 2)).inter_right
          (isClosed_le continuous_const Complex.continuous_im))).isClosed).preimage hjc)
    obtain ⟨d, hd, hdM⟩ := hMc.exists_forall_le' (f := fun z : ℂ => -z.im)
      Complex.continuous_im.neg.continuousOn (a := 0) (by
        rintro z ⟨-, x, ⟨z', ⟨-, hz'0⟩, rfl⟩, hx⟩
        have hx' : g • j z' = j z := hx
        have h1 : g • j z' ∉ Δ :=
          hΔG g hg (j z') (hjU z') ((hjΔ z').1 hz'0) (by rw [hx']; exact hjU z)
        rw [hx'] at h1
        have h2 : ¬ 0 ≤ z.im := fun h => h1 ((hjΔ z).1 h)
        show 0 < -z.im
        linarith)
    refine ⟨d, hd, fun z z' hz hz' hz'0 hzz' => ?_⟩
    have h1 := hdM z ⟨mem_closedBall_zero_iff.2 hz, j z',
      ⟨z', ⟨mem_closedBall_zero_iff.2 hz', hz'0⟩, rfl⟩, hzz'.symm⟩
    linarith
  choose! d hd hdM using hM
  obtain ⟨δ, hδ, hδd⟩ := hfin.exists_pos_forall_lt (f := d) fun g hg => hd g hg.1
  -- the push in the chart
  obtain ⟨Ψ, hΨc, hΨ0, hΨfix, hΨK, hΨlow⟩ :=
    Jordan.exists_isotopy_push_across hK' hAcl hKA hR hK0 hA0 hKc hAc hδ
  have hCδ : IsCompact (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im}) :=
    (isCompact_closedBall 0 (R + 2)).inter_right
      (isClosed_le continuous_const Complex.continuous_im)
  have hΨC : ∀ t, ∀ z, z ∉ closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im} → Ψ t z = z := by
    intro t z hz
    refine hΨfix t z ?_
    by_contra hcon
    push Not at hcon
    exact hz ⟨mem_closedBall_zero_iff.2 hcon.1.le, hcon.2.1.le⟩
  have hC₀ : (fun u : U => (u : E)) '' (c ⁻¹' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im})) =
      j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im}) := by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨c u, hu, hjc' u⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨j z, hjU z⟩, by rw [mem_preimage, hcj]; exact hz, rfl⟩
  -- the translates of the support are pairwise disjoint
  have hdisj : ∀ g : G, ((g • ·) '' (j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im})) ∩
      j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im})).Nonempty → g = 1 := by
    rintro g ⟨x, ⟨y, ⟨z', hz', rfl⟩, hyx⟩, ⟨z, hz, rfl⟩⟩
    have hyx' : g • j z' = j z := hyx
    by_contra hg
    rcases le_or_gt 0 z'.im with h0 | h0
    · have h1 := hdM g hg z z' (mem_closedBall_zero_iff.1 hz.1) (mem_closedBall_zero_iff.1 hz'.1)
        h0 hyx'.symm
      have h2 := hδd g ⟨hg, j z, ⟨j z', ⟨z', hz'.1, rfl⟩, hyx'⟩, ⟨z, hz.1, rfl⟩⟩
      have h3 : -δ ≤ z.im := hz.2
      linarith
    · rcases le_or_gt 0 z.im with h1 | h1
      · have hg' : g⁻¹ ≠ 1 := inv_ne_one.2 hg
        have hyx'' : j z' = g⁻¹ • j z := by rw [← hyx', inv_smul_smul]
        have h2 := hdM g⁻¹ hg' z' z (mem_closedBall_zero_iff.1 hz'.1)
          (mem_closedBall_zero_iff.1 hz.1) h1 hyx''
        have h3 := hδd g⁻¹ ⟨hg', j z', ⟨j z, ⟨z, hz.1, rfl⟩, hyx''.symm⟩, ⟨z', hz'.1, rfl⟩⟩
        have h4 : -δ ≤ z'.im := hz'.2
        linarith
      · exact hΔ₂G g hg (j z') (hjU z') ((hjΔ₂ z').1 h0.le) (by rw [hyx']; exact hjU z)
          (by rw [hyx']; exact (hjΔ₂ z).1 h1.le)
  obtain ⟨Φ, φ, hΦG, hφ, hΦC, hΦid, hiso⟩ := hp.exists_homeomorph_isotopicB_of_chart hU c hCδ Ψ
    hΨc hΨ0 hΨC (by rw [hC₀]; exact hdisj)
  rw [hC₀] at hΦid
  have hΦj : ∀ (g : G) (z : ℂ), z ∈ closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im} →
      Φ (g • j z) = g • j (Ψ 1 z) := by
    intro g z hz
    have h1 := hΦC g ⟨j z, hjU z⟩ (by rw [hcj]; exact hz)
    rwa [hcj, ← hj] at h1
  -- the points of `α ∩ Δ` lie in the support
  have hKmem : ∀ x ∈ α, x ∈ Δ → ∃ z, j z = x ∧
      z ∈ closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im} ∧ 0 ≤ z.im := by
    intro x hxα hxΔ
    obtain ⟨z, rfl⟩ := hjex x (hKU ⟨hxα, hxΔ⟩)
    have h1 : z ∈ j ⁻¹' (α ∩ Δ) := ⟨hxα, hxΔ⟩
    have h2 := mem_ball_zero_iff.1 (hR h1)
    have h3 := hK0 z h1
    exact ⟨z, rfl, ⟨mem_closedBall_zero_iff.2 (by linarith), by show -δ ≤ z.im; linarith⟩, h3⟩
  -- the image of a point of `α` in a translate of the support
  have hcase : ∀ x, ∀ (g : G) (z : ℂ), z ∈ closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im} →
      g • x = j z → Φ x = g⁻¹ • j (Ψ 1 z) := by
    intro x g z hz hgx
    have h1 := hΦj g⁻¹ z hz
    rwa [← hgx, inv_smul_smul] at h1
  have hone : ∀ x ∈ α, ∀ z : ℂ, x = j z → (Ψ 1 z).im < 0 := by
    intro x hx z hxz
    rcases le_or_gt 0 z.im with h0 | h0
    · exact hΨK z ⟨hxz ▸ hx, (hjΔ z).1 h0⟩
    · exact hΨlow z h0
  -- a translate of `α` that does not cross the axis is not moved above the axis
  have hprot : ∀ (g : G), g ∈ Γ → ∀ x ∈ α, ∀ z : ℂ, g • x = j z → 0 ≤ z.im → Ψ 1 z = z := by
    intro g hg x hx z hgx h0
    exact hΨfix 1 z (Or.inr (Or.inr ⟨h0, mem_iUnion.2 ⟨⟨g, hg⟩, x, hx, hgx⟩⟩))
  refine ⟨Φ, φ, j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im}), hΦG, hφ, hiso,
    hjcomp hCδ, ?_, hΦid, ?_, ?_⟩
  · rintro x ⟨z, -, rfl⟩
    exact hjU z
  · intro x hx hΦx
    by_cases h : ∃ g : G, g • x ∈ j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im})
    · obtain ⟨g, z, hz, hgx⟩ := h
      have hΦx' := hcase x g z hz hgx.symm
      by_cases hg : g = 1
      · subst hg
        rw [one_smul] at hgx
        rw [inv_one, one_smul] at hΦx'
        rw [hΦx'] at hΦx
        have h1 := hone x hx z hgx.symm
        have h2 := (hjΔ _).2 hΦx
        linarith
      · have hsw : ∀ y ∈ Δ₂, g⁻¹ • y ∈ Δ :=
          hswap g⁻¹ (inv_ne_one.2 hg) (j (Ψ 1 z)) (hjU _) (hΦx' ▸ hΦx)
        have hxg : g⁻¹ • j z = x := by rw [hgx, inv_smul_smul]
        rcases le_or_gt 0 z.im with h0 | h0
        · -- the translate does not cross the axis, so the point is not moved
          have hgΓ : g ∈ Γ := by
            refine (hΓ g).2 ⟨hg, fun x' hx' hcross => ?_⟩
            have h1 : x' ∈ Δ := by
              have h2 := hsw _ hcross.2.2
              rwa [inv_smul_smul] at h2
            exact hΔG g hg x' (hKU ⟨hx', h1⟩) h1 hcross.1 hcross.2.1
          rw [hΦx', hprot g hgΓ x hx z hgx.symm h0, hxg] at hΦx
          obtain ⟨z₀, hz₀, hz₀C, -⟩ := hKmem x hx hΦx
          exact hg (hdisj g ⟨j z, ⟨j z₀, ⟨z₀, hz₀C, rfl⟩, by
            show g • j z₀ = j z
            rw [hz₀, hgx]⟩, ⟨z, hz, rfl⟩⟩)
        · -- the point comes from `α ∩ Δ`, which the thin part of the support misses
          have h1 : x ∈ Δ := by
            have h2 := hsw _ ((hjΔ₂ z).1 h0.le)
            rwa [hxg] at h2
          obtain ⟨z₀, hz₀, hz₀C, hz₀0⟩ := hKmem x hx h1
          have hzz₀ : j z = g • j z₀ := by rw [hz₀, hgx]
          have h2 := hdM g hg z z₀ (mem_closedBall_zero_iff.1 hz.1)
            (mem_closedBall_zero_iff.1 hz₀C.1) hz₀0 hzz₀
          have h3 := hδd g ⟨hg, j z, ⟨j z₀, ⟨z₀, hz₀C.1, rfl⟩, hzz₀.symm⟩, ⟨z, hz.1, rfl⟩⟩
          have h4 : -δ ≤ z.im := hz.2
          linarith
    · push Not at h
      rw [hΦid x h] at hΦx
      obtain ⟨z₀, hz₀, hz₀C, -⟩ := hKmem x hx hΦx
      exact h 1 (by rw [one_smul]; exact ⟨z₀, hz₀C, hz₀⟩)
  · intro x hx
    by_cases h : ∃ g : G, g • x ∈ j '' (closedBall (0 : ℂ) (R + 2) ∩ {z : ℂ | -δ ≤ z.im})
    · obtain ⟨g, z, hz, hgx⟩ := h
      have hΦx' := hcase x g z hz hgx.symm
      have hgΦ : g • Φ x = j (Ψ 1 z) := by rw [hΦx', smul_inv_smul]
      by_cases hg : g = 1
      · refine Or.inr ⟨g, hgx ▸ hjU z, hgΦ ▸ hjU _, Or.inl ⟨hg, ?_⟩⟩
        subst hg
        rw [one_smul] at hgx
        rw [hgΦ]
        intro h1
        have h2 := hone x hx z hgx.symm
        have h3 := (hjΔ _).2 h1
        linarith
      · by_cases hcross : ∃ x' ∈ α, g • x' ∈ U ∧ g • x' ∈ Δ ∧ g • x' ∈ Δ₂
        · exact Or.inr ⟨g, hgx ▸ hjU z, hgΦ ▸ hjU _, Or.inr (Or.inl hcross)⟩
        · have hgΓ : g ∈ Γ := (hΓ g).2 ⟨hg, fun x' hx' h => hcross ⟨x', hx', h⟩⟩
          rcases le_or_gt 0 z.im with h0 | h0
          · left
            rw [hΦx', hprot g hgΓ x hx z hgx.symm h0, hgx, inv_smul_smul]
          · refine Or.inr ⟨g, hgx ▸ hjU z, hgΦ ▸ hjU _, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
            · rw [← hgx]
              intro h1
              have h2 := (hjΔ z).2 h1
              linarith
            · rw [hgΦ]
              intro h1
              have h2 := (hjΔ _).2 h1
              have h3 := hΨlow z h0
              linarith
    · push Not at h
      exact Or.inl (hΦid x h)

end IsQuotientCoveringMap
