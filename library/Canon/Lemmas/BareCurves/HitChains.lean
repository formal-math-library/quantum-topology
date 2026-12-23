/-
The number of hits of a surface and a four-chain that moves.
-/
import Canon.Lemmas.BareCurves.CurveValue
import Canon.Lemmas.BareCurves.HitParts

/-!
# Hits with moving chains

A part of a surface without boundary hits a proper four-chain in a compact set, as long as it does
not meet the boundary of the chain.

## Main results

* `BareCurves.hasHits_comp_iff`: the number of hits under oriented diffeomorphisms of the chain.
* `BareCurves.IsMovingChain`: families of chains that are proper over a manifold.
* `BareCurves.IsMovingChain.hasHits`: the number of hits is the same when surface and chain move.
-/

open Filter Function Manifold Set SignedZeros SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {W' : Type} [TopologicalSpace W'] [ChartedSpace (EuclideanHalfSpace 4) W']
  [IsManifold (𝓡∂ 4) ∞ W'] {o : Manifold.Orientation (𝓡∂ 4) W} {o' : Manifold.Orientation (𝓡∂ 4) W'}
  {K : Set S} {f : S → Room} {n : ℤ}

/-- One half of `hasHits_comp_iff`. -/
private theorem HasHits.of_diffeomorph (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hφ : o.Preserves o' φ)
    {g : W → Room} {g' : W' → Room} (hg : g' ∘ φ = g) (h : HasHits o K f g n) :
    HasHits o' K f g' n := by
  subst hg
  obtain ⟨κ, κ', hκ, hκ', h⟩ := h
  obtain ⟨μ, hμ⟩ := exists_isInsideAtlas o'
  have hloc (w : W) : IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ φ w := φ.isLocalDiffeomorph w
  have hint (w : W) : w ∈ (𝓡∂ 4).interior W ↔ φ w ∈ (𝓡∂ 4).interior W' :=
    (hloc w).isInteriorPoint_iff (by simp)
  let Φ (w : (𝓡∂ 4).interior W) : (𝓡∂ 4).interior W' := ⟨φ w, (hint w).1 w.2⟩
  have hΦ : IsOpenEmbedding Φ := IsOpenEmbedding.of_comp _
    ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).isOpenEmbedding_subtypeVal
      (φ.toHomeomorph.isOpenEmbedding.comp
        ((𝓡∂ 4).isOpen_interior (n := ∞) (by simp)).isOpenEmbedding_subtypeVal)
  refine ⟨κ, μ, hκ, hμ, HasZeroNumber.of_comp (Φ := fun r => (r.1, Φ r.2)) h
    (hκ.isOrientedAtlas.prod hμ.isOrientedAtlas) (hκ.isOrientedAtlas.prod hκ'.isOrientedAtlas)
    ⟨fun r hr => hr, fun r _ r' _ h => ?_, fun r hr => ?_⟩ (fun r _ => ?_) fun r _ => ?_⟩
  · exact Prod.ext (Prod.ext_iff.1 h).1 (hΦ.injective (Prod.ext_iff.1 h).2)
  · refine ⟨(r.1, ⟨φ.symm r.2, (hint _).2 (by simp)⟩), hr, Prod.ext rfl (Subtype.ext ?_)⟩
    simp [Φ]
  · rw [nhds_prod_eq, nhds_prod_eq, ← hΦ.map_nhds_eq]
    exact (prod_map_map_eq' id Φ _ _).symm
  · have hs := hκ.isOrientedAtlas.mem_source r.1
    have hs' := hκ'.isOrientedAtlas.mem_source r.2
    obtain ⟨h6, h7⟩ := contDiffAt_and_det_pos_of_preservesAt (hκ.contMDiffOn r.1)
      (hκ.preservesAt r.1) (T := (κ r.1).symm) (x := κ r.1 r.1)
      ((hκ.contMDiffOn r.1).contMDiffAt ((κ r.1).open_target.mem_nhds ((κ r.1).map_source hs)))
      (hκ.preservesAt r.1 _ ((κ r.1).map_source hs)) (by rwa [(κ r.1).left_inv hs])
    have h3 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞
        (fun x => ((κ' r.2).symm x : W)) (κ' r.2 r.2) :=
      (hκ'.contMDiffOn r.2).contMDiffAt ((κ' r.2).open_target.mem_nhds ((κ' r.2).map_source hs'))
    obtain ⟨h6', h7'⟩ := contDiffAt_and_det_pos_of_preservesAt (hμ.contMDiffOn (Φ r.2))
      (hμ.preservesAt _) (T := Φ ∘ (κ' r.2).symm) (x := κ' r.2 r.2)
      (φ.contMDiff.contMDiffAt.comp (κ' r.2 r.2) h3)
      ((hφ _).comp (hκ'.preservesAt r.2 _ ((κ' r.2).map_source hs'))
        (φ.contMDiff.mdifferentiable (by simp) _) (h3.mdifferentiableAt (by simp))) (by
        rw [Function.comp_apply, (κ' r.2).left_inv hs']
        exact hμ.isOrientedAtlas.mem_source _)
    refine ⟨h6.prodMap h6', (mul_pos h7 h7').trans_eq ?_⟩
    refine Eq.trans ?_ (congrArg ContinuousLinearMap.det (HasFDerivAt.prodMap
      (p := (κ r.1 r.1, κ' r.2 r.2)) (h6.differentiableAt (by simp)).hasFDerivAt
        (h6'.differentiableAt (by simp)).hasFDerivAt).fderiv).symm
    exact (LinearMap.det_prodMap _ _).symm

/-- **The number of hits under an oriented diffeomorphism** of the chain. -/
theorem hasHits_comp_iff (φ : W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W') (hφ : o.Preserves o' φ) {g : W' → Room} :
    HasHits o K f (g ∘ φ) n ↔ HasHits o' K f g n := by
  refine ⟨fun h => h.of_diffeomorph φ hφ rfl, fun h =>
    h.of_diffeomorph φ.symm (hφ.diffeomorph_symm) (funext fun w => ?_)⟩
  rw [comp_apply, comp_apply, φ.apply_symm_apply]

/-- The number of hits is what it is defined to be. -/
theorem HasHits.hitNumber_eq [T2Space W] {g : W → Room} (hK : IsOpen K) (hf : ContinuousOn f K)
    (hg : Continuous g) (h : HasHits o K f g n) : hitNumber o K f g = n := by
  have h' : ∃ n, HasHits o K f g n := ⟨n, h⟩
  rw [hitNumber, dif_pos h']
  exact h'.choose_spec.unique hK hf hg h

variable {X : Type*} [TopologicalSpace X] {L : Set X} {C : ℝ × W → X}

/-- The chains `C (s, ·)` in `X` have their boundary on the set `L`, and those for `0 ≤ s ≤ 1` are
proper together. -/
structure IsMovingChain (L : Set X) (C : ℝ × W → X) : Prop where
  continuous : Continuous C
  mem_of_mem_boundary : ∀ s, ∀ w ∈ (𝓡∂ 4).boundary W, C (s, w) ∈ L
  exists_isCompact : ∀ Z, IsCompact Z → ∃ Y, IsCompact Y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ w, C (s, w) ∈ Z → w ∈ Y

namespace IsMovingChain

omit [IsManifold (𝓡∂ 4) ∞ W] in
/-- Proper families of chains, with a change of the time. -/
theorem of_isProperMap {D : ℝ × W → X} (hD : IsProperMap fun q : ℝ × W => (q.1, D q))
    (hDL : ∀ s, ∀ w ∈ (𝓡∂ 4).boundary W, D (s, w) ∈ L) {τ : ℝ → ℝ} (hτ : Continuous τ) :
    IsMovingChain L fun q : ℝ × W => D (τ q.1, q.2) where
  continuous := (continuous_snd.comp hD.continuous).comp (by fun_prop)
  mem_of_mem_boundary s := hDL (τ s)
  exists_isCompact Z hZ := ⟨_, (hD.isCompact_preimage
    ((isCompact_Icc.image hτ).prod hZ)).image continuous_snd, fun s hs w hw =>
      ⟨(τ s, w), ⟨mem_image_of_mem τ hs, hw⟩, rfl⟩⟩

variable (hC : IsMovingChain L C) (hK : IsCompact K) (hKb : Disjoint K ((𝓡∂ 2).boundary S))
  {F : ℝ × S → X} (hF : Continuous F) (hFL : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ K, F (s, p) ∉ L)
  {room : X → Room} (hr : Continuous room) (hri : Injective room)

include hC hK hKb hF hFL hr hri

omit [BorderedRiemannSurface S] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The hits of a surface that does not meet the boundary of the chain are a compact set. -/
theorem isCompact_hits : IsCompact {q : ℝ × S × W | q.1 ∈ Icc 0 1 ∧
    q.2 ∈ hitSet K (fun p => room (F (q.1, p))) fun w => room (C (q.1, w))} := by
  obtain ⟨Y, hY, hCY⟩ := hC.exists_isCompact (F '' Icc 0 1 ×ˢ K) ((isCompact_Icc.prod hK).image hF)
  have hCc := hC.continuous
  convert (isCompact_Icc.prod (hK.prod hY)).inter_right (t := {q : ℝ × S × W |
    room (F (q.1, q.2.1)) = room (C (q.1, q.2.2))}) (isClosed_eq (by fun_prop) (by fun_prop))
    using 1
  ext q
  constructor
  · rintro ⟨h1, h2, -, h3⟩
    exact ⟨⟨h1, h2.1, hCY _ h1 _ ⟨(q.1, q.2.1), ⟨h1, h2.1⟩, hri h3⟩⟩, h3⟩
  · rintro ⟨⟨h1, h2, -⟩, h3⟩
    refine ⟨h1, ⟨h2, ?_⟩, ?_, h3⟩
    · rw [← (𝓡∂ 2).compl_boundary]
      exact disjoint_left.1 hKb h2
    · rw [← (𝓡∂ 4).compl_boundary]
      exact fun h => hFL _ h1 _ h2 ((hri h3).symm ▸ hC.mem_of_mem_boundary _ _ h)

/-- **The number of hits of a moving surface with a moving chain** does not change as long as the
surface does not meet the boundary of the chain. -/
theorem hasHits (hK' : IsOpen K) [T2Space W]
    (h : HasHits o K (fun p => room (F (0, p))) (fun w => room (C (0, w))) n) :
    HasHits o K (fun p => room (F (1, p))) (fun w => room (C (1, w))) n :=
  h.of_homotopy hK' (f := fun s p => room (F (s, p))) (g := fun s w => room (C (s, w)))
    (hr.comp hF).continuousOn (hr.comp hC.continuous) (hC.isCompact_hits hK hKb hF hFL hr hri)

/-- There is a number of hits. -/
theorem exists_hasHits (hK' : IsOpen K) [T2Space W] :
    ∃ n, HasHits o K (fun p => room (F (0, p))) (fun w => room (C (0, w))) n := by
  have hCc := hC.continuous
  refine BareCurves.exists_hasHits hK' (by fun_prop) (by fun_prop) ?_
  convert ((hC.isCompact_hits hK hKb hF hFL hr hri).inter_right (t := {q : ℝ × S × W | q.1 = 0})
    (isClosed_eq (by fun_prop) (by fun_prop))).image continuous_snd using 1
  ext r
  constructor
  · exact fun h => ⟨(0, r), ⟨⟨left_mem_Icc.2 zero_le_one, h⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨_, r⟩, ⟨⟨-, h⟩, rfl⟩, rfl⟩
    exact h

end IsMovingChain

end BareCurves
