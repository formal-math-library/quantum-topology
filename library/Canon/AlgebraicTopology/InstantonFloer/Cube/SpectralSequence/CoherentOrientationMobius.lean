import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequence

open Set DirectSum

namespace InstantonFloer

variable {M : OrientedThreeManifold} {N n : ℕ}

variable {I : SingularFloerData} in
/-- The cobordisms `S_vu : (Y, K_v, P_v) → (Y, K_u, P_u)` of the cube (`X_v = γ.singularLink J v`),
`v ≥ u`: `W_vu` embedded onto `[0, d] × Y`, `d = max(‖v - u‖∞, 1)`, ends at `t = 0, d`, carrying
the surface onto `composedSurface D v u`; they glue (`S_wu = S_vu ∘ S_wv`), `S_vv` is a cylinder,
with I-orientations `μ_vu`, `μ_vv` the unit and `μ_wu = μ_vu ∘ μ_wv`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.2, unnumbered (p. 95).
Catalogue: qt-con-cobordism-svu-and-i-orientation-for-arbitrary-comparable-v-u. -/
structure CoherentCubeIOrientation {C : CubeOfResolutions M N} (D : CubeSaddleData C)
    (A : AuxiliaryData) (J : SingularInstantonFunctorW I) (γ : CubeCurve C)
    (θ : ∀ v, A.Basepoints (γ.singularLink J v)) where
  /-- The cobordism `S_vu`. -/
  cob : ∀ v u, u ≤ v → SingularLinkCobordism (γ.singularLink J v) (γ.singularLink J u)
  /-- The identification of `W_vu` with `[0, d] × Y`. -/
  embed : ∀ v u (h : u ≤ v), (cob v u h).W → ℝ × M.Y
  isEmbedding_embed : ∀ v u h, Topology.IsEmbedding (embed v u h)
  range_embed : ∀ v u h, range (embed v u h) = Icc 0 (max ‖v - u‖ 1) ×ˢ univ
  embed_incl_inl : ∀ v u h (y : M.Y), embed v u h ((cob v u h).incl (.inl y)) = (0, y)
  embed_incl_inr : ∀ v u h (y : M.Y),
    embed v u h ((cob v u h).incl (.inr y)) = (max ‖v - u‖ 1, y)
  /-- `S_vu` is `composedSurface D v u`. -/
  image_surface : ∀ v u h, embed v u h '' (cob v u h).surface = D.composedSurface v u
  isGluing : ∀ w v u (h₁ : v ≤ w) (h₂ : u ≤ v),
    (cob w v h₁).IsGluing (cob v u h₂) (cob w u (h₂.trans h₁))
  isCylinder : ∀ v, (cob v v le_rfl).IsCylinder
  /-- The I-orientation `μ_vu`. -/
  μ : ∀ v u (h : u ≤ v), A.IOr (cob v u h) (θ v) (θ u)
  μ_self : ∀ v, μ v v le_rfl = A.unit _ (θ v)
  μ_trans : ∀ w v u (h₁ : v ≤ w) (h₂ : u ≤ v),
    μ w u (h₂.trans h₁) = A.compose _ (μ w v h₁) (μ v u h₂)

/-- `M ⊆ S₂₀`: the closed arc `δ ⊆ T₂₁ ∩ T₁₀` joining two points of `K₁` (it meets `K₁` in its
two endpoints alone), a 4-ball `b` around `[0, 2] × δ` with `S₂₀ ∩ b(B⁴)` the model band, its
core onto `γ = S₂₀ ∩ (ℝ × δ)`, the union of the preimages of `δ` in `S₂₁` and `S₁₀`.
Not claimed: the half-twist is left-handed (the `RP²` of self-intersection `+2`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §7.2, unnumbered (p. 96).
Catalogue: qt-con-the-m-bius-band-in-s2-0-splitting-off-the-rp-2-summand. -/
structure CubeSaddleData.MobiusNeighbourhood {C : CubeOfResolutions M 1}
    (D : CubeSaddleData C) where
  /-- The arc `δ`, a closed arc. -/
  arc : Icc (0 : ℝ) 1 → M.Y
  isEmbedding_arc : Topology.IsEmbedding arc
  /-- `δ ⊆ T₂₁ ∩ T₁₀`. -/
  range_arc_subset : range arc ⊆ D.mobiusArc
  /-- `δ` joins two points of `K₁` and meets `K₁` in them alone. -/
  range_arc_inter_link : range arc ∩ C.linkAt ![1] =
    {arc ⟨0, left_mem_Icc.2 zero_le_one⟩, arc ⟨1, right_mem_Icc.2 zero_le_one⟩}
  /-- The 4-ball. -/
  ball : EuclideanSpace ℝ (Fin 4) → ℝ × M.Y
  isEmbedding : Topology.IsEmbedding ball
  arc_subset : Icc 0 2 ×ˢ range arc ⊆ ball '' Metric.ball 0 1
  /-- `S₂₀ ∩ b(B⁴)` is a Möbius band. -/
  band : MobiusBand ≃ₜ ↥(D.composedSurface ![2] ![0] ∩ ball '' Metric.closedBall 0 1)
  range_core : range (fun x : ℝ => (band (Quot.mk _ (x, ⟨0, by norm_num⟩)) : ℝ × M.Y)) =
    D.composedSurface ![2] ![0] ∩ univ ×ˢ range arc

end InstantonFloer
