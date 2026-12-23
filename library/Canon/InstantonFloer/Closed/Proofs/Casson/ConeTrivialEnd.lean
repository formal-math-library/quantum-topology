/-
The last map of the cut cones against parallel functions, and the end at the trivial connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.ConeTop
import Canon.InstantonFloer.Closed.Proofs.Casson.CutPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.Cone
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# The cone at the trivial connection

In a cone cut along a slab the last map is, below the upper height, minus the divergence of a
form on the tube over the disc times a profile of the height, and it vanishes above the lower
one.  So it pairs with a parallel function to minus the mass of the form times the value of that
function.  At the trivial connection the chain map in degree zero gives the constants with the
opposite sign, so against the projection on the parallel functions the block at the top is the
mass times the identity.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.inner_coneTop`: the last map of a cut cone.
* `FarTopology.InstantonClosed.Casson.exists_trivialEnd`: the projection and the block.
-/

open InstantonFloer.Closed MeasureTheory Metric Set Filter Topology
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M}

namespace CollarLayers

variable [T2Space M] {g : ℕ} (C : CollarLayers o g) {e : OrientedFrame (-o)} {A : Form M}

/-- **The last map of a cut cone against a parallel function.**  Below `b` it is minus the
divergence of `χ` times a form `β` of the tube over the disc, with `χ = ψ` of the height rising
from `0` at `a₁` to `1` at `a`, and above `a` it vanishes. -/
theorem inner_coneTop (hA : IsConnection A) {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {a₁ a b b₁ r : ℝ} (ha₁ : a₁ ≤ a) (ha : 0 ≤ a) (hab : a < b)
    (htube : ∀ s ∈ Icc a₁ a ×ˢ closedBall (0 : E2) r, C.collar (C.disc s.2, s.1) ∈ U)
    {χ : M → ℝ} {ψ : ℝ → ℝ} (hprof : ∀ p t, χ (C.collar (p, t)) = ψ t) (hψ : ContDiff ℝ 1 ψ)
    (h0 : ψ a₁ = 0) (h1 : ψ a = 1) (hsupp : tsupport χ ⊆ C.heights (Ioo a₁ b₁))
    {β : Form M} {punct : formFields e}
    (hpunct : ∀ c x, (toPair punct.1).2 c x = χ x • β c x)
    (hβ0 : ∀ p, p ∉ C.disc '' closedBall (0 : E2) r → ∀ t ∈ Ioo a₁ b₁,
      ∀ c, β c (C.collar (p, t)) = 0)
    {η : M → ℍ[ℝ]} (hη : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) η x)
    (hηp : ∀ x ∈ U, ∀ c, covDeriv e A η c x = 0) {area : E2 → ℝ}
    (h12 : ∀ s ∈ Ioo a₁ a ×ˢ ball (0 : E2) r,
      ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1) (layerVec 2) c
        • β c (C.collar (C.disc s.2, s.1)) = area s.2 • η (C.collar (C.disc s.2, s.1)))
    (h01 : ∀ s ∈ Ioo a₁ a ×ˢ ball (0 : E2) r,
      ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0) (layerVec 1) c
        • β c (C.collar (C.disc s.2, s.1)) = 0)
    (h02 : ∀ s ∈ Ioo a₁ a ×ˢ ball (0 : E2) r,
      ∑ c, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0) (layerVec 2) c
        • β c (C.collar (C.disc s.2, s.1)) = 0)
    {Φ : functionFields e}
    (hbelow : restrict (functionFields e) (C.below b) Φ =
      restrict (functionFields e) (C.below b) (-gaugeAdjoint hA punct))
    (habove : restrict (functionFields e) (C.above a) Φ = restrict (functionFields e) (C.above a) 0)
    {γ : functionFields e} (hγ : ∀ x ∈ U, ∀ c, covDeriv e A (toPair γ.1).1 c x = 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ⟪γ, Φ⟫ = -(∫ v in closedBall (0 : E2) r, area v) * ⟪(toPair γ.1).1 x₀, η x₀⟫ := by
  set φ : ℝ × E2 → M := fun s => C.collar (C.disc s.2, s.1)
  have hb0 : 0 < b := ha.trans_lt hab
  obtain ⟨-, -, hp⟩ := isSmoothPair_toPair punct.1
  have hlow : ∀ x ∈ C.below b, (toPair Φ.1).1 x = -covAdjoint e A (toPair punct.1).2 x :=
    fun x hx => by
      have h := congrArg (fun w : imaginaryValues => w.1 0) (restrict_eq_iff.1 hbelow x hx)
      rw [← toPair_gaugeAdjoint hA]
      exact h
  refine C.inner_puncture hA hU hc ha₁ htube hγ (b := (toPair punct.1).2) (fun c => (hp c).1)
    hη hηp (fun s hs => hlow _ ((C.collar_mem_below hb0).2 (hs.1.2.trans hab))) (fun x hx => ?_)
    hψ h0 h1 (χ := area) (fun s hs => ?_) (fun s hs => ?_) (fun s hs => ?_) hx₀
  · rcases (C.below_union_above (a := a) hab).symm ▸ mem_univ x with h | h
    · by_cases hxa : x ∈ C.above a
      · exact congrArg (fun w : imaginaryValues => w.1 0) (restrict_eq_iff.1 habove x hxa)
      rw [hlow x h, neg_eq_zero]
      have hev : ∀ c, (toPair punct.1).2 c =ᶠ[𝓝 x] fun _ => 0 := by
        by_cases hs : x ∈ tsupport χ
        · have hK : IsClosed (φ '' (Icc a₁ a ×ˢ closedBall (0 : E2) r)) :=
            ((isCompact_Icc.prod (isCompact_closedBall _ _)).image
              C.contMDiff_discTube.continuous).isClosed
          obtain ⟨⟨p, t⟩, ⟨-, ht⟩, rfl⟩ := hsupp hs
          have hta : t ≤ a := not_lt.1 fun h' => hxa ((C.collar_mem_above ha).2 h')
          have hp : p ∉ C.disc '' closedBall (0 : E2) r := fun ⟨v, hv, he⟩ =>
            hx ⟨(t, v), ⟨⟨ht.1.le, hta⟩, hv⟩, by simp only [he]⟩
          have hD : IsClosed (C.disc '' closedBall (0 : E2) r) :=
            ((isCompact_closedBall _ _).image
              C.isLocalDiffeomorph_disc.contMDiff.continuous).isClosed
          intro c
          filter_upwards [(C.isLocalDiffeomorph.isOpenMap _
            (hD.isOpen_compl.prod isOpen_Ioo)).mem_nhds ⟨(p, t), ⟨hp, ht⟩, rfl⟩] with y hy
          obtain ⟨⟨q, u⟩, ⟨hq, hu⟩, rfl⟩ := hy
          rw [hpunct, hβ0 q hq u hu c, smul_zero]
        · exact fun c => ((isClosed_tsupport χ).isOpen_compl.mem_nhds hs) |>
            fun hn => mem_of_superset hn fun y hy => by
              show _ = _
              rw [hpunct, image_eq_zero_of_notMem_tsupport hy, zero_smul]
      simp only [covAdjoint, deriv_congr_germ e _ (hev _), fun c => (hev c).eq_of_nhds]
      simp [OrientedFrame.deriv, Manifold.frameDeriv, Ring.lie_def]
      exact Or.inr (add_zero 0)
    · exact congrArg (fun w : imaginaryValues => w.1 0) (restrict_eq_iff.1 habove x h)
  all_goals simp only [hpunct, hprof, smul_comm _ (ψ _), ← Finset.smul_sum]
  · exact (congrArg (ψ s.1 • ·) (h12 s hs)).trans (smul_smul _ _ _)
  · exact (congrArg (ψ s.1 • ·) (h01 s hs)).trans (smul_zero _)
  · exact (congrArg (ψ s.1 • ·) (h02 s hs)).trans (smul_zero _)

end CollarLayers

variable [ConnectedSpace M] {e : OrientedFrame o}

/-- **The end at the trivial connection.**  If the first map of the finite complex vanishes, the
chain map in degree zero takes the value `-vec` at a point and the last one pairs with parallel
functions to minus `m` times their value there, then the projection on the parallel functions is
symmetric and makes the block at the top `m` times the identity. -/
theorem exists_trivialEnd {F F₁ F₂ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁] [NormedAddCommGroup F₂]
    [InnerProductSpace ℝ F₂] {c : ConeData (functionFields e) (formFields e) F F₁ F₂ F}
    (hd : c.d = gaugeEnd (e := e) (isConnection_trivial (M := M))) (hJ : c.J = 0)
    {vec j : F → ℍ[ℝ]} (hvj : ∀ v u, ⟪vec v, j u⟫ = ⟪v, u⟫) {x₀ : M}
    (hΦ₀ : ∀ v, (toPair (c.Φ₀ v).1).1 x₀ = -vec v) {m : ℝ}
    (hpair : ∀ γ, gaugeEnd (isConnection_trivial (M := M)) γ = 0 → ∀ u,
      ⟪γ, c.Φ₃ u⟫ = -m * ⟪(toPair γ.1).1 x₀, j u⟫) :
    ∃ κ : functionFields e →ₗ[ℝ] functionFields e, (∀ γ, c.d (κ γ) = 0) ∧
      (∀ γ, c.d γ = 0 → κ γ = γ) ∧ (∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫) ∧
      c.Ψ₃ ∘ₗ κ ∘ₗ c.Φ₀ = m • LinearMap.id := by
  set W := LinearMap.ker c.d
  have hW : W.map (functionFields e).subtype ≤ LinearMap.range (constantFields e) := by
    rintro _ ⟨γ, hγ, rfl⟩
    exact exists_constantFields_eq (hd ▸ LinearMap.mem_ker.1 hγ)
  have : FiniteDimensional ℝ W :=
    have : FiniteDimensional ℝ (W.map (functionFields e).subtype) :=
      Submodule.finiteDimensional_of_le hW
    (Submodule.equivMapOfInjective _ (functionFields e).injective_subtype W).symm.finiteDimensional
  have : CompleteSpace W := FiniteDimensional.complete ℝ W
  have : W.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace W
  have hfix : ∀ γ, c.d γ = 0 → W.starProjection.toLinearMap γ = γ := fun γ hγ =>
    Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_ker.2 hγ)
  have hd₀ : ∀ v, c.d (c.Φ₀ v) = 0 := fun v => by
    rw [c.d_Φ₀, hJ, LinearMap.zero_apply, map_zero]
  refine ⟨W.starProjection.toLinearMap,
    fun γ => LinearMap.mem_ker.1 (W.starProjection_apply_mem γ), hfix,
    fun γ γ' => W.inner_starProjection_left_eq_right γ γ',
    comp_parallel_eq_smul c.inner_Ψ₃ (fun v => hfix _ (hd₀ v)) fun v u => ?_⟩
  rw [hpair _ (by rw [← hd]; exact hd₀ v) u, hΦ₀, inner_neg_left, hvj]
  ring

end FarTopology.InstantonClosed.Casson

end
