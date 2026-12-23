/-
Lemmas only: the frame of a knot from radial bands on which an angle is narrow.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingFrameExists

/-!
# The narrow frame from radial bands

On the surface of a zero-framed tube with tunnels around a knot in the three-sphere let an angle
be the angle of the tube where the surface meets the boundary torus, `1` on one lower circle,
nowhere `1` on the others and nowhere `-1` on the cores around the tunnels.  Thin bands then give
a winding frame of the knot with far data and with the diagrams of the knot and of its surgeries,
on which the angle is still nowhere `-1` on the bands around the tunnels, the angle on the
meridian and constant on the longitude.

## Main results

* `FarFloer.LensSpace.exists_windingFrame_of_angle`: the frame with its diagrams and the angle.
-/

open scoped Manifold ContDiff Real
open Set Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FarFloer.LensSpace

open FloerAnalysis FloerAnalysis.Surgery

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {t : ℕ}
  {T : Knot.Tube K} {φ : Fin t → E3 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
  {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

omit [ConnectedSpace X] in
/-- **Thin bands for an angle.**  Radial bands scaled thin enough give a frame with far data in
which an angle that is not `-1` on the cores around the tunnels is not `-1` on their bands. -/
theorem exists_tubeFrame_avoiding
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φ oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    (hφ : IsTunnelCharts T.closedTube φ) {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [RiemannSurface S₀]
    {Φ₀ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
    (hS₀ : _root_.Surface.IsOfType S₀ (t + 1) 0 0) {a₀ δ θ₀ : ℝ}
    {α : Fin (t + 1) → Circle → S₀} {B : Fin (t + 1) → ℝ × ℝ → S₀} {c₀ : Circle → S₀}
    {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ (level C ∘ Φ₀) a₀ θ₀ α B c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ₀) '' range (α i))) (g : C(X, Circle))
    (hside : ∀ (i : Fin t) (s : ℝ), g (Φ₀ (B i.castSucc (s, 0))) ≠ -1) :
    ∃ (F : WindingFrame S₀ (t + 1)) (δ₀ : ℝ) (σ₀ : ℝ × ℝ → ℝ),
      IsTubeFrame T φ (level C ∘ Φ₀) F a₀ δ₀ σ₀ ∧ F.lower = α ∧ F.s₀ = θ₀ ∧
      (∀ (i : Fin t) (p : ℝ × ℝ), |p.2| < 1 → g (Φ₀ (F.band i.castSucc p)) ≠ -1) ∧
      ∃ (Q K' : Set S₀) (circ : S₀ → Fin (t + 1)) (lo hi : S₀ → ℝ)
        (ch : S₀ → OpenPartialHomeomorph (univ : Set S₀) ℂ) (q : S₀ → ZMod 4 → S₀),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  have : T2Space S₀ := Φ₀.symm.toHomeomorph.t2Space
  have : CompactSpace S₀ := Φ₀.symm.toHomeomorph.compactSpace
  set μ : Fin (t + 1) := Fin.last t
  have hαs := (R.isRadial_lower μ).isSmoothEmbedding
  -- thin bands around the tunnels miss the half turn
  obtain ⟨w₁, hw₁, hw₁', hth⟩ := exists_strips_notMem (B := fun i : Fin t => B i.castSucc)
    (fun i => R.isBand i.castSucc) (K := {x | g (Φ₀ x) = -1})
    (isClosed_eq (g.continuous.comp Φ₀.continuous) continuous_const) one_pos hside
  have hw₁1 : w₁ ≤ 1 := by linarith
  set B₁ : Fin (t + 1) → ℝ × ℝ → S₀ := fun j p => B j (p.1, w₁ * p.2) with hB₁
  have hlt : ∀ {u : ℝ}, |u| < 1 → |w₁ * u| < 1 := fun hu => abs_mul_lt hw₁ hw₁1 hu
  have hg : ∀ j, graphCircle (B₁ j) 0 = graphCircle (B j) 0 := fun j =>
    graphCircle_zero_congr fun s => by simp [hB₁]
  have hd₁ : ∀ i j (p q : ℝ × ℝ), |p.2| < 1 → |q.2| < 1 → B₁ i p = B₁ j q → i = j :=
    fun i j p q hp hq e => R.band_disjoint i j _ _ (hlt hp) (hlt hq) e
  have hcd : HeegaardFloer.CurveFamily.IsCurveFamily fun j => graphCircle (B₁ j) 0 :=
    TorusChart.isCurveFamily (fun j => hg j ▸ (R.isBand j).isSmoothEmbedding_graph contDiff_const
      (fun _ => rfl) fun _ => by simp) fun i j hij => by
        refine disjoint_left.2 ?_
        rintro x ⟨u, rfl⟩ ⟨v, hv⟩
        obtain ⟨s, -, hs⟩ := exists_graphCircle_zero_eq (R.isBand i) u
        obtain ⟨r, -, hr⟩ := exists_graphCircle_zero_eq (R.isBand j) v
        simp only [hg] at hv
        rw [hr, hs] at hv
        exact hij (R.band_disjoint j i _ _ (by simp) (by simp) hv).symm
  have hcr : HeegaardFloer.CurveFamily.Crosses α fun j => graphCircle (B₁ j) 0 :=
    (funext hg : (fun j => graphCircle (B₁ j) 0) = fun j => graphCircle (B j) 0).symm ▸
      R.crosses_core
  -- far data in the thin bands
  obtain ⟨w₂, hw₂, hw₂', Q, K', circ, lo, hi, ch, q, hfar, hQ₁, hQ₂, hK'⟩ :=
    exists_thin_farData (fun j => isBand_scale (R.isBand j) hw₁ hw₁1) hd₁
      (fun j => (R.isRadial_lower j).scale hw₁ hw₁1)
      (TorusChart.isCurveFamily hαs R.lower_disjoint) hcd hcr (μ := μ) (s₀ := θ₀)
      fun i hi => R.zero_notMem μ i 0 (by simpa [μ] using hi)
  obtain ⟨F, W, hlow', hs₀, hband, hlong'⟩ := h.exists_tubeFrame_of_radialBands ho hz hφ Φ₀ hS₀ R
    hαc hαD (mul_pos hw₁ hw₂) (mul_le_one₀ hw₁1 hw₂.le (by linarith))
  have hband' : ∀ j (p : ℝ × ℝ), F.band j p = B₁ j (p.1, w₂ * p.2) := fun j p => by
    rw [hband, hB₁]
    simp only [mul_assoc]
  have hcore : F.core = fun j => graphCircle (B₁ j) 0 := funext fun j =>
    graphCircle_zero_congr fun s => by rw [hband' j]; simp
  refine ⟨F, _, _, W, hlow', hs₀, fun i p hp => ?_,
    Q, K', circ, lo, hi, ch, q, by rw [hlow', hcore]; exact hfar,
    by rw [hband', hs₀, W.index_eq]; exact hQ₁, by rw [hband', hs₀, W.index_eq]; exact hQ₂,
    fun j p hp => by rw [hband']; exact hK' j p hp⟩
  rw [hband']
  exact hth i (p.1, w₂ * p.2) (abs_mul_lt hw₂ (by linarith) hp).le

/-- **The frame from narrow radial bands.**  If an angle reads the boundary torus, is `1` on the
lower circle `i₀`, not `1` on the others and not `-1` on the cores around the tunnels, there is a
frame with `t + 1` lower circles whose cores present the knot and whose winding families present
its surgeries, with far data, no spheres through its generators and an angle with the values that
bound the turns. -/
theorem exists_windingFrame_of_angle
    (h : SurfaceCollar (Manifold.sphereOrientation 3) T φ oX C)
    (ho : T.PreservesOrientation (Manifold.sphereOrientation 3)) (hz : T.IsZeroFramed)
    (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) {S₀ : Type} [TopologicalSpace S₀]
    [ChartedSpace ℂ S₀] [RiemannSurface S₀] [Nonempty S₀]
    {oS₀ : Manifold.Orientation 𝓘(ℝ, ℂ) S₀}
    (hoS₀ : ∀ x, oS₀.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    {Φ₀ : S₀ ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} (hΦ₀ : oS₀.Preserves oX Φ₀)
    (hS₀ : _root_.Surface.IsOfType S₀ (t + 1) 0 0) {a₀ δ θ₀ : ℝ}
    {α : Fin (t + 1) → Circle → S₀} {B : Fin (t + 1) → ℝ × ℝ → S₀} {c₀ : Circle → S₀}
    {σ : ℝ × ℝ → ℝ} (R : IsRadialBands T φ (level C ∘ Φ₀) a₀ θ₀ α B c₀ δ σ)
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ₀) '' range (α i)))
    (hθ₀ : θ₀ ∈ Ioo 0 (2 * π)) (g : C(X, Circle))
    (htorus : ∀ x (a ϑ : ℝ), level C x = T 0 (a, (Circle.exp ϑ : ℂ)) → g x = Circle.exp ϑ)
    {i₀ : Fin (t + 1)} (hfib : ∀ u, g (Φ₀ (α i₀ u)) = 1)
    (hlow : ∀ i, i ≠ i₀ → ∀ u, g (Φ₀ (α i u)) ≠ 1)
    (hside : ∀ (i : Fin t) (s : ℝ), g (Φ₀ (B i.castSucc (s, 0))) ≠ -1) :
    ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : RiemannSurface S)
      (_ : Nonempty S) (F : WindingFrame S (t + 1)) (θ : C(S, Circle)),
      (∀ u, θ (F.lower i₀ u) = 1) ∧ (∀ i, i ≠ i₀ → ∀ u, θ (F.lower i u) ≠ 1) ∧
      (∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| < 1 → θ (F.band j p) ≠ -1) ∧
      (∀ s, θ (F.band F.μ (s, 0)) = Circle.exp s) ∧ F.s₀ ∈ Ioo 0 (2 * π) ∧
      (∀ u, θ (F.long u) = Circle.exp F.s₀) ∧
      (∀ a b, ((F.tripleW a b).pair 0 2 (by decide)).IsKnotDiagramOf
        (Manifold.sphereOrientation 3) (fun _ => F.zPoint) K) ∧
      (∀ u v : ℂ → SymmetricProductSpace S (t + 1),
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (t + 1) → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 ∈ HeegaardFloer.torus (range ∘ F.lower) ∩ HeegaardFloer.torus (range ∘ F.core) →
          ∀ z, u z = u 0) ∧
      (∀ (a b : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y]
        [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
        (o : Manifold.Orientation (𝓡 3) Y),
        IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => ((a + b + 1 : ℕ) : ℤ))
          (fun _ => 1) o →
        ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf o) ∧
      ∃ (Q K' : Set S) (circ : S → Fin (t + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨F, δ₀, σ₀, W, hlow', hs₀, hbandg, hfar⟩ :=
    exists_tubeFrame_avoiding h ho hz hφ hS₀ R hαc hαD g hside
  obtain ⟨S, _, _, _, _, oS, Φ, e, hpos, hoS, hΦ, W', hs, hfar'⟩ :=
    W.exists_transport_generic (h.isOfType ho hφ hH) hoS₀ hΦ₀
      hfar
  -- the angle on the frame
  set θ : C(S, Circle) := ⟨fun x => g (Φ₀ (e.symm x)),
    g.continuous.comp (Φ₀.continuous.comp e.symm.continuous)⟩
  have hθe : ∀ x, θ (e x) = g (Φ₀ x) := fun x =>
    congrArg (fun y => g (Φ₀ y)) (e.symm_apply_apply x)
  refine ⟨S, ‹_›, ‹_›, ‹_›, ‹_›, F.transport e hpos, θ, fun u => ?_, fun i hi u => ?_,
    fun j hj p hp => ?_, fun s => ?_, ?_, fun u => ?_,
    fun a b => W'.isKnotDiagramOf_tripleW h ho hφ hH hoS hΦ a b, ?_,
    fun a b Y _ _ _ _ o hM => W'.isDiagramOf_tripleZ h hφ hH hoS hΦ a b hM, hfar'⟩
  · show θ (e (F.lower i₀ u)) = 1
    rw [hθe, hlow', hfib]
  · show θ (e (F.lower i u)) ≠ 1
    rw [hθe, hlow']
    exact hlow i hi u
  · obtain ⟨i, rfl⟩ : ∃ i : Fin t, i.castSucc = j :=
      Fin.exists_castSucc_eq.2 fun e' => hj (e'.trans W.index_eq.symm)
    show θ (e (F.band i.castSucc p)) ≠ -1
    rw [hθe]
    exact hbandg i p hp
  · show θ (e (F.band F.μ (s, 0))) = Circle.exp s
    rw [hθe]
    have hl := W.level_band (s, 0) (by simp)
    rw [W.angle_zero] at hl
    exact htorus _ _ _ hl
  · show F.s₀ ∈ Ioo 0 (2 * π)
    rw [hs₀]
    exact hθ₀
  · show θ (e (F.long u)) = Circle.exp F.s₀
    rw [hθe]
    obtain ⟨a, ha⟩ : level C (Φ₀ (F.long u)) ∈
        range fun a : ℝ => T 0 (a, (Circle.exp F.s₀ : ℂ)) :=
      W.level_long ▸ mem_range_self (f := fun v => (level C ∘ Φ₀) (F.long v)) u
    exact htorus _ a _ ha.symm
  · exact hs

end FarFloer.LensSpace

end
