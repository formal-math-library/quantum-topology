/-
The diagram of a manifold on the tube with tunnels of a knot in it.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.DualCircleClass
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FillingUpper
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.LowerCircles
import Canon.Lemmas.FloerAnalysis.SURG.TrivialFilling

/-!
# The diagram of the cores

A knot with a tube and tunnels gives a diagram of its own manifold: the lower circles bound discs
in the exterior, the upper circles have the images of the circles around the tunnels and of a
meridian.  When all maps of the manifold to the circle have logarithms, as in a rational homology
sphere, some map of the surface to the circle is `1` on the lower circles, has degree zero around
the tunnels and positive degree on the meridian.

## Main results

* `FloerAnalysis.Surgery.SurfaceCollar.isSmoothDiagram_of_cores`: the diagram.
* `FloerAnalysis.Surgery.SurfaceCollar.exists_circleMap_of_cores`: the map to the circle.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y}

/-- The upper piece of the meridian filling is the tube with tunnels. -/
theorem Filling.upperBody_meridian (hT : T.PreservesOrientation oY)
    (hφ : IsTunnelCharts T.closedTube φ) :
    (Filling.meridian hT).upperBody φ = tunnelBody T φ := by
  rw [Filling.upperBody, tunnelBody_eq hφ]
  congr 1
  · ext y
    simp only [Filling.solidTorus, Knot.Tube.closedTube, mem_iUnion, Fin.exists_fin_one]
    rfl
  · refine iUnion_congr fun i => (image_congr fun y hy => ?_).trans (image_id _)
    exact Filling.extend_meridian hT (Filling.image_tunnelPiece_subset_complement hφ i hy)

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {a₀ : ℝ} {α k : Fin (t + 1) → Circle → S}

/-- **The diagram of the cores**: lower circles that bound discs in the exterior and circles with
the images of the upper circles of the meridian filling, with a basepoint off them. -/
theorem SurfaceCollar.isSmoothDiagram_of_cores (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hfeet : ∀ θ : ℝ, T 0 (a₀, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i)))
    (hks : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (k j))
    (hkr : ∀ j, (level C ∘ Φ) '' range (k j) =
      range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j))
    (hcross : HeegaardFloer.CurveFamily.Crosses α k) {p : S}
    (hp : p ∉ (⋃ i, range (α i)) ∪ ⋃ j, range (k j)) :
    IsSmoothDiagram oY (t + 1) 1 oX C (tunnelExterior T φ) (tunnelBody T φ)
      (fun i => Φ ∘ α i) (fun j => Φ ∘ k j) ![Φ p] := by
  have hextC : (Filling.meridian ho).extend ∘ C = C := funext fun z =>
    Filling.extend_meridian ho (h.mem_complement z)
  have himage : ∀ c : Circle → S, level C '' range (Φ ∘ c) = (level C ∘ Φ) '' range c := fun c => by
    rw [← range_comp, ← range_comp]
    rfl
  have hΦs : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun _ => Φ.symm_apply_apply _
  have hd := h.isSmoothDiagram_of_upperCircle (Filling.meridian ho) hφ hH
    (a := fun i => Φ ∘ α i) (b := fun j => Φ ∘ k j) (f := fun _ => a₀)
    (fun i => isSmoothEmbedding_symm_comp Φ (hαs i))
    (fun i j hij => by
      simp only [range_comp]
      exact (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hαd hij))
    (by
      simp only [range_comp, ← image_iUnion, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
      exact IsConnected.image (⟨⟨p, fun hm => hp (Or.inl hm)⟩, hαc⟩ :
        IsConnected (⋃ i, range (α i))ᶜ) _ Φ.continuous.continuousOn)
    (fun i => by rw [himage]; exact hαD i)
    (fun j => isSmoothEmbedding_symm_comp Φ (hks j)) contMDiff_const
    (disjoint_left.2 fun x ⟨u, hu⟩ hx => hfeet (Complex.arg (u : ℂ))
      (by rw [← hu] at hx; simpa [slopeLoop] using hx))
    (fun j => by rw [himage]; exact hkr j)
    (fun i j s u e => exists_axesChart_of_velocity Φ (isSmoothEmbedding_symm_comp Φ (hαs i))
      (isSmoothEmbedding_symm_comp Φ (hks j)) e (by
        rw [hΦs, hΦs]
        exact hcross i j s u (Φ.injective e)))
    (w := Φ p) (by
      simp only [range_comp, ← image_iUnion, ← image_union]
      rintro ⟨x, hx, ex⟩
      exact hp (Φ.injective ex ▸ hx))
  rwa [hextC, Filling.lowerBody_meridian, Filling.upperBody_meridian ho hφ] at hd

/-- **The map to the circle of a knot in a rational homology sphere.** -/
theorem SurfaceCollar.exists_circleMap_of_cores (h : SurfaceCollar oY T φ oX C)
    (ho : T.PreservesOrientation oY) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hY : ∀ u : C(Y, Circle), Bruschlinsky.IsNull u)
    (hfeet : ∀ θ : ℝ, T 0 (a₀, (Circle.exp θ : ℂ)) ∉ ⋃ i, φ i '' closedFeet)
    (hαs : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (α i))
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (hαc : IsPreconnected (⋃ i, range (α i))ᶜ)
    (hαD : ∀ i, Bridge.BoundsSingularDisc (tunnelExterior T φ)
      ((level C ∘ Φ) '' range (α i)))
    (hks : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (k j))
    (hkr : ∀ j, (level C ∘ Φ) '' range (k j) =
      range (upperCircle T φ (fun _ => 0) 1 0 0 1 (fun _ => a₀) j))
    (hcross : HeegaardFloer.CurveFamily.Crosses α k) {p : S}
    (hp : p ∉ (⋃ i, range (α i)) ∪ ⋃ j, range (k j)) :
    ∃ f : C(X, Circle), (∀ i v, f (Φ (α i v)) = 1) ∧
      (∀ i : Fin t, Circle.degree (f.comp
        ⟨Φ ∘ k i.castSucc, Φ.continuous.comp (hks _).isEmbedding.continuous⟩) = 0) ∧
      0 < Circle.degree (f.comp
        ⟨Φ ∘ k (Fin.last t), Φ.continuous.comp (hks _).isEmbedding.continuous⟩) := by
  obtain ⟨f, hf, h0, hpos⟩ := (h.isSmoothDiagram_of_cores ho hφ hH hfeet hαs hαd hαc hαD hks hkr
    hcross hp).exists_circleMap_degree_pos hY (Fin.last t)
  exact ⟨f, hf, fun i => h0 i.castSucc (Fin.castSucc_ne_last i), hpos⟩

end FloerAnalysis.Surgery

end
