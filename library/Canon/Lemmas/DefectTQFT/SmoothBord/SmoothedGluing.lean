/-
Gluing smoothed barycentric coordinates.
-/
import Canon.Lemmas.DefectTQFT.SmoothBord.GluedFunction
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedBordism
import Canon.Lemmas.DefectTQFT.SmoothBord.SmoothedParts

/-!
# Gluing smoothed coordinates

Smoothed coordinates of two triangulated bordisms that are the same ones at the common end make
together smoothed coordinates of the glued bordism with its amalgamated triangulation.

## Main result

* `DefectTQFT.BordismTriangulation.IsSmoothed.exists_glue`
-/

open Set Function
open scoped Manifold ContDiff

namespace Function

/-- Extending by zero twice. -/
theorem Injective.extend_extend_zero {α β γ : Type*} {f : α → β} {g : β → γ} (hf : Injective f)
    (hg : Injective g) (y : α → ℝ) :
    extend g (extend f y (0 : β → ℝ)) (0 : γ → ℝ) = extend (g ∘ f) y 0 := by
  funext c
  by_cases hc : ∃ b, g b = c
  · obtain ⟨b, rfl⟩ := hc
    rw [hg.extend_apply]
    by_cases hb : ∃ a, f a = b
    · obtain ⟨a, rfl⟩ := hb
      exact (hf.extend_apply _ _ a).trans ((hg.comp hf).extend_apply _ _ a).symm
    · rw [extend_apply' _ _ _ hb, extend_apply' (f := g ∘ f) _ _ _ fun ⟨a, ha⟩ => hb ⟨a, hg ha⟩]
      rfl
  · rw [extend_apply' _ _ _ hc, extend_apply' (f := g ∘ f) _ _ _ fun ⟨a, ha⟩ => hc ⟨f a, ha⟩]

end Function

/-- Coordinates extended by zero are smooth. -/
theorem ContMDiff.function_extend {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {a b : ℕ} {g : Fin a → Fin b} (hg : Injective g) {l : M → Fin a → ℝ}
    (hl : ContMDiff I 𝓘(ℝ, Fin a → ℝ) ∞ l) :
    ContMDiff I 𝓘(ℝ, Fin b → ℝ) ∞ fun x => extend g (l x) 0 := by
  refine contMDiff_pi_space.2 fun v => ?_
  by_cases hv : ∃ u, g u = v
  · obtain ⟨u, rfl⟩ := hv
    simpa only [hg.extend_apply] using contMDiff_pi_space.1 hl u
  · simpa only [extend_apply' _ _ _ hv] using contMDiff_const

namespace DefectTQFT.BordismTriangulation.IsSmoothed

variable {m : ℕ} {X Y Z : BordismB.ClosedOrientedManifold m} {W : BordismB X Z} {W₁ : BordismB X Y}
  {W₂ : BordismB Y Z} {j₁ : W₁.carrier → W.carrier} {j₂ : W₂.carrier → W.carrier}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y} {τ₃ : OrderedTriangulation Z}
  {t : BordismTriangulation W τ₁ τ₃} {t₁ : BordismTriangulation W₁ τ₁ τ₂}
  {t₂ : BordismTriangulation W₂ τ₂ τ₃} {ε : ℝ}
  {lX : X.carrier → Fin τ₁.toTriangulation.numVertices → ℝ}
  {lY : Y.carrier → Fin τ₂.toTriangulation.numVertices → ℝ}
  {lZ : Z.carrier → Fin τ₃.toTriangulation.numVertices → ℝ}
  {l₁ : W₁.carrier → Fin t₁.toTriangulation.numVertices → ℝ}
  {l₂ : W₂.carrier → Fin t₂.toTriangulation.numVertices → ℝ}

/-- **Smoothed coordinates glue.** On an amalgam of the triangulations of two bordisms with smoothed
coordinates that are the same ones at the common end, there are smoothed coordinates that are those
of the two bordisms. -/
theorem exists_glue (hε : 0 < ε)
    (hY : ContMDiff (𝓡 m) 𝓘(ℝ, Fin τ₂.toTriangulation.numVertices → ℝ) ∞ lY)
    (h₁ : t₁.IsSmoothed ε lX lY l₁) (h₂ : t₂.IsSmoothed ε lY lZ l₂)
    (hW : BordismB.IsGluing W₁ W₂ W j₁ j₂)
    {g₁ : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    {g₂ : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
    (hA : TriangulationB.IsAmalgam t.toTriangulation j₁ j₂ t₁.outVertex t₂.inVertex g₁ g₂)
    (hin : t.inVertex = g₁ ∘ t₁.inVertex) (hout : t.outVertex = g₂ ∘ t₂.outVertex) :
    ∃ l, t.IsSmoothed ε lX lZ l ∧ (∀ x, l (j₁ x) = extend g₁ (l₁ x) 0) ∧
      ∀ x, l (j₂ x) = extend g₂ (l₂ x) 0 := by
  have hg₁ := hA.strictMono₀.injective
  have hg₂ := hA.strictMono₁.injective
  have hgo := hg₁.comp t₁.strictMono_outVertex.injective
  have hgi : g₁ ∘ t₁.outVertex = g₂ ∘ t₂.inVertex := funext hA.comm
  obtain ⟨δ₁, hδ₁, hc₁⟩ := h₁.exists_outCollar
  obtain ⟨δ₂, hδ₂, hc₂⟩ := h₂.exists_inCollar
  have he₁ (p : EuclideanHalfSpace 1 × Y.carrier) (hp : p.1.1 0 < min δ₁ δ₂) :
      extend g₁ (l₁ (W₁.outCollar p)) 0 = extend (g₁ ∘ t₁.outVertex) (lY p.2) 0 := by
    rw [hc₁ p (hp.trans_le (min_le_left _ _)),
      t₁.strictMono_outVertex.injective.extend_extend_zero hg₁]
  have he₂ (p : EuclideanHalfSpace 1 × Y.carrier) (hp : p.1.1 0 < min δ₁ δ₂) :
      extend g₂ (l₂ (W₂.inCollar p)) 0 = extend (g₁ ∘ t₁.outVertex) (lY p.2) 0 := by
    rw [hc₂ p (hp.trans_le (min_le_right _ _)),
      t₂.strictMono_inVertex.injective.extend_extend_zero hg₂, hgi]
  have hδ := lt_min hδ₁ hδ₂
  have hz (y : Y.carrier) : ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × Y.carrier).1.1 0 <
      min δ₁ δ₂ := by
    simpa [Manifold.halfLineMk] using ⟨hδ₁, hδ₂⟩
  obtain ⟨l, hl₁, hl₂⟩ := hW.exists_function (f₁ := fun x => extend g₁ (l₁ x) 0)
    (f₂ := fun x => extend g₂ (l₂ x) 0) fun y => (he₁ _ (hz y)).trans (he₂ _ (hz y)).symm
  have hj₁ (x) : l (j₁ x) = extend g₁ (l₁ x) 0 := congrFun hl₁ x
  have hj₂ (x) : l (j₂ x) = extend g₂ (l₂ x) 0 := congrFun hl₂ x
  refine ⟨l, ⟨⟨hW.contMDiff_of_parts (hl₁ ▸ h₁.contMDiff.function_extend hg₁)
    (hl₂ ▸ h₂.contMDiff.function_extend hg₂) (hY.function_extend hgo) hδ
    (fun p hp => (hj₁ _).trans (he₁ p hp)) fun p hp => (hj₂ _).trans (he₂ p hp), fun x => ?_⟩,
    ?_, ?_⟩, hj₁, hj₂⟩
  · rcases (mem_union _ _ _).1 (hW.range_union.symm ▸ mem_univ x) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact .of_part hg₁ hA.mem₀ hA.apply₀ hε hj₁ (h₁.isSmoothedAt w)
    · exact .of_part hg₂ hA.mem₁ hA.apply₁ hε hj₂ (h₂.isSmoothedAt w)
  · obtain ⟨δ, hδ, hc⟩ := h₁.exists_inCollar
    obtain ⟨δ', hδ', hc'⟩ := hW.exists_inCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
    rw [← hc' p (hp.trans_le (min_le_right _ _)), hj₁, hc p (hp.trans_le (min_le_left _ _)),
      t₁.strictMono_inVertex.injective.extend_extend_zero hg₁, hin]
  · obtain ⟨δ, hδ, hc⟩ := h₂.exists_outCollar
    obtain ⟨δ', hδ', hc'⟩ := hW.exists_outCollar
    refine ⟨min δ δ', lt_min hδ hδ', fun p hp => ?_⟩
    rw [← hc' p (hp.trans_le (min_le_right _ _)), hj₂, hc p (hp.trans_le (min_le_left _ _)),
      t₂.strictMono_outVertex.injective.extend_extend_zero hg₂, hout]

end DefectTQFT.BordismTriangulation.IsSmoothed
