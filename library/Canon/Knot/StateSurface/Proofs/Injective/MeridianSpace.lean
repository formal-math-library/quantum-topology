/-
No loop of a state surface is a power of a meridian, in the complement of the link in space.
-/
import Canon.Knot.StateSurface.Proofs.Injective.Meridian
import Canon.Knot.StateSurface.Proofs.Injective.Pi1

/-!
# No meridian power at any component

Every component runs through a box, so at each one there is a chart round the link in which the
small circles about the axis are loops of the surface only if they turn no times.

## Main results

* `SkeinStructure.StateSurface.Drawing.IsPathValue.exists_meridian_chart`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold Real
open Canon (groundPoint groundPoint_planeHeightHomeomorph)
open Path.Homotopic (Quotient)

namespace SkeinStructure.StateSurface.Drawing

variable {n : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {F : Set (EuclideanSpace ℝ (Fin 3))} {C : Canon.LinkDiagram} {V : C.Visits L.toPeriodOne}
  {d : Drawing L F V} {G : Type} [Group G] {R κ : Fin C.numCrossings × Fin 4 → G}
  {φ : ℝ × ℝ → G} {ι : FreeGroup (Fin C.numCrossings) →* G}
  {Φ : ∀ {a b : L.toPeriodOne.complement}, Quotient a b → G}

/-- The points over the axis of a visit lie on its component. -/
theorem axisPoint_mem_range (d : Drawing L F V) (c : Fin C.numCrossings) (b : Bool) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : d.axisPoint c b s ∈ range (L (V.comp (c, b))) := by
  obtain ⟨t₀, t₁, h0, h1, -, he0, he1, hwin⟩ := d.exists_window c b
  set γ := L.toPeriodOne.curve (V.comp (c, b))
  have hf : ∀ x ∈ Icc (-1 : ℝ) 1, x ∈ uIcc (-forward C c b) (forward C c b) := fun x hx => by
    rcases forward_eq c b with h | h <;> rw [h] <;> simpa [uIcc] using hx
  have hax : ∀ t ∈ Icc t₀ t₁, ∃ x ∈ Icc (-1 : ℝ) 1, γ t = d.axisPoint c b x := fun t ht => by
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · exact ⟨_, by rcases forward_eq c b with h | h <;> norm_num [h], he0⟩
    rcases eq_or_lt_of_le ht.2 with rfl | hlt'
    · exact ⟨_, by rcases forward_eq c b with h | h <;> norm_num [h], he1⟩
    obtain ⟨x, hx, hxt⟩ := hwin t ⟨hlt, hlt'⟩
    exact ⟨x, Ioo_subset_Icc_self hx, hxt⟩
  have hcont : ContinuousOn (fun t => d.axisCoord c b (γ t)) (uIcc t₀ t₁) := by
    rw [uIcc_of_le (h0.trans h1).le]
    refine (d.continuousOn_axisCoord c b).comp (L.toPeriodOne.smooth _).continuous.continuousOn ?_
    intro t ht
    obtain ⟨x, hx, hxt⟩ := hax t ht
    exact ⟨_, axisBase_mem_square b hx,
      (congrArg groundPoint hxt).trans (groundPoint_planeHeightHomeomorph _).1 |>.symm⟩
  have hend : ∀ x : ℝ, x = 1 ∨ x = -1 → d.axisCoord c b (d.axisPoint c b x) = x := fun x hx =>
    d.axisCoord_axisPoint c b (by rcases hx with rfl | rfl <;> norm_num)
  have hsub := intermediate_value_uIcc hcont
  rw [he0, he1, hend _ (forward_eq c b),
    hend _ (by rcases forward_eq c b with h | h <;> norm_num [h])] at hsub
  obtain ⟨t, ht, hts⟩ := hsub (hf s hs)
  rw [uIcc_of_le (h0.trans h1).le] at ht
  obtain ⟨x, hx, hxt⟩ := hax t ht
  obtain rfl : x = s := by
    rw [← hts]
    exact ((congrArg (d.axisCoord c b) hxt).trans (d.axisCoord_axisPoint c b hx)).symm
  exact ⟨_, hxt⟩

/-- **At every component small circles round the link are loops of the surface only if they turn
no times.** -/
theorem IsPathValue.exists_meridian_chart (h : d.IsPathValue R φ Φ) (hφ : V.IsFaceLabel R φ)
    (hdehn : ∀ c, R (c, 2) * (R (c, 1))⁻¹ = R (c, 3) * (R (c, 0))⁻¹)
    (hκ : ∀ x y, C.toUnorientedDiagram.circleAt x = C.toUnorientedDiagram.circleAt y → κ x = κ y)
    (hedge : ∀ c, (R (c, 0))⁻¹ * R (c, 1) = κ (c, 3) * (ι (FreeGroup.of c))⁻¹ * (κ (c, 0))⁻¹)
    (hmer : ∀ x (j : ℤ) w, j ≠ 0 →
      ((R (C.toUnorientedDiagram.turn x))⁻¹ * R x) ^ j ≠ κ x * ι w * (κ x)⁻¹)
    (hA : C.toUnorientedDiagram.IsAAdequate) (hfree : ∀ i, ∃ x, V.comp x = i)
    [PathConnectedSpace ↥(F \ L.carrier)] (i : Fin n) :
    ∃ e : ℂ × ℝ → EuclideanSpace ℝ (Fin 3), IsOpenEmbedding e ∧
      (∀ p, e p ∈ L.carrier ↔ p.1 = 0) ∧ e (0, 0) ∈ range (L i) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (⟨y, y.2.2⟩ : ↥L.carrierᶜ) ⟨y, y.2.2⟩),
        (y : EuclideanSpace ℝ (Fin 3)) = e p →
        (∀ t, (μ t : EuclideanSpace ℝ (Fin 3)) =
          e (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map (f := fun y => (⟨y, y.2.2⟩ : ↥L.carrierᶜ)) (by fun_prop)).Homotopic μ → k = 0 := by
  obtain ⟨e, he, hcirc, 𝒞, h𝒞⟩ := exists_surfaceCover (d := d) hA hfree
  let back : C(↥L.carrierᶜ, ↥L.toPeriodOne.complement) :=
    ⟨fun p => ⟨p.1, fun hp => p.2 ((Knot.Link.image_toPeriodOne L).subset hp)⟩,
      continuous_subtype_val.subtype_mk _⟩
  obtain ⟨⟨c, b⟩, rfl⟩ := hfree i
  obtain ⟨ech, hech, hK, ⟨s, hs, h0⟩, hev⟩ : ∃ ech : ℂ × ℝ → EuclideanSpace ℝ (Fin 3),
      IsOpenEmbedding ech ∧ (∀ p, ech p ∈ L.carrier ↔ p.1 = 0) ∧
      (∃ s ∈ Icc (-1 : ℝ) 1, ech (0, 0) = d.axisPoint c b s) ∧
      ∀ᶠ p in 𝓝 ((0 : ℂ), (0 : ℝ)), ∀ (k : ℤ) (y : ↥(F \ L.carrier)) (γ : Path y y)
        (μ : Path (surfaceInclusion y) (surfaceInclusion y)), y.1 = ech p →
        (∀ t, (μ t).1 = ech (p.1 * Circle.exp (2 * π * k * t), p.2)) →
        (γ.map surfaceInclusion.continuous).Homotopic μ → k = 0 := by
    cases b
    · obtain ⟨ech, h1, h2, h3, h4⟩ :=
        h.exists_chart_under hφ he hdehn hκ hedge hcirc h𝒞 hmer c
      exact ⟨ech, h1, h2, ⟨-(1 / 2), by norm_num, h3.trans <| by
        simp [bandPoint, axisPoint, bandBase, axisBase]⟩, h4⟩
    · obtain ⟨ech, h1, h2, h3, h4⟩ :=
        h.exists_chart_over hφ he hdehn hκ hedge hcirc h𝒞 hmer c
      exact ⟨ech, h1, h2, ⟨1 / 2, by norm_num, h3.trans <| by
        simp [bandPoint, axisPoint, bandBase, axisBase]⟩, h4⟩
  refine ⟨ech, hech, hK, h0 ▸ d.axisPoint_mem_range c b hs, hev.mono ?_⟩
  intro p hp k y γ μ hy hμ hhom
  exact hp k y γ (μ.map back.continuous) hy hμ (hhom.map back)

end SkeinStructure.StateSurface.Drawing

end
