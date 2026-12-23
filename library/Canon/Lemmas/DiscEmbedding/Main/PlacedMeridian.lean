/-
Flat discs with null meridians from placed tower models.
-/
import Canon.Lemmas.DiscEmbedding.BoundaryCollar.DiscMeridian
import Canon.Lemmas.DiscEmbedding.Main.TowerToDiscs

/-!
# Flat discs with null meridians from placed models

Let tower models be placed on collared discs so that they meet a set `X₁`, which contains the half
collars, in the rims only.  If `X₁` also contains a fibre circle of each disc near the rim, its
radial segment out to the half collar and a null homotopy of it off the half collars, then the
flat discs made from the models have null meridians at their centres.

## Main results

* `DiscEmbedding.exists_flatDiscs_nullMeridians`: the flat discs and their meridians.
-/

open Set Metric Function OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {ι : Type*} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) ∞ M] [T2Space M]
  {f : ι → Plane → M} {F : ι → Plane × Plane → M} {δ : ℝ}

/-- **Flat discs with null meridians.**  The models of the discs meet `X₁` only in their rims,
which are fibres of radius at most `η`; in `X₁` a fibre circle of radius `ρ > η` of each disc
runs radially to the half collar and dies off the half collars. -/
theorem exists_flatDiscs_nullMeridians
    (hF : ∀ i, Manifold.IsNormalThickening (f i) (F i)) (h : IsCollared F δ) (b : ι → Bool)
    {η ρ : ℝ} (hη : 0 < η) (hηρ : η < ρ) (hρ : ρ ≤ δ / 2)
    {G : ι → List Bool → (ℂ × ℂ → ℂ × ℂ) → Set (ℂ × ℂ) → Prop} (hG : ∀ i, IsExtensionStep (G i))
    {R : ι → ∀ k, RootPiece k} (hR : ∀ i k, (R i k).IsGood (G i)) {κ : ι → ℂ × ℂ → M}
    (hκc : ∀ i, ContinuousOn (κ i) (R i rootChambers).model)
    (hκi : ∀ i, InjOn (κ i) (R i rootChambers).model)
    (hκint : ∀ i, MapsTo (κ i) (R i rootChambers).model ((𝓡∂ 4).interior M))
    (hκdisj : Pairwise fun i j =>
      Disjoint (κ i '' (R i rootChambers).model) (κ j '' (R j rootChambers).model))
    (hκrim : ∀ i, ∀ z w : ℂ, ‖z‖ = 1 → ‖w‖ ≤ 5 / 12 →
      κ i (z, w) = shrunkDisc (F i) δ (z, sheetFlip (b i) (η • w)))
    {X₁ : Set M} (hX₁ : collarUnion F δ ⊆ X₁)
    (hκoff : ∀ i, ∀ y ∈ (R i rootChambers).model, κ i y ∈ X₁ → ‖y.1‖ = 1)
    (hseg : ∀ i, ∃ (s : sphere (0 : Plane) 1) (r₀ : ℝ), 0 ≤ r₀ ∧ r₀ < 1 - δ / 2 ∧
      (∀ r ∈ Ico r₀ (1 - δ / 2), ∀ v : Plane, ‖v‖ = ρ → F i (r • (s : Plane), v) ∈ X₁) ∧
      ∃ m : C(Circle, ↥(X₁ \ collarUnion F δ)),
        (∀ z, (m z : M) = F i (r₀ • (s : Plane), ρ • Surface.circlePlane z)) ∧ m.Nullhomotopic) :
    ∃ e : ι → closedBall (0 : Plane) 1 × Plane → M,
      (∀ i, TopManifold.IsFlatDiscEmbedding (e i)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ i (s : sphere (0 : Plane) 1) (v : Plane), e i (⟨s, sphere_subset_closedBall s.2⟩, v) =
        F i (s, (η / 2 * (3 / 8)) • univUnitBall v)) ∧
      ∀ i, ∃ m : C(Circle,
          ↥(⋃ j, range fun x : closedBall (0 : Plane) 1 => e j (x, 0))ᶜ),
        (∀ z, (m z : M) =
          e i (⟨0, mem_closedBall_self zero_le_one⟩, Surface.circlePlane z)) ∧
        m.Nullhomotopic := by
  obtain ⟨e, he, hdisj, hb, hesub⟩ := exists_flatDiscs_of_placedModels hF h b hη
    (by linarith) hG hR hκc hκi hκint hκdisj hκrim fun i y hy hC => hκoff i y hy (hX₁ hC)
  set thin : Set M := ⋃ j, F j '' {p | p ∈ rimBlock (δ / 2) ∧ ‖p.2‖ ≤ η}
  have hthin : thin ⊆ collarUnion F δ := iUnion_mono fun _ => image_mono fun _ hp => hp.1
  -- inside `X₁` the discs are on the thin fibres of the collars
  have hX : ∀ j, range (e j) ∩ X₁ ⊆ thin := by
    rintro j x ⟨hx, hx1⟩
    rcases hesub j hx with h' | ⟨⟨y, hy, rfl⟩, hC⟩
    · exact h'
    · have hz := hκoff j y hy hx1
      refine absurd ?_ hC
      rw [hκrim j y.1 y.2 hz ((hR j rootChambers).norm_snd_le_of_mem_model hy hz)]
      refine (h.shrunkDisc_mem_collarUnion_iff j hz.le ?_).2 hz
      rw [show ‖sheetFlip (b j) (η • y.2)‖ = ‖η • y.2‖ by cases b j <;> simp [sheetFlip],
        norm_smul, Real.norm_of_nonneg hη.le]
      have := (hR j rootChambers).norm_snd_le_of_mem_model hy hz
      nlinarith
  refine ⟨e, he, hdisj, hb, fun i => ?_⟩
  obtain ⟨s, r₀, hr₀, hr₀', hsub, m, hm, hnull⟩ := hseg i
  have hoff : ∀ x ∈ X₁ \ collarUnion F δ,
      x ∈ (⋃ j, range fun y : closedBall (0 : Plane) 1 => e j (y, 0))ᶜ := by
    rintro x ⟨hx, hxC⟩ hmem
    obtain ⟨j, y, hy⟩ := mem_iUnion.1 hmem
    exact hxC (hthin (hX j ⟨⟨_, hy⟩, hx⟩))
  let incl : C(↥(X₁ \ collarUnion F δ),
      ↥(⋃ j, range fun y : closedBall (0 : Plane) 1 => e j (y, 0))ᶜ) :=
    ⟨fun x => ⟨x, hoff x x.2⟩, continuous_subtype_val.subtype_mk _⟩
  refine h.exists_nullhomotopic_meridian_centre hF he hdisj (c := η / 2 * (3 / 8)) (by positivity)
    (by linarith) hηρ hρ hb (fun j x hx => hX j ⟨hx.1, hX₁ hx.2⟩) i s hr₀ hr₀'.le
    (fun r hr v hv j hmem => ?_) (m := incl.comp m) (fun z => hm z) (hnull.comp_right incl)
  obtain ⟨k, p, ⟨hp, -⟩, hpe⟩ := mem_iUnion.1 (hX j ⟨hmem, hsub r hr v hv⟩)
  have hn : ‖r • (s : Plane)‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere s, mul_one, Real.norm_of_nonneg (hr₀.trans hr.1)]
  obtain ⟨-, rfl⟩ := h.eq_of_apply_eq k i p (rimBlock_half_subset h.pos.le hp)
    (r • (s : Plane), v) (by rw [hn]; linarith [hr.2, h.pos]) (by rw [hv]; linarith [h.pos]) hpe
  have h1 := hp.1
  rw [hn] at h1
  linarith [hr.2]

end DiscEmbedding

end
