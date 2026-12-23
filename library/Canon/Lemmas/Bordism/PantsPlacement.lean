/-
The pair of pants with holes of radius `1 / 4` about `-1 / 2` and `1 / 2`.
-/
import Canon.Lemmas.Bordism.CollarUnique
import Canon.Lemmas.Bordism.PantsFrobenius
import Canon.Lemmas.Bordism.PlanarClass
import Canon.Lemmas.Bordism.TwoDim

/-!
# A second round model of the pair of pants

The pair of pants `BordismB.pants` is fixed by a planar model with two holes of radius `1 / 12`
about `-1 / 4` and `1 / 4`.  Many sources draw it with the holes of radius `1 / 4` about `-1 / 2`
and `1 / 2`, the circles of the holes being the incoming circles through `z ↦ -1 / 2 + z / 4` and
`z ↦ 1 / 2 + z / 4` and the unit circle the outgoing one through `z ↦ z`.  A diffeomorphism of the
plane carries the first picture to the second, so a bordism has the first model only if it has
the second, and a bordism with the second model is determined by it up to equivalence.

## Main results

* `PlaneDiffeo.exists_isOrientedDiffeo_pantsPlacement`: an orientation-preserving diffeomorphism
  of the plane which enlarges the small discs about `-1 / 4` and `1 / 4` three times onto discs
  about `-1 / 2` and `1 / 2` and fixes the points near the unit circle and outside it.
* `BordismB.IsStandardPants.exists_isPlanarEmbedding_quarter`: a bordism with the standard model
  of the pair of pants has the model with holes of radius `1 / 4`.
* `BordismB.IsPlanarEmbedding.exists_diffeomorph`, `BordismB.IsPlanarEmbedding.equiv_of_boundary`:
  two bordisms with planar embeddings that have the same image are diffeomorphic, and they are
  equivalent as soon as the embeddings agree on the boundary.
* `BordismB.equiv_pants_of_isPlanarEmbedding_quarter`: a bordism with the model with holes of
  radius `1 / 4` is equivalent to the pair of pants.
* `BordismB.mk_pants_comp_handle_ne`: the pair of pants followed by a handle is not the pair of
  pants.
-/

open Set Function Metric
open scoped ContDiff Manifold

noncomputable section

namespace PlaneDiffeo

/-- **Placing the holes of the pair of pants.**  There is an orientation-preserving
diffeomorphism of the plane which is `z ↦ -1 / 2 + 3 (z + 1 / 4)` on the closed disc of radius
`1 / 8` about `-1 / 4`, is `z ↦ 1 / 2 + 3 (z - 1 / 4)` on the closed disc of radius `1 / 8` about
`1 / 4`, and is the identity outside the disc of radius `15 / 16` about the origin. -/
theorem exists_isOrientedDiffeo_pantsPlacement :
    ∃ F : ℂ ≃ₜ ℂ, IsOrientedDiffeo F ∧
      (∀ z : ℂ, ‖z - (-1 / 4)‖ ≤ 1 / 8 → F z = -1 / 2 + ((3 : ℝ) : ℂ) * (z - (-1 / 4))) ∧
      (∀ z : ℂ, ‖z - 1 / 4‖ ≤ 1 / 8 → F z = 1 / 2 + ((3 : ℝ) : ℂ) * (z - 1 / 4)) ∧
      ∀ z : ℂ, 15 / 16 ≤ ‖z‖ → F z = z := by
  obtain ⟨T₁, hT₁, h₁t, -, h₁r, -, h₁o⟩ := exists_isOrientedDiffeo_translate_re (-1 / 4 : ℂ)
    (-1 / 4 : ℂ) (by norm_num) (by norm_num) (r := 1 / 8) (R := 3 / 16) (lo := -1 / 2)
    (hi := -1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨T₂, hT₂, h₂t, h₂l, -, -, h₂o⟩ := exists_isOrientedDiffeo_translate_re (1 / 4 : ℂ)
    (1 / 4 : ℂ) (by norm_num) (by norm_num) (r := 1 / 8) (R := 3 / 16) (lo := 1 / 4)
    (hi := 1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨D₁, hD₁, hD₁s, hD₁o⟩ := exists_isOrientedDiffeo_dilation (-1 / 2 : ℂ) (c := 3)
    (ρ := 1 / 8) (R := 7 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨D₂, hD₂, hD₂s, hD₂o⟩ := exists_isOrientedDiffeo_dilation (1 / 2 : ℂ) (c := 3)
    (ρ := 1 / 8) (R := 7 / 16) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hre : ∀ (z a : ℂ) (ρ : ℝ), ‖z - a‖ ≤ ρ → a.re - ρ ≤ z.re ∧ z.re ≤ a.re + ρ :=
    fun z a ρ hz => by
      have h := abs_le.1 ((Complex.abs_re_le_norm (z - a)).trans hz)
      rw [Complex.sub_re] at h
      constructor <;> linarith [h.1, h.2]
  have hmax : max (-(-1 / 2 : ℝ)) (-1 / 4) = 1 / 2 := by
    rw [max_eq_left (by norm_num)]
    norm_num
  have hmax' : max (-(1 / 4 : ℝ)) (1 / 2) = 1 / 2 := max_eq_right (by norm_num)
  refine ⟨T₁.trans (T₂.trans (D₁.trans D₂)), hT₁.trans (hT₂.trans (hD₁.trans hD₂)), ?_, ?_, ?_⟩
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e1 : T₁ z = z + -1 / 4 := h₁t z hz
    have e2 : T₂ (z + -1 / 4) = z + -1 / 4 := h₂l _ (by
      rw [Complex.add_re]
      norm_num
      linarith [hb.2])
    have hd : dist (z + -1 / 4) (-1 / 2 : ℂ) ≤ 1 / 8 := by
      rw [dist_eq_norm]
      have : z + -1 / 4 - (-1 / 2 : ℂ) = z - (-1 / 4) := by ring
      rw [this]
      exact hz
    have e3 : D₁ (z + -1 / 4) = -1 / 2 + ((3 : ℝ) : ℂ) * (z - (-1 / 4)) := by
      rw [hD₁s _ hd, Complex.real_smul]
      ring
    have e4 : D₂ (-1 / 2 + ((3 : ℝ) : ℂ) * (z - (-1 / 4))) =
        -1 / 2 + ((3 : ℝ) : ℂ) * (z - (-1 / 4)) := hD₂o _ (by
      rw [dist_eq_norm]
      have h3 : ‖((3 : ℝ) : ℂ) * (z - (-1 / 4))‖ ≤ 3 / 8 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        linarith
      have h := norm_sub_norm_le (-1 : ℂ) (-(((3 : ℝ) : ℂ) * (z - (-1 / 4))))
      have heq : -1 / 2 + ((3 : ℝ) : ℂ) * (z - (-1 / 4)) - 1 / 2 =
          -1 - -(((3 : ℝ) : ℂ) * (z - (-1 / 4))) := by ring
      rw [heq]
      simp only [norm_neg, norm_one] at h
      linarith)
    change D₂ (D₁ (T₂ (T₁ z))) = _
    rw [e1, e2, e3, e4]
  · intro z hz
    have hb := hre z _ _ hz
    norm_num at hb
    have e1 : T₁ z = z := h₁r z (by linarith [hb.1])
    have e2 : T₂ z = z + 1 / 4 := h₂t z hz
    have e3 : D₁ (z + 1 / 4) = z + 1 / 4 := hD₁o _ (by
      rw [dist_eq_norm]
      have h := norm_sub_norm_le (1 : ℂ) (-(z - 1 / 4))
      have heq : z + 1 / 4 - (-1 / 2 : ℂ) = 1 - -(z - 1 / 4) := by ring
      rw [heq]
      simp only [norm_neg, norm_one] at h
      linarith)
    have hd : dist (z + 1 / 4) (1 / 2 : ℂ) ≤ 1 / 8 := by
      rw [dist_eq_norm]
      have : z + 1 / 4 - (1 / 2 : ℂ) = z - 1 / 4 := by ring
      rw [this]
      exact hz
    have e4 : D₂ (z + 1 / 4) = 1 / 2 + ((3 : ℝ) : ℂ) * (z - 1 / 4) := by
      rw [hD₂s _ hd, Complex.real_smul]
      ring
    change D₂ (D₁ (T₂ (T₁ z))) = _
    rw [e1, e2, e3, e4]
  · intro z hz
    have e1 : T₁ z = z := h₁o z (by rw [hmax]; linarith)
    have e2 : T₂ z = z := h₂o z (by rw [hmax']; linarith)
    have e3 : D₁ z = z := hD₁o z (by
      rw [dist_eq_norm]
      have h := norm_sub_norm_le z (-1 / 2)
      have h2 : ‖(-1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith)
    have e4 : D₂ z = z := hD₂o z (by
      rw [dist_eq_norm]
      have h := norm_sub_norm_le z (1 / 2)
      have h2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      linarith)
    change D₂ (D₁ (T₂ (T₁ z))) = _
    rw [e1, e2, e3, e4]

end PlaneDiffeo

namespace BordismB

section Boundary

variable {M N : ClosedOrientedManifold 1} {W W' : BordismB M N} {ι : W.carrier → ℂ}
  {ι' : W'.carrier → ℂ}

/-- Two bordisms with planar embeddings that have the same image are diffeomorphic, by an
orientation-preserving diffeomorphism which commutes with the embeddings. -/
theorem IsPlanarEmbedding.exists_diffeomorph (h : W.IsPlanarEmbedding ι)
    (h' : W'.IsPlanarEmbedding ι') (hrange : range ι = range ι') :
    ∃ ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier,
      W.orientation.Preserves W'.orientation ψ ∧ ∀ x, ι' (ψ x) = ι x := by
  have hmem : ∀ x, ∃ y, ι' y = Homeomorph.refl ℂ (ι x) := fun x => by
    have : ι x ∈ range ι' := hrange ▸ mem_range_self x
    exact this
  have hmem' : ∀ y, ∃ x, ι x = Homeomorph.refl ℂ (ι' y) := fun y => by
    have : ι' y ∈ range ι := hrange ▸ mem_range_self y
    exact this
  choose ψ hψ using hmem
  choose φ hφ using hmem'
  have hleft : ∀ x, φ (ψ x) = x := fun x => h.1 ((hφ _).trans (hψ x))
  have hright : ∀ y, ψ (φ y) = y := fun y => h'.1 ((hψ _).trans (hφ y))
  have hψs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ :=
    h.isSmoothDomain.contMDiff_of_ambient h'.isSmoothDomain
      PlaneDiffeo.IsOrientedDiffeo.refl.contDiff hψ
  have hφs : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ φ :=
    h'.isSmoothDomain.contMDiff_of_ambient h.isSmoothDomain
      PlaneDiffeo.IsOrientedDiffeo.refl.contDiff hφ
  refine ⟨⟨⟨ψ, φ, hleft, hright⟩, hψs, hφs⟩, fun x => ?_, hψ⟩
  exact Manifold.IsSmoothDomain.preservesAt_of_ambient PlanarDomain.complexOrientation hψ
    (h.preserves x) (h'.preserves (ψ x)) (PlaneDiffeo.IsOrientedDiffeo.refl.det_pos (ι x))
    (PlaneDiffeo.IsOrientedDiffeo.refl.contDiff.differentiable (by simp) _)
    (h.2.1.mdifferentiable (by simp) _) (h'.2.1.mdifferentiable (by simp) _)
    (hψs.mdifferentiable (by simp) _)

/-- A planar embedding read through an orientation-preserving diffeomorphism of bordisms is a
planar embedding. -/
theorem IsPlanarEmbedding.comp_diffeomorph (h' : W'.IsPlanarEmbedding ι')
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) : W.IsPlanarEmbedding (ι' ∘ ψ) := by
  refine isPlanarEmbedding_iff.2 ⟨h'.isSmoothDomain.comp_diffeomorph ψ, fun x => ?_⟩
  exact Manifold.Orientation.PreservesAt.comp (h'.preserves (ψ x)) (hψ x)
    (h'.2.1.mdifferentiable (by simp) _) (ψ.mdifferentiable (by simp) _)

/-- Two bordisms with planar embeddings that have the same image and agree on the boundary, at
the points `inCollar (0, x)` and `outCollar (0, y)`, are equivalent: the collars need not
agree. -/
theorem IsPlanarEmbedding.equiv_of_boundary (h : W.IsPlanarEmbedding ι)
    (h' : W'.IsPlanarEmbedding ι') (hrange : range ι = range ι')
    (hin : ∀ x : M.carrier, ι (W.inCollar (Manifold.halfLineMk 0, x)) =
      ι' (W'.inCollar (Manifold.halfLineMk 0, x)))
    (hout : ∀ y : N.carrier, ι (W.outCollar (Manifold.halfLineMk 0, y)) =
      ι' (W'.outCollar (Manifold.halfLineMk 0, y))) : W.Equiv W' := by
  obtain ⟨ψ, hψ, hψι⟩ := h.exists_diffeomorph h' hrange
  exact BordismB.equiv_of_boundary ψ hψ (fun x => h'.1 ((hψι _).trans (hin x)))
    fun y => h'.1 ((hψι _).trans (hout y))

end Boundary

section Quarter

variable {W : BordismB (circle.sum circle) circle} {ι : W.carrier → ℂ}

/-- The image of the standard model of the pair of pants, as a difference of discs. -/
theorem pantsRegion_eq_diff :
    {z : ℂ | ‖z‖ ≤ 1 ∧ 1 / 12 ≤ ‖z + 1 / 4‖ ∧ 1 / 12 ≤ ‖z - 1 / 4‖} =
      closedBall 0 1 \ (ball (-1 / 4) (1 / 12) ∪ ball (1 / 4) (1 / 12)) := by
  ext z
  have h : z - -1 / 4 = z + 1 / 4 := by ring
  simp only [mem_ofPred_eq, mem_sdiff, mem_closedBall, mem_union, mem_ball, dist_eq_norm, not_or,
    not_lt, sub_zero, h]

/-- **The pair of pants with holes of radius `1 / 4`.**  A bordism with the standard model of the
pair of pants has a planar embedding onto the closed unit disc minus the open discs of radius
`1 / 4` about `-1 / 2` and `1 / 2`, which carries the first and the second incoming circle to the
circles of the two holes by `z ↦ -1 / 2 + z / 4` and `z ↦ 1 / 2 + z / 4` and the outgoing circle
to the unit circle by `z ↦ z`. -/
theorem IsStandardPants.exists_isPlanarEmbedding_quarter (h : IsStandardPants W ι) :
    ∃ ι' : W.carrier → ℂ, W.IsPlanarEmbedding ι' ∧
      range ι' = closedBall 0 1 \ (ball (-1 / 2) (1 / 4) ∪ ball (1 / 2) (1 / 4)) ∧
      (∀ z : Circle, ι' (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4) ∧
      (∀ z : Circle, ι' (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4) ∧
      ∀ z : Circle, ι' (W.outCollar (Manifold.halfLineMk 0, z)) = z := by
  obtain ⟨F, hF, hF₁, hF₂, hFo⟩ := PlaneDiffeo.exists_isOrientedDiffeo_pantsPlacement
  have h0 : (Manifold.halfLineMk 0).1 0 = 0 := by simp [Manifold.halfLineMk]
  refine ⟨F ∘ ι, h.1.comp_isOrientedDiffeo hF, ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · rw [range_comp, h.2.1, pantsRegion_eq_diff, image_sdiff F.injective, image_union,
      PlaneDiffeo.image_closedBall_of_fix (R := 15 / 16) (by norm_num) hFo,
      PlaneDiffeo.image_ball_of_dilation (by norm_num) hF₁ (by norm_num),
      PlaneDiffeo.image_ball_of_dilation (by norm_num) hF₂ (by norm_num)]
    norm_num
  · have hv := h.2.2.1 (Manifold.halfLineMk 0, z)
    simp only [h0, Real.arctan_zero, zero_div, add_zero] at hv
    change F (ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z))) = _
    rw [hv, hF₁ _ (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num)]
    push_cast
    ring
  · have hv := h.2.2.2.1 (Manifold.halfLineMk 0, z)
    simp only [h0, Real.arctan_zero, zero_div, add_zero] at hv
    change F (ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z))) = _
    rw [hv, hF₂ _ (by
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Circle.norm_coe]
      norm_num)]
    push_cast
    ring
  · have hv := h.2.2.2.2 (Manifold.halfLineMk 0, z)
    simp only [h0, Real.arctan_zero, zero_div, sub_zero, Complex.ofReal_one, one_mul] at hv
    exact (congrArg F hv).trans (hFo _ (by rw [Circle.norm_coe]; norm_num))

/-- The pair of pants has the planar model with holes of radius `1 / 4` about `-1 / 2` and
`1 / 2`. -/
theorem exists_isPlanarEmbedding_pants_quarter :
    ∃ ι : pants.carrier → ℂ, pants.IsPlanarEmbedding ι ∧
      range ι = closedBall 0 1 \ (ball (-1 / 2) (1 / 4) ∪ ball (1 / 2) (1 / 4)) ∧
      (∀ z : Circle, ι (pants.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4) ∧
      (∀ z : Circle, ι (pants.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4) ∧
      ∀ z : Circle, ι (pants.outCollar (Manifold.halfLineMk 0, z)) = z := by
  obtain ⟨ι₀, h₀⟩ := pants_spec
  exact h₀.exists_isPlanarEmbedding_quarter

/-- A bordism from two circles to one circle with the planar model with holes of radius `1 / 4`
about `-1 / 2` and `1 / 2` is equivalent to the pair of pants, whatever its collars. -/
theorem equiv_pants_of_isPlanarEmbedding_quarter (h : W.IsPlanarEmbedding ι)
    (hr : range ι = closedBall 0 1 \ (ball (-1 / 2) (1 / 4) ∪ ball (1 / 2) (1 / 4)))
    (h₁ : ∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inl z)) = -1 / 2 + z / 4)
    (h₂ : ∀ z : Circle, ι (W.inCollar (Manifold.halfLineMk 0, Sum.inr z)) = 1 / 2 + z / 4)
    (h₃ : ∀ z : Circle, ι (W.outCollar (Manifold.halfLineMk 0, z)) = z) : W.Equiv pants := by
  obtain ⟨ι₀, h₀, hr₀, h₀₁, h₀₂, h₀₃⟩ := exists_isPlanarEmbedding_pants_quarter
  refine h.equiv_of_boundary h₀ (hr.trans hr₀.symm) ?_ fun z => (h₃ z).trans (h₀₃ z).symm
  rintro (z | z)
  · exact (h₁ z).trans (h₀₁ z).symm
  · exact (h₂ z).trans (h₀₂ z).symm

end Quarter

section Handle

open CategoryTheory MonoidalCategory

/-- The class of the pair of pants is planar. -/
theorem isPlanar_mk_pants : Hom.IsPlanar (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
  have := connectedSpace_pants
  exact Hom.isPlanar_mk_iff.2
    ⟨genus_pants, fun c => Or.inr ⟨ConnectedComponents.mk (1 : Circle), Subsingleton.elim _ _⟩⟩

/-- The pair of pants followed by a handle, the reversed pair of pants followed by the pair of
pants, is not the pair of pants: it has genus one. -/
theorem mk_pants_comp_handle_ne :
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ≫
        ((Hom.mk copants : circle ⟶ circle ⊗ circle) ≫
          (Hom.mk pants : circle ⊗ circle ⟶ circle) : circle ⟶ circle) :
        circle ⊗ circle ⟶ circle) ≠
      (Hom.mk pants : circle ⊗ circle ⟶ circle) := by
  intro h
  have hp := isPlanar_mk_pants
  rw [← h] at hp
  obtain ⟨H, c, hH, hc⟩ := exists_genus_ne_zero_handle
  exact hc (hp.genus_eq_zero_of_comp H hH c)

end Handle

end BordismB
