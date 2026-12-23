/-
The model member of a genus, read about the holed rectangle.
-/
import Canon.Homfly.GraphBasis.Proofs.Existence.Model
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.LocalDiffeomorphAt
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.RibbonGraph.SpaceChart
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.Front.Model.Squeeze

/-!
# The model member

The filling of the surface of genus `g` by the model handlebody embeds in space over the inside
of the holed rectangle of `max g 1` holes, upright segment by upright segment, along a chart of
the reference region of `g` slots.  Any embedding of
the filling in a manifold that continues to a bicollar of its surface extends along this
embedding to an open set of space that also contains the rectangle.

## Main results

* `FieldTheoryResults.Orbifold.exists_memberModel`: the embedding and the extensions.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff
open Canon.HandlebodyProfile (rounded)
open Canon.DoubleModel (spaceCollar collarLevel)
open SkeinStructure.GraphBasis (Model.bordism Model.surface Model.toSpace Model.solid
  Model.openSolid Model.ofSpace)

noncomputable section

namespace FieldTheoryResults.Orbifold

variable (g : ℕ)

/-- Off the seam a point of the model filling is inside the solid. -/
theorem toSpace_mem_openSolid {w : (Model.bordism g).carrier}
    (hw : w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0}) :
    Model.toSpace g w ∈ Model.openSolid g := by
  have hL := (Canon.StandardCollar.level_spec g).1
  have h : Model.toSpace g w ∈ Model.solid g := by
    rw [← SkeinStructure.GraphBasis.Model.range_toSpace]
    exact mem_range_self w
  refine lt_of_le_of_ne (α := ℝ) h fun he => hw ?_
  obtain ⟨⟨x, s⟩, hx⟩ := Canon.DoubleModel.exists_spaceCollar_eq g
    (q := Skein.ofCoords3 (Model.toSpace g w)) (by linarith) (by linarith)
  have hs : s = 0 := by
    rw [← hx, Canon.DoubleModel.rounded_spaceCollar, ← Canon.DoubleModel.collarLevel_zero] at he
    exact ((Canon.DoubleModel.strictMono_collarLevel g).injective he).symm
  subst hs
  refine ⟨(Manifold.halfLineMk 0, x), show (Manifold.halfLineMk 0).1 0 = 0 by
    simp [Manifold.halfLineMk], ?_⟩
  apply SkeinStructure.GraphBasis.Model.injective_toSpace
  rw [SkeinStructure.GraphBasis.Model.toSpace_outCollar,
    show (Manifold.halfLineMk 0).1 0 = 0 by simp [Manifold.halfLineMk], hx,
    Skein.coords3_ofCoords3]

/-- The bicollar of the surface in space, its negative side inside. -/
def modelBicollarIn (Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (p : ℝ × (Model.surface g).carrier) : EuclideanSpace ℝ (Fin 3) :=
  Θ (spaceCollar g (p.2, -p.1))

/-- The bicollar in space is a local diffeomorphism. -/
theorem isLocalDiffeomorph_modelBicollarIn {Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hΘ : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Θ (spaceCollar g p)) :
    IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ (modelBicollarIn g Θ) := fun p =>
  (((((ContinuousLinearEquiv.neg ℝ (M := ℝ)).toDiffeomorph.prodCongr
    (Diffeomorph.refl (𝓡 2) (Model.surface g).carrier ∞)).trans
      (Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (Model.surface g).carrier ∞)).isLocalDiffeomorph
        p).comp _ _ (Canon.DoubleModel.isLocalDiffeomorph_spaceCollar g _)).comp _ _ (hΘ _)

/-- **The model member.** -/
theorem exists_memberModel {δ : RegionIndex g → C(stdSimplex ℝ (Fin 3), ℝ × ℝ)}
    {K : ℝ × ℝ × ℝ → ℂ} {h₀ : 1 + g ≤ g + 2} (hδ : IsRegionPattern g δ)
    (hK : IsRegionChart h₀ δ K) :
    ∃ (ι : (Model.bordism g).carrier → EuclideanSpace ℝ (Fin 3))
        (V : Set (EuclideanSpace ℝ (Fin 3))), Continuous ι ∧ Injective ι ∧
      (∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
        IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
          (Model.bordism g).orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w) ∧
      (∀ w, ∀ s ∈ Icc (0 : ℝ) 1, scaleNormal s (ι w) ∈ range ι) ∧
      (∀ w, ι w 0 ∈ Ioo (-1 / 2 : ℝ) (((max g 1 : ℕ) : ℝ) - 1 / 2) ∧
        ι w 2 ∈ Ioo (-1 / 2 : ℝ) (1 / 2) ∧
        ∀ i : Fin (max g 1), 1 / 16 < (ι w 0 - (i : ℕ)) ^ 2 + (ι w 2) ^ 2) ∧
      IsOpen V ∧ range ι ⊆ V ∧ holedRect (max g 1) ⊆ V ∧
      (∃ (O : Set (EuclideanSpace ℝ (Fin 3))) (δ X₀ X₁ Y₀ Y₁ r₁ r₂ : ℝ), IsOpen O ∧ O ⊆ range ι ∧
        (∀ w, ι w ∈ O → IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
          (Model.bordism g).orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w) ∧
        0 < δ ∧ 0 ≤ r₁ ∧ 0 ≤ r₂ ∧ r₂ < 1 / 2 ∧
        -1 ≤ X₀ ∧ X₀ < X₁ ∧ X₁ ≤ g ∧ -1 ≤ Y₀ ∧ Y₀ < -r₁ ∧ r₁ < Y₁ ∧ Y₁ ≤ 1 ∧
        (∀ j : Fin g, X₀ < (j : ℕ) - r₂ ∧ (j : ℕ) + r₂ < X₁) ∧
        ∀ x : EuclideanSpace ℝ (Fin 3), x 1 ∈ Ioo (-δ) δ → x 0 ∈ Ioo X₀ X₁ → x 2 ∈ Ioo Y₀ Y₁ →
          (∀ j : Fin g, r₁ < |x 2| ∨ r₂ < |x 0 - (j : ℕ)|) → x ∈ O) ∧
      (∃ Θ, (∀ w, ι w = Θ (Skein.ofCoords3 (Model.toSpace g w))) ∧
        IsModelSqueeze g K (Canon.StandardCollar.level g / 2) Θ) ∧
      ∀ {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
          {X : Type}
        [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X]
        (oX : Manifold.Orientation I X) (j : (Model.bordism g).carrier → X)
        (β : ℝ × (Model.surface g).carrier → X), Injective j →
        (∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
          IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) I ∞ j w ∧
            (Model.bordism g).orientation.PreservesAt oX j w) →
        Injective β → IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) I ∞ β →
        (∀ y t, 0 ≤ t → β (-t, y) = j ((Model.bordism g).outCollar (Manifold.halfLineMk t, y))) →
        (∀ y t, 0 < t → β (t, y) ∉ range j) →
        ∃ e : EuclideanSpace ℝ (Fin 3) → X, InjOn e V ∧
          (∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) I ∞ e x ∧
            (Manifold.Orientation.euclidean 3).PreservesAt oX e x) ∧
          e ∘ ι = j ∧ e '' V ⊆ range j ∪ range β := by
  classical
  have hL := (Canon.StandardCollar.level_spec g).1
  obtain ⟨Θ, hΘ, hΘinj, hΘdet, hΘs, hΘin, hΘrect,
      ⟨d, X₀, X₁, Y₀, Y₁, r₁, r₂, hd, hr₁, hr₂, hr₃, hX, hXX, hXg, hY, hY₀, hY₁, hY₂, hj, hbox⟩,
      hsq⟩ :=
    exists_modelSqueeze hK hδ (half_pos hL) (SkeinStructure.GraphBasis.Model.level_half_lt_edge g)
  have hU : IsOpen {q : EuclideanSpace ℝ (Fin 3) | 0 < rounded g q} :=
    isOpen_lt continuous_const (Canon.HandlebodyProfile.contDiff_rounded g).continuous
  have hΘloc : ∀ q, 0 < rounded g q → IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Θ q := fun q hq =>
    isLocalDiffeomorph_of_det_pos hU hΘ hΘinj hΘdet hq
  have hcol : ∀ p : (Model.surface g).carrier × ℝ, 0 < rounded g (spaceCollar g p) := fun p => by
    rw [Canon.DoubleModel.rounded_spaceCollar]
    exact (Canon.DoubleModel.collarLevel_mem g p.2).1
  let ι : (Model.bordism g).carrier → EuclideanSpace ℝ (Fin 3) := fun w => Θ
      (Skein.ofCoords3 (Model.toSpace g w))
  let B := modelBicollarIn g Θ
  have hB : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ B p :=
    isLocalDiffeomorph_modelBicollarIn g fun p => hΘloc _ (hcol p)
  have hBinj : Injective B := fun a b h => by
    have h' := Canon.DoubleModel.injective_spaceCollar g (hΘinj (hcol _) (hcol _) h)
    exact Prod.ext (neg_injective (congrArg Prod.snd h' :)) (congrArg Prod.fst h' :)
  have hmem : ∀ w, Canon.StandardCollar.level g / 2 ≤
      rounded g (Skein.ofCoords3 (Model.toSpace g w)) := fun w => by
    have h : Model.toSpace g w ∈ Model.solid g := by
      rw [← SkeinStructure.GraphBasis.Model.range_toSpace]
      exact mem_range_self w
    exact h
  have hpos : ∀ w, 0 < rounded g (Skein.ofCoords3 (Model.toSpace g w)) := fun w =>
    lt_of_lt_of_le (half_pos hL) (hmem w)
  have hιinj : Injective ι := fun a b h => SkeinStructure.GraphBasis.Model.injective_toSpace g
    (RibbonGraphB.injective_ofCoords3 (hΘinj (hpos a) (hpos b) h))
  have hBι : ∀ y t, 0 ≤ t →
      B (-t, y) = ι ((Model.bordism g).outCollar (Manifold.halfLineMk t, y)) := fun y t ht => by
    simp only [ι, B, modelBicollarIn]
    rw [SkeinStructure.GraphBasis.Model.toSpace_outCollar,
      show (Manifold.halfLineMk t).1 0 = t by simp [Manifold.halfLineMk, ht],
      Skein.ofCoords3_coords3, neg_neg]
  have hBout : ∀ p : ℝ × (Model.surface g).carrier, 0 < p.1 → B p ∉ range ι := by
    rintro ⟨t, y⟩ ht ⟨w, hw⟩
    have h := hmem w
    rw [hΘinj (hpos w) (hcol _) hw, Canon.DoubleModel.rounded_spaceCollar,
      ← Canon.DoubleModel.collarLevel_zero] at h
    have := (Canon.DoubleModel.strictMono_collarLevel g).le_iff_le.1 h
    simp only at this ht
    linarith
  have hιcont : Continuous ι := hΘ.continuousOn.comp_continuous (Skein.ofCoords3.continuous.comp
    (SkeinStructure.GraphBasis.Model.contMDiff_toSpace g).continuous) hpos
  have hιloc : ∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) (𝓡 3) ∞ ι w ∧
        (Model.bordism g).orientation.PreservesAt (Manifold.Orientation.euclidean 3) ι w := by
    intro w hw
    have hT := SkeinStructure.GraphBasis.Model.isLocalDiffeomorphAt_toSpace g
      (toSpace_mem_openSolid g hw)
    rw [SkeinStructure.GraphBasis.Model.ofSpace_toSpace] at hT
    have hC := (ContinuousLinearEquiv.equivOfInverse Skein.ofCoords3 Knot.coords3
      Skein.coords3_ofCoords3 Skein.ofCoords3_coords3).toDiffeomorph.isLocalDiffeomorph
        (Model.toSpace g w)
    refine ⟨(hT.comp _ _ hC).comp _ _ (hΘloc _ (hpos w)), ?_⟩
    exact Manifold.Orientation.PreservesAt.comp (g := Θ)
      (f := fun v => Skein.ofCoords3 (Model.toSpace g v))
      (preservesAt_of_det_pos (hΘdet _ (hpos w)))
      ((RibbonGraphB.preserves_ofCoords3 _).comp
        (SkeinStructure.GraphBasis.Model.preserves_toSpace g w)
        (hC.mdifferentiableAt (by simp)) (hT.mdifferentiableAt (by simp)))
      (((hΘ.contDiffAt (hU.mem_nhds (hpos w))).differentiableAt (by simp)).mdifferentiableAt)
      ((hT.comp _ _ hC).mdifferentiableAt (by simp))
  -- the thickened solid is the image and the outer side of the bicollar
  set V := Θ '' {q | 0 < rounded g q} with hV
  have hVsplit : ∀ x ∈ V, (∃ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} ∧ ι w = x) ∨
      x ∈ range B := by
    rintro _ ⟨q, hq, rfl⟩
    rcases lt_or_ge (rounded g q) (Canon.StandardCollar.level g) with h | h
    · obtain ⟨⟨y, s⟩, rfl⟩ := Canon.DoubleModel.exists_spaceCollar_eq g hq h
      exact Or.inr ⟨(-s, y), by simp [B, modelBicollarIn]⟩
    · have hp : Knot.coords3 q ∈ Model.solid g := by
        show _ ≤ rounded g (Skein.ofCoords3 (Knot.coords3 q))
        rw [Skein.ofCoords3_coords3]
        linarith
      refine Or.inl ⟨Model.ofSpace g (Knot.coords3 q), ?_, ?_⟩
      · rintro ⟨p, hp0, hpe⟩
        have h' := congrArg (Model.toSpace g) hpe
        rw [SkeinStructure.GraphBasis.Model.toSpace_ofSpace g hp,
          SkeinStructure.GraphBasis.Model.toSpace_outCollar] at h'
        rw [← Knot.coords3_injective h', Canon.DoubleModel.rounded_spaceCollar,
          show p.1.1 0 = 0 from hp0, Canon.DoubleModel.collarLevel_zero] at h
        linarith
      · simp only [ι, SkeinStructure.GraphBasis.Model.toSpace_ofSpace g hp,
          Skein.ofCoords3_coords3]
  refine ⟨ι, V, hιcont, hιinj, hιloc, fun w s hs => ?_, fun w => hΘin _ (hmem w), ?_, ?_, hΘrect,
    ⟨Θ '' {q | Canon.StandardCollar.level g / 2 < rounded g q}, d, X₀, X₁, Y₀, Y₁, r₁, r₂,
      Manifold.isOpen_image_of_isLocalDiffeomorphAt
        (isOpen_lt continuous_const (Canon.HandlebodyProfile.contDiff_rounded g).continuous)
        fun q hq => hΘloc q ((half_pos hL).trans hq),
      ?_, ?_, hd, hr₁, hr₂, hr₃, hX, hXX, hXg, hY, hY₀, hY₁, hY₂, hj, hbox⟩,
    ⟨Θ, fun _ => rfl, hsq⟩, ?_⟩
  · set q := Skein.ofCoords3 (Model.toSpace g w) with hq
    have hp : Knot.coords3 !₂[q 0, q 1, s * q 2] ∈ Model.solid g := by
      show _ ≤ rounded g (Skein.ofCoords3 (Knot.coords3 _))
      rw [Skein.ofCoords3_coords3]
      refine le_trans (hmem w) ?_
      simp only [rounded, Canon.HandlebodyProfile.profile_congr
        (q := !₂[q 0, q 1, s * q 2]) (q' := q) (g := g) (by simp) (by simp), ← hq]
      have : (s * q 2) ^ 2 ≤ q 2 ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hs.1 hs.2)
      simp
      linarith
    refine ⟨Model.ofSpace g (Knot.coords3 !₂[q 0, q 1, s * q 2]), ?_⟩
    simp only [ι, SkeinStructure.GraphBasis.Model.toSpace_ofSpace g hp,
      Skein.ofCoords3_coords3]
    exact (hΘs s q).symm
  · rw [hV]
    exact Manifold.isOpen_image_of_isLocalDiffeomorphAt hU hΘloc
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, lt_of_lt_of_le (half_pos hL) (hmem w), rfl⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hp : Knot.coords3 q ∈ Model.solid g := by
      show _ ≤ rounded g (Skein.ofCoords3 (Knot.coords3 q))
      rw [Skein.ofCoords3_coords3]
      exact le_of_lt (α := ℝ) hq
    exact ⟨Model.ofSpace g (Knot.coords3 q), by simp only [ι,
      SkeinStructure.GraphBasis.Model.toSpace_ofSpace g hp, Skein.ofCoords3_coords3]⟩
  · rintro w ⟨q, hq, hqw⟩
    refine hιloc w ?_
    rintro ⟨p, hp0, hpe⟩
    rw [hΘinj ((half_pos hL).trans hq) (hpos w) hqw, ← hpe, mem_ofPred_eq,
      SkeinStructure.GraphBasis.Model.toSpace_outCollar, Skein.ofCoords3_coords3, Canon.DoubleModel.rounded_spaceCollar,
      show p.1.1 0 = 0 from hp0, Canon.DoubleModel.collarLevel_zero] at hq
    exact lt_irrefl _ hq
  intro H _ I X _ _ _ oX j β hj hjloc hβinj hβloc hβj hβoff
  have : Nonempty X := ⟨j (Classical.arbitrary _)⟩
  let e : EuclideanSpace ℝ (Fin 3) → X := extend ι j (extend B β fun _ => Classical.arbitrary X)
  have heι : e ∘ ι = j := funext fun w => hιinj.extend_apply _ _ w
  have heB : e ∘ B = β := funext fun p => by
    obtain ⟨t, y⟩ := p
    rcases le_or_gt t 0 with ht | ht
    · have h := hBι y (-t) (neg_nonneg.2 ht)
      have h' := hβj y (-t) (neg_nonneg.2 ht)
      rw [neg_neg] at h h'
      rw [comp_apply, h, h', ← heι]
      rfl
    · simp only [comp_apply, e]
      rw [extend_apply' _ _ _ (fun ⟨w, hw⟩ => hBout (t, y) ht ⟨w, hw⟩), hBinj.extend_apply]
  have hrange : ∀ x ∈ V, x ∈ range ι ∨ ∃ p : ℝ × (Model.surface g).carrier, 0 < p.1 ∧ B p = x := by
    intro x hx
    rcases hVsplit x hx with ⟨w, -, hw⟩ | ⟨⟨t, y⟩, rfl⟩
    · exact Or.inl ⟨w, hw⟩
    rcases le_or_gt t 0 with ht | ht
    · refine Or.inl ⟨_, (hBι y (-t) (neg_nonneg.2 ht)).symm.trans ?_⟩
      rw [neg_neg]
    · exact Or.inr ⟨(t, y), ht, rfl⟩
  have hinj : InjOn e V := by
    intro x hx x' hx' h
    rcases hrange x hx with ⟨w, rfl⟩ | ⟨⟨t, y⟩, ht, rfl⟩ <;>
      rcases hrange x' hx' with ⟨w', rfl⟩ | ⟨⟨t', y'⟩, ht', rfl⟩
    · change (e ∘ ι) w = (e ∘ ι) w' at h
      rw [heι] at h
      rw [hj h]
    · change (e ∘ ι) w = (e ∘ B) (t', y') at h
      rw [heι, heB] at h
      exact absurd ⟨w, h⟩ (hβoff y' t' ht')
    · change (e ∘ B) (t, y) = (e ∘ ι) w' at h
      rw [heι, heB] at h
      exact absurd ⟨w', h.symm⟩ (hβoff y t ht)
    · change (e ∘ B) (t, y) = (e ∘ B) (t', y') at h
      rw [heB] at h
      rw [hβinj h]
  have heBloc : ∀ p, IsLocalDiffeomorphAt (𝓡 3) I ∞ e (B p) := fun p =>
    Manifold.isLocalDiffeomorphAt_of_comp_right (hB p) (heB ▸ hβloc p)
  have hin : ∀ w, w ∉ (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡 3) I ∞ e (ι w) ∧
        (Manifold.Orientation.euclidean 3).PreservesAt oX e (ι w) := fun w hw => by
    have he : IsLocalDiffeomorphAt (𝓡 3) I ∞ e (ι w) :=
      Manifold.isLocalDiffeomorphAt_of_comp_right (hιloc w hw).1 (heι ▸ (hjloc w hw).1)
    exact ⟨he, Manifold.Orientation.PreservesAt.of_comp_right (hιloc w hw).2
      (heι ▸ (hjloc w hw).2) (he.mdifferentiableAt (by simp))
      ((hιloc w hw).1.mdifferentiableAt (by simp))⟩
  -- along each fibre of the bicollar the orientation is constant
  have heBor : ∀ p, (Manifold.Orientation.euclidean 3).PreservesAt oX e (B p) := by
    rintro ⟨t, y⟩
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => B (s, y)
    have hγ : Continuous γ := continuous_iff_continuousAt.2 fun s =>
      ContinuousAt.comp (g := B) (f := fun r : ℝ => (r, y)) (hB (s, y)).contMDiffAt.continuousAt
        (continuous_id.prodMk continuous_const).continuousAt
    let S := {s : ℝ | (Manifold.Orientation.euclidean 3).PreservesAt oX e (γ s)}
    have hSo : IsOpen S := isOpen_iff_mem_nhds.2 fun s hs => hγ.continuousAt.preimage_mem_nhds
      (hs.eventually ((heBloc (s, y)).contMDiffAt.of_le (by simp)))
    have hSc : IsClosed S := isClosed_iff_clusterPt.2 fun s hs =>
      Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (by simp)
        (heBloc (s, y)) (map_mem_closure hγ (mem_closure_iff_clusterPt.2 hs) fun _ h => h)
    have h1 : (-1 : ℝ) ∈ S := by
      have hw : (Model.bordism g).outCollar (Manifold.halfLineMk 1, y) ∉
          (Model.bordism g).outCollar '' {p | p.1.1 0 = 0} := by
        rintro ⟨r, hr, hre⟩
        rw [(Model.bordism g).injective_outCollar.eq_iff] at hre
        subst hre
        have hr' : (Manifold.halfLineMk 1).1 0 = 0 := hr
        simp [Manifold.halfLineMk] at hr'
      show (Manifold.Orientation.euclidean 3).PreservesAt oX e (B (-1, y))
      rw [hBι y 1 zero_le_one]
      exact (hin _ hw).2
    exact (IsClopen.eq_univ ⟨hSc, hSo⟩ ⟨-1, h1⟩ ▸ mem_univ t : t ∈ S)
  refine ⟨e, hinj, fun x hx => ?_, heι, ?_⟩
  · rcases hVsplit x hx with ⟨w, hw, rfl⟩ | ⟨p, rfl⟩
    exacts [hin w hw, ⟨heBloc p, heBor p⟩]
  · rintro _ ⟨x, hx, rfl⟩
    rcases hrange x hx with ⟨w, rfl⟩ | ⟨p, -, rfl⟩
    · exact Or.inl ⟨w, (congrFun heι w).symm⟩
    · exact Or.inr ⟨p, (congrFun heB p).symm⟩

end FieldTheoryResults.Orbifold

end
