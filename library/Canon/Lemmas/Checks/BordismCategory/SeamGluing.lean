/-
Two manifolds glued along a collared face: collars defined on the whole half-cylinder, and the
existence of the glued manifold.
-/
import Canon.Bordism.TwoGluing
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.Manifold.Orientation.CollarSupport
import Canon.Lemmas.Manifold.Orientation.SeamGluing
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Gluing along a collared face

`BordismB.IsSeamGluing` glues two manifolds along a face, through a collar of the face in each of
them.  A collar enters through its germ: `BordismB.IsFaceCollar` asks of a map `c` on
`[0, ∞) × F` only that it is a diffeomorphism from some open neighbourhood of `{0} × F` onto an
open set.

## Main results

* `Checks.isFaceCollar_iff_exists_collar`: this is the same as to say that `c` agrees, near
  `{0} × F`, with a diffeomorphism from the whole of `[0, ∞) × F` onto an open neighbourhood of
  the face.
* `Checks.exists_isSeamGluing`: two oriented manifolds with a common compact face, which has a
  collar in each of them, have a gluing along it, as soon as the two collars induce opposite
  orientations of the face.  Nothing else is asked of the orientations.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Manifold BordismB

noncomputable section

namespace Checks

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type} [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {F : Type} [TopologicalSpace F] [ChartedSpace H' F]
  {A : Type} [TopologicalSpace A] [ChartedSpace H A]
  {B : Type} [TopologicalSpace B] [ChartedSpace H B]

/-- The diffeomorphism `(t, y) ↦ (ε y * t, y)` of `[0, ∞) × F`, for a smooth positive function
`ε` on `F`. -/
def stretch (ε : F → ℝ) (hε : ContMDiff J 𝓘(ℝ, ℝ) ∞ ε) (h0 : ∀ y, 0 < ε y) :
    (EuclideanHalfSpace 1 × F) ≃ₘ^∞⟮(𝓡∂ 1).prod J, (𝓡∂ 1).prod J⟯ (EuclideanHalfSpace 1 × F) where
  toFun p := (halfLineMk (ε p.2 * halfLineCoord p.1), p.2)
  invFun p := (halfLineMk ((ε p.2)⁻¹ * halfLineCoord p.1), p.2)
  left_inv p := by
    have h := halfLineCoord_nonneg p.1
    have h' := h0 p.2
    dsimp only
    rw [halfLineCoord_mk_of_nonneg (by positivity), inv_mul_cancel_left₀ h'.ne', halfLineMk_coord]
  right_inv p := by
    have h := halfLineCoord_nonneg p.1
    have h' := h0 p.2
    dsimp only
    rw [halfLineCoord_mk_of_nonneg (by positivity), mul_inv_cancel_left₀ h'.ne', halfLineMk_coord]
  contMDiff_toFun := by
    refine ContMDiff.prodMk (contMDiff_halfLineMk_comp ?_ fun p => ?_) contMDiff_snd
    · exact (hε.comp contMDiff_snd).mul (contMDiff_halfLineCoord.comp contMDiff_fst)
    · exact mul_nonneg (h0 _).le (halfLineCoord_nonneg _)
  contMDiff_invFun := by
    refine ContMDiff.prodMk (contMDiff_halfLineMk_comp ?_ fun p => ?_) contMDiff_snd
    · exact ((hε.comp contMDiff_snd).inv₀ fun p => (h0 _).ne').mul
        (contMDiff_halfLineCoord.comp contMDiff_fst)
    · exact mul_nonneg (inv_nonneg.2 (h0 _).le) (halfLineCoord_nonneg _)

/-- Near every compact part of a face, and so near the whole face when this is a countable union
of compact sets, an open neighbourhood of `{0} × F` contains the points `(t, y)` with `t < ε y`,
for some smooth positive function `ε`. -/
theorem exists_width [T2Space F] [SigmaCompactSpace F] [FiniteDimensional ℝ E'] [IsManifold J ∞ F]
    {U : Set (EuclideanHalfSpace 1 × F)} (hU : IsOpen U) (h0 : ∀ y : F, (halfLineMk 0, y) ∈ U) :
    ∃ ε : F → ℝ, ContMDiff J 𝓘(ℝ, ℝ) ∞ ε ∧ (∀ y, 0 < ε y) ∧
      ∀ p : EuclideanHalfSpace 1 × F, halfLineCoord p.1 < ε p.2 → p ∈ U := by
  set t : F → Set ℝ := fun y => {e | 0 < e ∧ ∀ p : EuclideanHalfSpace 1, halfLineCoord p < e →
    (p, y) ∈ U} with ht
  have hconv : ∀ y, Convex ℝ (t y) := fun y => OrdConnected.convex
    ⟨fun a ha b hb c hc => ⟨ha.1.trans_le hc.1, fun p hp => hb.2 p (hp.trans_le hc.2)⟩⟩
  have hloc : ∀ y, ∃ δ : ℝ, ∀ᶠ z in 𝓝 y, δ ∈ t z := fun y => by
    have hc : ContinuousAt (fun q : ℝ × F => ((halfLineMk q.1, q.2) : EuclideanHalfSpace 1 × F))
        (0, y) := ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd).continuousAt
    have hmem := hc.preimage_mem_nhds (hU.mem_nhds (h0 y))
    rw [nhds_prod_eq] at hmem
    obtain ⟨S, hS, T, hT, hST⟩ := Filter.mem_prod_iff.1 hmem
    obtain ⟨δ, hδ, hδS⟩ := Metric.mem_nhds_iff.1 hS
    refine ⟨δ, ?_⟩
    filter_upwards [hT] with z hz
    refine ⟨hδ, fun p hp => ?_⟩
    have hq : ((halfLineCoord p, z) : ℝ × F) ∈ S ×ˢ T := by
      refine ⟨hδS ?_, hz⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (halfLineCoord_nonneg p)]
      exact hp
    have := hST hq
    rwa [mem_preimage, halfLineMk_coord] at this
  obtain ⟨g, hg⟩ :=
    exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) J hconv hloc
  exact ⟨g, g.contMDiff, fun y => (hg y).1, fun p hp => (hg p.2).2 p.1 hp⟩

/-- **A collar of a face is the germ of a collar defined everywhere.**  A map `c` on
`[0, ∞) × F` is a collar of the face `F` of `A`, in the sense of the gluings of
`BordismB.IsSeamGluing`, exactly when its values `c (0, y)` embed `F` as a closed subset and it
agrees, near `{0} × F`, with an injective local diffeomorphism of the whole of `[0, ∞) × F`: a
diffeomorphism onto an open neighbourhood of the face. -/
theorem isFaceCollar_iff_exists_collar [T2Space F] [SigmaCompactSpace F] [FiniteDimensional ℝ E']
    [IsManifold J ∞ F] {c : EuclideanHalfSpace 1 × F → A} :
    IsFaceCollar I J c ↔ Topology.IsClosedEmbedding (fun y : F => c (halfLineMk 0, y)) ∧
      ∃ C : EuclideanHalfSpace 1 × F → A, Injective C ∧
        IsLocalDiffeomorph ((𝓡∂ 1).prod J) I ∞ C ∧
        ∃ V : Set (EuclideanHalfSpace 1 × F), IsOpen V ∧ (∀ y : F, (halfLineMk 0, y) ∈ V) ∧
          EqOn C c V := by
  refine ⟨fun h => ⟨h.1, ?_⟩, ?_⟩
  · obtain ⟨U, hUo, hU, hi, hl⟩ := h.2
    obtain ⟨ε, hε, hpos, hεU⟩ := exists_width (J := J) hUo hU
    -- the half-cylinder, shrunk into the part `t < ε y`
    have hd := SmoothReparam.deriv_shrink_pos one_pos
    have hz := SmoothReparam.shrink_zero one_pos
    set s := stretch (J := J) ε hε hpos with hs
    set r : EuclideanHalfSpace 1 × F → EuclideanHalfSpace 1 × F :=
      s ∘ Prod.map (halfLineMap (SmoothReparam.shrink 1)) id ∘ s.symm with hr
    have hrv : ∀ p, r p = (halfLineMk (ε p.2 *
        SmoothReparam.shrink 1 ((ε p.2)⁻¹ * halfLineCoord p.1)), p.2) := fun p => by
      have h1 : 0 ≤ (ε p.2)⁻¹ * halfLineCoord p.1 :=
        mul_nonneg (inv_nonneg.2 (hpos _).le) (halfLineCoord_nonneg _)
      show (halfLineMk (ε p.2 * halfLineCoord (halfLineMap (SmoothReparam.shrink 1)
        (halfLineMk ((ε p.2)⁻¹ * halfLineCoord p.1)))), p.2) = _
      rw [halfLineMap_mk _ h1, halfLineCoord_mk_of_nonneg (SmoothReparam.shrink_nonneg one_pos h1)]
    have hrU : ∀ p, r p ∈ U := fun p => hεU _ (by
      have h1 : 0 ≤ (ε p.2)⁻¹ * halfLineCoord p.1 :=
        mul_nonneg (inv_nonneg.2 (hpos _).le) (halfLineCoord_nonneg _)
      rw [hrv, halfLineCoord_mk_of_nonneg
        (mul_nonneg (hpos _).le (SmoothReparam.shrink_nonneg one_pos h1))]
      exact mul_lt_of_lt_one_right (hpos _) (SmoothReparam.shrink_lt one_pos _))
    have hri : Injective r := s.injective.comp (((injective_halfLineMap
      (SmoothReparam.strictMono_shrink one_pos) hz).prodMap injective_id).comp s.symm.injective)
    have hrl : IsLocalDiffeomorph ((𝓡∂ 1).prod J) ((𝓡∂ 1).prod J) ∞ r := fun p =>
      ((s.symm.isLocalDiffeomorph p).comp _ _
        (isLocalDiffeomorph_prodMap_halfLineMap (SmoothReparam.contDiff_shrink 1) hd hz _)).comp
          _ _ (s.isLocalDiffeomorph _)
    refine ⟨c ∘ r, fun p q hpq => hri (hi (hrU p) (hrU q) hpq),
      fun p => (hrl p).comp _ _ (hl ⟨_, hrU p⟩), {p | halfLineCoord p.1 < ε p.2 / 4},
      isOpen_lt (continuous_halfLineCoord.comp continuous_fst)
        ((hε.continuous.comp continuous_snd).div_const 4), fun y => ?_, fun p hp => ?_⟩
    · show halfLineCoord (halfLineMk 0) < ε y / 4
      rw [halfLineCoord_mk_of_nonneg le_rfl]
      exact div_pos (hpos y) four_pos
    · have hp' : (ε p.2)⁻¹ * halfLineCoord p.1 ≤ 1 / 4 := by
        rw [inv_mul_le_iff₀ (hpos _)]
        have := le_of_lt (show halfLineCoord p.1 < ε p.2 / 4 from hp)
        linarith
      rw [comp_apply, hrv, SmoothReparam.shrink_of_le one_pos hp',
        mul_inv_cancel_left₀ (hpos _).ne', halfLineMk_coord]
  · rintro ⟨hf, C, hi, hl, V, hVo, hV, he⟩
    refine ⟨hf, V, hVo, hV, fun p hp q hq hpq => hi (by rw [he hp, he hq, hpq]), fun p => ?_⟩
    exact isLocalDiffeomorphAt_congr_of_eventuallyEq (hl p.1)
      (he.eventuallyEq_of_mem (hVo.mem_nhds p.2))

/-- **Two manifolds with a common collared face can be glued.**  Let `A` and `B` be oriented
manifolds, possibly with boundary and corners, and let the compact oriented manifold `F`, itself
possibly with boundary and corners, be a face of both, with the collars `c₁` and `c₂`.  If at the
points of the face `c₁` reverses and `c₂` preserves the product orientation of `[0, ∞) × F`, then
some oriented manifold `X` is a gluing of `A` and `B` along `F` through these collars. -/
theorem exists_isSeamGluing [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [CompactSpace F]
    [IsManifold J ∞ F] [IsManifold I ∞ A] [IsManifold I ∞ B] [T2Space A] [T2Space B]
    {c₁ : EuclideanHalfSpace 1 × F → A} {c₂ : EuclideanHalfSpace 1 × F → B}
    (h₁ : IsFaceCollar I J c₁) (h₂ : IsFaceCollar I J c₂) (oA : Manifold.Orientation I A)
    (oB : Manifold.Orientation I B) (oF : Manifold.Orientation J F)
    (ho₁ : ∀ y, (BordismB.halfLine.prod oF).PreservesAt (-oA) c₁ (halfLineMk 0, y))
    (ho₂ : ∀ y, (BordismB.halfLine.prod oF).PreservesAt oB c₂ (halfLineMk 0, y)) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace H X) (_ : IsManifold I ∞ X)
      (oX : Manifold.Orientation I X) (j₁ : A → X) (j₂ : B → X),
      IsSeamGluing I J c₁ c₂ oA oB oX j₁ j₂ := by
  have : T2Space F := h₁.1.isEmbedding.t2Space
  obtain ⟨-, C₁, hi₁, hl₁, V₁, hV₁o, hV₁, he₁⟩ := isFaceCollar_iff_exists_collar.1 h₁
  obtain ⟨-, C₂, hi₂, hl₂, V₂, hV₂o, hV₂, he₂⟩ := isFaceCollar_iff_exists_collar.1 h₂
  set a : F → A := fun y => c₁ (halfLineMk 0, y) with ha
  set b : F → B := fun y => c₂ (halfLineMk 0, y) with hb
  have ha₁ : ∀ y, C₁ (halfLineMk 0, y) = a y := fun y => he₁ (hV₁ y)
  have hb₂ : ∀ y, C₂ (halfLineMk 0, y) = b y := fun y => he₂ (hV₂ y)
  let cs := gluedChartedSpace hl₁ hi₁ hl₂ hi₂ ha₁ hb₂
  have hm : IsManifold I ∞ (GluedSpace a b) :=
    isManifold_gluedChartedSpace hl₁ hi₁ hl₂ hi₂ ha₁ hb₂
  have hoff₁ : ∀ w, w ∉ C₁ '' {p | p.1.1 0 = 0} → w ∉ range a := by
    rintro _ hw ⟨y, rfl⟩
    exact hw ((mem_image_halfLine_zero_iff C₁ _).2 ⟨y, (ha₁ y).symm⟩)
  have hoff₂ : ∀ w, w ∉ C₂ '' {p | p.1.1 0 = 0} → w ∉ range b := by
    rintro _ hw ⟨y, rfl⟩
    exact hw ((mem_image_halfLine_zero_iff C₂ _).2 ⟨y, (hb₂ y).symm⟩)
  have hdl := fun w hw => isLocalDiffeomorphAt_glue_inl hl₁ hi₁ hl₂ hi₂ ha₁ hb₂ (hoff₁ w hw)
  have hdr := fun w hw => isLocalDiffeomorphAt_glue_inr hl₁ hi₁ hl₂ hi₂ ha₁ hb₂ (hoff₂ w hw)
  have hβ := isLocalDiffeomorphAt_glueBicollar hl₁ hi₁ hl₂ hi₂ ha₁ hb₂
  have hmeet : ∀ w z, GluedSpace.inl a b w = GluedSpace.inr a b z ↔
      ∃ y, w = a y ∧ z = b y := fun w z =>
    GluedSpace.inl_eq_inr_iff h₁.1.injective h₂.1.injective
  have hcov : range (GluedSpace.inl a b) ∪ range (GluedSpace.inr a b) = univ :=
    eq_univ_of_forall fun x => (GluedSpace.exists_inl_or_inr x).imp
      (fun ⟨w, hw⟩ => ⟨w, hw.symm⟩) fun ⟨z, hz⟩ => ⟨z, hz.symm⟩
  have hg₁ : ∀ y : F, c₁ =ᶠ[𝓝 (halfLineMk 0, y)] C₁ := fun y =>
    (he₁.eventuallyEq_of_mem (hV₁o.mem_nhds (hV₁ y))).symm
  have hg₂ : ∀ y : F, c₂ =ᶠ[𝓝 (halfLineMk 0, y)] C₂ := fun y =>
    (he₂.eventuallyEq_of_mem (hV₂o.mem_nhds (hV₂ y))).symm
  obtain ⟨oX, ⟨hoX₁, hoX₂⟩, -⟩ := Manifold.Orientation.existsUnique_of_seamGluing
    (X := GluedSpace a b) oA oB oF hl₁ hi₁
    (Orientation.preserves_of_preservesAt_zero (by simp) hl₁ fun y =>
      (ho₁ y).congr_of_eventuallyEq (hg₁ y)) hl₂ hi₂
    (Orientation.preserves_of_preservesAt_zero (by simp) hl₂ fun y =>
      (ho₂ y).congr_of_eventuallyEq (hg₂ y))
    (GluedSpace.inl_injective h₁.1.injective h₂.1.injective)
    (GluedSpace.inr_injective h₁.1.injective h₂.1.injective) hcov
    (fun w z => by simp_rw [hmeet, ha₁, hb₂]) hdl hdr fun y => hβ (0, y)
  have hz₁ : c₁ '' {p | p.1.1 0 = 0} = C₁ '' {p | p.1.1 0 = 0} := by
    ext w
    rw [mem_image_halfLine_zero_iff, mem_image_halfLine_zero_iff]
    simp_rw [ha₁]
    rfl
  have hz₂ : c₂ '' {p | p.1.1 0 = 0} = C₂ '' {p | p.1.1 0 = 0} := by
    ext w
    rw [mem_image_halfLine_zero_iff, mem_image_halfLine_zero_iff]
    simp_rw [hb₂]
    rfl
  refine ⟨GluedSpace a b, inferInstance, cs, hm, oX, GluedSpace.inl a b, GluedSpace.inr a b,
    ⟨GluedSpace.continuous_inl, GluedSpace.continuous_inr⟩,
    ⟨GluedSpace.inl_injective h₁.1.injective h₂.1.injective,
      GluedSpace.inr_injective h₁.1.injective h₂.1.injective⟩, ⟨hcov, hmeet⟩, ?_, ?_,
    fun y => ?_, h₁, h₂⟩
  · rw [hz₁]
    exact fun w hw => ⟨hdl w hw, hoX₁ w hw⟩
  · rw [hz₂]
    exact fun w hw => ⟨hdr w hw, hoX₂ w hw⟩
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq (hβ (0, y)) ?_
    have hn : ContinuousAt (fun q : ℝ × F => ((halfLineMk (-q.1), q.2) :
        EuclideanHalfSpace 1 × F)) (0, y) :=
      ((continuous_halfLineMk.comp continuous_fst.neg).prodMk continuous_snd).continuousAt
    have hp : ContinuousAt (fun q : ℝ × F => ((halfLineMk q.1, q.2) :
        EuclideanHalfSpace 1 × F)) (0, y) :=
      ((continuous_halfLineMk.comp continuous_fst).prodMk continuous_snd).continuousAt
    filter_upwards [hn.preimage_mem_nhds (hV₁o.mem_nhds (by rw [neg_zero]; exact hV₁ y)),
      hp.preimage_mem_nhds (hV₂o.mem_nhds (hV₂ y))] with q hq₁ hq₂
    rw [glueBicollar, seamBicollar, he₁ hq₁, he₂ hq₂]

end Checks
