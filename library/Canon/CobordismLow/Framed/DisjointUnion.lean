import Canon.CobordismLow.Framed.VerticalComposite
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Disjoint unions of framed points, bordisms and 2-bordisms

Two summands in `ℓ²` are told apart by a new first coordinate, `0` on the first and `1` on the
second, the other coordinates being shifted by one. Heights, times and framings are kept.

## Main definitions

* `CobordismLow.FramedPoints.disjUnion`: disjoint union of framed points.
* `CobordismLow.FramedBordism.disjUnion`: disjoint union of framed 1-bordisms.
* `CobordismLow.FramedTwoBordism.disjUnion`: disjoint union of framed 2-bordisms.
-/

open Set Filter Topology Function
open scoped ContDiff InnerProductSpace

noncomputable section

namespace CobordismLow

/-- The unit vector of `ℓ²` in the first coordinate. -/
def tagAxis : Ambient := lp.single 2 0 1

/-- The first coordinate of a point of `ℓ²`. -/
def firstCoord : Ambient →L[ℝ] ℝ := innerSL ℝ tagAxis

/-- The first coordinate of the first unit vector is one. -/
theorem firstCoord_tagAxis : firstCoord tagAxis = 1 := by
  simp [firstCoord, tagAxis]

/-- The unit vectors in the coordinates after the first are orthonormal. -/
theorem orthonormal_single_succ :
    Orthonormal ℝ fun i : ℕ ↦ (lp.single 2 (i + 1) 1 : Ambient) := by
  rw [orthonormal_iff_ite]
  intro i j
  rw [lp.inner_single_left, lp.single_apply]
  by_cases h : i = j <;> simp [h]

/-- The shift of `ℓ²` by one coordinate to the right. -/
def shiftCoords : Ambient →ₗᵢ[ℝ] Ambient :=
  orthonormal_single_succ.orthogonalFamily.linearIsometry

/-- The shift of `ℓ²` by one coordinate to the left. -/
def unshiftCoords : Ambient →L[ℝ] Ambient :=
  ContinuousLinearMap.adjoint shiftCoords.toContinuousLinearMap

/-- Shifting left undoes shifting right. -/
theorem unshiftCoords_shiftCoords (u : Ambient) : unshiftCoords (shiftCoords u) = u :=
  DFunLike.congr_fun shiftCoords.adjoint_comp_self u

/-- A shifted vector is orthogonal to the first unit vector. -/
theorem inner_tagAxis_shiftCoords (u : Ambient) : ⟪tagAxis, shiftCoords u⟫_ℝ = 0 := by
  have h := (orthonormal_single_succ.orthogonalFamily.hasSum_linearIsometry u).mapL
    (innerSL ℝ tagAxis)
  refine h.unique ?_
  convert hasSum_zero with i
  rw [innerSL_apply_apply, LinearIsometry.toSpanSingleton_apply, inner_smul_right, tagAxis,
    lp.inner_single_left, lp.single_apply]
  simp

/-- A shifted vector has first coordinate zero. -/
theorem firstCoord_shiftCoords (u : Ambient) : firstCoord (shiftCoords u) = 0 :=
  inner_tagAxis_shiftCoords u

/-- Shifting left kills the first unit vector. -/
theorem unshiftCoords_tagAxis : unshiftCoords tagAxis = 0 := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [unshiftCoords, ContinuousLinearMap.adjoint_inner_right, inner_zero_right, real_inner_comm]
  exact inner_tagAxis_shiftCoords u

/-- The tag by the number `b`: `u` goes to `b` followed by the coordinates of `u`. -/
def pointTag (b : ℝ) (u : Ambient) : Ambient := b • tagAxis + shiftCoords u

/-- The first coordinate of a tagged point is the tag. -/
theorem firstCoord_pointTag (b : ℝ) (u : Ambient) : firstCoord (pointTag b u) = b := by
  simp [pointTag, firstCoord_tagAxis, firstCoord_shiftCoords]

/-- Shifting left removes a tag. -/
theorem unshiftCoords_pointTag (b : ℝ) (u : Ambient) : unshiftCoords (pointTag b u) = u := by
  simp [pointTag, unshiftCoords_tagAxis, unshiftCoords_shiftCoords]

/-- Tags are injective. -/
theorem injective_pointTag (b : ℝ) : Injective (pointTag b) :=
  Function.LeftInverse.injective (g := unshiftCoords) (unshiftCoords_pointTag b)

/-- The tag by a number, as an embedding. -/
def pointTagEmbedding (b : ℝ) : Ambient ↪ Ambient :=
  ⟨pointTag b, injective_pointTag b⟩

/-- Points with different tags are different. -/
theorem pointTag_ne {b c : ℝ} (h : b ≠ c) (u v : Ambient) : pointTag b u ≠ pointTag c v :=
  fun e ↦ h (by simpa [firstCoord_pointTag] using congrArg firstCoord e)

/-- The tag by a number on `ℝ × (ℝ × ℓ²)`, keeping height and time. -/
def surfaceTag (b : ℝ) (q : SurfaceSpace) : SurfaceSpace := (q.1, (q.2.1, pointTag b q.2.2))

/-- The removal of a tag on `ℝ × (ℝ × ℓ²)`. -/
def surfaceUntag (q : SurfaceSpace) : SurfaceSpace := (q.1, (q.2.1, unshiftCoords q.2.2))

/-- The shift of `ℓ²` on `ℝ × (ℝ × ℓ²)`: the differential of every tag. -/
def surfaceShift : SurfaceSpace →L[ℝ] SurfaceSpace :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap shiftCoords.toContinuousLinearMap)

/-- The value of the shift on `ℝ × (ℝ × ℓ²)`. -/
theorem surfaceShift_apply (w : SurfaceSpace) :
    surfaceShift w = (w.1, (w.2.1, shiftCoords w.2.2)) := rfl

/-- The shift is injective. -/
theorem injective_surfaceShift : Injective surfaceShift := fun v w h ↦ by
  simp only [surfaceShift_apply, Prod.ext_iff] at h
  exact Prod.ext h.1 (Prod.ext h.2.1 (shiftCoords.injective h.2.2))

/-- Removing a tag undoes tagging. -/
theorem surfaceUntag_surfaceTag (b : ℝ) (q : SurfaceSpace) :
    surfaceUntag (surfaceTag b q) = q := by
  simp [surfaceTag, surfaceUntag, unshiftCoords_pointTag]

/-- The removal of tags is smooth. -/
theorem contDiff_surfaceUntag : ContDiff ℝ ∞ surfaceUntag :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (unshiftCoords.contDiff.comp (contDiff_snd.comp contDiff_snd)))

/-- The differential of a tag is the shift. -/
theorem hasFDerivAt_surfaceTag (b : ℝ) (q : SurfaceSpace) :
    HasFDerivAt (surfaceTag b) surfaceShift q := by
  have h : surfaceTag b = fun p ↦ ((0 : ℝ), ((0 : ℝ), b • tagAxis)) + surfaceShift p := by
    funext p
    simp [surfaceTag, surfaceShift_apply, pointTag]
  rw [h]
  exact surfaceShift.hasFDerivAt.const_add _

/-- Tags are smooth. -/
theorem contDiff_surfaceTag (b : ℝ) : ContDiff ℝ ∞ (surfaceTag b) :=
  contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
    (contDiff_const.add
      (shiftCoords.toContinuousLinearMap.contDiff.comp (contDiff_snd.comp contDiff_snd))))

open scoped Classical in
/-- Extension by zero along a tag, evaluated at any point. -/
theorem extend_surfaceTag {α : Type*} [Zero α] (b : ℝ) (F : SurfaceSpace → α) (q : SurfaceSpace) :
    Function.extend (surfaceTag b) F 0 q =
      if surfaceTag b (surfaceUntag q) = q then F (surfaceUntag q) else 0 := by
  by_cases h : surfaceTag b (surfaceUntag q) = q
  · rw [if_pos h]
    nth_rw 1 [← h]
    exact (Function.LeftInverse.injective (g := surfaceUntag) (surfaceUntag_surfaceTag b)).extend_apply _ _ _
  · rw [if_neg h, Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ h (by
      rw [← hp, surfaceUntag_surfaceTag])]
    rfl

/-- A chart of `S` tagged, as a chart of any set that is the tagged copy of `S` over `U`. -/
def SubmanifoldChart.tag {S A : Set SurfaceSpace} (c : SubmanifoldChart 2 S) (b : ℝ) (U : Set ℝ)
    (hU : IsOpen U) (hb : b ∈ U)
    (hA : ∀ q, firstCoord q.2.2 ∈ U → (q ∈ A ↔ ∃ p ∈ S, surfaceTag b p = q)) :
    SubmanifoldChart 2 A where
  domain := c.domain
  source := {q | firstCoord q.2.2 ∈ U} ∩ surfaceUntag ⁻¹' c.source
  param := surfaceTag b ∘ c.param
  coord := c.coord ∘ surfaceUntag
  isOpen_domain := c.isOpen_domain
  isOpen_source := (hU.preimage (firstCoord.continuous.comp
    (continuous_snd.comp continuous_snd))).inter
      (c.isOpen_source.preimage contDiff_surfaceUntag.continuous)
  contDiffOn_param := (contDiff_surfaceTag b).comp_contDiffOn c.contDiffOn_param
  contDiffOn_coord := c.contDiffOn_coord.comp contDiff_surfaceUntag.contDiffOn fun _ hq ↦ hq.2
  param_mem x hx := by
    have hU' : firstCoord (surfaceTag b (c.param x)).2.2 ∈ U := by
      simpa [surfaceTag, firstCoord_pointTag] using hb
    refine ⟨(hA _ hU').2 ⟨_, (c.param_mem x hx).1, rfl⟩, hU', ?_⟩
    simpa [surfaceUntag_surfaceTag] using (c.param_mem x hx).2
  coord_mem q hq := c.coord_mem _ hq.2
  coord_param x hx := by simpa [surfaceUntag_surfaceTag] using c.coord_param x hx
  param_coord q hq := by
    obtain ⟨p, hp, rfl⟩ := (hA q hq.2.1).1 hq.1
    have hps : p ∈ c.source := by simpa [surfaceUntag_surfaceTag] using hq.2.2
    simp [surfaceUntag_surfaceTag, c.param_coord p ⟨hp, hps⟩]

namespace FramedSurface

variable (S T : FramedSurface)

/-- The set of a disjoint union: the copy of `S` tagged by `0` and that of `T` tagged by `1`. -/
def disjUnionCarrier : Set SurfaceSpace :=
  surfaceTag 0 '' S.carrier ∪ surfaceTag 1 '' T.carrier

/-- The fields of a disjoint union: those of the two summands moved by the tags, zero elsewhere. -/
def disjUnionFrame : SurfaceSpace → Fin 2 → SurfaceSpace :=
  fun q ↦ Function.extend (surfaceTag 0) (fun p i ↦ surfaceShift (S.frame p i)) 0 q +
    Function.extend (surfaceTag 1) (fun p i ↦ surfaceShift (T.frame p i)) 0 q

/-- The fields of a union at a point tagged by `0`. -/
theorem disjUnionFrame_left (p : SurfaceSpace) :
    disjUnionFrame S T (surfaceTag 0 p) = fun i ↦ surfaceShift (S.frame p i) := by
  have h : surfaceTag 1 p ≠ surfaceTag 0 p := fun e ↦
    pointTag_ne one_ne_zero p.2.2 p.2.2 (congrArg (·.2.2) e)
  simp [disjUnionFrame, extend_surfaceTag, surfaceUntag_surfaceTag, h]

/-- The fields of a union at a point tagged by `1`. -/
theorem disjUnionFrame_right (p : SurfaceSpace) :
    disjUnionFrame S T (surfaceTag 1 p) = fun i ↦ surfaceShift (T.frame p i) := by
  have h : surfaceTag 0 p ≠ surfaceTag 1 p := fun e ↦
    pointTag_ne zero_ne_one p.2.2 p.2.2 (congrArg (·.2.2) e)
  simp [disjUnionFrame, extend_surfaceTag, surfaceUntag_surfaceTag, h]

/-- Left of `1/2` a union is the first summand. -/
theorem mem_disjUnionCarrier_of_lt {q : SurfaceSpace} (hq : firstCoord q.2.2 ∈ Iio (1 / 2 : ℝ)) :
    q ∈ disjUnionCarrier S T ↔ ∃ p ∈ S.carrier, surfaceTag 0 p = q := by
  refine ⟨fun h ↦ h.resolve_right ?_, Or.inl⟩
  rintro ⟨p, -, rfl⟩
  rw [mem_Iio, surfaceTag, firstCoord_pointTag] at hq
  linarith

/-- Right of `1/2` a union is the second summand. -/
theorem mem_disjUnionCarrier_of_gt {q : SurfaceSpace} (hq : firstCoord q.2.2 ∈ Ioi (1 / 2 : ℝ)) :
    q ∈ disjUnionCarrier S T ↔ ∃ p ∈ T.carrier, surfaceTag 1 p = q := by
  refine ⟨fun h ↦ h.resolve_left ?_, Or.inr⟩
  rintro ⟨p, -, rfl⟩
  rw [mem_Ioi, surfaceTag, firstCoord_pointTag] at hq
  linarith

/-- Fields moved by a tag are smooth on the tagged copy. -/
theorem contDiffWithinAt_of_tag {A : Set SurfaceSpace} {F : SurfaceSpace → Fin 2 → SurfaceSpace}
    {b : ℝ} {U : Set ℝ} (hU : IsOpen U) (hb : b ∈ U)
    (hA : ∀ q, firstCoord q.2.2 ∈ U → (q ∈ A ↔ ∃ p ∈ S.carrier, surfaceTag b p = q))
    (hF : ∀ p, F (surfaceTag b p) = fun i ↦ surfaceShift (S.frame p i))
    {p : SurfaceSpace} (hp : p ∈ S.carrier) : ContDiffWithinAt ℝ ∞ F A (surfaceTag b p) := by
  set W := {q : SurfaceSpace | firstCoord q.2.2 ∈ U}
  have hpW : surfaceTag b p ∈ W := by simpa [W, surfaceTag, firstCoord_pointTag] using hb
  have hW : W ∈ 𝓝 (surfaceTag b p) :=
    (hU.preimage (firstCoord.continuous.comp (continuous_snd.comp continuous_snd))).mem_nhds hpW
  have hg : ContDiffOn ℝ ∞ (fun q i ↦ surfaceShift (S.frame (surfaceUntag q) i)) (A ∩ W) := by
    refine contDiffOn_pi.2 fun i ↦ surfaceShift.contDiff.comp_contDiffOn
      ((contDiffOn_pi.1 S.contDiffOn_frame i).comp contDiff_surfaceUntag.contDiffOn fun q hq ↦ ?_)
    obtain ⟨r, hr, rfl⟩ := (hA q hq.2).1 hq.1
    rwa [surfaceUntag_surfaceTag]
  refine (contDiffWithinAt_inter hW).1 ?_
  refine (hg _ ⟨(hA _ hpW).2 ⟨p, hp, rfl⟩, hpW⟩).congr (fun q hq ↦ ?_) ?_
  · obtain ⟨r, hr, rfl⟩ := (hA q hq.2).1 hq.1
    simp [hF, surfaceUntag_surfaceTag]
  · simp [hF, surfaceUntag_surfaceTag]

/-- A tag carries a tangent frame to a tangent frame. -/
theorem isTangentFrame_surfaceTag {A : Set SurfaceSpace} {b : ℝ}
    (hA : surfaceTag b '' S.carrier ⊆ A) {p : SurfaceSpace} (hp : p ∈ S.carrier) :
    IsTangentFrame A (surfaceTag b p) fun i ↦ surfaceShift (S.frame p i) := by
  obtain ⟨-, hi, ht⟩ := S.isTangentFrame p hp
  refine ⟨hA ⟨p, hp, rfl⟩,
    hi.map' surfaceShift.toLinearMap (LinearMap.ker_eq_bot.2 injective_surfaceShift), fun i ↦ ?_⟩
  refine Submodule.span_mono ?_ (Submodule.apply_mem_span_image_of_mem_span
    surfaceShift.toLinearMap (ht i))
  rintro _ ⟨w, hw, rfl⟩
  exact tangentConeAt_mono hA
    ((hasFDerivAt_surfaceTag b p).hasFDerivWithinAt.mapsTo_tangent_cone hw)

/-- The disjoint union of two framed surfaces: `S` tagged by `0` and `T` tagged by `1`. -/
def disjUnion : FramedSurface where
  carrier := disjUnionCarrier S T
  frame := disjUnionFrame S T
  isSubmanifold := by
    rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · obtain ⟨c, hc⟩ := S.isSubmanifold p hp
      exact ⟨c.tag 0 (Iio (1 / 2)) isOpen_Iio (by norm_num)
        fun _ ↦ mem_disjUnionCarrier_of_lt S T,
        show firstCoord (pointTag 0 p.2.2) ∈ Iio (1 / 2 : ℝ) by norm_num [firstCoord_pointTag],
        by simpa [surfaceUntag_surfaceTag] using hc⟩
    · obtain ⟨c, hc⟩ := T.isSubmanifold p hp
      exact ⟨c.tag 1 (Ioi (1 / 2)) isOpen_Ioi (by norm_num)
        fun _ ↦ mem_disjUnionCarrier_of_gt S T,
        show firstCoord (pointTag 1 p.2.2) ∈ Ioi (1 / 2 : ℝ) by norm_num [firstCoord_pointTag],
        by simpa [surfaceUntag_surfaceTag] using hc⟩
  contDiffOn_frame := by
    rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · exact contDiffWithinAt_of_tag S isOpen_Iio (by norm_num)
        (fun _ ↦ mem_disjUnionCarrier_of_lt S T) (disjUnionFrame_left S T) hp
    · exact contDiffWithinAt_of_tag T isOpen_Ioi (by norm_num)
        (fun _ ↦ mem_disjUnionCarrier_of_gt S T) (disjUnionFrame_right S T) hp
  isTangentFrame := by
    rintro q (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · rw [disjUnionFrame_left]
      exact isTangentFrame_surfaceTag S subset_union_left hp
    · rw [disjUnionFrame_right]
      exact isTangentFrame_surfaceTag T subset_union_right hp
  frame_eq_zero q hq := by
    funext i
    have h₀ : surfaceTag 0 (surfaceUntag q) = q → S.frame (surfaceUntag q) = 0 := fun e ↦
      S.frame_eq_zero _ fun h ↦ hq (.inl ⟨_, h, e⟩)
    have h₁ : surfaceTag 1 (surfaceUntag q) = q → T.frame (surfaceUntag q) = 0 := fun e ↦
      T.frame_eq_zero _ fun h ↦ hq (.inr ⟨_, h, e⟩)
    simp only [disjUnionFrame, extend_surfaceTag, Pi.add_apply]
    split_ifs with e₀ e₁ e₁ <;> simp_all

/-- Membership in a disjoint union. -/
theorem mem_disjUnion_iff {q : SurfaceSpace} : q ∈ (S.disjUnion T).carrier ↔
    (surfaceTag 0 (surfaceUntag q) = q ∧ surfaceUntag q ∈ S.carrier) ∨
      (surfaceTag 1 (surfaceUntag q) = q ∧ surfaceUntag q ∈ T.carrier) := by
  refine or_congr ⟨?_, fun h ↦ ⟨_, h.2, h.1⟩⟩ ⟨?_, fun h ↦ ⟨_, h.2, h.1⟩⟩ <;>
    rintro ⟨p, hp, rfl⟩ <;> simp [surfaceUntag_surfaceTag, hp]

/-- A point tagged by `0` lies in a union iff it comes from the first summand. -/
theorem surfaceTag_mem_disjUnion_left {p : SurfaceSpace} :
    surfaceTag 0 p ∈ (S.disjUnion T).carrier ↔ p ∈ S.carrier := by
  have h : surfaceTag 1 p ≠ surfaceTag 0 p := fun e ↦
    pointTag_ne one_ne_zero p.2.2 p.2.2 (congrArg (·.2.2) e)
  simp [mem_disjUnion_iff, surfaceUntag_surfaceTag, h]

/-- A point tagged by `1` lies in a union iff it comes from the second summand. -/
theorem surfaceTag_mem_disjUnion_right {p : SurfaceSpace} :
    surfaceTag 1 p ∈ (S.disjUnion T).carrier ↔ p ∈ T.carrier := by
  have h : surfaceTag 0 p ≠ surfaceTag 1 p := fun e ↦
    pointTag_ne zero_ne_one p.2.2 p.2.2 (congrArg (·.2.2) e)
  simp [mem_disjUnion_iff, surfaceUntag_surfaceTag, h]

/-- The set of a union is the union of the two tagged copies. -/
theorem mem_disjUnion {q : SurfaceSpace} : q ∈ (S.disjUnion T).carrier ↔
    q ∈ surfaceTag 0 '' S.carrier ∨ q ∈ surfaceTag 1 '' T.carrier :=
  Iff.rfl

/-- The fields of a union on the first summand are those of that summand, shifted. -/
theorem frame_disjUnion_left (p : SurfaceSpace) :
    (S.disjUnion T).frame (surfaceTag 0 p) = fun i ↦ surfaceShift (S.frame p i) :=
  disjUnionFrame_left S T p

/-- The fields of a union on the second summand are those of that summand, shifted. -/
theorem frame_disjUnion_right (p : SurfaceSpace) :
    (S.disjUnion T).frame (surfaceTag 1 p) = fun i ↦ surfaceShift (T.frame p i) :=
  disjUnionFrame_right S T p

variable {S T}

/-- Unions of summands that agree in a region agree over that region. -/
theorem AgreeOn.disjUnion {U : Set SurfaceSpace} {S' T' : FramedSurface}
    (hS : AgreeOn U S S') (hT : AgreeOn U T T') :
    AgreeOn (surfaceUntag ⁻¹' U) (S.disjUnion T) (S'.disjUnion T') := fun q hq ↦ by
  refine ⟨?_, ?_⟩
  · simp only [mem_disjUnion_iff, (hS _ hq).1, (hT _ hq).1]
  · show disjUnionFrame S T q = disjUnionFrame S' T' q
    simp only [disjUnionFrame, extend_surfaceTag, (hS _ hq).2, (hT _ hq).2]

variable (S T)

/-- Disjoint union commutes with translations in height and time. -/
theorem translate_disjUnion (a c : ℝ) :
    (S.disjUnion T).translate a c = (S.translate a c).disjUnion (T.translate a c) := by
  have h₁ : ∀ q : SurfaceSpace, surfaceUntag (q - (a, (c, 0))) = surfaceUntag q - (a, (c, 0)) :=
    fun q ↦ by simp [surfaceUntag]
  have h₂ : ∀ (b : ℝ) (q : SurfaceSpace),
      surfaceTag b (surfaceUntag q - (a, (c, 0))) = q - (a, (c, 0)) ↔
        surfaceTag b (surfaceUntag q) = q := fun b q ↦ by
    simp [surfaceTag, surfaceUntag, Prod.ext_iff]
  refine FramedSurface.ext (Set.ext fun q ↦ ?_) (funext fun q ↦ ?_)
  · show q - (a, (c, 0)) ∈ (S.disjUnion T).carrier ↔ _
    rw [mem_disjUnion_iff, mem_disjUnion_iff, h₁, h₂, h₂]
    rfl
  · show disjUnionFrame S T (q - (a, (c, 0))) =
      disjUnionFrame (S.translate a c) (T.translate a c) q
    have h₃ : ∀ b : ℝ, surfaceTag b (surfaceUntag (q - (a, (c, 0)))) = q - (a, (c, 0)) ↔
        surfaceTag b (surfaceUntag q) = q := fun b ↦ by rw [h₁, h₂]
    simp only [disjUnionFrame, extend_surfaceTag]
    classical
    refine congrArg₂ (· + ·) (if_congr (h₃ 0) ?_ rfl) (if_congr (h₃ 1) ?_ rfl) <;>
      rw [h₁] <;> rfl

variable {S T}

/-- The part of a union over a compact set of the plane is compact when those of both summands
are. -/
theorem isCompact_disjUnion_inter {K : Set (ℝ × ℝ)}
    (hS : IsCompact (S.carrier ∩ heightTime ⁻¹' K))
    (hT : IsCompact (T.carrier ∩ heightTime ⁻¹' K)) :
    IsCompact ((S.disjUnion T).carrier ∩ heightTime ⁻¹' K) := by
  show IsCompact ((surfaceTag 0 '' S.carrier ∪ surfaceTag 1 '' T.carrier) ∩ _)
  rw [union_inter_distrib_right, ← image_inter_preimage, ← image_inter_preimage]
  exact (hS.image (contDiff_surfaceTag 0).continuous).union
    (hT.image (contDiff_surfaceTag 1).continuous)

/-- A union of height-invariant surfaces is height-invariant. -/
theorem IsHeightInvariant.disjUnion (hS : S.IsHeightInvariant) (hT : T.IsHeightInvariant) :
    (S.disjUnion T).IsHeightInvariant := fun a ↦ by
  rw [translate_disjUnion, hS a, hT a]

end FramedSurface

open FramedSurface

namespace FramedPoints

/-- The disjoint union of framed points: the points of `X` with a new first coordinate `0` and
those of `Y` with a new first coordinate `1`, each with its basis of the plane.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the summands are told apart by a new first coordinate of ℓ², 0 on the first and 1 on the second, the other coordinates being shifted by one. -/
def disjUnion (X Y : FramedPoints) : FramedPoints where
  carrier := (X.carrier.map (pointTagEmbedding 0)).disjUnion
    (Y.carrier.map (pointTagEmbedding 1)) (Finset.disjoint_left.2 fun x hx hy ↦ by
      obtain ⟨u, -, rfl⟩ := Finset.mem_map.1 hx
      obtain ⟨v, -, hv⟩ := Finset.mem_map.1 hy
      exact pointTag_ne one_ne_zero v u hv)
  frame x := Function.extend (pointTag 0) X.frame 0 x + Function.extend (pointTag 1) Y.frame 0 x
  linearIndependent x hx := by
    rcases Finset.mem_disjUnion.1 hx with h | h <;> obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 h
    · show LinearIndependent ℝ (Function.extend (pointTag 0) X.frame 0 (pointTag 0 u) +
        Function.extend (pointTag 1) Y.frame 0 (pointTag 0 u))
      rw [(injective_pointTag 0).extend_apply, Function.extend_apply' _ _ _
        fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v u hv]
      simpa using X.linearIndependent u hu
    · show LinearIndependent ℝ (Function.extend (pointTag 0) X.frame 0 (pointTag 1 u) +
        Function.extend (pointTag 1) Y.frame 0 (pointTag 1 u))
      rw [(injective_pointTag 1).extend_apply, Function.extend_apply' _ _ _
        fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v u hv]
      simpa using Y.linearIndependent u hu
  frame_eq_zero x hx := by
    have h : ∀ (b : ℝ) (Z : FramedPoints), x ∉ Z.carrier.map (pointTagEmbedding b) →
        Function.extend (pointTag b) Z.frame 0 x = 0 := fun b Z hZ ↦ by
      by_cases he : ∃ u, pointTag b u = x
      · obtain ⟨u, rfl⟩ := he
        rw [(injective_pointTag b).extend_apply]
        exact Z.frame_eq_zero u fun hu ↦ hZ (Finset.mem_map_of_mem _ hu)
      · rw [Function.extend_apply' _ _ _ he]
        rfl
    rw [Finset.mem_disjUnion, not_or] at hx
    show Function.extend (pointTag 0) X.frame 0 x + Function.extend (pointTag 1) Y.frame 0 x = 0
    rw [h 0 X hx.1, h 1 Y hx.2, add_zero]

/-- The thickening of a disjoint union is the union of the thickenings. -/
theorem sheet_disjUnion (X Y : FramedPoints) :
    (X.disjUnion Y).sheet = X.sheet.disjUnion Y.sheet := by
  have hc : ∀ q : SurfaceSpace, q ∈ (X.disjUnion Y).sheet.carrier ↔
      q ∈ (X.sheet.disjUnion Y.sheet).carrier := fun q ↦ by
    show q.2.2 ∈ (X.disjUnion Y).carrier ↔
      q ∈ surfaceTag 0 '' X.sheet.carrier ∪ surfaceTag 1 '' Y.sheet.carrier
    simp only [disjUnion, Finset.mem_disjUnion, Finset.mem_map]
    refine or_congr ?_ ?_ <;>
      exact ⟨fun ⟨u, hu, h⟩ ↦ ⟨(q.1, (q.2.1, u)), hu, Prod.ext rfl (Prod.ext rfl h)⟩,
        fun ⟨p, hp, h⟩ ↦ ⟨p.2.2, hp, congrArg (·.2.2) h⟩⟩
  refine FramedSurface.ext (Set.ext hc) (funext fun q ↦ ?_)
  by_cases hq : q ∈ (X.sheet.disjUnion Y.sheet).carrier
  · rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine Eq.trans ?_ (disjUnionFrame_left X.sheet Y.sheet p).symm
      funext i
      simp [sheet, disjUnion, surfaceTag, surfaceShift_apply,
        (injective_pointTag 0).extend_apply,
        Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne one_ne_zero v p.2.2 hv]
    · refine Eq.trans ?_ (disjUnionFrame_right X.sheet Y.sheet p).symm
      funext i
      simp [sheet, disjUnion, surfaceTag, surfaceShift_apply,
        (injective_pointTag 1).extend_apply,
        Function.extend_apply' _ _ _ fun ⟨v, hv⟩ ↦ pointTag_ne zero_ne_one v p.2.2 hv]
  · rw [(X.disjUnion Y).sheet.frame_eq_zero q (mt (hc q).1 hq),
      (X.sheet.disjUnion Y.sheet).frame_eq_zero q hq]

end FramedPoints

namespace FramedBordism

variable {X X' Y Y' : FramedPoints}

/-- The disjoint union of two framed bordisms. Its length is the larger of the two lengths, the
shorter summand being continued by the product beyond its end.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the length of a union is the larger length; the summands are tagged as for points. -/
def disjUnion (M : FramedBordism X Y) (N : FramedBordism X' Y') :
    FramedBordism (X.disjUnion X') (Y.disjUnion Y') where
  length := max M.length N.length
  toSurface := M.toSurface.disjUnion N.toSurface
  length_nonneg := M.length_nonneg.trans (le_max_left _ _)
  isHeightInvariant := M.isHeightInvariant.disjUnion N.isHeightInvariant
  isCompact_slab := isCompact_disjUnion_inter
    (M.isCompact_inter (isCompact_singleton.prod isCompact_Icc))
    (N.isCompact_inter (isCompact_singleton.prod isCompact_Icc))
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    obtain ⟨δ', hδ', hX', hY'⟩ := N.exists_collar
    refine ⟨min δ δ', lt_min hδ hδ', ?_, ?_⟩ <;> rw [FramedPoints.sheet_disjUnion] <;> intro q hq
    · exact AgreeOn.disjUnion (U := beforeTime (min δ δ'))
        (fun r hr ↦ hX r ((mem_ofPred_eq ▸ hr).trans_le (min_le_left _ _)))
        (fun r hr ↦ hX' r ((mem_ofPred_eq ▸ hr).trans_le (min_le_right _ _))) q hq
    · refine AgreeOn.disjUnion (U := afterTime (max M.length N.length - min δ δ'))
        (fun r hr ↦ hY r ?_) (fun r hr ↦ hY' r ?_) q hq
      · have hr' : max M.length N.length - min δ δ' < r.2.1 := hr
        show M.length - δ < r.2.1
        linarith [le_max_left M.length N.length, min_le_left δ δ']
      · have hr' : max M.length N.length - min δ δ' < r.2.1 := hr
        show N.length - δ' < r.2.1
        linarith [le_max_right M.length N.length, min_le_right δ δ']

end FramedBordism

namespace FramedTwoBordism

variable {X X' Y Y' : FramedPoints} {M N : FramedBordism X Y} {M' N' : FramedBordism X' Y'}

/-- The disjoint union of two framed 2-bordisms.

See more: pstragowski-dualizable-objects-bicategories p.60
Convention: the summands are told apart by a new first coordinate, as for points. -/
def disjUnion (S : FramedTwoBordism M N) (T : FramedTwoBordism M' N') :
    FramedTwoBordism (M.disjUnion M') (N.disjUnion N') where
  toSurface := S.toSurface.disjUnion T.toSurface
  isCompact_inter K hK :=
    isCompact_disjUnion_inter (S.isCompact_inter K hK) (T.isCompact_inter K hK)
  exists_bottom := by
    obtain ⟨a, ha⟩ := S.exists_bottom
    obtain ⟨a', ha'⟩ := T.exists_bottom
    exact ⟨min a a', AgreeOn.disjUnion (U := belowHeight (min a a'))
      (fun q hq ↦ ha q ((show q.1 < _ from hq).trans_le (min_le_left _ _)))
      (fun q hq ↦ ha' q ((show q.1 < _ from hq).trans_le (min_le_right _ _)))⟩
  exists_top := by
    obtain ⟨b, hb⟩ := S.exists_top
    obtain ⟨b', hb'⟩ := T.exists_top
    exact ⟨max b b', AgreeOn.disjUnion (U := aboveHeight (max b b'))
      (fun q hq ↦ hb q ((le_max_left _ _).trans_lt (show _ < q.1 from hq)))
      (fun q hq ↦ hb' q ((le_max_right _ _).trans_lt (show _ < q.1 from hq)))⟩
  exists_left := by
    obtain ⟨δ, hδ, h⟩ := S.exists_left
    obtain ⟨δ', hδ', h'⟩ := T.exists_left
    refine ⟨min δ δ', lt_min hδ hδ', ?_⟩
    rw [FramedPoints.sheet_disjUnion]
    exact AgreeOn.disjUnion (U := beforeTime (min δ δ'))
      (fun q hq ↦ h q ((show q.2.1 < _ from hq).trans_le (min_le_left _ _)))
      (fun q hq ↦ h' q ((show q.2.1 < _ from hq).trans_le (min_le_right _ _)))
  exists_right := by
    obtain ⟨R, h⟩ := S.exists_right
    obtain ⟨R', h'⟩ := T.exists_right
    refine ⟨max R R', ?_⟩
    rw [FramedPoints.sheet_disjUnion]
    exact AgreeOn.disjUnion (U := afterTime (max R R'))
      (fun q hq ↦ h q ((le_max_left _ _).trans_lt (show _ < q.2.1 from hq)))
      (fun q hq ↦ h' q ((le_max_right _ _).trans_lt (show _ < q.2.1 from hq)))

end FramedTwoBordism

end CobordismLow
