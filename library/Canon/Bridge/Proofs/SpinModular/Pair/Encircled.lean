import Canon.Bridge.Proofs.SpinModular.Pair.Cylinder
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.EncircledDrawing

/-!
# A coloured circle round a bundle as a drawing

The flat circle round a unit framed bundle of a coloured graph, framed radially, is isotopic to a
graph that shows in the chart of the cube a drawing of the circle round the bundle, with nothing
changed outside.

## Main results

* `Canon.RibbonValue.exists_encircled_drawing`
* `Canon.RibbonValue.exists_encircled_drawing_of_framingNumber`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Canon.RibbonValue

open Skein Skein.Encircled Skein.RibbonLevel CylinderProfile
open Skein.RibbonExamples (Space framedPoint velocityWithin_eq)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The ribbons of the planar tilted circle in the chart are those of the circle of the drawing. -/
theorem chartPicture_planarTilted (o : Bool) (U : C) :
    (chartPicture (RibbonPicture.ofGraph
        ((planarTilted o).toFramedLink.toRibbonGraph
          (Coupon := CouponColour C) fun _ => U).1)).ribbons =
      RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U := by
  let P : ℝ → ℝ → RibbonPoint (C) (𝓡 3) Space := fun t q =>
    (framedPoint (circlePoint o t) (chartField t), ⟨circlePoint o t, q • circleVel o t⟩, U)
  have hper : ∀ q, Function.Periodic (fun t => P t q) 1 := fun q t => by
    have h1 : circlePoint o (t + 1) = circlePoint o t := by simp [circlePoint, mul_add]
    have h2 : circleVel o (t + 1) = circleVel o t := by simp [circleVel, mul_add]
    have key : ∀ {p p' v v' a a' : Space}, p = p' → v = v' → a = a' →
        ((framedPoint p a, ⟨p, q • v⟩, U) : RibbonPoint (C) (𝓡 3) Space) =
          (framedPoint p' a', ⟨p', q • v'⟩, U) := by
      rintro _ _ _ _ _ _ rfl rfl rfl
      rfl
    exact key h1 h2 ((isPlanarFraming_chartField o).periodic t)
  have hcircle : RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U =
      {d | ∃ t ∈ Icc (0 : ℝ) 1, ∃ q : ℝ, 0 < q ∧ d = P t q} := by
    refine Set.ext fun d => exists_congr fun t => and_congr_right fun ht => exists_congr fun q =>
      and_congr_right fun _ => ?_
    have hv : (mfderivWithin 𝓘(ℝ) (𝓡 3) (fun u => (circleBand o chartField u).proj) (Icc 0 1) t
        (1 : ℝ) : Space) = circleVel o t := velocityWithin_eq _ (hasDerivAt_circlePoint o t) ht
    show d = (_, ⟨_, q • _⟩, U) ↔ _
    dsimp only [tangentMapWithin]
    erw [hv]
    rfl
  rw [hcircle]
  set T := ((planarTilted o).toFramedLink.toRibbonGraph
    (Coupon := CouponColour C) fun _ => U).1
  have hpt : ∀ (i : Fin 1) (t q : ℝ), bundleChartPoint ((T.band (.inl i) t,
      ⟨T.curve (.inl i) t, q • T.velocity (.inl i) t⟩, T.strandColour (.inl i)) :
        RibbonPoint (C) (𝓡 3) Space) = P t q := fun i t q => by
    have hv : T.velocity (.inl i) t = deriv (tilted.curve o) t := by
      show (mfderivWithin 𝓘(ℝ) (𝓡 3) (tilted.curve o) univ t (1 : ℝ) : Space) = _
      rw [mfderivWithin_univ, mfderiv_eq_fderiv]
      show fderiv ℝ (tilted.curve o) t 1 = _
      rw [fderiv_apply_one_eq_deriv]
    refine Prod.ext (Bundle.TotalSpace.ext (bundleChart_tilted o t) (heq_of_eq ?_))
      (Prod.ext (Bundle.TotalSpace.ext (bundleChart_tilted o t) (heq_of_eq ?_)) rfl)
    · show (4 / 3 : ℝ) • mfderiv (𝓡 3) (𝓡 3) bundleChart (tilted.curve o t) (planarField t) = _
      rw [mfderiv_bundleChart]
      exact bundleChart_planarField t
    · show mfderiv (𝓡 3) (𝓡 3) bundleChart (tilted.curve o t) (q • T.velocity (.inl i) t) = _
      rw [mfderiv_bundleChart, hv]
      exact (map_smul bundleChart q _).trans (congrArg (q • ·) (bundleChart_deriv_tilted o t))
  ext d
  constructor
  · rintro ⟨_, ⟨e, t, -, q, hq, rfl⟩, rfl⟩
    rcases e with i | i
    · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, q, hq, ?_⟩
      rw [hpt i t q]
      exact ((hper q).sub_int_mul_eq ⌊t⌋).symm.trans (by rw [mul_one]; rfl)
    · exact i.elim0
  · rintro ⟨t, -, q, hq, rfl⟩
    exact ⟨_, ⟨.inl ⟨0, Nat.one_pos⟩, t, mem_univ _, q, hq, rfl⟩, hpt _ t q⟩

/-- **The circle in the chart.** A unit framed bundle with the radially framed flat circle round it
is isotopic to a graph that shows what the bundle shows in the chart off the open cube and a
drawing of the circle round the bundle inside. -/
theorem exists_encircled_drawing (o : Bool) (R : ClosedGraph C)
    {s : List (TangleEnd (C))} (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (U : C)
    (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
      R.1.image) :
    ∃ S : ClosedGraph C,
      (withLoops R _ (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling o s U) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hd₁ : Disjoint (tilted.toLink o).toFramedLink.image R.1.image := by
    refine h.disjoint_twistWall.symm.mono_left ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    refine ⟨?_, ?_⟩
    · show (tilted.curve o t) 0 ^ 2 + (tilted.curve o t) 1 ^ 2 = 1
      simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin (tilted.angle t) ^ 2 * side_mul_self o +
        cos_sq_add_sin_sq (tilted.angle t)
    · show |tilted.curve o t 2| ≤ 1
      simpa [curve, point, tilted] using (abs_tiltHeight_le t).trans (by norm_num)
  have hd₂ : Disjoint (planarTilted o).toFramedLink.image R.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ hd₁
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  have hflat : ∀ t, |P.height t| ≤ 1 := fun t => by simp [P, flat]
  have h1 := withLoops_isIsotopic_cylinder o R h.disjoint_twistWall P tilted
    (fun t => by simp [P, flat, pi_pos]) rfl hflat
    (fun t => (abs_tiltHeight_le t).trans (by norm_num)) U hd hd₁
  have h2 := withLoops_isIsotopic_of_framings R (tilted.toLink o) (fun _ => planarField)
    (fun _ => isFraming_planarField o) (fun _ => areFramingsHomotopic_planarField o)
    (fun _ => U) hd₁ hd₂
  set X : ClosedGraph C := withLoops R (planarTilted o).toFramedLink (fun _ => U) hd₂
  set L := chartPicture (RibbonPicture.ofGraph
    ((planarTilted o).toFramedLink.toRibbonGraph
      (Coupon := CouponColour C) fun _ => U).1)
  have hX : RibbonPicture.ofGraph X.bundleCharted.1 =
      L.union (chartPicture (RibbonPicture.ofGraph R.1)) := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    refine (congrArg chartPicture (RibbonPicture.ofGraph_union _ R.1
      (hd₂.mono_left (FramedLink.image_toRibbonGraph _ _).le))).trans ?_
    exact Prod.ext (image_union ..) (by
      simp only [chartPicture, RibbonPicture.map_union]; rfl)
  have hLc : L.coupons = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact c.elim0
  have hLr : L.ribbons = RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U :=
    chartPicture_planarTilted o U
  have hLmem : ∀ d ∈ L.ribbons, d.framed.proj ∈ modelBox := fun d hd => by
    rw [hLr] at hd
    obtain ⟨t, -, q, -, rfl⟩ := hd
    exact circlePoint_mem_modelBox o t
  have hout : (RibbonPicture.ofGraph X.bundleCharted.1).restrict modelBoxᶜ =
      (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ := by
    rw [hX, ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted, RibbonPicture.restrict_union]
    refine Prod.ext (union_eq_right.2 ?_) (union_eq_right.2 ?_)
    · exact fun d hd => absurd (hLmem d hd.1) hd.2
    · exact fun c hc => absurd hc.1 (by rw [hLc]; exact notMem_empty c)
  have hin : (RibbonPicture.ofGraph X.bundleCharted.1).restrict closedBox =
      picture o s (fun _ => 1) chartField U := by
    rw [hX, RibbonPicture.restrict_union, h.restrict_chartPicture hu]
    refine Prod.ext ?_ ?_
    · show _ ∪ (linesPicture s).1 = _ ∪ _
      rw [union_comm]
      refine congrArg₂ (· ∪ ·) rfl ((Set.ext fun d => ⟨fun hd => hd.1, fun hd => ?_⟩).trans hLr)
      exact ⟨hd, fun i => (hLmem d hd i).le⟩
    · show (L.restrict closedBox).coupons ∪ ∅ = ∅
      rw [union_empty]
      exact subset_empty_iff.1 fun c hc => hLc ▸ hc.1
  refine ⟨X.bundleCharted, ?_, hout, ?_, fun a b ha hb hab => ?_⟩
  · exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2 X.isIsotopic_bundleCharted)
  · rw [hin]
    exact Encircled.isDrawing (fun _ => one_pos) (isPlanarFraming_chartField o)
  · have hrow : IsStraightRow (RibbonPicture.ofGraph R.bundleCharted.1) s (lane s.length) a b := by
      rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
      exact h.isStraightRow_chartPicture hu ha hb
    refine hrow.congr ?_
    have hK : columnBox a b ⊆ modelBoxᶜ := fun z hz hm => by
      have := abs_lt.1 (hm 1)
      rcases hab with hab | hab <;> linarith [hz.2.2.1, hz.2.2.2]
    rw [← RibbonPicture.restrict_restrict _ hK, hout, RibbonPicture.restrict_restrict _ hK]

/-- A circle of framing number zero over the flat unit circle, round a unit framed bundle, is
drawn as the circle round the bundle. -/
theorem exists_encircled_drawing_of_framingNumber (o : Bool) (R : ClosedGraph C)
    {s : List (TangleEnd (C))} (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (K : SpatialFramedLink) (hK : K.numComponents = 1) (hf : ∀ i, K.framingNumber i = 0)
    (hcurve : ∀ i t, K.curve i t = !₂[cos (2 * π * t), side o * sin (2 * π * t), 0])
    (U : C) (hd : Disjoint K.toFramedLink.image R.1.image) :
    ∃ S : ClosedGraph C,
      (withLoops R K.toFramedLink (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      IsDrawing ((RibbonPicture.ofGraph S.1).restrict closedBox)
        (SlicedTangle.encircling o s U) ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -1 ∨ 1 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  obtain ⟨L, v, hv⟩ := K
  obtain ⟨n, γ, hγs, hγp, hγd, hγe⟩ := L
  obtain rfl : n = 1 := hK
  obtain rfl : γ = fun _ => (flat (fun _ => π) 0 contDiff_const (by simp)).curve o :=
    funext fun i => funext fun t => hcurve i t
  set F := (flat (fun _ => π) 0 contDiff_const (by simp)).toLink o
  have hfr : ∀ i : Fin 1, AreFramingsHomotopic (F.curve i) (v i) (F.framing i) := fun i =>
    SpatialFramedLink.areFramingsHomotopic_of_framingNumber_eq (L := F.toLink) hv F.isFraming i
      ((hf i).trans (by
        refine (Eq.symm ?_)
        exact (framingNumber_flat o (fun _ => π) 0 contDiff_const (by simp) i).trans
          (by cases o <;> simp)))
  have hd' : Disjoint F.toFramedLink.image R.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ hd
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  obtain ⟨S, hiso, hS⟩ := exists_encircled_drawing o R h hu U hd'
  exact ⟨S, Relation.EqvGen.trans _ _ _ (withLoops_isIsotopic_of_framings R ⟨F.toLink, v, hv⟩
    (fun i => F.framing i) F.isFraming hfr (fun _ => U) hd hd') hiso, hS⟩

end Canon.RibbonValue

end
