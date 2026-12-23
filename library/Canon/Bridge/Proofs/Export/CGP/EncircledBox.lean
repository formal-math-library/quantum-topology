import Canon.Bridge.Proofs.Export.CGP.EncircledShown
import Canon.Bridge.Proofs.Export.CGP.EncirclingExpression
import Canon.Bridge.Proofs.Export.CGP.GluedPicture
import Canon.Bridge.Proofs.Export.CGP.SpaceAxes

/-!
# The picture of the encircled bundle in the chart

The graph that shows the encircling word in the cube has a picture that is the charted picture of
the bundle outside the open cube and a diagram of the encircling tangle inside the closed one.

## Main results

* `Export.EncircledBox.exists_boxed_picture`
-/

universe v u

open CategoryTheory MonoidalCategory Set Function Filter RibbonGraphB Real
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.EncircledBox

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame bundleCylinder TangleEnd)
open Canon.Skein (IsPositiveEmbedding RibbonPicture RibbonPoint modelBox closedBox widthMap
  columnBox)
open Canon.Skein.RibbonLevel (ClosedGraph)
open Canon.Skein.RibbonTangle (modelBox_subset_closedBox)
open Canon.RibbonValue (withLoops)
open Canon.CylinderProfile (flat)
open RibbonSkein.OtherBridge
open RibbonDiagramB.OtherBridge (nest)
open SpacePictures SpaceAxes

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The first vector of the box is twice the third one of space. -/
theorem push_boxSpace {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : IsPositiveEmbedding (o₃).toOther (widthMap f)) (p : ℝ × ℝ × ℝ) :
    ((boxSpace hφ).push p ((1 : ℝ), (0 : ℝ), (0 : ℝ)) : Space) =
      (2 : ℝ) • EuclideanSpace.single 2 1 := by
  refine (slabSpace_push hφ neg_one_lt_one' p _).trans ?_
  obtain ⟨h0, h1, h2⟩ := Canon.Skein.coord_tangentMap_widthMap hf
    (⟨slabChart (-1) 1 p, slabLinear (-1) 1 ((1 : ℝ), (0 : ℝ), (0 : ℝ))⟩ :
      TangentBundle (𝓡 3) Space)
  ext i
  fin_cases i
  · exact h0.trans (by simp [Canon.Skein.coord, slabLinear_apply])
  · exact h1.trans (by simp [Canon.Skein.coord, slabLinear_apply])
  · exact h2.trans (by simp [Canon.Skein.coord, slabLinear_apply])

/-- A picture of a graph gives, in space, positive frames. -/
theorem isPositiveFrame_of_picture {T : ClosedGraph V} {A : InManifold V o₃}
    (hA : IsPictureOf T A) (a : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain a) {r : ℝ} (hr : 0 < r)
    {n : Space} {X : V} (h : (⟨T.1.curve a t, r • T.1.velocity a t, n, X⟩ :
      Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ A.strands)
    {ρ k : ℝ} (hρ : 0 < ρ) (hk : 0 < k) {x u v : Space} (hx : x = T.1.curve a t)
    (hu : u = ρ • (T.1.velocity a t : Space)) (hv : v = k • ((T.1.band a t).2 : Space)) :
    IsPositiveFrame ((o₃).toFun x) (frame3 (x := x) u v n) := by
  obtain ⟨θ, hθ⟩ := exists_upright_chart (o := o₃) T isOpen_univ (subset_univ _) (D₀ := id)
    contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x
  obtain ⟨L⟩ := exists_lift hθ.subset_image
  have hd := hA.det3_pos hθ.subset_image L a ht hr h
  subst hx hu hv
  refine (θ.isPositiveFrame_iff (hθ.subset_image (curve_mem_image a ht)) _ _ _).2 ?_
  have e : ∀ (c : ℝ) (w : Space), θ.pull (T.1.curve a t) (c • w : Space) =
      c • θ.pull (T.1.curve a t) w := fun c w => map_smul _ c w
  refine lt_of_lt_of_eq (mul_pos (mul_pos hρ hk) hd) ?_
  refine Eq.trans ?_ (congrArg₂ (fun p q => det3 p q (θ.pull (T.1.curve a t) n))
    (e ρ (T.1.velocity a t)) (e k (T.1.band a t).2)).symm
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A normal along the third axis of space, up to a positive multiple and a multiple of the
tangent. -/
def IsBoxNormal (τ n : Space) : Prop :=
  ∃ b > (0 : ℝ), ∃ c : ℝ, n = b • ((2 : ℝ) • EuclideanSpace.single 2 1 : Space) + c • τ

variable [BraidedCategory V] [Canon.RibbonCategory V]

/-- **The picture in the chart.** -/
theorem exists_boxed_picture (o : Bool) (U : V) {T : ClosedGraph V} {s : List (TangleEnd V)}
    (hb : T.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ T.1.domain a, T.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((T.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
      T.1.image)
    {A : InManifold V o₃} (hA : IsPictureOf T A)
    (hA' : ∀ z ∈ A.strands, z.1 ∈ bundleCylinder 2 →
      (∃ v : ℝ, v ≠ 0 ∧ (z.2.1 : Space) = v • EuclideanSpace.single 2 1) ∧
      WithLp.ofLp (z.2.2.1 : Space) 0 = 0 ∧ WithLp.ofLp (z.2.2.1 : Space) 1 < 0) :
    ∃ (S : ClosedGraph V) (P : InManifold V o₃) (f : ℝ → ℝ)
      (E E' : Diagram (RibbonDiagramB.boundary (nest s)) (RibbonDiagramB.boundary (nest s))),
      (withLoops T _ (fun _ => U) hd).IsIsotopic S ∧ IsPictureOf S P ∧
      ManifoldFigure.part P.figure modelBoxᶜ = ManifoldFigure.part
        (A.mapDiffeomorph chartTurn.toDiffeomorph
          (preserves_linear _ det_pos.2.2.2.1)).figure modelBoxᶜ ∧
      TangleB.IsIncrDiffeo f ∧ f (-1) = -1 ∧ f 1 = 1 ∧
      E.IsDeformableTo E' ∧ E'.figure = (encirclingTangle o U (nest s)).figure ∧
      ManifoldFigure.part P.figure closedBox =
        Figure.image (𝓡 3) (widthMap f ∘ slabChart (-1) 1) E.figure := by
  obtain ⟨S, f, hiso, hout, -, hf, hf0, hf1, -, F, hF, hshow⟩ :=
    Encircled.exists_shown o T hb hu U hd
  obtain ⟨E, E', rfl, hdef, hE'⟩ := Encircled.exists_isDeformableTo_encirclingTangle o U s hF
  set Q := A.mapDiffeomorph chartTurn.toDiffeomorph (preserves_linear _ det_pos.2.2.2.1) with hQdef
  have hQ : IsPictureOf (linearImage T chartTurn) Q := isPictureOf_map hA chartTurn det_pos.2.2.2.1
  have hφ : IsPositiveEmbedding (o₃).toOther (widthMap f) := by
    rw [Manifold.Orientation.toOther_euclidean]
    exact Encircled.isPositiveEmbedding_widthMap hf
  have hbox : (boxSpace hφ).chart '' Icc 0 1 = closedBox := by
    rw [boxSpace_chart_Icc hφ]
    refine Set.ext fun z => ⟨?_, fun hz => ⟨!₂[invFun f (z 0), z 1, z 2], ⟨?_, ?_, ?_⟩, ?_⟩⟩
    · rintro ⟨w, ⟨h0, h2, h1⟩, rfl⟩ i
      fin_cases i
      · show |f (w 0)| ≤ 1
        rw [abs_le, ← hf0]
        refine ⟨hf.strictMono.monotone (abs_le.1 h0).1, ?_⟩
        exact (hf.strictMono.monotone (abs_le.1 h0).2).trans_eq hf1
      · exact abs_le.2 h1
      · exact h2
    · show |invFun f (z 0)| ≤ 1
      rw [abs_le, ← hf.strictMono.le_iff_le, hf0, ← hf.strictMono.le_iff_le (b := 1), hf1,
        hf.apply_invFun]
      exact abs_le.1 (hz 0)
    · exact hz 2
    · exact abs_le.1 (hz 1)
    · ext i
      fin_cases i <;> simp [widthMap, hf.apply_invFun]
  have hframe : ∀ top : Bool, ∀ a ∈ (if top then RibbonDiagramB.boundary (nest s)
      else RibbonDiagramB.boundary (nest s)).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0 := fun top => by
    cases top <;> exact RibbonDiagramB.boundary_framing _
  have hdom : ∀ a, (linearImage T chartTurn).1.domain a = T.1.domain a := by
    rintro (i | i) <;> rfl
  have hcurve : ∀ a t, (linearImage T chartTurn).1.curve a t = chartTurn (T.1.curve a t) :=
    fun a t => T.1.curve_map chartTurn.contDiff.contMDiff chartTurn.injective
      (injective_mfderiv_linear chartTurn) a t
  have hvel : ∀ a, ∀ t ∈ T.1.domain a,
      ((linearImage T chartTurn).1.velocity a t : Space) = chartTurn (T.1.velocity a t) :=
    fun a t ht => (T.1.velocity_map chartTurn.contDiff.contMDiff chartTurn.injective
      (injective_mfderiv_linear chartTurn) a ht).trans (by rw [mfderiv_linear]; rfl)
  have hband : ∀ a t, (((linearImage T chartTurn).1.band a t).2 : Space) =
      chartTurn ((T.1.band a t).2 : Space) := fun a t =>
    (congrArg (fun b : TangentBundle (𝓡 3) Space => (b.2 : Space))
      (T.1.band_map chartTurn.contDiff.contMDiff chartTurn.injective
        (injective_mfderiv_linear chartTurn) a t)).trans (by
          show (mfderiv (𝓡 3) (𝓡 3) (⇑chartTurn) _ (T.1.band a t).2 : Space) = _
          rw [mfderiv_linear]
          rfl)
  have hcol : ∀ a, (linearImage T chartTurn).1.strandColour a = T.1.strandColour a := by
    rintro (i | i) <;> rfl
  have hchart : ∀ x v : Space,
      (mfderiv (𝓡 3) (𝓡 3) (⇑Canon.bundleChart) x v : Space) = chartTurn v := fun x v => by
    rw [Canon.mfderiv_bundleChart]
    rfl
  -- outside the open cube the graph is the charted bundle
  rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted] at hout
  have hfrom : ∀ a, ∀ t ∈ S.1.domain a, S.1.curve a t ∉ modelBox →
      ∃ n : Space, (⟨S.1.curve a t, S.1.velocity a t, n, S.1.strandColour a⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ Q.strands ∧
        IsPositiveFrame ((o₃).toFun (S.1.curve a t))
          (frame3 (x := S.1.curve a t) (S.1.velocity a t) (S.1.band a t).2 n) := by
    intro a t ht hx
    obtain ⟨⟨_, ⟨e, u, hu', r, hr, rfl⟩, heq⟩, -⟩ := (congrArg RibbonPicture.ribbons hout).subset
      (show ((S.1.band a t, ⟨S.1.curve a t, (1 : ℝ) • S.1.velocity a t⟩, S.1.strandColour a) :
        RibbonPoint V (𝓡 3) Space) ∈ ((RibbonPicture.ofGraph S.1).restrict modelBoxᶜ).ribbons from
        ⟨⟨a, t, ht, 1, one_pos, rfl⟩, hx⟩)
    have h1 : (linearImage T chartTurn).1.curve e u = S.1.curve a t :=
      (hcurve e u).trans (congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.1.proj) heq)
    have h2 : r • ((linearImage T chartTurn).1.velocity e u : Space) = S.1.velocity a t := by
      rw [hvel e u hu', ← map_smul, ← one_smul ℝ (S.1.velocity a t)]
      exact (hchart (T.1.curve e u) _).symm.trans
        (congrArg (fun d : RibbonPoint V (𝓡 3) Space => (d.2.1.2 : Space)) heq)
    have h3 : (4 / 3 : ℝ) • (((linearImage T chartTurn).1.band e u).2 : Space) =
        (S.1.band a t).2 := by
      rw [hband e u]
      exact (congrArg ((4 / 3 : ℝ) • ·) (hchart (T.1.curve e u) _).symm).trans
        (congrArg (fun d : RibbonPoint V (𝓡 3) Space => (d.1.2 : Space)) heq)
    obtain ⟨n, hn⟩ := hQ.strand_mem e u ((hdom e).symm ▸ hu') r hr
    refine ⟨n, Eq.mp (congrArg (· ∈ Q.strands) ?_) hn,
      isPositiveFrame_of_picture hQ e ((hdom e).symm ▸ hu') hr hn hr
        (by norm_num : (0 : ℝ) < 4 / 3) h1.symm h2.symm h3.symm⟩
    exact sigma_tangent_ext h1 (Prod.ext h2 (Prod.ext rfl ((hcol e).trans
      (congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.2.2) heq))))
  have hto : ∀ z ∈ Q.strands, z.1 ∉ modelBox → ∃ a, ∃ t ∈ S.1.domain a, ∃ r > (0 : ℝ),
      z.1 = S.1.curve a t ∧ (z.2.1 : Space) = r • S.1.velocity a t := by
    intro z hz hx
    obtain ⟨e, u, hu', r, hr, h1, h2, -, -⟩ := hQ.exists_strand z hz
    rw [hdom] at hu'
    obtain ⟨⟨a, t, ht, ρ, hρ, heq⟩, -⟩ := (congrArg RibbonPicture.ribbons hout).symm.subset
      (show Canon.bundleChartPoint ((T.1.band e u, ⟨T.1.curve e u, r • T.1.velocity e u⟩,
          T.1.strandColour e) : RibbonPoint V (𝓡 3) Space) ∈
        ((Canon.chartPicture (RibbonPicture.ofGraph T.1)).restrict modelBoxᶜ).ribbons from
        ⟨⟨_, ⟨e, u, hu', r, hr, rfl⟩, rfl⟩, by
          show Canon.bundleChart (T.1.curve e u) ∉ modelBox
          rw [← chartTurn_eq_bundleChart, ← hcurve e u, ← h1]
          exact hx⟩)
    refine ⟨a, t, ht, ρ, hρ, h1.trans ((hcurve e u).trans
      (congrArg (fun d : RibbonPoint V (𝓡 3) Space => d.1.proj) heq)), ?_⟩
    refine h2.trans (Eq.trans ?_
      (congrArg (fun d : RibbonPoint V (𝓡 3) Space => (d.2.1.2 : Space)) heq))
    rw [hvel e u hu', ← map_smul]
    exact (hchart (T.1.curve e u) _).symm
  -- near the cube the normals are along the first vector of the box
  have hnear : ∀ z ∈ Q.strands, chartTurn.symm z.1 ∈ bundleCylinder 2 →
      IsBoxNormal z.2.1 z.2.2.1 := by
    rintro _ ⟨z, hz, rfl⟩ hm
    change chartTurn.symm (chartTurn z.1) ∈ bundleCylinder 2 at hm
    rw [chartTurn.symm_apply_apply] at hm
    obtain ⟨⟨v, hv, hτ⟩, hn0, hn1⟩ := hA' z hz hm
    have e : ∀ w : Space, (mfderiv (𝓡 3) (𝓡 3) (⇑chartTurn.toDiffeomorph) z.1 w : Space) =
        chartTurn w := fun w => by
      rw [show (⇑chartTurn.toDiffeomorph : Space → Space) = ⇑chartTurn from rfl, mfderiv_linear]
      rfl
    refine ⟨-(3 / 8) * WithLp.ofLp (z.2.2.1 : Space) 1, by linarith,
      WithLp.ofLp (z.2.2.1 : Space) 2 / v, ?_⟩
    obtain ⟨z₁, τ, n, X⟩ := z
    have key : ∀ w : Space, w 0 = 0 → chartTurn w = (-(3 / 8) * w 1) •
        ((2 : ℝ) • EuclideanSpace.single 2 1 : Space) +
          (w 2 / v) • chartTurn (v • EuclideanSpace.single 2 1 : Space) := fun w hw => by
      ext i
      fin_cases i <;> simp [chartTurn_apply, hw]
      all_goals field_simp
      all_goals ring
    exact (e n).trans ((key n hn0).trans (congrArg (fun w : Space => _ + _ • w)
      ((congrArg chartTurn hτ).symm.trans (e τ).symm)))
  have hopen : ∀ x ∈ closedBox, ∀ᶠ y in 𝓝 x, chartTurn.symm y ∈ bundleCylinder 2 := by
    intro x hx
    have hW : IsOpen {y : Space | (4 / 3 * y 0) ^ 2 + (4 / 3 * y 2) ^ 2 < 2 ^ 2 ∧
        |3 / 2 * y 1| < 2} :=
      (isOpen_lt (f := fun y : Space => (4 / 3 * y 0) ^ 2 + (4 / 3 * y 2) ^ 2)
        (g := fun _ => (2 : ℝ) ^ 2) (by fun_prop)
        continuous_const).inter (isOpen_lt (f := fun y : Space => |3 / 2 * y 1|)
          (g := fun _ => (2 : ℝ)) (by fun_prop)
          continuous_const)
    have h0 := abs_le.1 (hx 0)
    have h2 := abs_le.1 (hx 2)
    filter_upwards [hW.mem_nhds ⟨by nlinarith, by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
      linarith [hx 1]⟩] with y hy
    show (4 / 3 * y 0) ^ 2 + (-(4 / 3 * y 2)) ^ 2 ≤ 2 ^ 2 ∧ |3 / 2 * y 1| ≤ 2
    rw [neg_sq]
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨P, hP, hPs⟩ := exists_glued_picture (P₀ := Q) hφ hshow hframe
    (fun a t ht hx => hfrom a t ht fun hm => hx (hbox ▸ modelBox_subset_closedBox hm))
    (fun z hz hx => hto z hz fun hm => hx (hbox ▸ modelBox_subset_closedBox hm))
    (fun p hp _ => by
      filter_upwards [hopen _ (hbox ▸ mem_image_of_mem _ hp)] with y hy _ τ n X hn
      obtain ⟨b, hb', c, h⟩ := hnear _ hn hy
      exact ⟨b, hb', c, h.trans (congrArg (fun v : Space => b • v + c • τ)
        (push_boxSpace hf.contDiff hφ _).symm)⟩)
  -- on the faces of the cube the normals are along the first vector of the box too
  have hfaceP : ∀ z ∈ P.strands, z.1 ∈ closedBox → z.1 ∉ modelBox →
      IsBoxNormal z.2.1 z.2.2.1 := by
    intro z hz hK hB
    obtain ⟨-, z₁, hz₁, rfl⟩ | ⟨h, -⟩ := (hPs z).1 hz
    swap
    · exact absurd (hbox.symm ▸ hK) h
    obtain ⟨hp, -⟩ := exists_strand_of_mem hφ hshow hz₁
    have hpo : z₁.1 ∉ RibbonGraphB.openCube := fun ho => hB (by
      simp only [RibbonGraphB.openCube, RibbonGraphB.openSquare, mem_prod, mem_Ioo] at ho
      intro i
      fin_cases i
      · show |f (2 * z₁.1.2.1 - 1)| < 1
        rw [abs_lt]
        constructor
        · rw [← hf0]; exact hf.strictMono (by linarith [ho.1.2.1])
        · rw [← hf1]; exact hf.strictMono (by linarith [ho.1.2.2])
      · show |-1 + z₁.1.2.2 * (1 - -1)| < 1
        rw [abs_lt]
        constructor <;> linarith [ho.2.1, ho.2.2]
      · show |2 * z₁.1.1 - 1| < 1
        rw [abs_lt]
        constructor <;> linarith [ho.1.1.1, ho.1.1.2])
    obtain ⟨b, hb', c, hn⟩ := (E.exists_nhds_normal_face hframe hpo).self_of_nhds z₁ hz₁ rfl
    refine ⟨b, hb', c, ?_⟩
    refine (congrArg ((boxSpace hφ).push z₁.1) hn).trans ?_
    rw [map_add, map_smul, map_smul]
    exact congrArg (fun w : Space => b • w + c • _) (push_boxSpace hf.contDiff hφ z₁.1)
  have hfaceQ : ∀ z ∈ Q.strands, z.1 ∈ closedBox → IsBoxNormal z.2.1 z.2.2.1 := fun z hz hK =>
    hnear z hz (hopen _ hK).self_of_nhds
  have hswap : ∀ {B : InManifold V o₃} {x τ n m : Space} {X : V},
      (⟨x, τ, n, X⟩ : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ B.strands →
      IsBoxNormal τ n → IsBoxNormal τ m →
      (⟨x, τ, m, X⟩ : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ B.strands :=
    fun {B x τ n m X} h ⟨b, hb', c, hn⟩ ⟨b', hb'', c', hm⟩ => by
      have key : (b' / b) • n + (c' - b' / b * c) • τ = m := by
        rw [hn, hm, smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb'.ne']
        module
      exact (congrArg (fun w : Space => (⟨x, τ, w, X⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ B.strands) key).mp
          (SpaceStrands.smul_add_mem h (div_pos hb'' hb') (c' - b' / b * c))
  refine ⟨S, P, f, E, E', hiso, hP, Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_), hf, hf0,
    hf1, hdef, hE', Prod.ext (Set.ext fun z => ?_) ?_⟩
  · constructor
    · rintro ⟨hz, hx⟩
      refine ⟨?_, hx⟩
      by_cases hK : z.1 ∈ closedBox
      · obtain ⟨a, t, ht, r, hr, h1, h2, h3, -⟩ := hP.exists_strand z hz
        obtain ⟨x, τ, m, X⟩ := z
        obtain rfl : x = S.1.curve a t := h1
        obtain rfl : τ = r • S.1.velocity a t := h2
        obtain rfl : X = S.1.strandColour a := h3
        obtain ⟨n, hn, -⟩ := hfrom a t ht hx
        have hn' := Q.smul_tangent_mem_strands hn hr
        exact hswap hn' (hfaceQ _ hn' hK) (hfaceP _ hz hK hx)
      · obtain ⟨h, -⟩ | ⟨-, h⟩ := (hPs z).1 hz
        · exact absurd (hbox ▸ h) hK
        · exact h
    · rintro ⟨hz, hx⟩
      refine ⟨?_, hx⟩
      by_cases hK : z.1 ∈ closedBox
      · obtain ⟨a, t, ht, r, hr, h1, h2⟩ := hto z hz hx
        obtain ⟨x, τ, m, X⟩ := z
        obtain rfl : x = S.1.curve a t := h1
        obtain rfl : τ = r • S.1.velocity a t := h2
        obtain ⟨n₀, hn₀, -⟩ := hfrom a t ht hx
        obtain ⟨rfl, -, -⟩ :=
          SpaceStrands.exists_normal_eq (Q.smul_tangent_mem_strands hn₀ hr) hz rfl
        obtain ⟨n, hn⟩ := hP.strand_mem a t ht r hr
        exact hswap hn (hfaceP _ hn hK hx) (hfaceQ _ hz hK)
      · exact (hPs z).2 (.inr ⟨fun h => hK (hbox ▸ h), hz⟩)
  · have hc : ((RibbonPicture.ofGraph S.1).restrict modelBoxᶜ).coupons =
        ((Canon.chartPicture (RibbonPicture.ofGraph T.1)).restrict modelBoxᶜ).coupons :=
      congrArg RibbonPicture.coupons hout
    constructor
    · rintro ⟨hw, hwx⟩
      refine ⟨?_, hwx⟩
      obtain ⟨k, hwk, hsame⟩ := hP.coupons_eq.subset hw
      obtain ⟨x, hx, hxB⟩ := hwx
      obtain ⟨q, hq⟩ : x ∈ range fun q : unitSquare => S.1.coupon k q := hsame.range_eq ▸ hx
      obtain ⟨⟨_, ⟨k', rfl⟩, he⟩, -⟩ := hc.subset (show
        ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon k p), S.1.label k) ∈
          ((RibbonPicture.ofGraph S.1).restrict modelBoxᶜ).coupons from
        ⟨⟨k, rfl⟩, squarePoint q, show S.1.coupon k q ∈ modelBoxᶜ from
          (show S.1.coupon k q = x from hq) ▸ hxB⟩)
      refine hQ.coupons_eq.symm.subset ⟨k',
        hwk.trans (congrArg labelArrow (congrArg Prod.snd he).symm), ?_⟩
      have hfun : (fun q : unitSquare => (linearImage T chartTurn).1.coupon k' q) =
          fun q : unitSquare => S.1.coupon k q :=
        funext fun q => congrFun (congrArg Prod.fst he) (squarePoint q)
      rw [hfun]
      exact hsame
    · rintro ⟨hw, hwx⟩
      refine ⟨?_, hwx⟩
      obtain ⟨k, hwk, hsame⟩ := hQ.coupons_eq.subset hw
      obtain ⟨x, hx, hxB⟩ := hwx
      obtain ⟨q, hq⟩ : x ∈ range fun q : unitSquare => (linearImage T chartTurn).1.coupon k q :=
        hsame.range_eq ▸ hx
      obtain ⟨⟨k', hk'⟩, -⟩ := hc.symm.subset (show
        ((fun p : Icc (0 : ℝ × ℝ) 1 => Canon.bundleChart (T.1.coupon k p)), T.1.label k) ∈
          ((Canon.chartPicture (RibbonPicture.ofGraph T.1)).restrict modelBoxᶜ).coupons from
        ⟨⟨_, ⟨k, rfl⟩, rfl⟩, squarePoint q, show Canon.bundleChart (T.1.coupon k q) ∈ modelBoxᶜ from
          (show Canon.bundleChart (T.1.coupon k q) = x from hq) ▸ hxB⟩)
      refine hP.coupons_eq.symm.subset ⟨k',
        hwk.trans (congrArg labelArrow (congrArg Prod.snd hk').symm), ?_⟩
      have hfun : (fun q : unitSquare => S.1.coupon k' q) =
          fun q : unitSquare => (linearImage T chartTurn).1.coupon k q :=
        funext fun q => congrFun (congrArg Prod.fst hk') (squarePoint q)
      rw [hfun]
      exact hsame
  · constructor
    · rintro ⟨hz, hK⟩
      obtain ⟨-, h⟩ | ⟨h, -⟩ := (hPs z).1 hz
      · exact h
      · exact absurd (hbox.symm ▸ hK) h
    · intro h
      have hK : z.1 ∈ closedBox := by
        obtain ⟨z₁, hz₁, rfl⟩ := id h
        exact hbox ▸ mem_image_of_mem _ (exists_strand_of_mem hφ hshow hz₁).1
      exact ⟨(hPs z).2 (.inl ⟨hbox.symm ▸ hK, h⟩), hK⟩
  · rw [← hbox]
    exact part_coupons_eq hφ hshow
      (fun _ _ _ _ p' _ => ⟨!₂[invFun f _, _, _], by
        ext i; fin_cases i <;> simp [widthMap, hf.apply_invFun] <;> rfl⟩) hP

end Export.EncircledBox

end
