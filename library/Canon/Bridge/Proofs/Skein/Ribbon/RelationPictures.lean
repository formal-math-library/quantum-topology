import Canon.Bridge.Proofs.Skein.Ribbon.BoxSpace
import Canon.Bridge.Proofs.Skein.Ribbon.CouponsShown
import Canon.Bridge.Proofs.Skein.Ribbon.FigureNormals
import Canon.Bridge.Proofs.Skein.Ribbon.Isotopy
import Canon.Bridge.Proofs.Skein.Ribbon.OutsideNormal
import Canon.Bridge.Proofs.Skein.Ribbon.PictureNormals
import Canon.Bridge.Proofs.Skein.Ribbon.SlabSpace
import Canon.Lemmas.RibbonDiagram.CouponDiagram
import Canon.Lemmas.Skein.RibbonSkein.Basic

/-!
# Shown figures give skein relations

Closed graphs which are equal outside a box and show in it the figures of expressions have
pictures which are equal outside the box and are these figures inside it: the normals are those
of the figures in the box and one common field outside, which agrees with the first coordinate
vector of the cube near its faces. These pictures form an instance of the skein relation.

## Main results

* `RibbonSkein.OtherBridge.exists_picture_showsFigure`: the picture of one graph.
* `RibbonSkein.OtherBridge.sum_smul_mk_eq_zero_of_showsFigure`: the relation.
-/

universe v u w

open CategoryTheory MonoidalCategory Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding columnBox)
open RibbonGraphB (det3 unitSquare Boundary Diagram Figure IsSameCoupon ManifoldFigure openCube)

/-- The open cube is open. -/
theorem isOpen_openCube : IsOpen openCube := by
  have h : openCube = (Ioo (0 : ℝ) 1) ×ˢ ((Ioo (0 : ℝ) 1) ×ˢ (Ioo (0 : ℝ) 1)) := by
    ext p
    simp [openCube, RibbonGraphB.openSquare, mem_prod, and_assoc]
  rw [h]
  exact isOpen_Ioo.prod (isOpen_Ioo.prod isOpen_Ioo)

/-- The open cube lies in the closed one. -/
theorem openCube_subset_Icc : openCube ⊆ Icc (0 : ℝ × ℝ × ℝ) 1 := by
  rintro p ⟨⟨⟨h1, h1'⟩, h2, h2'⟩, h3, h3'⟩
  exact ⟨⟨h1.le, h2.le, h3.le⟩, ⟨h1'.le, h2'.le, h3'.le⟩⟩

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type w} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞
      M]
  {o : Manifold.Orientation (𝓡 3) M} {φ : (EuclideanSpace ℝ (Fin 3)) → M} (hφ : IsPositiveEmbedding
      o.toOther φ)
  {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A B : Boundary V} {D : Diagram A B}

/-- The chart at a point of the box. -/
theorem boxSpace_chart_Icc : (boxSpace hφ).chart '' Icc 0 1 = φ '' columnBox (-1) 1 := by
  rw [slabSpace_chart, image_comp, image_slabChart_Icc neg_one_lt_one']

/-- Two graphs equal outside a region have the same strands there. -/
theorem exists_eq_of_restrict_eq {U : Set M}
    (h : (RibbonPicture.ofGraph T.1).restrict U = (RibbonPicture.ofGraph T'.1).restrict U)
    (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) (hU : T.1.curve e t ∈ U) :
    ∃ e', ∃ t' ∈ T'.1.domain e', ∃ r : ℝ, 0 < r ∧ T.1.curve e t = T'.1.curve e' t' ∧
      (T.1.velocity e t : (EuclideanSpace ℝ (Fin 3))) = r • (T'.1.velocity e' t' : (EuclideanSpace
          ℝ (Fin 3))) ∧
      ((T.1.band e t).2 : (EuclideanSpace ℝ (Fin 3))) = (T'.1.band e' t').2 ∧
      T.1.strandColour e = T'.1.strandColour e' := by
  have hm : ((T.1.band e t, ⟨T.1.curve e t, (1 : ℝ) • T.1.velocity e t⟩, T.1.strandColour e) :
      Canon.Skein.RibbonPoint V (𝓡 3) M) ∈ ((RibbonPicture.ofGraph T.1).restrict U).ribbons :=
    ⟨⟨e, t, ht, 1, one_pos, rfl⟩, hU⟩
  rw [h] at hm
  obtain ⟨⟨e', t', ht', r, hr, heq⟩, -⟩ := hm
  refine ⟨e', t', ht', r, hr, congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => d.1.proj) heq,
    ?_, congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => (d.1.2 : (EuclideanSpace ℝ (Fin
        3)))) heq,
    congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => d.2.2) heq⟩
  exact (one_smul ℝ (T.1.velocity e t : (EuclideanSpace ℝ (Fin 3)))).symm.trans
    (congrArg (fun d : Canon.Skein.RibbonPoint V (𝓡 3) M => (d.2.1.2 : (EuclideanSpace ℝ (Fin 3))))
        heq)

/-- **The picture of a graph that shows the figure of a diagram**: the normals of the figure in
the box, the mixed normal outside. -/
theorem exists_picture_showsFigure [T2Space M] [CompactSpace M]
    (hT : ∃ θ : SpaceChart o, IsUprightIn θ T) (hshow : ShowsFigure φ (-1) 1 T D.figure)
    (hframe : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0)
    {χ : M → ℝ} {ψ : SpaceChart o} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hχ1 : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p ∉ openCube →
      ∀ᶠ y in 𝓝 ((boxSpace hφ).chart p), χ y = 1)
    (hχ0 : ∀ x, x ∈ (boxSpace hφ).image ∨ ∀ᶠ y in 𝓝 x, χ y = 0)
    (hout : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∉ (boxSpace hφ).chart '' Icc 0 1 →
      T.1.curve e t ∈ ψ.image ∧ IsPositiveFrame (o.toFun (T.1.curve e t))
        (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2
          (outsideNormal χ (boxSpace hφ) ψ (T.1.curve e t) (T.1.velocity e t)
            (T.1.band e t).2))) :
    ∃ P : RibbonGraphB.InManifold V o, IsPictureOf T P ∧
      (∀ z, z.1 ∈ (boxSpace hφ).chart '' Icc 0 1 →
        (z ∈ P.strands ↔ z ∈ (Figure.image (𝓡 3) (boxSpace hφ).chart D.figure).1)) ∧
      ∀ z, z.1 ∉ (boxSpace hφ).chart '' Icc 0 1 → (z ∈ P.strands ↔
        ∃ e, ∃ t ∈ T.1.domain e, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          z = ⟨T.1.curve e t, a • T.1.velocity e t,
            b • outsideNormal χ (boxSpace hφ) ψ (T.1.curve e t) (T.1.velocity e t)
              (T.1.band e t).2 + c • T.1.velocity e t, T.1.strandColour e⟩) := by
  classical
  obtain ⟨θ, hθ⟩ := hT
  set Φ := boxSpace hφ with hΦ
  set K := Φ.chart '' Icc (0 : ℝ × ℝ × ℝ) 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (Φ.contMDiffOn.continuousOn.mono (subset_univ _))).isClosed
  let inN : M → (EuclideanSpace ℝ (Fin 3)) := fun x => if h : ∃ z ∈ D.strandFigure, Φ.chart z.1 = x
      then
    Φ.push h.choose.1 h.choose.2.2.1 else 0
  let N : T.1.Strand → ℝ → (EuclideanSpace ℝ (Fin 3)) := fun e t => if T.1.curve e t ∈ K then inN
      (T.1.curve e t)
    else outsideNormal χ Φ ψ (T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2
  have hin : ∀ e, ∀ t ∈ T.1.domain e, ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, T.1.curve e t = Φ.chart p →
      ∃ z ∈ D.strandFigure, z.1 = p ∧ N e t = Φ.push p z.2.2.1 ∧
        z.2.2.2 = T.1.strandColour e ∧ ∃ r : ℝ, 0 < r ∧
          z.2.1 = r • Φ.pull (T.1.curve e t) (T.1.velocity e t) ∧
          0 < det3 (Φ.pull (T.1.curve e t) (T.1.velocity e t))
            (Φ.pull (T.1.curve e t) (T.1.band e t).2) z.2.2.1 := by
    intro e t ht p hp hx
    obtain ⟨⟨z₀, hz₀, hz₀p⟩, hdata⟩ := shows_data hφ hshow e ht hp hx
    have hex : ∃ z ∈ D.strandFigure, Φ.chart z.1 = T.1.curve e t :=
      ⟨z₀, hz₀, by rw [hz₀p, hx]⟩
    obtain ⟨hz, hzx⟩ := hex.choose_spec
    have hzp : hex.choose.1 = p :=
      Φ.injOn (mem_univ _) (mem_univ _) (hzx.trans hx)
    refine ⟨hex.choose, hz, hzp, ?_, hdata _ hz hzp⟩
    simp only [N, inN]
    rw [if_pos (hx ▸ mem_image_of_mem _ hp), dif_pos hex, hzp]
  have hpos : ∀ e, ∀ t ∈ T.1.domain e, IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 (N e t)) := by
    intro e t ht
    by_cases hx : T.1.curve e t ∈ K
    · obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨z, -, -, hN, -, -, -, -, hdet⟩ := hin e t ht p hp hpx.symm
      refine (Φ.isPositiveFrame_iff ⟨p, mem_univ p, hpx⟩ _ _ _).2 ?_
      rw [hN]
      have hpp : Φ.pull (T.1.curve e t) (Φ.push p z.2.2.1) = z.2.2.1 := by
        rw [← hpx]
        exact Φ.pull_push (mem_univ p) _
      rw [hpp]
      exact hdet
    · simp only [N, if_neg hx]
      exact (hout e t ht hx).2
  have hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1 := fun i t => by
    have hband : T.1.band (Sum.inl i) (t + 1) = T.1.band (Sum.inl i) t :=
      T.1.isFramedLinkBand.periodic i t
    have hc : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj hband
    have hv : (T.1.velocity (Sum.inl i) (t + 1) : (EuclideanSpace ℝ (Fin 3))) = T.1.velocity
        (Sum.inl i) t :=
      velocity_periodic hθ.subset_image i t
    simp only [N]
    rw [hc, hv, congrArg (fun b : TangentBundle (𝓡 3) M => (b.2 : (EuclideanSpace ℝ (Fin 3))))
        hband]
  have hsm : ∀ e, ContDiffOn ℝ ∞ (readNormal θ T N e) (T.1.domain e) := by
    intro e t ht
    have hcomb := contDiffWithinAt_readNormal_of_combination hθ.subset_image N hpos e ht
    have hcc := (contMDiffOn_curve e t ht).continuousWithinAt
    -- inside, a smooth normal of the figure serves
    have hfig : ∀ {W : ℝ → ℝ × ℝ × ℝ} {s : ℝ}, s ∈ T.1.domain e →
        T.1.curve e s ∈ Φ.image → Φ.inv (T.1.curve e s) ∈ Icc (0 : ℝ × ℝ × ℝ) 1 →
        (∀ z ∈ D.strandFigure, z.1 = Φ.inv (T.1.curve e s) →
          ∃ b > (0 : ℝ), ∃ c : ℝ, z.2.2.1 = b • W s + c • z.2.1) →
        ∃ b > (0 : ℝ), ∃ c : ℝ, θ.pull (T.1.curve e s) (N e s) =
          b • θ.pull (T.1.curve e s) (Φ.push (Φ.inv (T.1.curve e s)) (W s)) +
            c • θ.pull (T.1.curve e s) (T.1.velocity e s) := by
      intro W s hs hxs hI hW
      obtain ⟨z, hz, hzp, hN, -, r, -, hτ, -⟩ := hin e s hs _ hI (Φ.chart_inv hxs).symm
      obtain ⟨b, hb, c, hbc⟩ := hW z hz hzp
      refine ⟨b, hb, c * r, ?_⟩
      have hback : Φ.push (Φ.inv (T.1.curve e s)) (Φ.pull (T.1.curve e s) (T.1.velocity e s)) =
          T.1.velocity e s := Φ.push_pull hxs _
      rw [hN, hbc, hτ, map_add (Φ.push _), map_smul (Φ.push _), map_smul (Φ.push _),
        map_smul (Φ.push _), hback, map_add (θ.pull _), map_smul (θ.pull _), map_smul (θ.pull _),
        map_smul (θ.pull _), smul_smul]
    by_cases hx : T.1.curve e t ∈ K
    · obtain ⟨p, hp, hpx⟩ := hx
      have hxi : T.1.curve e t ∈ Φ.image := ⟨p, mem_univ p, hpx⟩
      have hinv : Φ.inv (T.1.curve e t) = p := by rw [← hpx, Φ.inv_chart (mem_univ p)]
      have hγ := contDiffWithinAt_inv_curve Φ e ht hxi
      by_cases hpo : p ∈ openCube
      · obtain ⟨z, hz, hzp, -⟩ := hin e t ht p hp hpx.symm
        obtain ⟨r, s₀, hs₀, a, -, b, -, c, hzr⟩ := hz
        obtain ⟨W, hW, hev⟩ := D.exists_smooth_normal hγ hs₀
          (hinv.trans (hzp.symm.trans (congrArg Prod.fst hzr)))
        refine hcomb _ (contDiffWithinAt_push hθ.subset_image e ht hxi hW) ?_
        filter_upwards [hev, eventually_curve_mem_image Φ e ht hxi, self_mem_nhdsWithin,
          hγ.continuousWithinAt.preimage_mem_nhdsWithin
            (isOpen_openCube.mem_nhds (show Φ.inv (T.1.curve e t) ∈ openCube by rwa [hinv]))]
          with s hW hxs hs hcube
        exact hfig hs hxs (openCube_subset_Icc hcube) hW
      · refine hcomb _ (contDiffWithinAt_push hθ.subset_image e ht hxi
          (contDiffWithinAt_const (c := ((1 : ℝ), (0 : ℝ), (0 : ℝ))))) ?_
        filter_upwards [eventually_curve_mem_image Φ e ht hxi, self_mem_nhdsWithin,
          hγ.continuousWithinAt.eventually
            (hinv.symm ▸ D.exists_nhds_normal_face hframe hpo),
          hcc.eventually (hpx ▸ hχ1 p hp hpo)] with s hxs hs hW hone
        by_cases hxK : T.1.curve e s ∈ K
        · obtain ⟨q, hq, hqx⟩ := hxK
          refine hfig (W := fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) hs hxs ?_ hW
          rwa [← hqx, Φ.inv_chart (mem_univ q)]
        · refine ⟨1, one_pos, 0, ?_⟩
          simp only [N, if_neg hxK, outsideNormal]
          rw [hone, sub_self, zero_smul, add_zero, one_smul, zero_smul, one_smul, add_zero]
    · obtain ⟨hψ, -⟩ := hout e t ht hx
      refine hcomb _ (contDiffWithinAt_outsideNormal hχ hθ.subset_image e ht hψ
        (hχ0 (T.1.curve e t))) ?_
      filter_upwards [hcc.preimage_mem_nhdsWithin (hKc.isOpen_compl.mem_nhds hx)] with s hs
      refine ⟨1, one_pos, 0, ?_⟩
      simp only [N, if_neg (show T.1.curve e s ∉ K from hs)]
      rw [one_smul, zero_smul, add_zero]
  obtain ⟨P, hP, hstr⟩ := exists_isPictureOf_of_normals hθ N hpos hper hsm
  refine ⟨P, hP, fun z hzK => ?_, fun z hzK => ?_⟩
  · rw [hstr]
    constructor
    · rintro ⟨e, t, ht, a, ha, b, hb, c, rfl⟩
      obtain ⟨p, hp, hpx⟩ := hzK
      obtain ⟨z₀, hz₀, hzp, hN, hcol, r, hr, hτ, -⟩ := hin e t ht p hp hpx.symm
      refine ⟨_, D.add_normal_mem (p := z₀.1) (τ := z₀.2.1) (n := z₀.2.2.1) (X := z₀.2.2.2) hz₀
        (div_pos ha hr) hb (c / r), ?_⟩
      have hback : Φ.push p (Φ.pull (T.1.curve e t) (T.1.velocity e t)) = T.1.velocity e t := by
        have h := Φ.push_pull (x := T.1.curve e t) ⟨p, mem_univ p, hpx⟩ (T.1.velocity e t)
        have hinv : Φ.inv (T.1.curve e t) = p :=
          (congrArg Φ.inv hpx.symm).trans (Φ.inv_chart (mem_univ p))
        rwa [hinv] at h
      refine RibbonGraphB.sigma_tangent_ext (by rw [hzp]; exact hpx) ?_
      show (Φ.push z₀.1 ((a / r) • z₀.2.1), Φ.push z₀.1 (b • z₀.2.2.1 + (c / r) • z₀.2.1),
        z₀.2.2.2) = (a • T.1.velocity e t, b • N e t + c • T.1.velocity e t, T.1.strandColour e)
      rw [hzp, hτ, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne',
        map_add, map_smul, map_smul, map_smul, hback, hN, hcol]
    · rintro ⟨z₁, hz₁, rfl⟩
      obtain ⟨hp, e, t, ht, hx⟩ := exists_strand_of_mem hφ hshow hz₁
      obtain ⟨z₀, hz₀, hzp, hN, hcol, r, hr, hτ, -⟩ := hin e t ht z₁.1 hp hx
      obtain ⟨hX, s, hs, b, hb, c, hτ₁, hn₁⟩ := D.exists_normal_eq hz₀ hz₁ hzp
      refine ⟨e, t, ht, s * r, mul_pos hs hr, b, hb, c * r, ?_⟩
      have hback : Φ.push z₁.1 (Φ.pull (T.1.curve e t) (T.1.velocity e t)) =
          T.1.velocity e t := by
        have h := Φ.push_pull (x := T.1.curve e t) ⟨z₁.1, mem_univ _, hx.symm⟩ (T.1.velocity e t)
        have hinv : Φ.inv (T.1.curve e t) = z₁.1 :=
          (congrArg Φ.inv hx).trans (Φ.inv_chart (mem_univ z₁.1))
        rwa [hinv] at h
      refine RibbonGraphB.sigma_tangent_ext hx.symm ?_
      show (Φ.push z₁.1 z₁.2.1, Φ.push z₁.1 z₁.2.2.1, z₁.2.2.2) =
        ((s * r) • T.1.velocity e t, b • N e t + (c * r) • T.1.velocity e t, T.1.strandColour e)
      rw [hτ₁, hn₁, hX, hcol, hτ, smul_smul, smul_smul, map_add, map_smul, map_smul, map_smul,
        hback, hN]
  · rw [hstr]
    refine exists_congr fun e => exists_congr fun t => and_congr_right fun ht => ?_
    refine exists_congr fun a => and_congr_right fun _ => exists_congr fun b =>
      and_congr_right fun _ => exists_congr fun c => ⟨fun h => ?_, fun h => ?_⟩
    all_goals
      have hx : T.1.curve e t ∉ K := by
        have h1 := congrArg Sigma.fst h
        exact fun hc => hzK (h1 ▸ hc)
      simp only [N, if_neg hx] at h ⊢
      exact h

omit [RightRigidCategory V] [IsManifold (𝓡 3) ∞ M] in
/-- A point of the closed square of parameters as a point of the unit square. -/
theorem squarePoint_surjective (q : Icc (0 : ℝ × ℝ) 1) :
    ∃ q' : unitSquare, squarePoint q' = q :=
  ⟨⟨q.1, ⟨⟨q.2.1.1, q.2.2.1⟩, ⟨q.2.1.2, q.2.2.2⟩⟩⟩, rfl⟩

/-- The squares of a shown figure are the coupons of the graph that meet the box, when every
coupon that meets the box lies in the embedded space. -/
theorem mem_image_coupons_iff {F : Figure V} (hshow : ShowsFigure φ (-1) 1 T F)
    (hins : CouponsShown φ T (columnBox (-1) 1)) {w : (unitSquare → M) × Arrow V} :
    w ∈ (Figure.image (𝓡 3) (boxSpace hφ).chart F).2 ↔
      (∃ c, w.2 = labelArrow (T.1.label c) ∧
        IsSameCoupon (fun q : unitSquare => T.1.coupon c q) w.1) ∧
        (range w.1 ∩ φ '' columnBox (-1) 1).Nonempty := by
  constructor
  · rintro ⟨w₀, hw₀, hcol, hsame⟩
    obtain ⟨d, ⟨⟨c, hc⟩, q, hq⟩, hcol₁, hsame₁⟩ := hshow.coupon_covered w₀ hw₀
    have hc1 : ∀ q : Icc (0 : ℝ × ℝ) 1, φ (d.1 q) = T.1.coupon c q := fun q =>
      congrFun (congrArg Prod.fst hc).symm q
    have hc2 : T.1.label c = d.2 := congrArg Prod.snd hc
    have h := hsame₁.comp_left φ
    have hfun : (φ ∘ (d.1 ∘ squarePoint)) = fun q : unitSquare => T.1.coupon c q :=
      funext fun q => hc1 (squarePoint q)
    rw [hfun] at h
    have h' : IsSameCoupon (fun q : unitSquare => T.1.coupon c q) w.1 :=
      IsSameCoupon.trans (IsSameCoupon.symm h) hsame
    refine ⟨⟨c, hcol.trans (hcol₁.trans (congrArg labelArrow hc2).symm), h'⟩, ?_⟩
    obtain ⟨q', hq'⟩ := squarePoint_surjective q
    refine ⟨φ (d.1 q), ?_, mem_image_of_mem _ hq⟩
    rw [h'.range_eq, hc1 q, ← hq']
    exact mem_range_self q'
  · rintro ⟨⟨c, hcol, hsame⟩, x, ⟨q₀, rfl⟩, hbox⟩
    obtain ⟨q₁, hq₁⟩ : w.1 q₀ ∈ range fun q : unitSquare => T.1.coupon c q :=
      hsame.range_eq ▸ mem_range_self q₀
    have hx₁ : T.1.coupon c (squarePoint q₁).1 = w.1 q₀ := hq₁
    have hall := hins c _ (squarePoint q₁).2 (by rw [hx₁]; exact hbox)
    choose c₀ hc₀ using fun q : Icc (0 : ℝ × ℝ) 1 => hall q.1 q.2
    obtain ⟨w₁, hw₁, hcol₁, hsame₁⟩ := hshow.coupon_subset
      (c₀, T.1.label c) ⟨⟨c, Prod.ext (funext fun q => (hc₀ q).symm) rfl⟩, squarePoint q₁, by
        obtain ⟨y, hy, hyx⟩ := hbox
        have h : φ (c₀ (squarePoint q₁)) = φ y := (hc₀ _).trans (hq₁.trans hyx.symm)
        show c₀ (squarePoint q₁) ∈ columnBox (-1) 1
        rwa [hφ.1.injective h]⟩
    refine ⟨w₁, hw₁, hcol.trans hcol₁.symm, IsSameCoupon.trans ?_ hsame⟩
    have h := hsame₁.comp_left φ
    have hfun : (φ ∘ (c₀ ∘ squarePoint)) = fun q : unitSquare => T.1.coupon c q :=
      funext fun q => hc₀ (squarePoint q)
    rw [hfun] at h
    exact h

/-- The coupons of a picture of a graph in the box are those of the shown figure, when every
coupon that meets the box lies in the embedded space. -/
theorem part_coupons_eq {F : Figure V} (hshow : ShowsFigure φ (-1) 1 T F)
    (hins : CouponsShown φ T (columnBox (-1) 1))
    {P : RibbonGraphB.InManifold V o} (hP : IsPictureOf T P) :
    (ManifoldFigure.part P.figure ((boxSpace hφ).chart '' Icc 0 1)).2 =
      (Figure.image (𝓡 3) (boxSpace hφ).chart F).2 := by
  ext w
  rw [mem_image_coupons_iff hφ hshow hins, boxSpace_chart_Icc hφ]
  show w ∈ P.coupons ∧ _ ↔ _
  rw [hP.coupons_eq]
  rfl

/-- A frame stays positive when the first vector is multiplied by a positive number. -/
theorem isPositiveFrame_of_eq_smul {x y : M} (ψ : SpaceChart o) (hy : y ∈ ψ.image)
    {u u' v v' n n' : (EuclideanSpace ℝ (Fin 3))} {r : ℝ} (hr : 0 < r) (hxy : x = y) (hu : u = r •
        u') (hv : v = v')
    (hn : n = n') (h : IsPositiveFrame (o.toFun y) (frame3 (x := y) u' v' n')) :
    IsPositiveFrame (o.toFun x) (frame3 (x := x) u v n) := by
  subst hxy hu hv hn
  refine (ψ.isPositiveFrame_iff hy _ _ _).2 ?_
  have h' := mul_pos hr ((ψ.isPositiveFrame_iff hy _ _ _).1 h)
  rw [map_smul]
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h' ⊢
  linear_combination h'

/-- The mixed normal does not see positive multiples of the velocity. -/
theorem outsideNormal_eq {x y : M} {u u' w w' : (EuclideanSpace ℝ (Fin 3))} (χ : M → ℝ) (Φ ψ :
    SpaceChart o) {r : ℝ}
    (hr : 0 < r) (hxy : x = y) (hu : u = r • u') (hw : w = w') :
    outsideNormal χ Φ ψ x u w = outsideNormal χ Φ ψ y u' w' := by
  subst hxy hu hw
  exact outsideNormal_smul_left χ Φ ψ _ _ _ hr

/-- On the faces of the box the first coordinate vector is a normal. -/
theorem isPositiveFrame_face (hshow : ShowsFigure φ (-1) 1 T D.figure)
    (hframe : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0)
    (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ Icc (0 : ℝ × ℝ × ℝ) 1) (hpo : p ∉ openCube)
    (hpx : T.1.curve e t = (boxSpace hφ).chart p) :
    IsPositiveFrame (o.toFun (T.1.curve e t)) (frame3 (x := T.1.curve e t) (T.1.velocity e t)
      (T.1.band e t).2 ((boxSpace hφ).push ((boxSpace hφ).inv (T.1.curve e t)) (1, 0, 0))) := by
  obtain ⟨⟨z, hz, hzp⟩, hdata⟩ := shows_data hφ hshow e ht hp hpx
  obtain ⟨-, r, -, hτ, hdet⟩ := hdata z hz hzp
  obtain ⟨b, hb, a, hn⟩ := (D.exists_nhds_normal_face hframe hpo).self_of_nhds z hz hzp
  have hxi : T.1.curve e t ∈ (boxSpace hφ).image := ⟨p, mem_univ p, hpx.symm⟩
  refine ((boxSpace hφ).isPositiveFrame_iff hxi _ _ _).2 ?_
  rw [(boxSpace hφ).pull_push_inv hxi]
  rw [hn, hτ, smul_smul] at hdet
  generalize (boxSpace hφ).pull (T.1.curve e t) (T.1.velocity e t) = u at hdet ⊢
  generalize (boxSpace hφ).pull (T.1.curve e t) (T.1.band e t).2 = v at hdet ⊢
  refine pos_of_mul_pos_right (a := b) ?_ hb.le
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
  linear_combination hdet

/-- The mixed normal of a graph also serves for a graph equal to it outside a region. -/
theorem isPositiveFrame_outside_of_eq {χ : M → ℝ} {ψ : SpaceChart o} (hψ : T'.1.image ⊆ ψ.image)
    (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1) {Φ : SpaceChart o}
    (hpos : ∀ e, ∀ t ∈ T'.1.domain e, χ (T'.1.curve e t) ≠ 0 →
      IsPositiveFrame (o.toFun (T'.1.curve e t)) (frame3 (x := T'.1.curve e t)
        (T'.1.velocity e t) (T'.1.band e t).2 (Φ.push (Φ.inv (T'.1.curve e t)) (1, 0, 0))))
    {U : Set M}
    (hout : (RibbonPicture.ofGraph T.1).restrict U = (RibbonPicture.ofGraph T'.1).restrict U)
    (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) (hU : T.1.curve e t ∈ U) :
    T.1.curve e t ∈ ψ.image ∧ IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2
        (outsideNormal χ Φ ψ (T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2)) := by
  obtain ⟨e', t', ht', r, hr, hc, hv, hb, -⟩ := exists_eq_of_restrict_eq hout e ht hU
  have hxψ := hψ (curve_mem_image e' ht')
  refine ⟨hc ▸ hxψ, ?_⟩
  exact isPositiveFrame_of_eq_smul ψ hxψ hr hc hv hb (outsideNormal_eq χ Φ ψ hr hc hv hb)
    (isPositiveFrame_outsideNormal χ Φ ψ hψ e' ht' (hχI _) (hpos e' t' ht'))

/-- Graphs equal outside a region whose pictures take the same normals there have the same
strands there. -/
theorem strands_subset_of_eq {χ : M → ℝ} {Φ ψ : SpaceChart o} {U : Set M}
    (hout : (RibbonPicture.ofGraph T.1).restrict U = (RibbonPicture.ofGraph T'.1).restrict U)
    {P P' : RibbonGraphB.InManifold V o}
    (hP : ∀ z, z.1 ∈ U → (z ∈ P.strands → ∃ e, ∃ t ∈ T.1.domain e, ∃ a > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨T.1.curve e t, a • T.1.velocity e t,
        b • outsideNormal χ Φ ψ (T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 +
          c • T.1.velocity e t, T.1.strandColour e⟩))
    (hP' : ∀ z, z.1 ∈ U → ((∃ e, ∃ t ∈ T'.1.domain e, ∃ a > (0 : ℝ),
      ∃ b > (0 : ℝ), ∃ c : ℝ, z = ⟨T'.1.curve e t, a • T'.1.velocity e t,
        b • outsideNormal χ Φ ψ (T'.1.curve e t) (T'.1.velocity e t) (T'.1.band e t).2 +
          c • T'.1.velocity e t, T'.1.strandColour e⟩) → z ∈ P'.strands))
    {z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V} (hzU : z.1 ∈ U)
    (hz : z ∈ P.strands) : z ∈ P'.strands := by
  obtain ⟨e, t, ht, a, ha, b, hb, s, rfl⟩ := hP z hzU hz
  obtain ⟨e', t', ht', r, hr, hc, hv, hw, hcol⟩ := exists_eq_of_restrict_eq hout e ht hzU
  refine hP' _ hzU ⟨e', t', ht', a * r, mul_pos ha hr, b, hb, s * r, ?_⟩
  refine RibbonGraphB.sigma_tangent_ext hc ?_
  have hN := outsideNormal_eq χ Φ ψ hr hc hv hw
  refine Prod.ext ?_ (Prod.ext ?_ hcol)
  · exact (congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => a • v) hv).trans (smul_smul a r _)
  · exact congrArg₂ (fun n v : (EuclideanSpace ℝ (Fin 3)) => b • n + v) hN
      ((congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => s • v) hv).trans (smul_smul s r _))

/-- Pictures of graphs equal outside a region have the same coupons there. -/
theorem coupons_subset_of_eq {U : Set M}
    (hout : (RibbonPicture.ofGraph T.1).restrict U = (RibbonPicture.ofGraph T'.1).restrict U)
    {P P' : RibbonGraphB.InManifold V o} (hP : IsPictureOf T P) (hP' : IsPictureOf T' P')
    {w : (unitSquare → M) × Arrow V} (hwU : (range w.1 ∩ U).Nonempty) (hw : w ∈ P.coupons) :
    w ∈ P'.coupons := by
  rw [hP.coupons_eq] at hw
  obtain ⟨d, hcol, hsame⟩ := hw
  obtain ⟨x, hx, hxU⟩ := hwU
  obtain ⟨q, hq⟩ : x ∈ range fun q : unitSquare => T.1.coupon d q := hsame.range_eq ▸ hx
  have hm : ((fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon d p), T.1.label d) ∈
      ((RibbonPicture.ofGraph T.1).restrict U).coupons :=
    ⟨⟨d, rfl⟩, squarePoint q, show T.1.coupon d q ∈ U from
      (show T.1.coupon d q = x from hq) ▸ hxU⟩
  rw [hout] at hm
  obtain ⟨⟨d', hd'⟩, -⟩ := hm
  rw [hP'.coupons_eq]
  refine ⟨d', hcol.trans (congrArg labelArrow (congrArg Prod.snd hd').symm), ?_⟩
  have hfun : (fun q : unitSquare => T'.1.coupon d' q) = fun q : unitSquare => T.1.coupon d q :=
    funext fun q => congrFun (congrArg Prod.fst hd') (squarePoint q)
  rw [hfun]
  exact hsame

include hφ in
/-- **Shown figures give skein relations**: closed graphs equal outside a box that show in it the
figures of expressions with vanishing combination of values have pictures with vanishing
combination of classes, provided that a coupon meeting the box lies in the embedded space. -/
theorem sum_smul_mk_eq_zero_of_showsFigure [T2Space M] [CompactSpace M] {k : Type*} [CommRing k]
    [BraidedCategory V] [Preadditive V] [Linear k V] [MonoidalPreadditive V] [MonoidalLinear k V]
    {θ : 𝟭 V ≅ 𝟭 V} (hθ : TensorCat.IsRibbon θ)
    (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
      ∃ ψ : SpaceChart o, IsUprightIn ψ S)
    {n : ℕ} {c : Fin n → k} {S : Fin n → ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
    {X Y : FreeMonoidalCategory (V × Bool)} {E : Fin n → RibbonDiagramB V X Y}
    (hout : ∀ i j, (RibbonPicture.ofGraph (S i).1).restrict (φ '' columnBox (-1) 1)ᶜ =
      (RibbonPicture.ofGraph (S j).1).restrict (φ '' columnBox (-1) 1)ᶜ)
    (hshow : ∀ i, ShowsFigure φ (-1) 1 (S i) (RibbonDiagramB.figure (E i)))
    (hins : ∀ i, CouponsShown φ (S i) (columnBox (-1) 1))
    (heval : ∑ i, c i • RibbonDiagramB.eval θ (E i) = 0)
    {S' : Fin n → RibbonGraphB.InManifold V o} (hS' : ∀ i, IsPictureOf (S i) (S' i)) :
    ∑ i, c i • skeinModule.mk k θ (S' i) = 0 := by
  classical
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨i₀⟩⟩
  · simp
  have hKbox : (boxSpace hφ).chart '' Icc 0 1 = φ '' columnBox (-1) 1 := boxSpace_chart_Icc hφ
  choose D hD using fun i => RibbonDiagramB.isDrawn (E i)
  have hshow' : ∀ i, ShowsFigure φ (-1) 1 (S i) (D i).figure := fun i => by
    rw [hD i]
    exact hshow i
  have hframe : ∀ top : Bool, ∀ a ∈ (if top then RibbonDiagramB.boundary Y
      else RibbonDiagramB.boundary X).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0 := fun top => by
    cases top <;> exact RibbonDiagramB.boundary_framing _
  obtain ⟨ψ, hψ⟩ := hC (S i₀)
  have hfaces : IsCompact ((boxSpace hφ).chart '' (Icc 0 1 \ openCube)) :=
    (isCompact_Icc.diff isOpen_openCube).image_of_continuousOn
      ((boxSpace hφ).contMDiffOn.continuousOn.mono (subset_univ _))
  obtain ⟨χ, hχ, hχI, hχ1, hχ0, hχpos⟩ := exists_cutoff (boxSpace hφ) hψ.subset_image hfaces
    (fun x ⟨p, _, hpx⟩ => ⟨p, mem_univ p, hpx⟩)
    (fun e t ht ⟨p, ⟨hp, hpo⟩, hpx⟩ =>
      isPositiveFrame_face hφ (hshow' i₀) hframe e ht hp hpo hpx.symm)
  have hU : ∀ {x : M}, x ∉ (boxSpace hφ).chart '' Icc 0 1 → x ∈ (φ '' columnBox (-1) 1)ᶜ :=
    fun {x} hx => by rwa [← hKbox]
  choose P hP hPin hPout using fun i => exists_picture_showsFigure hφ (hC (S i)) (hshow' i)
    hframe hχ (fun p hp hpo => hχ1 _ (mem_image_of_mem _ ⟨hp, hpo⟩)) hχ0
    (fun e t ht hx => isPositiveFrame_outside_of_eq hψ.subset_image hχI hχpos (hout i i₀) e ht
      (hU hx))
  have hrel : IsRelationInstance θ o c P (boxSpace hφ).chart E := by
    refine ⟨hθ, isOrientedCube_slabChart hφ neg_one_lt_one', fun i j => Prod.ext ?_ ?_,
      fun i => Prod.ext ?_ ?_, heval⟩
    · have hsub : ∀ i j, ∀ z, z.1 ∉ (boxSpace hφ).chart '' Icc 0 1 → z ∈ (P i).strands →
          z ∈ (P j).strands := fun i j z hzK hz =>
        strands_subset_of_eq (U := ((boxSpace hφ).chart '' Icc 0 1)ᶜ)
          (by rw [hKbox]; exact hout i j) (fun z hz => (hPout i z hz).1)
          (fun z hz => (hPout j z hz).2) hzK hz
      ext z
      exact ⟨fun h => ⟨hsub i j z h.2 h.1, h.2⟩, fun h => ⟨hsub j i z h.2 h.1, h.2⟩⟩
    · have hsub : ∀ i j, ∀ w : (unitSquare → M) × Arrow V,
          (range w.1 ∩ ((boxSpace hφ).chart '' Icc 0 1)ᶜ).Nonempty → w ∈ (P i).coupons →
          w ∈ (P j).coupons := fun i j w hw hwi =>
        coupons_subset_of_eq (by rw [hKbox]; exact hout i j) (hP i) (hP j) hw hwi
      ext w
      exact ⟨fun h => ⟨hsub i j w h.2 h.1, h.2⟩, fun h => ⟨hsub j i w h.2 h.1, h.2⟩⟩
    · ext z
      rw [← hD i]
      refine ⟨fun h => (hPin i z h.2).1 h.1, fun h => ?_⟩
      have hzK : z.1 ∈ (boxSpace hφ).chart '' Icc 0 1 := by
        obtain ⟨z₁, hz₁, rfl⟩ := h
        exact mem_image_of_mem _ (exists_strand_of_mem hφ (hshow' i) hz₁).1
      exact ⟨(hPin i z hzK).2 h, hzK⟩
    · rw [← hD i]
      exact part_coupons_eq hφ (hshow' i) (hins i) (hP i)
  have heq : ∀ i, skeinModule.mk k θ (S' i) = skeinModule.mk k θ (P i) := fun i =>
    rel_of_pictures (R := fun A B : RibbonGraphB.InManifold V o =>
      skeinModule.mk k θ A = skeinModule.mk k θ B)
      (fun Q Q' F h1 h2 h3 h4 h5 => skeinModule.mk_eq_of_isotopic
        (RibbonSkein.EmbeddedRibbonGraph.isDrawnIsotopy_iff.2
          ⟨Q, Q', F, h1, h2, h3, h4, h5, rfl, rfl⟩).isotopic)
      hC (hS' i) (hP i)
  simp only [heq]
  exact skeinModule.sum_smul_mk_eq_zero hrel

end RibbonSkein.OtherBridge
