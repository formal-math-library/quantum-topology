import Canon.Bridge.Proofs.Skein.Ribbon.DrawnNormal
import Canon.Bridge.Proofs.Skein.Ribbon.RelationPictures
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Bridge.Proofs.Export.CGP.SpaceStrands
import Canon.Other.Proofs.Lemmas.Skein.Finiteness.ChartOrientation
import Canon.Other.Proofs.Lemmas.Skein.KinkValue

/-!
# A picture with a figure in a box and a given ribbon graph outside

A closed graph in space that shows the figure of a diagram in a box and covers outside it the
ribbons of a ribbon graph, whose normals near the faces of the box are the first vector of the
box, is pictured by the ribbon graph that is the figure in the box and the given one outside.

## Main results

* `Export.exists_glued_picture`
-/

universe v u

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (IsPositiveEmbedding)
open RibbonSkein.OtherBridge
open RibbonGraphB (det3 Boundary Diagram Figure openCube InManifold)

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) Space}
  {φ : Space → Space} {A B : Boundary V} {D : Diagram A B} {P₀ : InManifold V o₃}

/-- **The glued picture.** The normals of the figure in the box and those of the given ribbon
graph outside are the normals of one picture of the graph. -/
theorem exists_glued_picture (hφ : IsPositiveEmbedding (o₃).toOther φ)
    (hshow : ShowsFigure φ (-1) 1 T D.figure)
    (hframe : ∀ top : Bool, ∀ a ∈ (if top then B else A).pts, 0 < a.2.1.1 ∧ a.2.1.2 = 0)
    (hout : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∉ (boxSpace hφ).chart '' Icc 0 1 →
      ∃ n : Space, (⟨T.1.curve e t, T.1.velocity e t, n, T.1.strandColour e⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P₀.strands ∧
        IsPositiveFrame ((o₃).toFun (T.1.curve e t))
          (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 n))
    (hcover : ∀ z ∈ P₀.strands, z.1 ∉ (boxSpace hφ).chart '' Icc 0 1 →
      ∃ e, ∃ t ∈ T.1.domain e, ∃ r > (0 : ℝ),
        z.1 = T.1.curve e t ∧ (z.2.1 : Space) = r • T.1.velocity e t)
    (hface : ∀ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, p ∉ openCube →
      ∀ᶠ y in 𝓝 ((boxSpace hφ).chart p), y ∉ (boxSpace hφ).chart '' Icc 0 1 →
        ∀ (τ n : Space) (X : V), (⟨y, τ, n, X⟩ :
          Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P₀.strands →
          ∃ b > (0 : ℝ), ∃ c : ℝ, n =
            b • (boxSpace hφ).push ((boxSpace hφ).inv y) ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + c • τ) :
    ∃ P : InManifold V o₃, IsPictureOf T P ∧
      ∀ z, (z ∈ P.strands ↔
        (z.1 ∈ (boxSpace hφ).chart '' Icc 0 1 ∧
          z ∈ (Figure.image (𝓡 3) (boxSpace hφ).chart D.figure).1) ∨
        (z.1 ∉ (boxSpace hφ).chart '' Icc 0 1 ∧ z ∈ P₀.strands)) := by
  classical
  obtain ⟨θ, hθ⟩ := exists_upright_chart (o := o₃) T isOpen_univ (subset_univ _) (D₀ := id)
    contMDiff_id.contMDiffOn (injOn_id _) fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x
  set Φ := boxSpace hφ with hΦ
  set K := Φ.chart '' Icc (0 : ℝ × ℝ × ℝ) 1 with hK
  have hKc : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (Φ.contMDiffOn.continuousOn.mono (subset_univ _))).isClosed
  let inN : Space → Space := fun x =>
    if h : ∃ z ∈ D.strandFigure, Φ.chart z.1 = x then Φ.push h.choose.1 h.choose.2.2.1 else 0
  let outN : Space → Space → V → Space := fun x v X =>
    if h : ∃ n : Space, (⟨x, v, n, X⟩ :
      Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P₀.strands
    then h.choose else 0
  let N : T.1.Strand → ℝ → Space := fun e t => if T.1.curve e t ∈ K then inN (T.1.curve e t)
    else outN (T.1.curve e t) (T.1.velocity e t) (T.1.strandColour e)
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
    have hzp : hex.choose.1 = p := Φ.injOn (mem_univ _) (mem_univ _) (hzx.trans hx)
    refine ⟨hex.choose, hz, hzp, ?_, hdata _ hz hzp⟩
    simp only [N, inN]
    rw [if_pos (hx ▸ mem_image_of_mem _ hp), dif_pos hex, hzp]
  -- outside the chosen normal is one of the given graph
  have hmem : ∀ e, ∀ t ∈ T.1.domain e, T.1.curve e t ∉ K →
      (⟨T.1.curve e t, T.1.velocity e t, N e t, T.1.strandColour e⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P₀.strands := by
    intro e t ht hx
    obtain ⟨n, hn, -⟩ := hout e t ht hx
    have h : ∃ n : Space, (⟨T.1.curve e t, T.1.velocity e t, n, T.1.strandColour e⟩ :
      Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ P₀.strands := ⟨n, hn⟩
    simp only [N, outN]
    rw [if_neg hx, dif_pos h]
    exact h.choose_spec
  have hpos : ∀ e, ∀ t ∈ T.1.domain e, IsPositiveFrame ((o₃).toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 (N e t)) := by
    intro e t ht
    by_cases hx : T.1.curve e t ∈ K
    · obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨z, -, -, hN, -, -, -, -, hdet⟩ := hin e t ht p hp hpx.symm
      refine (Φ.isPositiveFrame_iff ⟨p, mem_univ p, hpx⟩ _ _ _).2 ?_
      have hpp : Φ.pull (T.1.curve e t) (Φ.push p z.2.2.1) = z.2.2.1 := by
        rw [← hpx]
        exact Φ.pull_push (mem_univ p) _
      rw [hN, hpp]
      exact hdet
    · obtain ⟨n, hn, hnf⟩ := hout e t ht hx
      obtain ⟨b, hb, c, hbc⟩ := RibbonSkein.OtherBridge.exists_framing_eq hn (hmem e t ht hx)
      have hxi : T.1.curve e t ∈ θ.image := hθ.subset_image (curve_mem_image e ht)
      refine (θ.isPositiveFrame_iff hxi _ _ _).2 ?_
      have h := (θ.isPositiveFrame_iff hxi _ _ _).1 hnf
      rw [hbc, map_add, map_smul, map_smul]
      simp only [det3, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul]
        at h ⊢
      nlinarith [mul_pos hb h]
  have hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1 := fun i t => by
    have hc : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj (T.1.isFramedLinkBand.periodic i t)
    have hv : (T.1.velocity (Sum.inl i) (t + 1) : Space) = T.1.velocity (Sum.inl i) t :=
      velocity_periodic hθ.subset_image i t
    simp only [N]
    rw [hc, hv]
  have hsm : ∀ e, ContDiffOn ℝ ∞ (readNormal θ T N e) (T.1.domain e) := by
    intro e t ht
    have hcomb := contDiffWithinAt_readNormal_of_combination hθ.subset_image N hpos e ht
    have hcc := (contMDiffOn_curve e t ht).continuousWithinAt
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
          hcc.eventually (hpx ▸ hface p hp hpo)] with s hxs hs hW hone
        by_cases hxK : T.1.curve e s ∈ K
        · obtain ⟨q, hq, hqx⟩ := hxK
          refine hfig (W := fun _ => ((1 : ℝ), (0 : ℝ), (0 : ℝ))) hs hxs ?_ hW
          rwa [← hqx, Φ.inv_chart (mem_univ q)]
        · obtain ⟨b, hb, c, hbc⟩ := hone hxK _ _ _ (hmem e s hs hxK)
          refine ⟨b, hb, c, ?_⟩
          rw [hbc, map_add (θ.pull _), map_smul (θ.pull _), map_smul (θ.pull _)]
    · obtain ⟨P, hP⟩ := SpaceStrands.exists_drawing_of_mem (hmem e t ht hx)
      obtain ⟨W, hW, hev⟩ := exists_smooth_drawn_normal P hθ.subset_image e ht
        (hP.symm ▸ hmem e t ht hx)
      refine hcomb W hW ?_
      filter_upwards [hev, self_mem_nhdsWithin,
        hcc.preimage_mem_nhdsWithin (hKc.isOpen_compl.mem_nhds hx)] with s hsW hs hsK
      exact hsW _ _ (hP.symm ▸ hmem e s hs hsK)
  obtain ⟨P, hP, hstr⟩ := exists_isPictureOf_of_normals hθ N hpos hper hsm
  have hback : ∀ e t p, T.1.curve e t = Φ.chart p →
      Φ.push p (Φ.pull (T.1.curve e t) (T.1.velocity e t)) = T.1.velocity e t := fun e t p hx => by
    have h := Φ.push_pull (x := T.1.curve e t) ⟨p, mem_univ p, hx.symm⟩ (T.1.velocity e t)
    rwa [show Φ.inv (T.1.curve e t) = p from
      (congrArg Φ.inv hx).trans (Φ.inv_chart (mem_univ p))] at h
  refine ⟨P, hP, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨e, t, ht, a, ha, b, hb, c, rfl⟩ := (hstr z).1 hz
    by_cases hx : T.1.curve e t ∈ K
    · refine .inl ⟨hx, ?_⟩
      obtain ⟨p, hp, hpx⟩ := hx
      obtain ⟨z₀, hz₀, hzp, hN, hcol, r, hr, hτ, -⟩ := hin e t ht p hp hpx.symm
      refine ⟨_, D.add_normal_mem (p := z₀.1) (τ := z₀.2.1) (n := z₀.2.2.1) (X := z₀.2.2.2) hz₀
        (div_pos ha hr) hb (c / r), ?_⟩
      refine RibbonGraphB.sigma_tangent_ext (by rw [hzp]; exact hpx) ?_
      show (Φ.push z₀.1 ((a / r) • z₀.2.1), Φ.push z₀.1 (b • z₀.2.2.1 + (c / r) • z₀.2.1),
        z₀.2.2.2) = (a • T.1.velocity e t, b • N e t + c • T.1.velocity e t, T.1.strandColour e)
      rw [hzp, hτ, smul_smul, smul_smul, div_mul_cancel₀ _ hr.ne', div_mul_cancel₀ _ hr.ne',
        map_add, map_smul, map_smul, map_smul, hback e t p hpx.symm, hN, hcol]
    · refine .inr ⟨hx, ?_⟩
      have h := P₀.smul_tangent_mem_strands (hmem e t ht hx) ha
      have h2 := SpaceStrands.smul_add_mem h hb (c / a)
      refine (congrArg (fun w : Space => (⟨T.1.curve e t, a • T.1.velocity e t, w,
        T.1.strandColour e⟩ : Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈
          P₀.strands) ?_).mp h2
      show b • N e t + (c / a) • (a • T.1.velocity e t : Space) = _
      rw [smul_smul, div_mul_cancel₀ _ ha.ne']
  · rintro (⟨hxK, z₁, hz₁, rfl⟩ | ⟨hxK, hz⟩)
    · obtain ⟨hp, e, t, ht, hx⟩ := exists_strand_of_mem hφ hshow hz₁
      obtain ⟨z₀, hz₀, hzp, hN, hcol, r, hr, hτ, -⟩ := hin e t ht z₁.1 hp hx
      obtain ⟨hX, s, hs, b, hb, c, hτ₁, hn₁⟩ := D.exists_normal_eq hz₀ hz₁ hzp
      refine (hstr _).2 ⟨e, t, ht, s * r, mul_pos hs hr, b, hb, c * r, ?_⟩
      refine RibbonGraphB.sigma_tangent_ext hx.symm ?_
      show (Φ.push z₁.1 z₁.2.1, Φ.push z₁.1 z₁.2.2.1, z₁.2.2.2) =
        ((s * r) • T.1.velocity e t, b • N e t + (c * r) • T.1.velocity e t, T.1.strandColour e)
      rw [hτ₁, hn₁, hX, hcol, hτ, smul_smul, smul_smul, map_add, map_smul, map_smul, map_smul,
        hback e t z₁.1 hx, hN]
    · obtain ⟨x, τ, n, X⟩ := z
      obtain ⟨e, t, ht, r, hr, rfl, hτ⟩ := hcover _ hz hxK
      obtain rfl : τ = r • T.1.velocity e t := hτ
      obtain ⟨hcol, ⟨a, -, -⟩, b, hb, c, hn⟩ := SpaceStrands.exists_normal_eq
        (P₀.smul_tangent_mem_strands (hmem e t ht hxK) hr) hz rfl
      refine (hstr _).2 ⟨e, t, ht, r, hr, b, hb, c * r, ?_⟩
      refine RibbonGraphB.sigma_tangent_ext rfl (Prod.ext rfl (Prod.ext ?_ hcol))
      show n = b • N e t + (c * r) • (T.1.velocity e t : Space)
      rw [← smul_smul]
      exact hn

end Export

end
