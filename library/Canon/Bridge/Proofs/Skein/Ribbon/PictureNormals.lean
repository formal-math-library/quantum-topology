import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique

/-!
# The picture with given normals

Vectors along the strands of an upright graph that complete velocity and band vector to positive
frames, and whose classes up to positive multiples and multiples of the velocity are smooth, are
the normals of one picture of the graph.

## Main results

* `RibbonSkein.OtherBridge.contDiffWithinAt_readNormal_of_combination`: a local smooth field of
  representatives makes the normalised normals smooth.
* `RibbonSkein.OtherBridge.exists_isPictureOf_of_normals`: the picture.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open RibbonGraphB (det3 unitNormal outward)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

/-- The normalised normal at a point of a strand, read in a chart. -/
def readNormal (φ : SpaceChart o) (T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M)
    (N : T.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3)) (e : T.1.Strand) (t : ℝ) : ℝ × ℝ × ℝ :=
  unitNormal (φ.pull (T.1.curve e t) (T.1.velocity e t))
    (φ.pull (T.1.curve e t) (T.1.band e t).2) (φ.pull (T.1.curve e t) (N e t))

/-- Positive frames at a point of a strand, read in a chart. -/
theorem det3_pull_pos (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e)
    {n : EuclideanSpace ℝ (Fin 3)}
    (h : IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 n)) :
    0 < det3 (φ.pull (T.1.curve e t) (T.1.velocity e t))
      (φ.pull (T.1.curve e t) (T.1.band e t).2) (φ.pull (T.1.curve e t) n) :=
  (φ.isPositiveFrame_iff (hT (curve_mem_image e ht)) _ _ _).1 h

/-- A smooth field of representatives of the normals near a parameter makes the normalised normals
smooth there. -/
theorem contDiffWithinAt_readNormal_of_combination (hT : T.1.image ⊆ φ.image)
    (N : T.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ e, ∀ t ∈ T.1.domain e, IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 (N e t)))
    (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) (W : ℝ → ℝ × ℝ × ℝ)
    (hW : ContDiffWithinAt ℝ ∞ W (T.1.domain e) t)
    (heq : ∀ᶠ s in 𝓝[T.1.domain e] t, ∃ b > (0 : ℝ), ∃ c : ℝ,
      φ.pull (T.1.curve e s) (N e s) = b • W s + c • φ.pull (T.1.curve e s) (T.1.velocity e s)) :
    ContDiffWithinAt ℝ ∞ (readNormal φ T N e) (T.1.domain e) t := by
  obtain ⟨γ, β, hγ, hβ, -, hγβ⟩ := exists_read_extension (φ := φ) hT e
  obtain ⟨L⟩ := exists_lift (φ := φ) hT
  have hval : ∀ s ∈ T.1.domain e, φ.pull (T.1.curve e s) (T.1.velocity e s) =
      deriv (L.strand e) s ∧ φ.pull (T.1.curve e s) (T.1.band e s).2 = β s := fun s hs =>
    ⟨(L.deriv_strand hT e hs).symm, (hγβ s hs).2.symm⟩
  have key : ∀ᶠ s in 𝓝[T.1.domain e] t,
      readNormal φ T N e s = unitNormal (deriv (L.strand e) s) (β s) (W s) := by
    filter_upwards [heq, self_mem_nhdsWithin] with s ⟨b, hb, c, hbc⟩ hs
    rw [readNormal, hbc, (hval s hs).1, (hval s hs).2]
    exact RibbonGraphB.unitNormal_combination _ _ _ hb.ne' c
  obtain ⟨b, hb, c, hbc⟩ := heq.self_of_nhdsWithin ht
  have hdet : det3 (deriv (L.strand e) t) (β t) (W t) ≠ 0 := by
    have h := det3_pull_pos (φ := φ) hT e ht (hpos e t ht)
    rw [hbc, (hval t ht).1, (hval t ht).2] at h
    intro h0
    have e1 := det3_smul_left_add (deriv (L.strand e) t) (β t) (W t) 1 b c
    rw [one_smul, one_mul, h0, mul_zero] at e1
    rw [e1] at h
    exact lt_irrefl _ h
  have hd : ContDiffWithinAt ℝ ∞ (fun s => unitNormal (deriv (L.strand e) s) (β s) (W s))
      (T.1.domain e) t := by
    let Φ : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) → ℝ × ℝ × ℝ :=
      fun p => unitNormal p.1 p.2.1 p.2.2
    have hΦ : ContDiffAt ℝ ∞ Φ (deriv (L.strand e) t, β t, W t) :=
      RibbonGraphB.contDiffAt_unitNormal contDiffAt_fst (contDiffAt_fst.comp _ contDiffAt_snd)
        (contDiffAt_snd.comp _ contDiffAt_snd) hdet
    exact ContDiffAt.comp_contDiffWithinAt (g := Φ) t hΦ
      (((contDiff_infty_iff_deriv.1 (L.strand_contDiff e)).2.contDiffWithinAt).prodMk
        (hβ.contDiffWithinAt.prodMk hW))
  exact hd.congr_of_eventuallyEq key (key.self_of_nhdsWithin ht)

/-- **The picture with given normals.** -/
theorem exists_isPictureOf_of_normals (hT : IsUprightIn φ T)
    (N : T.1.Strand → ℝ → EuclideanSpace ℝ (Fin 3))
    (hpos : ∀ e, ∀ t ∈ T.1.domain e, IsPositiveFrame (o.toFun (T.1.curve e t))
      (frame3 (x := T.1.curve e t) (T.1.velocity e t) (T.1.band e t).2 (N e t)))
    (hper : ∀ i, Function.Periodic (N (Sum.inl i)) 1)
    (hsm : ∀ e, ContDiffOn ℝ ∞ (readNormal φ T N e) (T.1.domain e)) :
    ∃ T' : RibbonGraphB.InManifold V o, IsPictureOf T T' ∧ ∀ z, z ∈ T'.strands ↔
      ∃ e, ∃ t ∈ T.1.domain e, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
        z = ⟨T.1.curve e t, a • T.1.velocity e t, b • N e t + c • T.1.velocity e t,
          T.1.strandColour e⟩ := by
  have hTi := hT.subset_image
  obtain ⟨L₀⟩ := exists_lift (φ := φ) hTi
  have hperm : ∀ i, Function.Periodic (readNormal φ T N (Sum.inl i)) 1 := fun i t => by
    have hband : T.1.band (Sum.inl i) (t + 1) = T.1.band (Sum.inl i) t :=
      T.1.isFramedLinkBand.periodic i t
    have hcurve : T.1.curve (Sum.inl i) (t + 1) = T.1.curve (Sum.inl i) t :=
      congrArg Bundle.TotalSpace.proj hband
    have key : ∀ (b b' : TangentBundle (𝓡 3) M), b = b' →
        ((b.2 : EuclideanSpace ℝ (Fin 3)) = (b'.2 : EuclideanSpace ℝ (Fin 3))) :=
      fun b b' hb => by rw [hb]
    have ht : t ∈ T.1.domain (Sum.inl i) := mem_univ t
    have ht1 : t + 1 ∈ T.1.domain (Sum.inl i) := mem_univ _
    rw [readNormal, readNormal, ← L₀.deriv_strand hTi _ ht1, ← L₀.deriv_strand hTi _ ht,
      L₀.periodic_deriv_strand i t, hcurve, key _ _ hband, hper i t]
  have hext : ∀ e, ∃ m : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ m ∧
      (e.isLeft = true → Function.Periodic m 1) ∧ EqOn m (readNormal φ T N e) (T.1.domain e) := by
    intro e
    have hs := hsm e
    rcases e with i | i
    · exact ⟨_, contDiffOn_univ.1 hs, fun _ => hperm i, fun _ _ => rfl⟩
    · obtain ⟨m, hm, hmeq⟩ := Canon.exists_contDiff_eqOn_Icc zero_lt_one hs
      exact ⟨m, hm, fun h => by simp at h, hmeq⟩
  choose m hm hmper hmeq using hext
  have hcomb : ∀ e, ∀ t ∈ T.1.domain e, ∃ b > (0 : ℝ), ∃ c : ℝ,
      φ.pull (T.1.curve e t) (N e t) = b • m e t + c • deriv (L₀.strand e) t ∧
      det3 (deriv (L₀.strand e) t) (φ.pull (T.1.curve e t) (T.1.band e t).2) (m e t) = 1 := by
    intro e t ht
    have hp := det3_pull_pos (φ := φ) hTi e ht (hpos e t ht)
    obtain ⟨b, hb, c, hbc⟩ := RibbonGraphB.exists_combination_unitNormal hp
    refine ⟨b, hb, c, ?_, ?_⟩
    · rw [hmeq e ht, L₀.deriv_strand hTi e ht]
      exact hbc
    · rw [hmeq e ht, L₀.deriv_strand hTi e ht]
      exact RibbonGraphB.det3_unitNormal hp
  let L : Lift φ T := { L₀ with
    framing := m
    framing_contDiff := hm
    periodic := fun i => ⟨(L₀.periodic i).1, hmper _ rfl⟩
    positive := fun e t ht => by
      obtain ⟨-, -, -, -, h⟩ := hcomb e t ht
      rw [h]
      exact one_pos }
  refine ⟨(L.drawing hT).graph, L.isPictureOf hT, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨r, s, hs, a, ha, b, hb, c, hzr⟩ := (L.drawing hT).mem_strands_graph_iff.1 hz
    set e := (ribbonIndex T).symm r with he
    have hs' : s ∈ T.1.domain e := Icc_subset_domain e hs
    have hx : T.1.curve e s ∈ φ.image := hTi (curve_mem_image e hs')
    obtain ⟨b₀, hb₀, c₀, heq, -⟩ := hcomb e s hs'
    refine ⟨e, s, hs', a, ha, b / b₀, div_pos hb hb₀, c - b / b₀ * c₀, ?_⟩
    rw [hzr]
    refine RibbonGraphB.sigma_tangent_ext (L.curve_eq_chart hTi e hs')
      (Prod.ext ?_ (Prod.ext ?_ rfl))
    · show φ.push (L.strand e s) ((a * outward true) • deriv (L.strand e) s) = a • T.1.velocity e s
      rw [L.deriv_strand hTi e hs', L.strand_eq e s hs', RibbonGraphB.outward,
        if_pos rfl, mul_one, map_smul, φ.push_pull hx]
    · show φ.push (L.strand e s) (b • m e s + c • deriv (L.strand e) s) =
        (b / b₀) • N e s + (c - b / b₀ * c₀) • T.1.velocity e s
      rw [← φ.push_pull hx ((b / b₀) • N e s + (c - b / b₀ * c₀) • T.1.velocity e s),
        map_add (φ.pull _), map_smul (φ.pull _), map_smul (φ.pull _), heq,
        ← L.deriv_strand hTi e hs', L.strand_eq e s hs']
      congr 1
      show b • m e s + c • deriv (L₀.strand e) s =
        (b / b₀) • (b₀ • m e s + c₀ • deriv (L₀.strand e) s) +
          (c - b / b₀ * c₀) • deriv (L₀.strand e) s
      rw [smul_add, smul_smul, smul_smul, div_mul_cancel₀ _ hb₀.ne']
      module
  · rintro ⟨e, t, ht, a, ha, b, hb, c, rfl⟩
    obtain ⟨b₀, hb₀, c₀, heq, -⟩ := hcomb e t ht
    obtain ⟨s, hs, -, hst, hdst, hfst⟩ := L.exists_mem_Icc e ht
    have he : (ribbonIndex T).symm (ribbonIndex T e) = e := (ribbonIndex T).symm_apply_apply e
    have hx : T.1.curve e t ∈ φ.image := hTi (curve_mem_image e ht)
    refine (L.drawing hT).mem_strands_graph_iff.2 ⟨ribbonIndex T e, s, hs, a, ha, b * b₀,
      mul_pos hb hb₀, b * c₀ + c, ?_⟩
    refine RibbonGraphB.sigma_tangent_ext (show T.1.curve e t =
      φ.chart (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s) by
        rw [he, ← hst, L.curve_eq_chart hTi e ht]) ?_
    show (_, _, _) = (φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((a * outward true) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((b * b₀) • L.framing ((ribbonIndex T).symm (ribbonIndex T e)) s +
          (b * c₀ + c) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      T.1.strandColour ((ribbonIndex T).symm (ribbonIndex T e)))
    rw [he, ← hst, ← hdst, ← hfst, RibbonGraphB.outward, if_pos rfl, mul_one]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · show a • T.1.velocity e t = φ.push (L.strand e t) (a • deriv (L.strand e) t)
      rw [L.deriv_strand hTi e ht, L.strand_eq e t ht, map_smul, φ.push_pull hx]
    · show (b • N e t + c • T.1.velocity e t : EuclideanSpace ℝ (Fin 3)) =
        φ.push (L.strand e t) ((b * b₀) • m e t + (b * c₀ + c) • deriv (L.strand e) t)
      rw [← φ.push_pull hx (b • N e t + c • T.1.velocity e t), map_add (φ.pull _),
        map_smul (φ.pull _), map_smul (φ.pull _), heq, ← L.deriv_strand hTi e ht,
        L.strand_eq e t ht]
      congr 1
      show b • (b₀ • m e t + c₀ • deriv (L₀.strand e) t) + c • deriv (L₀.strand e) t =
        (b * b₀) • m e t + (b * c₀ + c) • deriv (L₀.strand e) t
      module

end RibbonSkein.OtherBridge
