/-
A collar of a boundary edge of a punctured bordered surface.
-/
import Canon.Bridge.Proofs.Skein.Marked.Sweep.PeriodicCover
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold.SurfaceCollar
import Canon.Skein.Bigon
import Canon.Surface.PuncturedBordered
import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Collars of boundary edges

Every boundary edge of a punctured bordered surface has a collar: a closed embedding of the strip
`[0, 1] × ℝ` which is open on `x < 1`, preserves the orientation, meets the boundary there in
`x = 0` alone and carries `x = 0` onto the edge.  In the compact surface `K ⊇ K ∖ P` the edge is
an open arc of a circle of `∂K` between two points of `P`; the strip goes onto the part of a
collar of `∂K` over this arc whose depth tends to zero at the two ends.

## Main statements

* `Skein.exists_edgeCollar`: the collar.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.EdgeCollar

/-- A closed periodic set of the line leaves a gap of length at most `1` round every point
outside it. -/
theorem exists_gap {A : Set ℝ} (hA : IsClosed A) (hne : A.Nonempty)
    (hper : ∀ s ∈ A, ∀ n : ℤ, s + n ∈ A) {s₀ : ℝ} (hs₀ : s₀ ∉ A) :
    ∃ a b, a < s₀ ∧ s₀ < b ∧ b ≤ a + 1 ∧ a ∈ A ∧ b ∈ A ∧ ∀ s ∈ Ioo a b, s ∉ A := by
  obtain ⟨p, hp⟩ := hne
  have hlo : (A ∩ Iic s₀).Nonempty := ⟨p + ((⌊s₀ - p⌋ : ℤ) : ℝ), hper p hp _,
    mem_Iic.2 (by linarith [Int.floor_le (s₀ - p)])⟩
  have hhi : (A ∩ Ici s₀).Nonempty := ⟨p + ((⌈s₀ - p⌉ : ℤ) : ℝ), hper p hp _,
    mem_Ici.2 (by linarith [Int.le_ceil (s₀ - p)])⟩
  have hbdd : BddAbove (A ∩ Iic s₀) := ⟨s₀, fun _ h => h.2⟩
  have hbdd' : BddBelow (A ∩ Ici s₀) := ⟨s₀, fun _ h => h.2⟩
  have ha := (hA.inter isClosed_Iic).csSup_mem hlo hbdd
  have hb := (hA.inter isClosed_Ici).csInf_mem hhi hbdd'
  set a := sSup (A ∩ Iic s₀) with ha'
  set b := sInf (A ∩ Ici s₀) with hb'
  have has : a < s₀ := lt_of_le_of_ne ha.2 fun h => hs₀ (h ▸ ha.1)
  refine ⟨a, b, has, lt_of_le_of_ne hb.2 fun h => hs₀ (h ▸ hb.1), ?_, ha.1, hb.1, ?_⟩
  · have ha1 : a + ((1 : ℤ) : ℝ) ∈ A := hper a ha.1 1
    rw [Int.cast_one] at ha1
    refine csInf_le hbdd' ⟨ha1, mem_Ici.2 ?_⟩
    by_contra h
    have := le_csSup hbdd ⟨ha1, mem_Iic.2 (not_le.1 h).le⟩
    linarith
  · intro s hs hsA
    rcases le_total s s₀ with h | h
    · exact absurd (le_csSup hbdd ⟨hsA, h⟩) (not_le.2 hs.1)
    · exact absurd (csInf_le hbdd' ⟨hsA, h⟩) (not_le.2 hs.2)

/-- Turning the strip upside down reverses its orientation. -/
theorem preserves_neg_reflect : Bigon.orientation.Preserves (-Bigon.orientation)
    (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) (fun y : ℝ => -y)) := fun z => by
  have h := Manifold.Orientation.PreservesAt.prodMap (o₂ := Manifold3.realLine)
    (o₂' := -Manifold3.realLine)
    (Manifold.Orientation.preservesAt_id (Manifold.Orientation.icc 0 1) z.1)
    (Manifold.Orientation.preservesAt_neg_ofModel_of_hasDerivAt_neg (hasDerivAt_neg z.2)
      neg_one_lt_zero _)
    mdifferentiableAt_id (hasDerivAt_neg z.2).differentiableAt.mdifferentiableAt (p := z)
  rw [Manifold.Orientation.prod_neg] at h
  exact h

/-- The map of the strip into the half line times the line which puts `(x, y)` at depth
`ε x u (1 - u)` over the point `a + (b - a) u`, where `u` is the sigmoid of `y`. -/
def stripMap (a b ε : ℝ) (z : Icc (0 : ℝ) 1 × ℝ) : EuclideanHalfSpace 1 × ℝ :=
  (Manifold.halfLineMk (ε * z.1 * (Real.sigmoid z.2 * (1 - Real.sigmoid z.2))),
    a + (b - a) * Real.sigmoid z.2)

/-- The weight `u (1 - u)` of the depth is positive. -/
theorem weight_pos (y : ℝ) : 0 < Real.sigmoid y * (1 - Real.sigmoid y) :=
  mul_pos (Real.sigmoid_pos y) (sub_pos.2 (Real.sigmoid_lt_one y))

/-- The depth of a point of the strip. -/
theorem halfLineCoord_stripMap {a b ε : ℝ} (hε : 0 ≤ ε) (z : Icc (0 : ℝ) 1 × ℝ) :
    Manifold.halfLineCoord (stripMap a b ε z).1 =
      ε * z.1 * (Real.sigmoid z.2 * (1 - Real.sigmoid z.2)) :=
  Manifold.halfLineCoord_mk_of_nonneg
    (mul_nonneg (mul_nonneg hε z.1.2.1) (weight_pos z.2).le)

/-- The map of the strip is injective. -/
theorem injective_stripMap {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    Injective (stripMap a b ε) := by
  intro z z' h
  have h2 : Real.sigmoid z.2 = Real.sigmoid z'.2 :=
    mul_left_cancel₀ (sub_pos.2 hab).ne' (add_left_cancel (congrArg Prod.snd h))
  have h1 := congrArg (fun q : EuclideanHalfSpace 1 × ℝ => Manifold.halfLineCoord q.1) h
  simp only [halfLineCoord_stripMap hε.le, h2] at h1
  exact Prod.ext (Subtype.ext (mul_left_cancel₀ hε.ne'
    (mul_right_cancel₀ (weight_pos z'.2).ne' h1))) (Real.sigmoid_inj.1 h2)

/-- The image of the part `x < 1` of the strip. -/
theorem image_stripMap_lt_one {a b ε : ℝ} (hab : a < b) (hε : 0 < ε) :
    stripMap a b ε '' {z | (z.1 : ℝ) < 1} = {q | a < q.2 ∧ q.2 < b ∧
      Manifold.halfLineCoord q.1 < ε * ((q.2 - a) * (b - q.2)) / (b - a) ^ 2} := by
  have hba := sub_pos.2 hab
  have hfrac : ∀ u : ℝ, (a + (b - a) * u - a) * (b - (a + (b - a) * u)) / (b - a) ^ 2 =
      u * (1 - u) := fun u => by
    field_simp
    ring
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h0 := Real.sigmoid_pos z.2
    have h1 := Real.sigmoid_lt_one z.2
    refine ⟨?_, ?_, ?_⟩
    · show a < a + (b - a) * Real.sigmoid z.2
      nlinarith
    · show a + (b - a) * Real.sigmoid z.2 < b
      nlinarith
    · rw [halfLineCoord_stripMap hε.le, mul_div_assoc]
      show _ < ε * ((a + (b - a) * Real.sigmoid z.2 - a) *
        (b - (a + (b - a) * Real.sigmoid z.2)) / (b - a) ^ 2)
      rw [hfrac, mul_assoc]
      exact mul_lt_mul_of_pos_left
        (mul_lt_of_lt_one_left (weight_pos z.2) hz) hε
  · rintro ⟨hqa, hqb, hq⟩
    obtain ⟨y, hy⟩ : (q.2 - a) / (b - a) ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos (sub_pos.2 hqa) hba, (div_lt_one hba).2 (by linarith)⟩
    have hq2 : a + (b - a) * Real.sigmoid y = q.2 := by
      rw [hy]
      field_simp
      ring
    have hw : ε * ((q.2 - a) * (b - q.2)) / (b - a) ^ 2 =
        ε * (Real.sigmoid y * (1 - Real.sigmoid y)) := by
      rw [← hfrac, ← hq2, mul_div_assoc]
    rw [hw] at hq
    have hpos := mul_pos hε (weight_pos y)
    set x := Manifold.halfLineCoord q.1 / (ε * (Real.sigmoid y * (1 - Real.sigmoid y))) with hx
    have hx1 : x < 1 := (div_lt_one hpos).2 hq
    refine ⟨(⟨x, div_nonneg (Manifold.halfLineCoord_nonneg _) hpos.le, hx1.le⟩, y), hx1,
      Prod.ext (Manifold.halfLine_ext ?_) hq2⟩
    refine (halfLineCoord_stripMap hε.le _).trans ?_
    show ε * x * (Real.sigmoid y * (1 - Real.sigmoid y)) = _
    rw [hx, mul_right_comm, mul_div_cancel₀ _ hpos.ne']

/-- The map of the strip is smooth. -/
theorem contMDiff_stripMap {a b ε : ℝ} (hε : 0 ≤ ε) :
    ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (stripMap a b ε) := by
  have hs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun z : Icc (0 : ℝ) 1 × ℝ => Real.sigmoid z.2 :=
    (contDiff_sigmoid.of_le le_top).contMDiff.comp contMDiff_snd
  have hx : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  refine ContMDiff.prodMk ?_ ?_
  · exact Manifold.contMDiff_halfLineMk_comp
      ((contMDiff_const.mul hx).mul (hs.mul (contMDiff_const.sub hs)))
      fun z => mul_nonneg (mul_nonneg hε z.1.2.1) (weight_pos z.2).le
  · exact contMDiff_const.add (contMDiff_const.mul hs)

/-- The differential of the map of the strip is bijective. -/
theorem bijective_mfderiv_stripMap {a b ε : ℝ} (hab : a < b) (hε : 0 < ε)
    (z : Icc (0 : ℝ) 1 × ℝ) :
    Bijective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripMap a b ε) z) := by
  set φ : ℝ × ℝ → ℝ × ℝ := fun p =>
    (ε * p.1 * (Real.sigmoid p.2 * (1 - Real.sigmoid p.2)), a + (b - a) * Real.sigmoid p.2)
    with hφdef
  set ι : Icc (0 : ℝ) 1 × ℝ → ℝ × ℝ := Prod.map Subtype.val id with hιdef
  set q : EuclideanHalfSpace 1 × ℝ → ℝ × ℝ := Prod.map Manifold.halfLineCoord id with hqdef
  have hcomp : q ∘ stripMap a b ε = φ ∘ ι :=
    funext fun w => Prod.ext (halfLineCoord_stripMap (a := a) (b := b) hε.le w) rfl
  -- the differential of the plane map
  have hs : HasDerivAt Real.sigmoid (Real.sigmoid z.2 * (1 - Real.sigmoid z.2)) z.2 :=
    Real.hasDerivAt_sigmoid z.2
  have hs' : HasFDerivAt (fun p : ℝ × ℝ => Real.sigmoid p.2)
      ((Real.sigmoid z.2 * (1 - Real.sigmoid z.2)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ι z) :=
    HasDerivAt.comp_hasFDerivAt (h₂ := Real.sigmoid) (f := Prod.snd) (ι z) hs hasFDerivAt_snd
  have hd := ((hasFDerivAt_fst.const_mul ε).mul (hs'.mul (hs'.const_sub 1))).prodMk
    ((hs'.const_mul (b - a)).const_add a)
  have hφinj : Injective (fderiv ℝ φ (ι z)) := by
    have hd' : HasFDerivAt φ _ (ι z) := hd
    rw [hd'.fderiv]
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h2 : v.2 = 0 := by
      have := congrArg Prod.snd hv
      simpa [(sub_pos.2 hab).ne', (weight_pos z.2).ne', (Real.sigmoid_pos z.2).ne',
        (sub_pos.2 (Real.sigmoid_lt_one z.2)).ne'] using this
    have h1 := congrArg Prod.fst hv
    simp [hιdef, h2, hε.ne', (Real.sigmoid_pos z.2).ne',
      (sub_pos.2 (Real.sigmoid_lt_one z.2)).ne'] at h1
    exact Prod.ext h1 h2
  -- the chain rule
  have hΦd := (contMDiff_stripMap (a := a) (b := b) hε.le z).mdifferentiableAt (by simp)
  have hval : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) z.1 :=
    (contMDiff_subtypeVal_Icc (n := 1) _).mdifferentiableAt one_ne_zero
  have hqd : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q
      (stripMap a b ε z) :=
    ((Manifold.contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero).prodMap
      mdifferentiableAt_id
  have hιd : MDifferentiableAt ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ι z :=
    hval.prodMap mdifferentiableAt_id
  have hφd : MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ (ι z) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hd.differentiableAt.mdifferentiableAt
  have hι : Injective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ι z) := by
    rw [hιdef, mfderiv_prodMap hval mdifferentiableAt_id]
    exact (Manifold.injective_mfderiv_subtypeVal_Icc z.1).prodMap (by
      rw [mfderiv_id]
      exact fun v w h => h)
  have hφ' : Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ (ι z)) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    exact hφinj
  have hinj : Injective
      (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripMap a b ε) z) := by
    intro v w h
    have h1 := congrArg (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q
      (stripMap a b ε z)) h
    have hL : ∀ u, mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) q (stripMap a b ε z)
        (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripMap a b ε) z u) =
        mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) φ (ι z)
          (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ι z u) := fun u => by
      rw [← mfderiv_comp_apply z hqd hΦd u, ← mfderiv_comp_apply z hφd hιd u, hcomp]
    rw [hL, hL] at h1
    exact hι (hφ' h1)
  let D : EuclideanSpace ℝ (Fin 1) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (stripMap a b ε) z
  exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (D : EuclideanSpace ℝ (Fin 1) × ℝ →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 1) × ℝ))).1 hinj⟩

/-- **The collar in the compact surface.**  At a point of the boundary outside a finite set `P`
which meets every boundary component there is a map of the strip into the compact surface minus
`P` with all properties of a collar, whose images of closed sets are closed outside `P`. -/
theorem exists_collarMap {K : Type} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    [ChartedSpace (EuclideanHalfSpace 2) K] [IsManifold (𝓡∂ 2) ∞ K]
    (oK : Manifold.Orientation (𝓡∂ 2) K) {P : Set K} (hP : P.Finite) {y₀ : K}
    (hy₀ : y₀ ∈ (𝓡∂ 2).boundary K) (hy₀P : y₀ ∉ P)
    (hmeet : (connectedComponentIn ((𝓡∂ 2).boundary K) y₀ ∩ P).Nonempty) :
    ∃ F : Icc (0 : ℝ) 1 × ℝ → K, ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ F ∧
      Injective F ∧ (∀ z, F z ∉ P) ∧ Bigon.orientation.Preserves oK F ∧
      IsOpen (F '' {z | (z.1 : ℝ) < 1}) ∧
      (∀ z, F z ∈ (𝓡∂ 2).boundary K ↔ (z.1 : ℝ) = 0) ∧
      (∀ C, IsClosed C → ∃ C' : Set K, IsClosed C' ∧ F '' C = C' \ P) ∧
      y₀ ∈ F '' {z | (z.1 : ℝ) = 0} := by
  let : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary K) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 K
  have : IsManifold (𝓡 1) ∞ ((𝓡∂ 2).boundary K) :=
    Manifold.BoundaryChart.isManifold_boundary 2 K
  have : CompactSpace ((𝓡∂ 2).boundary K) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨c, hc, hcinj, hc0, hcint, -⟩ := Manifold.exists_collar_boundary (F := K)
  obtain ⟨g, hg, hgr, hgeq⟩ := MarkedBridge.exists_periodicCover_component
    (M := (𝓡∂ 2).boundary K) ⟨y₀, hy₀⟩
  obtain ⟨s₀, hs₀⟩ : (⟨y₀, hy₀⟩ : (𝓡∂ 2).boundary K) ∈ range g := hgr ▸ mem_connectedComponent
  have hgc : Continuous g := hg.contMDiff.continuous
  -- the arc
  obtain ⟨a, b, has, hsb, hab1, haA, hbA, hgap⟩ := exists_gap (A := {s | (g s : K) ∈ P})
    (hP.isClosed.preimage (continuous_subtype_val.comp hgc)) (by
      obtain ⟨p, hpC, hpP⟩ := hmeet
      rw [connectedComponentIn_eq_image hy₀, ← hgr] at hpC
      obtain ⟨_, ⟨s, rfl⟩, rfl⟩ := hpC
      exact ⟨s, hpP⟩)
    (fun s hs n => by
      rw [mem_ofPred_eq, ← (hgeq s (s + n)).2 ⟨n, rfl⟩]
      exact hs)
    (s₀ := s₀) (by rw [mem_ofPred_eq, hs₀]; exact hy₀P)
  have hab : a < b := has.trans hsb
  -- the depth
  obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary K,
      c p ∈ P → 0 < Manifold.halfLineCoord p.1 → ε < Manifold.halfLineCoord p.1 := by
    set Z : Set ℝ := (fun p : EuclideanHalfSpace 1 × (𝓡∂ 2).boundary K =>
      Manifold.halfLineCoord p.1) '' (c ⁻¹' P) ∩ Ioi 0 with hZ
    have hZf : Z.Finite := ((hP.preimage hcinj.injOn).image _).inter_of_left _
    obtain ⟨δ, hδ, hδZ⟩ := Metric.isOpen_iff.1 hZf.isClosed.isOpen_compl 0 fun h =>
      lt_irrefl (0 : ℝ) h.2
    refine ⟨δ / 2, by linarith, fun p hp h0 => ?_⟩
    by_contra h
    exact hδZ (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos h0]; linarith)
      ⟨⟨p, hp, rfl⟩, h0⟩
  set Q : EuclideanHalfSpace 1 × ℝ → K := c ∘ Prod.map id g with hQ
  have hQd : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ Q := fun q =>
    (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).isLocalDiffeomorph q.1).prodMap
      (hg q.2)).comp _ _ (hc _)
  set F₀ : Icc (0 : ℝ) 1 × ℝ → K := Q ∘ stripMap a b ε with hF₀def
  have hF₀s : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ F₀ :=
    hQd.contMDiff.comp (contMDiff_stripMap hε.le)
  have hbij : ∀ z, Bijective (mfderiv ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) F₀ z) := fun z => by
    rw [hF₀def, mfderiv_comp z ((hQd _).mdifferentiableAt hn)
      ((contMDiff_stripMap hε.le z).mdifferentiableAt hn)]
    exact ((hQd _).mfderivToContinuousLinearEquiv hn).bijective.comp
      (bijective_mfderiv_stripMap hab hε z)
  have hscale : ∀ z : Icc (0 : ℝ) 1 × ℝ, Manifold.halfLineCoord (stripMap a b ε z).1 ≤ ε := by
    intro z
    rw [halfLineCoord_stripMap hε.le]
    have h0 := Real.sigmoid_pos z.2
    have h1 := Real.sigmoid_lt_one z.2
    calc ε * z.1 * (Real.sigmoid z.2 * (1 - Real.sigmoid z.2)) ≤ ε * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left z.1.2.2 hε.le)
            (mul_le_one₀ h1.le (by linarith) (by linarith)) (weight_pos z.2).le
            (by linarith)
      _ = ε := by ring
  have hmid : ∀ z : Icc (0 : ℝ) 1 × ℝ, (stripMap a b ε z).2 ∈ Ioo a b := by
    intro z
    have h0 := Real.sigmoid_pos z.2
    have h1 := Real.sigmoid_lt_one z.2
    have hba := sub_pos.2 hab
    show a + (b - a) * Real.sigmoid z.2 ∈ Ioo a b
    constructor <;> nlinarith
  have hbottom : ∀ (q : EuclideanHalfSpace 1 × ℝ),
      Manifold.halfLineCoord q.1 = 0 → Q q = g q.2 := by
    intro q hq
    have h : q.1 = Manifold.halfLineMk 0 :=
      Manifold.halfLine_ext (hq.trans (Manifold.halfLineCoord_mk_of_nonneg le_rfl).symm)
    show c (q.1, g q.2) = _
    rw [h, hc0]
  have hzero : ∀ z : Icc (0 : ℝ) 1 × ℝ,
      Manifold.halfLineCoord (stripMap a b ε z).1 = 0 ↔ (z.1 : ℝ) = 0 := by
    intro z
    rw [halfLineCoord_stripMap hε.le]
    simp [hε.ne', (weight_pos z.2).ne']
  have hbd₀ : ∀ z, F₀ z ∈ (𝓡∂ 2).boundary K ↔ (z.1 : ℝ) = 0 := by
    intro z
    rw [← hzero z]
    constructor
    · intro hb
      by_contra h
      exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
        (hcint _ _ (lt_of_le_of_ne (Manifold.halfLineCoord_nonneg _) (Ne.symm h))) hb
    · intro h
      rw [hF₀def, comp_apply, hbottom _ h]
      exact (g _).2
  have hF₀P : ∀ z, F₀ z ∉ P := by
    intro z hz
    rcases (Manifold.halfLineCoord_nonneg (stripMap a b ε z).1).eq_or_lt with h | h
    · rw [hF₀def, comp_apply, hbottom _ h.symm] at hz
      exact hgap _ (hmid z) hz
    · exact absurd (hscale z) (not_le.2 (hεP _ hz h))
  have hF₀i : Injective F₀ := by
    intro z z' h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hcinj h)
    obtain ⟨n, hn'⟩ := (hgeq _ _).1 h2
    have hz := hmid z
    have hz' := hmid z'
    change (stripMap a b ε z').2 = (stripMap a b ε z).2 + n at hn'
    have hn0 : n = 0 := by
      have hl : ((-1 : ℤ) : ℝ) < n := by push_cast; linarith [hz.1, hz.2, hz'.1, hz'.2]
      have hu : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith [hz.1, hz.2, hz'.1, hz'.2]
      have := Int.cast_lt.1 hl
      have := Int.cast_lt.1 hu
      omega
    subst hn0
    exact injective_stripMap hab hε (Prod.ext h1 (by simpa using hn'.symm))
  have hopen₀ : IsOpen (F₀ '' {z | (z.1 : ℝ) < 1}) := by
    rw [hF₀def, image_comp, image_stripMap_lt_one hab hε]
    refine hQd.isOpenMap _ ?_
    exact (isOpen_lt continuous_const continuous_snd).inter
      ((isOpen_lt continuous_snd continuous_const).inter
        (isOpen_lt (Manifold.continuous_halfLineCoord.comp continuous_fst) (by fun_prop)))
  -- the orientation
  obtain ⟨R, hRc, hRR, hR1, hRs, hpres⟩ : ∃ R : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ,
      Continuous R ∧ (∀ z, R (R z) = z) ∧ (∀ z, (R z).1 = z.1) ∧
      ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ R ∧
      Bigon.orientation.Preserves oK (F₀ ∘ R) := by
    have : PreconnectedSpace (Icc (0 : ℝ) 1) :=
      Subtype.preconnectedSpace isPreconnected_Icc
    have hF1 : ContMDiffOn ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) 1 F₀ univ :=
      (hF₀s.of_le (by simp)).contMDiffOn
    set z₀ : Icc (0 : ℝ) 1 × ℝ := (⟨0, le_rfl, zero_le_one⟩, 0) with hz₀
    rcases Manifold.Orientation.preservesAt_or_neg Bigon.orientation oK (hbij z₀) with h | h
    · exact ⟨id, continuous_id, fun _ => rfl, fun _ => rfl, contMDiff_id, fun z =>
        Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
          isPreconnected_univ hF1 (fun y _ => hbij y) (mem_univ z₀) h (mem_univ z)⟩
    · have hall : Bigon.orientation.Preserves (-oK) F₀ := fun z =>
        Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected isOpen_univ
          isPreconnected_univ hF1 (fun y _ => hbij y) (mem_univ z₀) h (mem_univ z)
      have hall' : (-Bigon.orientation).Preserves oK F₀ := fun z => (hall z).of_neg_right
      have hRs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
          (Prod.map (id : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) fun y : ℝ => -y) :=
        contMDiff_id.prodMap contDiff_neg.contMDiff
      exact ⟨_, hRs.continuous, fun z => Prod.ext rfl (neg_neg z.2), fun _ => rfl, hRs,
        fun z => (hall' _).comp (preserves_neg_reflect z)
          ((hF₀s _).mdifferentiableAt hn) ((hRs z).mdifferentiableAt hn)⟩
  have himage : ∀ p : ℝ → Prop, R '' {z | p (z.1 : ℝ)} = {z | p (z.1 : ℝ)} := by
    intro p
    ext z
    refine ⟨?_, fun h => ⟨R z, ?_, hRR z⟩⟩
    · rintro ⟨w, hw, rfl⟩
      rw [mem_ofPred_eq, hR1]
      exact hw
    · rw [mem_ofPred_eq, hR1]
      exact h
  refine ⟨F₀ ∘ R, hF₀s.comp hRs,
    hF₀i.comp (LeftInverse.injective hRR), fun z => hF₀P _, hpres, ?_, fun z => ?_,
    fun C hC => ?_, ?_⟩
  · rw [image_comp, himage fun x => x < 1]
    exact hopen₀
  · rw [comp_apply, hbd₀, hR1]
  · set Ψ : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → K := fun w =>
      Q (Manifold.halfLineMk (ε * w.1 * ((w.2 : ℝ) * (1 - w.2))), a + (b - a) * w.2) with hΨdef
    have hΨc : Continuous Ψ :=
      hQd.contMDiff.continuous.comp
        ((Manifold.continuous_halfLineMk.comp (by fun_prop)).prodMk (by fun_prop))
    set ι : Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 := fun z =>
      (z.1, ⟨Real.sigmoid z.2, (Real.sigmoid_pos _).le, (Real.sigmoid_lt_one _).le⟩) with hιdef
    have hΨι : Ψ ∘ ι = F₀ := rfl
    have hι : Topology.IsInducing ι := by
      have hs : Topology.IsEmbedding Real.sigmoid :=
        Real.sigmoid_strictMono.isEmbedding_of_ordConnected
          (by rw [Real.range_sigmoid]; exact ordConnected_Ioo)
      have hu : Topology.IsInducing fun y : ℝ => (⟨Real.sigmoid y, (Real.sigmoid_pos _).le,
          (Real.sigmoid_lt_one _).le⟩ : Icc (0 : ℝ) 1) :=
        Topology.IsInducing.of_comp (hs.continuous.subtype_mk _) continuous_subtype_val
          hs.isInducing
      exact Topology.IsInducing.id.prodMap hu
    have hC₀ : IsClosed (R '' C) := by
      rw [image_eq_preimage_of_inverse hRR hRR]
      exact hC.preimage hRc
    refine ⟨Ψ '' closure (ι '' (R '' C)),
      (isClosed_closure.isCompact.image hΨc).isClosed, ?_⟩
    rw [image_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨ι z, subset_closure (mem_image_of_mem ι hz), congrFun hΨι z⟩, hF₀P z⟩
    · rintro _ ⟨⟨w, hw, rfl⟩, hwP⟩
      have hw2 : (w.2 : ℝ) ∈ Ioo 0 1 := by
        refine ⟨lt_of_le_of_ne w.2.2.1 fun h => hwP ?_, lt_of_le_of_ne w.2.2.2 fun h => hwP ?_⟩
        · rw [hΨdef]
          dsimp only
          rw [← h, hbottom _ (by simp [Manifold.halfLineCoord, Manifold.halfLineMk]), mul_zero,
            add_zero]
          exact haA
        · rw [hΨdef]
          dsimp only
          rw [h, hbottom _ (by simp [Manifold.halfLineCoord, Manifold.halfLineMk]), mul_one,
            add_sub_cancel]
          exact hbA
      rw [← Real.range_sigmoid] at hw2
      obtain ⟨y, hy⟩ := hw2
      have hwι : w = ι (w.1, y) := Prod.ext rfl (Subtype.ext hy.symm)
      refine ⟨(w.1, y), ?_, by rw [← hΨι, comp_apply, ← hwι]⟩
      rw [← hC₀.closure_eq, hι.closure_eq_preimage_closure_image, mem_preimage, ← hwι]
      exact hw
  · obtain ⟨y, hy⟩ : (s₀ - a) / (b - a) ∈ range Real.sigmoid := by
      rw [Real.range_sigmoid]
      exact ⟨div_pos (sub_pos.2 has) (sub_pos.2 hab),
        (div_lt_one (sub_pos.2 hab)).2 (by linarith)⟩
    rw [image_comp, himage fun x => x = 0]
    refine ⟨(⟨0, le_rfl, zero_le_one⟩, y), rfl, ?_⟩
    rw [hF₀def, comp_apply, hbottom _ ((hzero _).2 rfl)]
    show (g (a + (b - a) * Real.sigmoid y) : K) = y₀
    rw [hy, mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel, hs₀]

end Skein.EdgeCollar

namespace Skein

/-- **A collar of a boundary edge.**  At every boundary point of a punctured bordered surface
there is a closed embedding of the strip `[0, 1] × ℝ` which is open on `x < 1`, preserves the
orientation, meets the boundary there in `x = 0` alone and carries `x = 0` onto the boundary edge
of the point. -/
theorem exists_edgeCollar {V : Type} [TopologicalSpace V]
    [ChartedSpace (EuclideanHalfSpace 2) V] [IsManifold (𝓡∂ 2) ∞ V]
    {o : Manifold.Orientation (𝓡∂ 2) V} (hV : Surface.IsPuncturedBordered o) {x₀ : V}
    (hx₀ : x₀ ∈ (𝓡∂ 2).boundary V) :
    ∃ κ : Icc (0 : ℝ) 1 × ℝ → V, ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ ∧
      Injective κ ∧ IsClosedMap κ ∧ IsOpen (κ '' {z | (z.1 : ℝ) < 1}) ∧
      Bigon.orientation.Preserves o κ ∧
      (∀ z, (z.1 : ℝ) < 1 → (κ z ∈ (𝓡∂ 2).boundary V ↔ (z.1 : ℝ) = 0)) ∧
      κ '' {z | (z.1 : ℝ) = 0} = connectedComponentIn ((𝓡∂ 2).boundary V) x₀ := by
  obtain ⟨K, tK, cK, mK, oK, P, U, e, hK, hK2, hP, -, hb, hU, ho⟩ := hV
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set j : V → K := fun x => (e x : K) with hj
  have hjd : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j := fun x =>
    (e.isLocalDiffeomorph x).comp (𝓡∂ 2) K (Manifold.isLocalDiffeomorph_subtype_val U (e x))
  have hjinj : Injective j := Subtype.val_injective.comp e.injective
  have hjP : ∀ x, j x ∉ P := fun x h => (hU.subset (e x).2) h
  have hjb : ∀ x, x ∈ (𝓡∂ 2).boundary V ↔ j x ∈ (𝓡∂ 2).boundary K :=
    fun x => (hjd x).isBoundaryPoint_iff hn
  obtain ⟨F, hFs, hFi, hFP, hFo, hFopen, hFb, hFc, hF0⟩ :=
    EdgeCollar.exists_collarMap oK hP ((hjb x₀).1 hx₀) (hjP x₀) (hb _ ((hjb x₀).1 hx₀))
  have hFU : ∀ z, F z ∈ U := fun z => hU.superset (hFP z)
  set κ : Icc (0 : ℝ) 1 × ℝ → V := fun z => e.symm ⟨F z, hFU z⟩ with hκdef
  have hjκ : ∀ z, j (κ z) = F z := fun z => by simp [hj, hκdef]
  have himg : ∀ C : Set (Icc (0 : ℝ) 1 × ℝ), κ '' C = j ⁻¹' (F '' C) := fun C => by
    rw [show F = j ∘ κ from funext fun z => (hjκ z).symm, image_comp, hjinj.preimage_image]
  have hκs : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ κ :=
    e.symm.contMDiff.comp ((ContMDiff.subtypeVal_comp_iff U _).1 hFs)
  have hclosed : IsClosedMap κ := fun C hC => by
    obtain ⟨C', hC', hCC'⟩ := hFc C hC
    rw [himg, hCC', show j ⁻¹' (C' \ P) = j ⁻¹' C' from
      ext fun x => ⟨fun h => h.1, fun h => ⟨h, hjP x⟩⟩]
    exact hC'.preimage hjd.contMDiff.continuous
  have hopen : IsOpen (κ '' {z | (z.1 : ℝ) < 1}) := by
    rw [himg]
    exact hFopen.preimage hjd.contMDiff.continuous
  have hbd : ∀ z, κ z ∈ (𝓡∂ 2).boundary V ↔ (z.1 : ℝ) = 0 := fun z => by
    rw [hjb, hjκ, hFb]
  refine ⟨κ, hκs, fun z z' h => hFi (by rw [← hjκ, ← hjκ, h]), hclosed, hopen, fun z => ?_,
    fun z _ => hbd z, ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left (g := j) (ho (κ z)) ?_
      ((hjd _).mdifferentiableAt hn) ((hκs z).mdifferentiableAt hn)
    rw [show j ∘ κ = F from funext hjκ]
    exact hFo z
  set E : Set V := κ '' {z | (z.1 : ℝ) = 0} with hE
  have hE0 : IsPreconnected E := by
    have h : IsPreconnected {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} := by
      have h' : {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = 0} =
          range fun y : ℝ => ((⟨0, le_rfl, zero_le_one⟩ : Icc (0 : ℝ) 1), y) := by
        ext z
        exact ⟨fun h => ⟨z.2, Prod.ext (Subtype.ext h.symm) rfl⟩, by rintro ⟨y, rfl⟩; rfl⟩
      rw [h']
      exact isPreconnected_range (by fun_prop)
    exact h.image _ hκs.continuous.continuousOn
  have hx₀E : x₀ ∈ E := by
    rw [hE, himg]
    exact hF0
  refine Subset.antisymm (hE0.subset_connectedComponentIn hx₀E ?_) fun x hx => ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact (hbd z).2 hz
  have hEc : IsClosed E := hclosed _ (isClosed_eq (by fun_prop) continuous_const)
  have hOE : ∀ y ∈ (𝓡∂ 2).boundary V, y ∈ κ '' {z | (z.1 : ℝ) < 1} → y ∈ E := by
    rintro _ hy ⟨z, -, rfl⟩
    exact ⟨z, (hbd z).1 hy, rfl⟩
  by_contra hxE
  obtain ⟨y, hyC, hy1, hy2⟩ := (isPreconnected_connectedComponentIn
    (F := (𝓡∂ 2).boundary V) (x := x₀)) _ _ hopen hEc.isOpen_compl
    (fun y _ => (em (y ∈ E)).imp (fun ⟨z, hz, hzy⟩ =>
      ⟨z, by rw [mem_ofPred_eq, show (z.1 : ℝ) = 0 from hz]; exact one_pos, hzy⟩) id)
    ⟨x₀, mem_connectedComponentIn hx₀, by
      obtain ⟨z, hz, hzx⟩ := hx₀E
      exact ⟨z, by rw [mem_ofPred_eq, show (z.1 : ℝ) = 0 from hz]; exact one_pos, hzx⟩⟩
    ⟨x, hx, hxE⟩
  exact hy2 (hOE y (connectedComponentIn_subset _ _ hyC) hy1)

end Skein

end
