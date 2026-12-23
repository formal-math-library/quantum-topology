/-
Collar maps around one line of a collar.
-/
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.Leg.ChartTurn
import Canon.Lemmas.DefectTQFT.FRS.NormalForm.SeamFamily
import Canon.Lemmas.Manifold.BallChart

/-!
# Charts around a line of a collar

Around the line of a collar over a boundary point there are two collar maps over one arc of the
boundary with the lines of the collar: in the one the height is the depth, in the other, near the
boundary, a given equation of the boundary.  Both have one coordinate along the arc.

## Main definitions

* `DefectTQFT.FRS.IsCollarLineChart c d π h p γ Y C C₀ ε`: these charts.

## Main results

* `DefectTQFT.FRS.exists_isCollarLineChart`: they exist.
* `DefectTQFT.FRS.IsCollarLineChart.exists_boxTurn`: motions supported in a box around the line.
-/

open Set Filter Function Manifold
open scoped ContDiff Manifold Topology

noncomputable section

namespace DefectTQFT.FRS

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]

/-- Two collar maps over the arc `γ` around the line over `p`, of depths and of heights, with the
coordinate `Y` along the arc. -/
structure IsCollarLineChart (c : BoundaryCollar X) (d : X → ℝ) (π : X → X) (h : X → ℝ) (p : X)
    (γ : ℝ → c.base.carrier) (Y : X → ℝ) (C C₀ : EuclideanHalfSpace 1 × c.base.carrier → X)
    (ε : ℝ) : Prop where
  arc : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ
  arc_injective : Injective γ
  arc_zero : c.point 0 (γ 0) = p
  collar : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C
  collar_injective : Injective C
  collar_eq : ∀ q, halfLineCoord q.1 ≤ 1 → d (C q) = halfLineCoord q.1 ∧ π (C q) = c.point 0 q.2
  height : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C₀
  height_injective : Injective C₀
  pos : 0 < ε
  height_eq : ∀ q, halfLineCoord q.1 < ε → h (C₀ q) = halfLineCoord q.1 ∧ π (C₀ q) = c.point 0 q.2
  coord : ∀ x y, π x = c.point 0 (γ y) → Y x = y

/-- **Charts around a line exist.** -/
theorem exists_isCollarLineChart [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] [CompactSpace X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {d : X → ℝ} {π : X → X} (hd : IsCollar d π) {h : X → ℝ}
    (hh : IsBoundaryDefining h) {p : X} (hp : p ∈ (𝓡∂ 2).boundary X) :
    ∃ c γ Y C C₀ ε, IsCollarLineChart c d π h p γ Y C C₀ ε := by
  classical
  obtain ⟨c, -⟩ := BoundaryCollar.exists_avoiding o (isClosed_empty (X := X)) (empty_subset _)
  obtain ⟨m, hm⟩ := c.mem_boundary_iff.1 hp
  obtain ⟨C, hC, hCi, -, hCe, -⟩ := hd.exists_collarMap c (K := ∅) isClosed_empty (by simp)
  obtain ⟨C₀, ε, hε, hC₀, hC₀i, -, hC₀e⟩ := hd.exists_heightCollarMap hh c
  obtain ⟨i, hi, hii, hi0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 1)) m
  let L : ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  set γ : ℝ → c.base.carrier := i ∘ L
  have hγi : Injective γ := hii.comp L.injective
  refine ⟨c, γ, fun x => invFun (fun y => c.point 0 (γ y)) (π x), C, C₀, ε, fun y =>
    IsLocalDiffeomorphAt.comp _ _ (L.toDiffeomorph.isLocalDiffeomorph y) (hi _), hγi,
    by simp [γ, hi0, hm], hC, hCi, hCe, hC₀, hC₀i, hε, hC₀e, fun x y hx => ?_⟩
  show invFun (fun y => c.point 0 (γ y)) (π x) = y
  rw [hx]
  exact leftInverse_invFun (fun a b hab => hγi (c.point_injective le_rfl le_rfl hab).2) y

namespace IsCollarLineChart

variable {c : BoundaryCollar X} {d : X → ℝ} {π : X → X} {h : X → ℝ} {p : X}
  {γ : ℝ → c.base.carrier} {Y : X → ℝ} {C C₀ : EuclideanHalfSpace 1 × c.base.carrier → X} {ε : ℝ}
  (hL : IsCollarLineChart c d π h p γ Y C C₀ ε)
include hL

theorem coord_collar {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    d (C (halfLineMk u, γ y)) = u ∧ Y (C (halfLineMk u, γ y)) = y := by
  have e := halfLineCoord_mk_of_nonneg hu.1
  obtain ⟨h1, h2⟩ := hL.collar_eq (halfLineMk u, γ y) (by rw [e]; exact hu.2)
  exact ⟨h1.trans e, hL.coord _ _ h2⟩

theorem coord_height {v : ℝ} (hv : v ∈ Ico (0 : ℝ) ε) (y : ℝ) :
    h (C₀ (halfLineMk v, γ y)) = v ∧ Y (C₀ (halfLineMk v, γ y)) = y := by
  have e := halfLineCoord_mk_of_nonneg hv.1
  obtain ⟨h1, h2⟩ := hL.height_eq (halfLineMk v, γ y) (by rw [e]; exact hv.2)
  exact ⟨h1.trans e, hL.coord _ _ h2⟩

/-- A point of the line is that of its depth in the collar map. -/
theorem eq_of_proj (hd : IsCollar d π) {x : X} (hx : d x ≤ 1) (hπ : π x = p) :
    x = C (halfLineMk (d x), γ 0) := by
  have hx0 : 0 ≤ d x := hd.1.nonneg x
  obtain ⟨h1, h2⟩ := hL.collar_eq (halfLineMk (d x), γ 0)
    (by rw [halfLineCoord_mk_of_nonneg hx0]; exact hx)
  rw [halfLineCoord_mk_of_nonneg hx0] at h1
  exact hd.2.2.2.2.injOn (show d x ≤ 1 from hx) (show d (C _) ≤ 1 from h1.le.trans hx)
    (Prod.ext (hπ.trans (h2.trans hL.arc_zero).symm) h1.symm)

/-- The collar map over the arc. -/
theorem isLocalDiffeomorph_collarArc :
    IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (C ∘ Prod.map id γ) := fun z =>
  IsLocalDiffeomorphAt.comp _ _ (((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1)
    ∞).isLocalDiffeomorph.prodMap hL.arc) z) (hL.collar _)

/-- The coordinate along the arc is smooth around the line. -/
theorem coord_contMDiffOn :
    ∃ Ω : Set X, IsOpen Ω ∧ (∀ u ∈ Ico (0 : ℝ) 1, ∀ y, C (halfLineMk u, γ y) ∈ Ω) ∧
      ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Y Ω := by
  set f := C ∘ Prod.map id γ
  refine ⟨f '' {q | halfLineCoord q.1 < 1},
    hL.isLocalDiffeomorph_collarArc.isLocalHomeomorph.isOpenMap _
      (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const),
    fun u hu y => ⟨(halfLineMk u, y),
      show halfLineCoord (halfLineMk u) < 1 by
        rw [halfLineCoord_mk_of_nonneg hu.1]; exact hu.2,
      rfl⟩, ?_⟩
  rintro _ ⟨q, hq1, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hq := hL.isLocalDiffeomorph_collarArc q
  refine (contMDiffAt_snd.comp _ hq.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  have e : hq.localInverse (f q) = q := hq.localInverse_eventuallyEq_left.self_of_nhds
  filter_upwards [hq.localInverse.open_source.mem_nhds hq.localInverse_mem_source,
    (continuous_halfLineCoord.comp continuous_fst).continuousAt.comp
      hq.localInverse_contMDiffAt.continuousAt |>.preimage_mem_nhds
      (Iio_mem_nhds (show halfLineCoord (hq.localInverse (f q)).1 < 1 by rw [e]; exact hq1))]
    with z hz hz1
  show Y z = (hq.localInverse z).2
  conv_lhs => rw [← hq.localInverse_right_inv hz]
  exact hL.coord _ _ (hL.collar_eq (Prod.map id γ (hq.localInverse z))
    (show halfLineCoord (hq.localInverse z).1 ≤ 1 from le_of_lt hz1)).2

/-- **The coordinate along the arc** is smooth at the points of the line and vanishes there, with
non-zero differential. -/
theorem coord_smooth [IsManifold (𝓡∂ 2) ∞ X] (hd : IsCollar d π) {x : X} (hx : d x < 1)
    (hπ : π x = p) : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Y x ∧ Y x = 0 ∧
      ∃ v : TangentSpace (𝓡∂ 2) x, mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y x v ≠ 0 := by
  have hu : d x ∈ Icc (0 : ℝ) 1 := ⟨hd.1.nonneg x, hx.le⟩
  have hxC := hL.eq_of_proj hd hx.le hπ
  obtain ⟨Ω, hΩ, hmem, hY⟩ := hL.coord_contMDiffOn
  have hsm : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ Y x := hY.contMDiffAt (hΩ.mem_nhds
    (hxC ▸ hmem _ ⟨hu.1, hx⟩ 0))
  refine ⟨hsm, hL.coord x 0 (hπ.trans hL.arc_zero.symm), ?_⟩
  let f : ℝ → X := fun y => C (halfLineMk (d x), γ y)
  have hf0 : f 0 = x := hxC.symm
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 :=
    ((hL.collar.contMDiff.comp (contMDiff_const.prodMk hL.arc.contMDiff)).mdifferentiableAt
      (by simp))
  have hY : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ) Y (f 0) (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) Y (f 0)) :=
    ((hf0.symm ▸ hsm).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 := hY.comp (0 : ℝ) hf.hasMFDerivAt
  rw [show Y ∘ f = id from funext fun y => (hL.coord_collar hu y).2] at h1
  have h2 := DFunLike.congr_fun
    (hasMFDerivAt_unique h1 (hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) (0 : ℝ))) (1 : ℝ)
  rw [← hf0]
  exact ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) f 0 (1 : ℝ), fun h0 => one_ne_zero (α := ℝ) (h2.symm.trans h0)⟩

end IsCollarLineChart

/-- **A motion supported in a box around the line**, inside an open set. -/
theorem exists_boxTurn [IsManifold (𝓡∂ 2) ∞ X] [T2Space X] (o : Manifold.Orientation (𝓡∂ 2) X)
    {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) M]
    {C : EuclideanHalfSpace 1 × M → X}
    (hC : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ C) (hCi : Injective C) {γ : ℝ → M}
    (hγ : IsLocalDiffeomorph 𝓘(ℝ, ℝ) (𝓡 1) ∞ γ) (hγi : Injective γ) {O : Set (X × ℝ)}
    {a b r : ℝ} (hbox : ∀ u ∈ Icc a b, 0 ≤ u → ∀ w : ℝ × ℝ, |w.1| ≤ r → |w.2| ≤ r →
      linePoint C γ u w ∈ O)
    {F G : ℝ → ℝ → ℝ × ℝ → ℝ × ℝ}
    (hF : ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => F z.1 z.2.1 z.2.2)
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × (ℝ × ℝ) => G z.1 z.2.1 z.2.2)
    (hFG : ∀ s u w, F s u (G s u w) = w) (hGF : ∀ s u w, G s u (F s u w) = w)
    (hF0 : ∀ u w, F 0 u w = w)
    (hout : ∀ s u w, (u, w) ∉ Icc a b ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) → F s u w = w) :
    ∃ Φ : (X × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (X × ℝ),
      (o.prod realLine).Preserves (o.prod realLine) Φ ∧
      (∀ u, 0 ≤ u → ∀ w, Φ (linePoint C γ u w) = linePoint C γ u (F 1 u w)) ∧
      (∀ p ∉ O, ⇑Φ =ᶠ[𝓝 p] id) ∧
      ∀ p, Φ p = p ∨ ∃ u ∈ Icc a b, 0 ≤ u ∧ ∃ w, p = linePoint C γ u w ∧ p ∈ O ∧
        linePoint C γ u (F 1 u w) ∈ O := by
  obtain ⟨Φ, hpres, hform, hfix⟩ := exists_chartTurn o hC hCi hγ hγi hF hG hFG hGF hF0
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)) hout
  refine ⟨Φ, hpres, hform, fun p hp => ?_, fun p => ?_⟩
  · set K : Set (ℝ × (ℝ × ℝ)) := (Icc a b ∩ Ici 0) ×ˢ (Icc (-r) r ×ˢ Icc (-r) r)
    have hK : IsCompact ((fun q : ℝ × (ℝ × ℝ) => linePoint C γ q.1 q.2) '' K) :=
      ((isCompact_Icc.inter_right isClosed_Ici).prod (isCompact_Icc.prod isCompact_Icc)).image
        ((hC.contMDiff.continuous.comp ((continuous_halfLineMk.comp continuous_fst).prodMk
          (hγ.contMDiff.continuous.comp (continuous_fst.comp continuous_snd)))).prodMk
            (continuous_snd.comp continuous_snd))
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds (fun ⟨q, hq, he⟩ => hp (he ▸
      hbox q.1 hq.1.1 hq.1.2 q.2 (abs_le.2 hq.2.1) (abs_le.2 hq.2.2)))] with z hz
    exact hfix z fun q hq h0 he => hz ⟨q, ⟨⟨hq.1, h0⟩, hq.2⟩, he⟩
  · by_cases h : ∀ q ∈ Icc a b ×ˢ (Icc (-r) r ×ˢ Icc (-r) r), 0 ≤ q.1 →
        linePoint C γ q.1 q.2 ≠ p
    · exact Or.inl (hfix p h)
    · push Not at h
      obtain ⟨⟨u, w⟩, hq, hu, rfl⟩ := h
      have hw : (u, F 1 u w) ∈ Icc a b ×ˢ (Icc (-r) r ×ˢ Icc (-r) r) := by
        refine ⟨hq.1, mem_of_fixed_outside (f := F 1 u) (LeftInverse.injective (hGF 1 u))
          (fun x hx => hout 1 u x fun h => hx h.2) hq.2⟩
      exact Or.inr ⟨u, hq.1, hu, w, rfl, hbox u hq.1 hu w (abs_le.2 hq.2.1) (abs_le.2 hq.2.2),
        hbox u hq.1 hu _ (abs_le.2 hw.2.1) (abs_le.2 hw.2.2)⟩

end DefectTQFT.FRS

end
