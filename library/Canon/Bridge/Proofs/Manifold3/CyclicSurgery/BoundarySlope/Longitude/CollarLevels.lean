/-
The levels of the collar of a proper surface.
-/
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Straight.Minimal
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides

/-!
# The levels of a collar

The part of the collar of a compact collared surface over a set of heights.  For a proper surface
the collar meets the boundary over that of the surface, and the closed band and the outside of the
open band are half spaces in charts at the levels `±1`.  The outside of the open band is path
connected when the surface does not separate; the levels are π₁-injective with the surface and
have its slope on the torus.

## Main definitions

* `CyclicSurgery.collarBand`: the points of the collar with height in a set.

## Main results

* `CyclicSurgery.exists_bandChart`, `exists_bandChart_boundary`: the half space charts.
* `CyclicSurgery.exists_push_compl_collarBand`, `isPathConnected_compl_collarBand`: the outside
  of the open band.
* `CyclicSurgery.hasSlope_collarBand`, `isPi1Injective_collarBand`: slope and injectivity.
-/

open Set Metric Topology Real
open scoped unitInterval

noncomputable section

namespace CyclicSurgery

variable {M : Type*} [TopologicalSpace M]

/-- A continuous map of a preconnected set with values in a finite set is constant. -/
theorem eq_of_continuousOn_finite {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T1Space Y] {S : Set X} (hS : IsPreconnected S) {f : X → Y} (hf : ContinuousOn f S)
    {T : Set Y} (hT : T.Finite) (hfT : MapsTo f S T) {x y : X} (hx : x ∈ S) (hy : y ∈ S) :
    f x = f y := by
  exact hS.constant_of_mapsTo hT.isDiscrete hf hfT hx hy

variable (C : Canon.TwoSidedCut M)

/-- The points of the collar with height in `T`. -/
def collarBand (T : Set ℝ) : Set M := C.collar '' (univ ×ˢ T)

theorem collar_mem_collarBand {s : C.surface} {t : ℝ} {T : Set ℝ} :
    C.collar (s, t) ∈ collarBand C T ↔ t ∈ T := by
  rw [collarBand, C.isOpenEmbedding.injective.mem_set_image]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

theorem surface_eq_collarBand : C.surface = collarBand C {0} := by
  refine Subset.antisymm (fun x hx => ⟨(⟨x, hx⟩, 0), ⟨mem_univ _, rfl⟩, C.collar_zero _⟩) ?_
  rintro _ ⟨⟨s, _⟩, ⟨-, rfl⟩, rfl⟩
  rw [C.collar_zero]
  exact s.2

theorem collarBand_mono {T T' : Set ℝ} (h : T ⊆ T') : collarBand C T ⊆ collarBand C T' :=
  image_mono (prod_mono subset_rfl h)

theorem isOpen_collarBand {T : Set ℝ} (hT : IsOpen T) : IsOpen (collarBand C T) :=
  C.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod hT)

theorem isClosed_collarBand [T2Space M] {T : Set ℝ} (hT : IsCompact T) :
    IsClosed (collarBand C T) :=
  haveI := isCompact_iff_compactSpace.1 C.isCompact
  ((isCompact_univ.prod hT).image C.isOpenEmbedding.continuous).isClosed

theorem isPathConnected_collarBand (hS : IsPathConnected C.surface) {T : Set ℝ}
    (hT : IsPathConnected T) : IsPathConnected (collarBand C T) := by
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  refine IsPathConnected.image ?_ C.isOpenEmbedding.continuous
  obtain ⟨t, ht⟩ := hT.nonempty
  obtain ⟨s⟩ : Nonempty C.surface := PathConnectedSpace.nonempty
  refine ⟨(s, t), ⟨mem_univ _, ht⟩, fun {p} hp => ?_⟩
  obtain ⟨γ, hγ⟩ := hT.joinedIn t ht p.2 hp.2
  exact ⟨(PathConnectedSpace.somePath s p.1).prod γ, fun u => ⟨mem_univ _, hγ u⟩⟩

/-- The closed band and the outside of the open one share the levels `±1`. -/
theorem compl_collarBand_inter :
    (collarBand C (Ioo (-1) 1))ᶜ ∩ collarBand C (Icc (-1) 1) = collarBand C {-1, 1} := by
  ext x
  constructor
  · rintro ⟨hx, ⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rw [mem_compl_iff, collar_mem_collarBand] at hx
    rw [collar_mem_collarBand, ← Icc_sdiff_Ioo_same (show (-1 : ℝ) ≤ 1 by norm_num)]
    exact ⟨ht, hx⟩
  · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
    rw [mem_inter_iff, mem_compl_iff, collar_mem_collarBand, collar_mem_collarBand]
    rw [← Icc_sdiff_Ioo_same (show (-1 : ℝ) ≤ 1 by norm_num)] at ht
    exact ⟨ht.2, ht.1⟩

/-- **Charts along the collar.** A chart of the manifold at a point of the surface, showing it as
height zero, gives one along the whole fibre whose height is `sg` times that of the collar less
one. -/
theorem exists_collarChart {X : Type*} [TopologicalSpace X] (Φ : OpenPartialHomeomorph M X)
    {hgt : X → ℝ} {ins : X → ℝ → X} (hhgt : Continuous hgt) (hins : Continuous ins.uncurry)
    (hii : ∀ v s t, ins (ins v s) t = ins v t) (hhi : ∀ v t, hgt (ins v t) = t)
    (hih : ∀ v, ins v (hgt v) = v) (hsurf : ∀ y ∈ Φ.source, y ∈ C.surface ↔ hgt (Φ y) = 0)
    {sg : ℝ} (hsg : sg * sg = 1) [Nonempty C.surface] :
    ∃ Ψ : OpenPartialHomeomorph M X,
      (∀ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source →
        C.collar (s, t) ∈ Ψ.source ∧ Ψ (C.collar (s, t)) = ins (Φ s) (sg * t - 1)) ∧
      ∀ y ∈ Ψ.source, ∃ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source ∧ C.collar (s, t) = y := by
  classical
  have hplane : ∀ s : C.surface, (s : M) ∈ Φ.source → ins (Φ s) 0 = Φ s := fun s hs => by
    conv_rhs => rw [← hih (Φ s), (hsurf _ hs).1 s.2]
  have hback : ∀ v, ins v 0 ∈ Φ.target → Φ.symm (ins v 0) ∈ C.surface := fun v hv => by
    rw [hsurf _ (Φ.map_target hv), Φ.right_inv hv, hhi]
  let inv : X → C.surface × ℝ := fun v =>
    (if h : Φ.symm (ins v 0) ∈ C.surface then ⟨_, h⟩ else Classical.arbitrary _,
      sg * (hgt v + 1))
  have hinv : ∀ v, ins v 0 ∈ Φ.target → ((inv v).1 : M) = Φ.symm (ins v 0) := fun v hv => by
    simp only [inv, dif_pos (hback v hv)]
  have hins0 : Continuous fun v => ins v 0 := hins.comp (continuous_id.prodMk continuous_const)
  let e : OpenPartialHomeomorph (C.surface × ℝ) X :=
    { toFun := fun p => ins (Φ p.1) (sg * p.2 - 1)
      invFun := inv
      source := {p | (p.1 : M) ∈ Φ.source}
      target := {v | ins v 0 ∈ Φ.target}
      map_source' := fun p hp => by
        show ins (ins (Φ p.1) (sg * p.2 - 1)) 0 ∈ Φ.target
        rw [hii, hplane _ hp]
        exact Φ.map_source hp
      map_target' := fun v hv => by
        show ((inv v).1 : M) ∈ Φ.source
        rw [hinv v hv]
        exact Φ.map_target hv
      left_inv' := fun p hp => by
        have h : ins (ins (Φ p.1) (sg * p.2 - 1)) 0 = Φ p.1 := by rw [hii, hplane _ hp]
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [hinv _ (by rw [h]; exact Φ.map_source hp), h, Φ.left_inv hp]
        · show sg * (hgt (ins _ _) + 1) = p.2
          rw [hhi, sub_add_cancel, ← mul_assoc, hsg, one_mul]
      right_inv' := fun v hv => by
        show ins (Φ (inv v).1) (sg * (sg * (hgt v + 1)) - 1) = v
        rw [hinv v hv, Φ.right_inv hv, hii, ← mul_assoc, hsg, one_mul, add_sub_cancel_right, hih]
      open_source := Φ.open_source.preimage (continuous_subtype_val.comp continuous_fst)
      open_target := Φ.open_target.preimage hins0
      continuousOn_toFun := hins.comp_continuousOn
        ((Φ.continuousOn.comp (continuous_subtype_val.comp continuous_fst).continuousOn
          fun p hp => hp).prodMk (by fun_prop))
      continuousOn_invFun := by
        refine ContinuousOn.prodMk ?_ (by fun_prop)
        rw [IsInducing.subtypeVal.continuousOn_iff]
        exact (Φ.continuousOn_symm.comp hins0.continuousOn fun v hv => hv).congr
          fun v hv => hinv v hv }
  let c : OpenPartialHomeomorph (C.surface × ℝ) M :=
    C.isOpenEmbedding.toOpenPartialHomeomorph C.collar
  have hc : ∀ p, c.symm (C.collar p) = p := fun p => c.left_inv (x := p) (by simp [c])
  refine ⟨c.symm.trans e, fun s t hs => ?_, fun y hy => ?_⟩
  · refine ⟨⟨by simp [c], ?_⟩, ?_⟩
    · show c.symm (C.collar (s, t)) ∈ e.source
      rw [hc]
      exact hs
    · show e (c.symm (C.collar (s, t))) = _
      rw [hc]
      rfl
  · obtain ⟨hy₁, hy₂⟩ := hy
    obtain ⟨⟨s, t⟩, rfl⟩ : y ∈ range C.collar := by simpa [c] using hy₁
    refine ⟨s, t, ?_, rfl⟩
    have : c.symm (C.collar (s, t)) ∈ e.source := hy₂
    rw [hc] at this
    exact this

/-- Setting the last coordinate. -/
def setLast (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[v 0, v 1, t]

theorem continuous_setLast : Continuous setLast.uncurry := by
  show Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ => !₂[p.1 0, p.1 1, p.2]
  fun_prop

/-- Setting the last coordinate of the half space. -/
def setLastHalf (v : EuclideanHalfSpace 3) (t : ℝ) : EuclideanHalfSpace 3 :=
  ⟨setLast v.1 t, by simpa [setLast] using v.2⟩

theorem continuous_setLastHalf : Continuous setLastHalf.uncurry :=
  Continuous.subtype_mk
    (continuous_setLast.comp (f := fun p : EuclideanHalfSpace 3 × ℝ => (p.1.1, p.2))
      (by fun_prop)) _

/-- The chart along the collar of a flat chart. -/
theorem exists_collarChart_flat (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)))
    (himg : Φ '' (Φ.source ∩ C.surface) = Φ.target ∩ TopManifold.coordPlane 3 2) {sg : ℝ}
    (hsg : sg * sg = 1) [Nonempty C.surface] :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)),
      (∀ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source →
        C.collar (s, t) ∈ Ψ.source ∧ Ψ (C.collar (s, t)) = setLast (Φ s) (sg * t - 1)) ∧
      ∀ y ∈ Ψ.source, ∃ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source ∧ C.collar (s, t) = y :=
  exists_collarChart C Φ (hgt := fun v => v 2) (by fun_prop) continuous_setLast
    (fun v s t => by simp [setLast]) (fun v t => by simp [setLast])
    (fun v => by ext i; fin_cases i <;> simp [setLast])
    (fun y hy => by
      refine ⟨fun h => (mem_coordPlane_iff _).1 (himg.subset ⟨y, ⟨hy, h⟩, rfl⟩).2, fun h => ?_⟩
      obtain ⟨z, hz, hzy⟩ := himg.symm.subset ⟨Φ.map_source hy, (mem_coordPlane_iff _).2 h⟩
      exact Φ.injOn hz.1 hy hzy ▸ hz.2) hsg

/-- The chart along the collar of a boundary chart. -/
theorem exists_collarChart_half (Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3))
    (himg : Φ '' (Φ.source ∩ C.surface) =
      Φ.target ∩ {v | v.1 ∈ TopManifold.coordPlane 3 2}) {sg : ℝ}
    (hsg : sg * sg = 1) [Nonempty C.surface] :
    ∃ Ψ : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
      (∀ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source →
        C.collar (s, t) ∈ Ψ.source ∧ Ψ (C.collar (s, t)) = setLastHalf (Φ s) (sg * t - 1)) ∧
      ∀ y ∈ Ψ.source, ∃ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source ∧ C.collar (s, t) = y :=
  exists_collarChart C Φ (hgt := fun v => v.1 2) (by fun_prop)
    continuous_setLastHalf
    (fun v s t => Subtype.ext (by simp [setLast, setLastHalf]))
    (fun v t => by simp [setLast, setLastHalf])
    (fun v => Subtype.ext (by ext i; fin_cases i <;> simp [setLast, setLastHalf]))
    (fun y hy => by
      refine ⟨fun h => (mem_coordPlane_iff _).1 (himg.subset ⟨y, ⟨hy, h⟩, rfl⟩).2, fun h => ?_⟩
      obtain ⟨z, hz, hzy⟩ := himg.symm.subset ⟨Φ.map_source hy, (mem_coordPlane_iff _).2 h⟩
      exact Φ.injOn hz.1 hy hzy ▸ hz.2) hsg

variable (hC : TopManifold.IsProperSubmanifold 3 2 C.surface)

include hC in
/-- The collar meets the boundary over that of the surface. -/
theorem collar_mem_boundary_iff (s : C.surface) (t : ℝ) :
    C.collar (s, t) ∈ TopManifold.boundary 3 M ↔ (s : M) ∈ TopManifold.boundary 3 M := by
  have : Nonempty C.surface := ⟨s⟩
  rcases hC.2.2 s s.2 with ⟨Φ, hsΦ, himg⟩ | ⟨-, Φ, hsΦ, hs0, himg⟩
  · obtain ⟨Ψ, hΨ, -⟩ := exists_collarChart_flat C Φ himg (one_mul (1 : ℝ))
    exact iff_of_false (TopManifold.notMem_boundary_of_mem_source Ψ (hΨ s t hsΦ).1)
      (TopManifold.notMem_boundary_of_mem_source Φ hsΦ)
  · obtain ⟨Ψ, hΨ, -⟩ := exists_collarChart_half C Φ himg (one_mul (1 : ℝ))
    refine iff_of_true ⟨Ψ, (hΨ s t hsΦ).1, ?_⟩ ⟨Φ, hsΦ, hs0⟩
    simpa [(hΨ s t hsΦ).2, setLastHalf, setLast] using hs0

/-- Near the level `sg = ±1` the height `sg t - 1` tells the closed band from the outside of the
open one. -/
theorem band_sides {sg t : ℝ} (hsg : sg = 1 ∨ sg = -1) (ht : 0 < sg * t) :
    (¬ t ∈ Ioo (-1 : ℝ) 1 ↔ 0 ≤ sg * t - 1) ∧ (t ∈ Icc (-1 : ℝ) 1 ↔ sg * t - 1 ≤ 0) := by
  simp only [mem_Ioo, mem_Icc, not_and_or, not_lt]
  rcases hsg with rfl | rfl
  · refine ⟨⟨fun h => h.elim (fun h => by linarith) fun h => by linarith, fun h => .inr ?_⟩,
      ⟨fun h => by linarith [h.2], fun h => ⟨by linarith, by linarith⟩⟩⟩
    linarith
  · refine ⟨⟨fun h => h.elim (fun h => by linarith) fun h => by linarith, fun h => .inl ?_⟩,
      ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, by linarith⟩⟩⟩
    linarith

/-- A chart along the collar, kept to one side, has the band as a half space. -/
theorem exists_sideChart {X : Type*} [TopologicalSpace X] {Φ : OpenPartialHomeomorph M X}
    {hgt : X → ℝ} {ins : X → ℝ → X} (hhi : ∀ v t, hgt (ins v t) = t) {sg : ℝ}
    (hsg : sg = 1 ∨ sg = -1) {Ψ : OpenPartialHomeomorph M X}
    (hΨ : ∀ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source →
      C.collar (s, t) ∈ Ψ.source ∧ Ψ (C.collar (s, t)) = ins (Φ s) (sg * t - 1))
    (hsrc : ∀ y ∈ Ψ.source, ∃ (s : C.surface) (t : ℝ), (s : M) ∈ Φ.source ∧ C.collar (s, t) = y)
    {s₀ : C.surface} (hs₀ : (s₀ : M) ∈ Φ.source) :
    ∃ Θ : OpenPartialHomeomorph M X, C.collar (s₀, sg) ∈ Θ.source ∧
      Θ (C.collar (s₀, sg)) = Ψ (C.collar (s₀, sg)) ∧
      ∀ y ∈ Θ.source, (y ∈ (collarBand C (Ioo (-1) 1))ᶜ ↔ 0 ≤ hgt (Θ y)) ∧
        (y ∈ collarBand C (Icc (-1) 1) ↔ hgt (Θ y) ≤ 0) := by
  have hU : IsOpen (collarBand C {t | 0 < sg * t}) :=
    isOpen_collarBand C (isOpen_lt continuous_const (by fun_prop))
  refine ⟨Ψ.restrOpen _ hU, ⟨(hΨ s₀ sg hs₀).1, collar_mem_collarBand C |>.2 ?_⟩, rfl, ?_⟩
  · rcases hsg with rfl | rfl <;> norm_num
  rintro y ⟨hyΨ, hyU⟩
  obtain ⟨s, t, hs, rfl⟩ := hsrc y hyΨ
  obtain ⟨h1, h2⟩ :=
    band_sides hsg ((collar_mem_collarBand C (T := {t | 0 < sg * t})).1 hyU)
  show (_ ↔ 0 ≤ hgt (Ψ (C.collar (s, t)))) ∧ (_ ↔ hgt (Ψ (C.collar (s, t))) ≤ 0)
  rw [(hΨ s t hs).2, hhi, mem_compl_iff, collar_mem_collarBand, collar_mem_collarBand]
  exact ⟨h1, h2⟩

include hC in
/-- At an inner point of the levels `±1` a chart has the band as a half space. -/
theorem exists_bandChart {x : M} (hx : x ∈ collarBand C {-1, 1})
    (hxb : x ∉ TopManifold.boundary 3 M) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)), x ∈ Φ.source ∧
      ∀ y ∈ Φ.source, (y ∈ (collarBand C (Ioo (-1) 1))ᶜ ↔ 0 ≤ Φ y 2) ∧
        (y ∈ collarBand C (Icc (-1) 1) ↔ Φ y 2 ≤ 0) := by
  obtain ⟨⟨s, sg⟩, ⟨-, hsg⟩, rfl⟩ := hx
  have hsg' : sg = 1 ∨ sg = -1 := Or.symm hsg
  have hsgsg : sg * sg = 1 := by rcases hsg' with rfl | rfl <;> norm_num
  have : Nonempty C.surface := ⟨s⟩
  rcases hC.2.2 s s.2 with ⟨Φ, hsΦ, himg⟩ | ⟨-, Φ, hsΦ, hs0, -⟩
  · obtain ⟨Ψ, hΨ, hsrc⟩ := exists_collarChart_flat C Φ himg hsgsg
    obtain ⟨Θ, hΘ, -, h⟩ := exists_sideChart C (hgt := fun v => v 2)
      (fun v t => by simp [setLast]) hsg' hΨ hsrc hsΦ
    exact ⟨Θ, hΘ, h⟩
  · exact absurd ((collar_mem_boundary_iff C hC s sg).2 ⟨Φ, hsΦ, hs0⟩) hxb

include hC in
/-- At a boundary point of the levels `±1` a boundary chart has the band as a half space. -/
theorem exists_bandChart_boundary {x : M} (hx : x ∈ collarBand C {-1, 1})
    (hxb : x ∈ TopManifold.boundary 3 M) :
    ∃ Φ : OpenPartialHomeomorph M (EuclideanHalfSpace 3), x ∈ Φ.source ∧ (Φ x).1 0 = 0 ∧
      ∀ y ∈ Φ.source, (y ∈ (collarBand C (Ioo (-1) 1))ᶜ ↔ 0 ≤ (Φ y).1 2) ∧
        (y ∈ collarBand C (Icc (-1) 1) ↔ (Φ y).1 2 ≤ 0) := by
  obtain ⟨⟨s, sg⟩, ⟨-, hsg⟩, rfl⟩ := hx
  have hsg' : sg = 1 ∨ sg = -1 := Or.symm hsg
  have hsgsg : sg * sg = 1 := by rcases hsg' with rfl | rfl <;> norm_num
  have : Nonempty C.surface := ⟨s⟩
  rcases hC.2.2 s s.2 with ⟨Φ, hsΦ, -⟩ | ⟨-, Φ, hsΦ, -, himg⟩
  · exact absurd ((collar_mem_boundary_iff C hC s sg).1 hxb)
      (TopManifold.notMem_boundary_of_mem_source Φ hsΦ)
  · obtain ⟨Ψ, hΨ, hsrc⟩ := exists_collarChart_half C Φ himg hsgsg
    obtain ⟨Θ, hΘ, -, h⟩ := exists_sideChart C (hgt := fun v => v.1 2)
      (fun v t => by simp [setLast, setLastHalf]) hsg' hΨ hsrc hsΦ
    exact ⟨Θ, hΘ, (TopManifold.mem_boundary_iff_of_mem_source Θ hΘ).1 hxb, h⟩

/-- **The outside of the open band.** The complement of the surface is deformed onto it along the
collar, fixing it. -/
theorem exists_push_compl_collarBand [T2Space M] :
    ∃ H : C(I × ↥C.surfaceᶜ, ↥C.surfaceᶜ), (∀ x, H (0, x) = x) ∧
      (∀ x, (H (1, x) : M) ∈ (collarBand C (Ioo (-1) 1))ᶜ) ∧
      ∀ t (x : ↥C.surfaceᶜ), (x : M) ∈ (collarBand C (Ioo (-1) 1))ᶜ → H (t, x) = x := by
  classical
  let out : ℝ → ℝ := fun r => if r < 0 then min r (-1) else max r 1
  have houtfix : ∀ r, r ∉ Ioo (-1 : ℝ) 1 → out r = r := fun r hr => by
    rw [mem_Ioo, not_and_or, not_lt, not_lt] at hr
    simp only [out]
    split_ifs with h
    · exact min_eq_left (hr.resolve_right (by linarith))
    · exact max_eq_left (hr.resolve_left (by linarith))
  have houtmem : ∀ r, out r ∉ Ioo (-1 : ℝ) 1 := fun r hr => by
    obtain ⟨h1, h2⟩ := hr
    simp only [out] at h1 h2
    split_ifs at h1 h2
    · linarith [min_le_right r (-1)]
    · linarith [le_max_right r 1]
  let mid : I → ℝ → ℝ := fun t r => (1 - (t : ℝ)) * r + t * out r
  have hmid : ∀ t r, r ≠ 0 → mid t r ≠ 0 := fun t r hr => by
    obtain ⟨h0, h1⟩ := t.2
    simp only [mid, out]
    rcases hr.lt_or_gt with h | h
    · rw [if_pos h]
      nlinarith [min_le_right r (-1), min_le_left r (-1)]
    · rw [if_neg h.not_gt]
      nlinarith [le_max_right r 1, le_max_left r 1]
  let push : I × M → M := fun p => Function.extend C.collar
    (fun q => C.collar (q.1, mid p.1 q.2)) id p.2
  have hpush : ∀ t s r, push (t, C.collar (s, r)) = C.collar (s, mid t r) := fun t s r =>
    C.isOpenEmbedding.injective.extend_apply _ _ (s, r)
  have hfar : ∀ t, ∀ x ∉ range C.collar, push (t, x) = x := fun t x hx =>
    Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hx ⟨q, hq⟩
  have hid : ∀ t, ∀ x ∈ (collarBand C (Ioo (-1) 1))ᶜ, push (t, x) = x := fun t x hx => by
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨s, r⟩, rfl⟩ := hr
      rw [hpush, show mid t r = r by
        simp only [mid, houtfix r fun h => hx (collar_mem_collarBand C |>.2 h)]
        ring]
    · exact hfar t x hr
  have hmem : ∀ t, ∀ x ∈ C.surfaceᶜ, push (t, x) ∈ C.surfaceᶜ := fun t x hx => by
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨s, r⟩, rfl⟩ := hr
      rw [hpush, mem_compl_iff, C.collar_mem_surface_iff]
      exact hmid t r fun h => hx (by rw [h, C.collar_zero]; exact s.2)
    · rwa [hfar t x hr]
  have hopen : IsOpen (univ ×ˢ C.surfaceᶜ : Set (I × M)) :=
    isOpen_univ.prod C.isCompact.isClosed.isOpen_compl
  have hcont : ContinuousOn push (univ ×ˢ C.surfaceᶜ) := by
    refine hopen.continuousOn_iff.2 fun {p} hp => ?_
    obtain ⟨t, x⟩ := p
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨s, r⟩, rfl⟩ := hr
      have hr0 : r ≠ 0 := fun h => hp.2 (by rw [h, C.collar_zero]; exact s.2)
      rw [show ((t, C.collar (s, r)) : I × M) = Prod.map id C.collar (t, (s, r)) from rfl,
        ← (IsOpenEmbedding.id.prodMap C.isOpenEmbedding).continuousAt_iff]
      rw [show push ∘ Prod.map id C.collar = fun q => C.collar (q.2.1, mid q.1 q.2.2) from
        funext fun q => hpush q.1 q.2.1 q.2.2]
      suffices hout : ContinuousAt out r from
        C.isOpenEmbedding.continuous.continuousAt.comp ((show ContinuousAt
          (fun q : I × C.surface × ℝ => q.2.1) (t, s, r) by fun_prop).prodMk
          ((show ContinuousAt (fun q : I × C.surface × ℝ => (1 - (q.1 : ℝ)) * q.2.2) (t, s, r)
            by fun_prop).add ((show ContinuousAt (fun q : I × C.surface × ℝ => (q.1 : ℝ))
              (t, s, r) by fun_prop).mul (ContinuousAt.comp (g := out) (x := (t, s, r)) hout
                (show ContinuousAt (fun q : I × C.surface × ℝ => q.2.2) (t, s, r) by fun_prop)))))
      rcases hr0.lt_or_gt with h | h
      · refine (show ContinuousAt (fun t : ℝ => min t (-1)) r by fun_prop).congr ?_
        filter_upwards [Iio_mem_nhds h] with t ht using (if_pos (show t < 0 from ht)).symm
      · refine (show ContinuousAt (fun t : ℝ => max t 1) r by fun_prop).congr ?_
        filter_upwards [Ioi_mem_nhds h] with t ht using
          (if_neg (not_lt.2 (show 0 < t from ht).le)).symm
    · refine continuousAt_snd.congr ?_
      have hnhd : Prod.snd ⁻¹' (collarBand C (Icc (-1) 1))ᶜ ∈ 𝓝 ((t, x) : I × M) :=
        continuous_snd.continuousAt.preimage_mem_nhds ((isClosed_collarBand C isCompact_Icc)
          |>.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h))
      filter_upwards [hnhd] with q hq
      exact (hid q.1 q.2 fun h => hq (collarBand_mono C Ioo_subset_Icc_self h)).symm
  refine ⟨⟨fun p => ⟨push (p.1, p.2), hmem p.1 p.2 p.2.2⟩,
    (hcont.comp_continuous (f := fun p : I × ↥C.surfaceᶜ => (p.1, (p.2 : M))) (by fun_prop)
      fun p => ⟨trivial, p.2.2⟩).subtype_mk _⟩, fun x => Subtype.ext ?_, fun x => ?_,
    fun t x hx => Subtype.ext (hid t x hx)⟩
  · show push (0, (x : M)) = x
    by_cases hr : (x : M) ∈ range C.collar
    · obtain ⟨⟨s, r⟩, hx⟩ := hr
      rw [← hx, hpush]
      simp [mid]
    · exact hfar 0 x hr
  · show push (1, (x : M)) ∈ _
    by_cases hr : (x : M) ∈ range C.collar
    · obtain ⟨⟨s, r⟩, hx⟩ := hr
      rw [← hx, hpush, mem_compl_iff, collar_mem_collarBand,
        show mid 1 r = out r by simp [mid]]
      exact houtmem r
    · rw [hfar 1 x hr]
      exact fun h => hr (image_subset_range _ _ h)

/-- The outside of the open band is path connected when the surface does not separate. -/
theorem isPathConnected_compl_collarBand [T2Space M] [LocallyPathConnectedSpace M]
    (hne : C.surface.Nonempty) (hcompl : IsPreconnected C.surfaceᶜ) :
    IsPathConnected (collarBand C (Ioo (-1) 1))ᶜ := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hone : C.collar (⟨x₀, hx₀⟩, 1) ∈ C.surfaceᶜ := fun h =>
    one_ne_zero (C.collar_mem_surface_iff.1 h)
  have := isPathConnected_iff_pathConnectedSpace.1
    (C.isCompact.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨_, hone⟩, hcompl⟩)
  obtain ⟨H, -, h1, hfix⟩ := exists_push_compl_collarBand C
  refine (show (collarBand C (Ioo (-1) 1))ᶜ = range (fun x => (H (1, x) : M)) from
    Subset.antisymm (fun x hx => ⟨⟨x, fun h => hx ?_⟩, congrArg Subtype.val (hfix 1 _ hx)⟩)
      (range_subset_iff.2 h1)) ▸ isPathConnected_range (by fun_prop)
  rw [surface_eq_collarBand] at h
  exact collarBand_mono C (by norm_num) h

include hC in
/-- **The slope of the levels.** A simple closed curve of the torus on finitely many levels is
deformed along the collar to one on the surface. -/
theorem hasSlope_collarBand {τ : Circle × Circle → M} (hτ : IsEmbedding τ)
    (hbd : range τ = TopManifold.boundary 3 M) {a b : ℤ} (hslope : HasSlope τ a b C.surface)
    {T : Set ℝ} (hT : T.Finite) : HasSlope τ a b (collarBand C T) := by
  intro f hf hfT
  have hmem : ∀ z, τ (f z) ∈ range C.collar := fun z => image_subset_range _ _ (hfT z)
  let p : Circle → C.surface × ℝ := fun z => C.coord ⟨τ (f z), hmem z⟩
  have hp : ∀ z, C.collar (p z) = τ (f z) := fun z => C.collar_coord _
  have hpc : Continuous p := C.continuous_coord.comp
    ((hτ.continuous.comp f.continuous).subtype_mk _)
  have hpT : ∀ z, (p z).2 ∈ T := fun z => by
    have h := hfT z
    rw [← hp] at h
    exact collar_mem_collarBand C |>.1 h
  have hconst : ∀ z z', (p z).2 = (p z').2 := fun z z' =>
    eq_of_continuousOn_finite isPreconnected_univ hpc.snd.continuousOn hT (fun z _ => hpT z)
      (mem_univ z) (mem_univ z')
  have hsrange : ∀ (t : ℝ) z, C.collar ((p z).1, t) ∈ range τ := fun t z => by
    rw [hbd, collar_mem_boundary_iff C hC, ← collar_mem_boundary_iff C hC _ (p z).2, ← hbd, hp]
    exact mem_range_self _
  let down : I × Circle → Circle × Circle := fun q =>
    hτ.toHomeomorph.symm ⟨_, hsrange ((1 - (q.1 : ℝ)) * (p q.2).2) q.2⟩
  have hdown : Continuous down := hτ.toHomeomorph.symm.continuous.comp
    ((C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _)
  have hτdown : ∀ q, τ (down q) = C.collar ((p q.2).1, (1 - (q.1 : ℝ)) * (p q.2).2) := fun q =>
    congrArg Subtype.val (hτ.toHomeomorph.apply_symm_apply ⟨_, hsrange _ q.2⟩)
  let g : C(Circle, Circle × Circle) := ⟨fun z => down (1, z), by fun_prop⟩
  have hg : ∀ z, τ (g z) = (p z).1 := fun z => by
    rw [show g z = down (1, z) from rfl, hτdown]
    simp [C.collar_zero]
  have hgf : g.Homotopic f := ⟨({
    toFun := down
    continuous_toFun := hdown
    map_zero_left := fun z => hτ.injective (by
      rw [hτdown]
      simp [hp])
    map_one_left := fun z => rfl } : f.Homotopy g).symm⟩
  refine (hslope g (fun z z' h => hf (hτ.injective ?_)) fun z => by rw [hg]; exact (p z).1.2).imp
    hgf.symm.trans hgf.symm.trans
  have h1 : ((p z).1 : M) = (p z').1 := by rw [← hg, ← hg, h]
  rw [← hp, ← hp]
  exact congrArg C.collar (Prod.ext (Subtype.ext h1) (hconst z z'))

/-- The levels are π₁-injective with the surface. -/
theorem isPi1Injective_collarBand (h : Manifold3.IsPi1Injective C.surface) (c : ℝ) :
    Manifold3.IsPi1Injective (collarBand C {c}) := by
  intro x
  let up : C(C.surface, collarBand C {c}) :=
    ⟨fun s => ⟨C.collar (s, c), collar_mem_collarBand C |>.2 rfl⟩,
      (C.isOpenEmbedding.continuous.comp (by fun_prop)).subtype_mk _⟩
  let down : C(collarBand C {c}, C.surface) :=
    ⟨fun y => (C.coord ⟨y, image_subset_range _ _ y.2⟩).1,
      continuous_fst.comp (C.continuous_coord.comp (continuous_subtype_val.subtype_mk _))⟩
  have hud : up.comp down = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
    obtain ⟨⟨s, t⟩, ⟨-, rfl⟩, hy⟩ := y.2
    have e : C.coord ⟨y, image_subset_range _ _ y.2⟩ = (s, t) :=
      C.isOpenEmbedding.injective ((C.collar_coord _).trans hy.symm)
    show C.collar ((C.coord ⟨y, image_subset_range _ _ y.2⟩).1, t) = y
    rw [e, hy])
  let ι : C(collarBand C {c}, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hhom : (⟨Subtype.val, continuous_subtype_val⟩ : C(C.surface, M)).Homotopic
      (ι.comp up) := ⟨{
    toFun := fun q => C.collar (q.2, (q.1 : ℝ) * c)
    continuous_toFun := C.isOpenEmbedding.continuous.comp (by fun_prop)
    map_zero_left := fun s => by simp [C.collar_zero]
    map_one_left := fun s => by simp [ι, up] }⟩
  have hx := Canon.fundamentalGroup_map_injective_of_homotopic hhom (h (down x))
  have key : Function.Injective (FundamentalGroup.map ((ι.comp up).comp down) x) := fun u v huv =>
    FundamentalGroup.map_injective_of_comp_eq_id down up hud x (hx (by
      simpa only [FundamentalGroup.map_comp_apply] using huv))
  rwa [ContinuousMap.comp_assoc, hud, ContinuousMap.comp_id] at key

end CyclicSurgery
