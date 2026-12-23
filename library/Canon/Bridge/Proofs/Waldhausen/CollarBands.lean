/-
Bands of a surface and of the level just below it.
-/
import Canon.Bridge.Proofs.Waldhausen.CollarModel
import Canon.Bridge.Proofs.Waldhausen.NullBands
import Canon.Bridge.Proofs.Waldhausen.ReducingCut
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Boundary

/-!
# Bands in a collar with slabs

A collar of a surface below its surgered surface is recorded with its retraction, its motion and
its push.  Bands of the surface correspond to those of the bottom level, essential ones to
essential ones, those null in the surface with the discs to those null in the collar and those
null below the surface to those null below the collar.

## Main definitions

* `WaldhausenSphere.Collar D g f₂`, `WaldhausenSphere.Collar.bottom`,
  `WaldhausenSphere.Collar.Lowers`.

## Main results

* `WaldhausenSphere.DiscSystem.exists_collar_le`, `WaldhausenSphere.DiscSystem.nonempty_collar`.
* `WaldhausenSphere.Collar.isEssential_iff`, `WaldhausenSphere.Collar.isNullIn_lower_iff`,
  `WaldhausenSphere.Collar.isNullIn_nonpos_iff`, `WaldhausenSphere.Collar.surfaceWeight_eq`,
  `WaldhausenSphere.Collar.isFreeGroup_nonpos`.
-/

open Set Metric Filter Function Topology Canon Canon.Chartwise
open scoped Manifold ContDiff

noncomputable section

namespace WaldhausenSphere

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {k : N → ℝ}

/-- A thin collar with slabs below the surface surgered along a disc system. -/
structure Collar (D : DiscSystem k) (g f₂ : N → ℝ) where
  /-- The depth. -/
  ε : ℝ
  pos : 0 < ε
  isCut : D.IsCut g
  isLayer : IsLayer g (fun x => k x + ε) f₂
  subset_lower : {x | k x = 0} ∪ D.discs ⊆ lower g fun x => k x + ε
  /-- The retraction onto the surface with the discs. -/
  retract : N → N
  continuousOn_retract : ContinuousOn retract (lower g fun x => k x + ε)
  mapsTo_retract : MapsTo retract (lower g fun x => k x + ε) ({x | k x = 0} ∪ D.discs)
  retract_eq : EqOn retract id ({x | k x = 0} ∪ D.discs)
  /-- The motion of the surface to the bottom. -/
  motion : ℝ × N → N
  continuous_motion : Continuous motion
  motion_zero : ∀ x, motion (0, x) = x
  apply_motion : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, k x = 0 → k (motion (s, x)) = -(s * ε)
  bijOn_motion : BijOn (fun x => motion (1, x)) {x | k x = 0} {x | k x + ε = 0}
  exists_lower : ∀ a : Band k, ∃ b : Band fun x => k x + ε,
    ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → b.toFun z = motion (1, a.toFun z)
  exists_raise : ∀ b : Band fun x => k x + ε, ∃ a : Band k,
    ∀ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) 2 → b.toFun z = motion (1, a.toFun z)
  /-- The push of the side below the surface below the bottom. -/
  push : N → N
  continuous_push : Continuous push
  mapsTo_push : MapsTo push {x | k x ≤ 0} {x | k x + ε ≤ 0}
  mapsTo_push_upper : MapsTo push (upper k f₂) (upper (fun x => k x + ε) f₂)
  push_eq : EqOn push id {x | k x + ε ≤ 0}
  push_zero : ∀ x, k x = 0 → push x = motion (1, x)

/-- A cut of a system has such collars of arbitrarily small depth. -/
theorem DiscSystem.exists_collar_le [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (D : DiscSystem k) {g f₂ : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hg : D.IsCut g)
    (hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂)
    (hreg₂ : ∀ x, f₂ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₂ x ≠ 0)
    (hpos : ∀ x, 0 ≤ k x → 0 < f₂ x) {η : ℝ} (hη : 0 < η) : ∃ C : Collar D g f₂, C.ε ≤ η := by
  obtain ⟨ε, hε, hεη, hl, hsub, ⟨r, hrc, hrm, hrid⟩, H, hH, hH0, hHk, hHb, hdown, hup, -, P, hPc,
    hPm, hPu, hPid, hP0⟩ := D.exists_collarModel hk hreg hg hf₂ hreg₂ hpos hη
  exact ⟨⟨ε, hε, hg, hl, hsub, r, hrc, hrm, hrid, H, hH, hH0, hHk, hHb, hdown, hup, P, hPc, hPm,
    hPu, hPid, hP0⟩, hεη⟩

/-- A cut of a system has such a collar. -/
theorem DiscSystem.nonempty_collar [T2Space N] [CompactSpace N] [IsManifold (𝓡 3) ∞ N]
    (D : DiscSystem k) {g f₂ : N → ℝ} (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hreg : ∀ x, k x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k x ≠ 0) (hg : D.IsCut g)
    (hf₂ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₂)
    (hreg₂ : ∀ x, f₂ x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f₂ x ≠ 0)
    (hpos : ∀ x, 0 ≤ k x → 0 < f₂ x) : Nonempty (Collar D g f₂) := by
  let ⟨C, _⟩ := D.exists_collar_le hk hreg hg hf₂ hreg₂ hpos one_pos
  exact ⟨C⟩

namespace Collar

variable {D : DiscSystem k} {g f₂ : N → ℝ} (C : Collar D g f₂)

/-- The function of the bottom level. -/
def fn : N → ℝ := fun x => k x + C.ε

/-- The surface moved to the bottom. -/
def bottom (x : N) : N := C.motion (1, x)

/-- The band `b` of the bottom is the band `a` of the surface moved down. -/
def Lowers (a : Band k) (b : Band C.fn) : Prop :=
  ∀ z ∈ sphere (0 : ℂ) 1, C.bottom (a.toFun z) = b.toFun z

/-- Every band of the surface moves down. -/
theorem exists_lowers (a : Band k) : ∃ b, C.Lowers a b := by
  obtain ⟨b, hb⟩ := C.exists_lower a
  exact ⟨b, fun z hz => (hb z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))).symm⟩

/-- Every band of the bottom comes from the surface. -/
theorem exists_raises (b : Band C.fn) : ∃ a, C.Lowers a b := by
  obtain ⟨a, ha⟩ := C.exists_raise b
  exact ⟨a, fun z hz => (ha z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz))).symm⟩

theorem continuous_bottom : Continuous C.bottom :=
  C.continuous_motion.comp (continuous_const.prodMk continuous_id)

/-- The motion stays in the collar. -/
theorem motion_mem_lower {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {x : N} (hx : k x = 0) :
    C.motion (s, x) ∈ lower g C.fn ∧ k (C.motion (s, x)) ≤ 0 := by
  have h := C.apply_motion s hs x hx
  have h1 : 0 ≤ s * C.ε := mul_nonneg hs.1 C.pos.le
  refine ⟨⟨C.isCut.nonpos_of_nonpos (by linarith), ?_⟩, by linarith⟩
  show 0 ≤ k (C.motion (s, x)) + C.ε
  nlinarith [hs.2, C.pos]

variable {a : Band k} {b : Band C.fn}

/-- A band and its lowering are null in the same sets that contain the motion. -/
theorem isNullIn_iff (hab : C.Lowers a b) {A : Set N}
    (hA : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, k x = 0 → C.motion (s, x) ∈ A) :
    a.IsNullIn A ↔ b.IsNullIn A :=
  Band.isNullIn_iff_of_homotopy C.continuous_motion C.motion_zero hab
    fun s hs _ hz => hA s hs _ (a.map_eq_zero _ (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))

/-- A band null in the collar is one null in the surface with the discs. -/
theorem isNullIn_lower_iff (hab : C.Lowers a b) :
    b.IsNullIn (lower g C.fn) ↔ a.IsNullIn ({x | k x = 0} ∪ D.discs) := by
  rw [← C.isNullIn_iff hab fun s hs x hx => (C.motion_mem_lower hs hx).1]
  exact ⟨fun ha => ha.of_map C.continuousOn_retract C.mapsTo_retract fun z hz =>
    C.retract_eq (Or.inl (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))),
    fun ha => ha.mono C.subset_lower⟩

/-- A band null below the surface is one null below the bottom. -/
theorem isNullIn_nonpos_iff (hab : C.Lowers a b) :
    b.IsNullIn {x | C.fn x ≤ 0} ↔ a.IsNullIn {x | k x ≤ 0} := by
  refine ⟨fun hb => (C.isNullIn_iff hab fun s hs x hx => (C.motion_mem_lower hs hx).2).2
    (hb.mono fun x (hx : k x + C.ε ≤ 0) => (by linarith [C.pos] : k x ≤ 0)), fun ha => ?_⟩
  exact ha.of_map C.continuous_push.continuousOn C.mapsTo_push fun z hz => (C.push_zero _
    (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))).trans (hab z hz)

/-- A band null below the surface and inside the layer is one null below the bottom there. -/
theorem isNullIn_upper_iff (hab : C.Lowers a b) :
    b.IsNullIn (upper C.fn f₂) ↔ a.IsNullIn (upper k f₂) := by
  refine ⟨fun hb => (C.isNullIn_iff hab fun s hs x hx => ?_).2
    (hb.mono fun x hx => ⟨by linarith [show k x + C.ε ≤ 0 from hx.1, C.pos], hx.2⟩), fun ha => ?_⟩
  · obtain ⟨h1, h2⟩ := C.motion_mem_lower hs hx
    exact ⟨h2, (C.isLayer.pos_of_nonneg _ h1.2).le⟩
  · exact ha.of_map C.continuous_push.continuousOn C.mapsTo_push_upper fun z hz => (C.push_zero _
      (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))).trans (hab z hz)

/-- Lowering keeps disjointness of cores. -/
theorem disjoint_core_iff {a' : Band k} {b' : Band C.fn} (hab : C.Lowers a b)
    (hab' : C.Lowers a' b') : Disjoint a.core a'.core ↔ Disjoint b.core b'.core := by
  rw [show b.core = C.bottom '' a.core from
      ((image_image C.bottom a.toFun _).trans (image_congr hab)).symm,
    show b'.core = C.bottom '' a'.core from
      ((image_image C.bottom a'.toFun _).trans (image_congr hab')).symm]
  rw [disjoint_iff_inter_eq_empty, disjoint_iff_inter_eq_empty,
    ← (show InjOn C.bottom {x | k x = 0} from C.bijOn_motion.injOn).image_inter a.core_subset
      a'.core_subset, image_eq_empty]

variable [T2Space N] [CompactSpace N]

/-- The bottom level moved back to the surface. -/
theorem exists_top (hk : Continuous k) : ∃ φ : N → N, ContinuousOn φ {x | C.fn x = 0} ∧
    MapsTo φ {x | C.fn x = 0} {x | k x = 0} ∧ ∀ x, k x = 0 → φ (C.bottom x) = x := by
  by_cases hN : Nonempty N
  · refine ⟨invFunOn C.bottom {x | k x = 0}, ?_,
      fun x hx => invFunOn_mem (C.bijOn_motion.surjOn hx),
      fun x hx => C.bijOn_motion.injOn.leftInvOn_invFunOn hx⟩
    exact (Jordan.continuousOn_invFunOn (isClosed_eq hk continuous_const).isCompact
      C.continuous_bottom.continuousOn C.bijOn_motion.injOn).mono C.bijOn_motion.image_eq.ge
  · exact ⟨id, continuousOn_id, fun x => (hN ⟨x⟩).elim, fun _ _ => (hN ⟨‹_›⟩).elim⟩

/-- A band and its lowering are essential together. -/
theorem isEssential_iff (hk : Continuous k) (hab : C.Lowers a b) :
    a.IsEssential ↔ b.IsEssential := by
  rw [Band.isEssential_iff, Band.isEssential_iff, not_iff_not]
  obtain ⟨φ, hφ, hφm, hφb⟩ := C.exists_top hk
  refine ⟨fun ha => ha.of_map C.continuous_bottom.continuousOn C.bijOn_motion.mapsTo hab,
    fun hb => hb.of_map hφ hφm fun z hz => ?_⟩
  rw [← hab z hz]
  exact hφb _ (a.map_eq_zero z (Band.norm_mem (mem_sphere_zero_iff_norm.1 hz)))

/-- The bottom level has the weight of the surface. -/
theorem surfaceWeight_eq (hk : Continuous k) :
    surfaceWeight {x | C.fn x = 0} = surfaceWeight {x | k x = 0} := by
  have : CompactSpace {x | k x = 0} :=
    isCompact_iff_compactSpace.1 (isClosed_eq hk continuous_const).isCompact
  exact (surfaceWeight_congr (Continuous.homeoOfEquivCompactToT2
    (f := C.bijOn_motion.equiv _)
    ((C.continuous_bottom.comp continuous_subtype_val).subtype_mk _))).symm

omit [T2Space N] [CompactSpace N] in
/-- The side below the bottom has free groups when the side below the surface has. -/
theorem isFreeGroup_nonpos
    (hfree : ∀ x : {x // k x ≤ 0}, IsFreeGroup (FundamentalGroup {x // k x ≤ 0} x))
    (x : {x // C.fn x ≤ 0}) : IsFreeGroup (FundamentalGroup {x // C.fn x ≤ 0} x) := by
  have hle : ∀ y, C.fn y ≤ 0 → k y ≤ 0 := fun y hy => by
    have h : k y + C.ε ≤ 0 := hy
    linarith [C.pos]
  let i : C({x // C.fn x ≤ 0}, {x // k x ≤ 0}) :=
    ⟨fun y => ⟨y.1, hle y.1 y.2⟩, continuous_subtype_val.subtype_mk fun y => hle y.1 y.2⟩
  have : IsFreeGroup (FundamentalGroup {x // k x ≤ 0} (i x)) := hfree (i x)
  let P : C({x // k x ≤ 0}, {x // C.fn x ≤ 0}) :=
    ⟨fun y => ⟨C.push y, C.mapsTo_push y.2⟩,
      (C.continuous_push.comp continuous_subtype_val).subtype_mk _⟩
  have hPi : ∀ y, P (i y) = y := fun y => Subtype.ext (C.push_eq y.2)
  refine isFreeGroup_of_injective (FundamentalGroup.map i x)
    ((fundamentalGroup_map_injective_iff _ x).2 fun q hq => ?_)
  induction q using Path.Homotopic.Quotient.ind with | mk γ =>
  obtain ⟨K⟩ := Path.Homotopic.Quotient.eq.1 hq
  exact Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun z => P (K z)
    continuous_toFun := P.continuous.comp K.continuous
    map_zero_left := fun s => (congrArg P (K.apply_zero s)).trans (hPi (γ s))
    map_one_left := fun s => (congrArg P (K.apply_one s)).trans (hPi x)
    prop' := fun t s hs => (congrArg P (K.eq_fst t hs)).trans (hPi (γ s)) }⟩

end Collar

end WaldhausenSphere
