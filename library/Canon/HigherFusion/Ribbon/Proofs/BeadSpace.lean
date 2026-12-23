import Canon.HigherFusion.Ribbon.Proofs.BeadTang
import Canon.Lemmas.HigherFusion.Ribbon.FramedSpace
import Canon.Lemmas.HigherFusion.Ribbon.SpreadExtension

/-!
# Spread tubes and tangles with beads over a cell

A framed spread tube in a cell with the rotation `1` has beads when it has a colour and a smooth
height on its set, and a width of zones which depends on the end height and the parameter alone,
such that where the height is within the width of the middle of a gap the point lies in no interval
of the last direction and the height increases along the centre curve of the rescaled coordinates.
With an aligned tangle on its centre it gives the tangle the same colour and height, with beads.

## Main definitions

* `HigherFusion.IsBeadTube`: the conditions.
* `HigherFusion.zoneAt`: the logarithm of the width of the zones at a point.
* `HigherFusion.BeadSpreadSimplex`, `HigherFusion.BeadAlignedSimplex`,
  `HigherFusion.BeadTangleSimplex`: the three kinds of simplices.
* `HigherFusion.beadSpreadSSet`, `HigherFusion.beadAlignedSSet`, `HigherFusion.beadTangleSSet`:
  their simplicial sets over the simplex of parameters.
* `HigherFusion.beadAlignedToTangle`: the tangle with beads of a spread tube with a tangle.
-/

open CategoryTheory Simplicial Opposite HigherBord Set
open scoped ContDiff Topology Matrix

noncomputable section

namespace HigherFusion

variable {S : Type} {c p q r : ℕ} {J : Cell}

/-- A functional positive at the positive direction of rows is positive at that of aligned rows. -/
theorem AreAligned.apply_rowCross_pos {L A : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ} (h : AreAligned L A)
    {ρ : (Fin 3 → ℝ) →L[ℝ] ℝ} (hρ : 0 < ρ (rowCross A)) : 0 < ρ (rowCross L) := by
  let r : Fin 3 → ℝ := fun j => ρ (Pi.single j 1)
  have key : ∀ v, ρ v = r ⬝ᵥ v := fun v => by
    conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show (Pi.single j (v j) : Fin 3 → ℝ) = v j • Pi.single j 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, smul_eq_mul, mul_comm]
  rw [key, ← det_frameMatrix] at hρ ⊢
  have hd := det_movedFrame_pos (L := L) (G := fun _ => frameMatrix A r) (fun _ => hρ)
    (by rwa [planeRows_frameMatrix]) 0
  have he : movedFrame L (fun _ => frameMatrix A r) 0 = frameMatrix L r := by
    rw [movedFrame, show ((0 : unitInterval) : ℝ) = 0 from rfl]
    simp only [sub_zero, one_smul, zero_smul, add_zero]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Ne.isUnit hρ.ne'), Matrix.mul_one]
    ext i j
    cases i using Fin.lastCases with
    | last =>
      exact congrFun ((setPlaneRows_last (frameMatrix A r) L).trans
        ((frameMatrix_two A r).trans (frameMatrix_two L r).symm)) j
    | cast i => simp [frameMatrix, setPlaneRows_castSucc]
  rwa [he] at hd

/-- The width of the zones with the logarithm `u`. -/
def zoneWidth (u : ℝ) : ℝ :=
  (8 + Real.exp u)⁻¹

/-- The width is positive. -/
theorem zoneWidth_pos (u : ℝ) : 0 < zoneWidth u :=
  inv_pos.2 (by positivity)

/-- The width is less than an eighth. -/
theorem zoneWidth_lt (u : ℝ) : zoneWidth u < 8⁻¹ :=
  inv_strictAnti₀ (by norm_num) (lt_add_of_pos_right 8 (Real.exp_pos u))

/-- The value at a point of a function of the end height and the parameter. -/
def zoneAt (J : Cell) (g : ℝ → ExtSimplex J.dim → ℝ) (x : SpacePoint J.dim) : ℝ :=
  g (endHeight J x) x.2

/-- The end height of a further restricted cell is that of the point over the simplex. -/
theorem endHeight_restrictParam_comp (θ : Fin (p + 1) →o Fin (J.dim + 1))
    (α : Fin (q + 1) →o Fin (p + 1)) (x : SpacePoint q) :
    endHeight (J.restrictParam (θ.comp α)) x = endHeight (J.restrictParam θ) (overParam α x) := by
  have h : ∀ s, ExtSimplex.map (θ.comp α) s = ExtSimplex.map θ (ExtSimplex.map α s) := fun s => by
    rw [OrderHom.comp_coe, ExtSimplex.map_comp]
  simp only [endHeight, overParam]
  change Real.smoothTransition (2 * (((J.I 2).b 0 (ExtSimplex.map (θ.comp α) x.2) - x.1 2) /
      ((J.I 2).b 0 (ExtSimplex.map (θ.comp α) x.2) -
        (J.I 2).a 0 (ExtSimplex.map (θ.comp α) x.2)))) /
      (x.1 2 - (J.I 2).a 0 (ExtSimplex.map (θ.comp α) x.2)) +
    Real.smoothTransition (2 * ((x.1 2 - (J.I 2).a (Fin.last _) (ExtSimplex.map (θ.comp α) x.2)) /
      ((J.I 2).b (Fin.last _) (ExtSimplex.map (θ.comp α) x.2) -
        (J.I 2).a (Fin.last _) (ExtSimplex.map (θ.comp α) x.2)))) /
      ((J.I 2).b (Fin.last _) (ExtSimplex.map (θ.comp α) x.2) - x.1 2) = _
  simp only [h]
  rfl

/-- A colour, a height and a width of zones with beads on the spread tube `W`, `φ`, `δ`; the
logarithm of the width is the function `g` of the end height and the parameter. -/
structure IsBeadTube (c : ℕ) (J : Cell) (W : Set (SpacePoint J.dim))
    (φ : SpacePoint J.dim → Fin 2 → ℝ) (δ : SpacePoint J.dim → ℝ)
    (colour : SpacePoint J.dim → Option S) (height : SpacePoint J.dim → ℝ)
    (g : ℝ → ExtSimplex J.dim → ℝ) : Prop where
  isSome_iff : ∀ x, (colour x).isSome ↔ x ∈ W
  colour_eventually : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, colour y = colour x
  height_eq_zero : ∀ x ∉ W, height x = 0
  smooth_height : ContDiffOn ℝ ∞ (fun v => height (spaceRetract v)) (spaceRetract ⁻¹' W)
  smooth_rate : ContDiff ℝ ∞ fun v : ℝ × (Fin (J.dim + 1) → ℝ) => g v.1 (retractToSimplex v.2)
  zone : ∀ x ∈ W, ‖φ x‖ ≤ Real.exp (δ x) → ∀ j < c,
    abs (height x - ((j : ℝ) + 1 / 2)) ≤ zoneWidth (zoneAt J g x) → ¬ J.InSlab 2 x ∧
      ∀ t ∈ Icc (0 : ℝ) 1,
        0 < sliceDeriv height x (rowCross (sliceDeriv φ x - (t • sliceDeriv δ x).smulRight (φ x)))

/-- A spread tube with beads. -/
structure BeadSpreadSimplex (S : Type) (c : ℕ) (J : Cell) (p : ℕ) extends
    FramedSpreadSimplex J p where
  rot_eq : rot = ContinuousMap.const _ 1
  /-- The colour. -/
  colour : SpacePoint p → Option S
  /-- The height. -/
  height : SpacePoint p → ℝ
  /-- The logarithm of the width of the zones, from the end height and the parameter. -/
  zoneRate : ℝ → ExtSimplex p → ℝ
  isBeadTube : IsBeadTube c (J.restrictParam param) W φ δ colour height zoneRate

/-- A spread tube with beads and an aligned tangle on its centre. -/
structure BeadAlignedSimplex (S : Type) (c : ℕ) (J : Cell) (p : ℕ) extends
    FramedAlignedSimplex J p where
  rot_eq : rot = ContinuousMap.const _ 1
  /-- The colour. -/
  colour : SpacePoint p → Option S
  /-- The height. -/
  height : SpacePoint p → ℝ
  /-- The logarithm of the width of the zones, from the end height and the parameter. -/
  zoneRate : ℝ → ExtSimplex p → ℝ
  isBeadTube : IsBeadTube c (J.restrictParam param) W φ δ colour height zoneRate

/-- A framed tangle in a cell with the rotation `1`, a colour and a height with beads, the beads
in no interval. -/
structure BeadTangleSimplex (S : Type) (c : ℕ) (J : Cell) (p : ℕ) extends
    FramedTangleSimplex J p where
  rot_eq : rot = ContinuousMap.const _ 1
  /-- The colour. -/
  colour : SpacePoint p → Option S
  /-- The height. -/
  height : SpacePoint p → ℝ
  isBead : IsBeadHeight c toFramedTangleSimplex.toTangleSimplex.points
    (fun x => tangle.normal (0, x)) (InIntervals tangle.I) colour height

/-- The logarithm of the width of the zones at a point. -/
abbrev BeadSpreadSimplex.zoneLog (a : BeadSpreadSimplex S c J p) : SpacePoint p → ℝ :=
  zoneAt (J.restrictParam a.param) a.zoneRate

/-- The logarithm of the width of the zones is smooth on the box. -/
theorem IsBeadTube.smooth_zone {W : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
    {δ : SpacePoint J.dim → ℝ} {colour : SpacePoint J.dim → Option S}
    {height : SpacePoint J.dim → ℝ} {g : ℝ → ExtSimplex J.dim → ℝ}
    (h : IsBeadTube c J W φ δ colour height g) :
    ContDiffOn ℝ ∞ (fun v => zoneAt J g (spaceRetract v)) (spaceRetract ⁻¹' boxFamily J.I) := by
  refine (h.smooth_rate.comp_contDiffOn (contDiffOn_endHeight.prodMk
    ((contDiff_retractToSimplex _).comp contDiff_snd).contDiffOn)).congr fun v _ => ?_
  exact congrArg (g _) (retractToSimplex_val (retractToSimplex v.2)).symm

/-- The logarithm of the width of the zones is constant in the gaps. -/
theorem IsBeadTube.zone_deriv {W : Set (SpacePoint J.dim)} {φ : SpacePoint J.dim → Fin 2 → ℝ}
    {δ : SpacePoint J.dim → ℝ} {colour : SpacePoint J.dim → Option S}
    {height : SpacePoint J.dim → ℝ} {g : ℝ → ExtSimplex J.dim → ℝ}
    (h : IsBeadTube c J W φ δ colour height g) (x : SpacePoint J.dim) (hx : x ∈ boxFamily J.I)
    (hs : ¬ J.InSlab 2 x) : sliceDeriv (zoneAt J g) x = 0 := by
  have he : zoneAt J g = fun y => g (endHeight J y) (retractToSimplex y.2.1) :=
    funext fun y => congrArg (g _) (retractToSimplex_val y.2).symm
  rw [he]
  exact (sliceDeriv_endHeight h.smooth_rate hx).2 hs

/-- Spread tubes with beads with the same data are equal. -/
@[ext]
theorem BeadSpreadSimplex.ext' {a b : BeadSpreadSimplex S c J p}
    (h₀ : a.toFramedSpreadSimplex = b.toFramedSpreadSimplex) (h₁ : a.colour = b.colour)
    (h₂ : a.height = b.height) (h₃ : a.zoneRate = b.zoneRate) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂ h₃
  rfl

/-- Spread tubes with beads and tangles with the same data are equal. -/
@[ext]
theorem BeadAlignedSimplex.ext' {a b : BeadAlignedSimplex S c J p}
    (h₀ : a.toFramedAlignedSimplex = b.toFramedAlignedSimplex) (h₁ : a.colour = b.colour)
    (h₂ : a.height = b.height) (h₃ : a.zoneRate = b.zoneRate) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂ h₃
  rfl

/-- Tangles with beads in a cell with the same data are equal. -/
@[ext]
theorem BeadTangleSimplex.ext' {a b : BeadTangleSimplex S c J p}
    (h₀ : a.toFramedTangleSimplex = b.toFramedTangleSimplex) (h₁ : a.colour = b.colour)
    (h₂ : a.height = b.height) : a = b := by
  cases a
  cases b
  subst h₀ h₁ h₂
  rfl

/-- Colours, heights and zones restrict along operators on the parameters. -/
theorem IsBeadTube.restrict {θ : Fin (p + 1) →o Fin (J.dim + 1)} {W : Set (SpacePoint p)}
    {φ : SpacePoint p → Fin 2 → ℝ} {δ : SpacePoint p → ℝ} {colour : SpacePoint p → Option S}
    {height : SpacePoint p → ℝ} {g : ℝ → ExtSimplex p → ℝ}
    (h : IsBeadTube c (J.restrictParam θ) W φ δ colour height g)
    (α : Fin (q + 1) →o Fin (p + 1)) :
    IsBeadTube c (J.restrictParam (θ.comp α)) (overParam α ⁻¹' W) (fun x => φ (overParam α x))
      (fun x => δ (overParam α x)) (fun x => colour (overParam α x))
      (fun x => height (overParam α x)) fun t s => g t (ExtSimplex.map α s) where
  isSome_iff _ := h.isSome_iff _
  colour_eventually x hx :=
    (continuous_overParam (p := p) (α : Fin (q + 1) → Fin (p + 1))).tendsto x
      (h.colour_eventually _ hx)
  height_eq_zero _ hx := h.height_eq_zero _ hx
  smooth_height := contDiffOn_comp_overParam (α : Fin (q + 1) → Fin (p + 1)) h.smooth_height
  smooth_rate := by
    have hα : ContDiff ℝ ∞ fun v : ℝ × (Fin (q + 1) → ℝ) =>
        (v.1, ExtSimplex.pushforward α (retractToSimplex v.2).1) :=
      contDiff_fst.prodMk ((ExtSimplex.pushforward α).contDiff.comp
        ((contDiff_retractToSimplex _).comp contDiff_snd))
    change ContDiff ℝ ∞ fun v : ℝ × (Fin (q + 1) → ℝ) =>
      g v.1 (ExtSimplex.map α (retractToSimplex v.2))
    convert h.smooth_rate.comp hα using 1
    funext (v : ℝ × (Fin (q + 1) → ℝ))
    exact congrArg (g v.1)
      (retractToSimplex_val (ExtSimplex.map α (retractToSimplex v.2))).symm
  zone x hx hle j hj hz := by
    have e : zoneAt (J.restrictParam (θ.comp α)) (fun t s => g t (ExtSimplex.map α s)) x =
        zoneAt (J.restrictParam θ) g (overParam α x) :=
      congrArg (fun t => g t (ExtSimplex.map α x.2)) (endHeight_restrictParam_comp θ α x)
    rw [e] at hz
    exact (h.zone (overParam α x) hx hle j hj hz).imp
      (fun hs hs' => hs ((inSlab_restrictParam_comp θ α 2 x).1 hs')) id

/-- The restriction of a spread tube with beads along an operator. -/
def BeadSpreadSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1)) (a : BeadSpreadSimplex S c J p) :
    BeadSpreadSimplex S c J q where
  toFramedSpreadSimplex := a.toFramedSpreadSimplex.restrict α
  rot_eq := (congrArg (rotOver α) a.rot_eq).trans rfl
  colour x := a.colour (overParam α x)
  height x := a.height (overParam α x)
  zoneRate t s := a.zoneRate t (ExtSimplex.map α s)
  isBeadTube := a.isBeadTube.restrict α

/-- The restriction of a spread tube with beads and a tangle along an operator. -/
def BeadAlignedSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadAlignedSimplex S c J p) : BeadAlignedSimplex S c J q where
  toFramedAlignedSimplex := a.toFramedAlignedSimplex.restrict α
  rot_eq := (congrArg (rotOver α) a.rot_eq).trans rfl
  colour x := a.colour (overParam α x)
  height x := a.height (overParam α x)
  zoneRate t s := a.zoneRate t (ExtSimplex.map α s)
  isBeadTube := a.isBeadTube.restrict α

/-- The restriction of a tangle with beads along an operator. -/
def BeadTangleSimplex.restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadTangleSimplex S c J p) : BeadTangleSimplex S c J q where
  toFramedTangleSimplex := a.toFramedTangleSimplex.restrict α
  rot_eq := (congrArg (rotOver α) a.rot_eq).trans rfl
  colour x := a.colour (overParam α x)
  height x := a.height (overParam α x)
  isBead := by
    refine a.isBead.comap (g := overParam α) (τ := ExtSimplex.map α) (fun _ => rfl) ?_
      (A := fun _ => ContinuousLinearMap.id ℝ _) (fun x => hasFDerivAt_id x.1) (fun _ => by simp)
      (fun x hx => ?_) fun x _ hc => hc
    · exact contDiff_fst.prodMk ((ExtSimplex.pushforward α).contDiff.comp
        ((contDiff_retractToSimplex _).comp contDiff_snd))
    · exact (OrientedTangSimplex.spatial_normal _ _ hx).trans
        (ContinuousLinearMap.comp_id _).symm

/-- The logarithm of the width of a restriction at a point. -/
theorem BeadSpreadSimplex.zoneLog_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadSpreadSimplex S c J p) (x : SpacePoint q) :
    (a.restrict α).zoneLog x = a.zoneLog (overParam α x) :=
  congrArg (fun t => a.zoneRate t (ExtSimplex.map α x.2))
    (endHeight_restrictParam_comp a.param α x)

/-- Restriction of spread tubes with beads along the identity changes nothing. -/
theorem BeadSpreadSimplex.restrict_id (a : BeadSpreadSimplex S c J p) :
    a.restrict OrderHom.id = a :=
  BeadSpreadSimplex.ext' a.toFramedSpreadSimplex.restrict_id
    (funext fun x => congrArg a.colour (overParam_id x))
    (funext fun x => congrArg a.height (overParam_id x))
    (funext fun t => funext fun s => congrArg (a.zoneRate t) (ExtSimplex.map_id s))

/-- Restriction of spread tubes with beads in two steps is restriction along the composite. -/
theorem BeadSpreadSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : BeadSpreadSimplex S c J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  BeadSpreadSimplex.ext' (a.toFramedSpreadSimplex.restrict_comp α β)
    (funext fun x => congrArg a.colour (overParam_comp α β x))
    (funext fun x => congrArg a.height (overParam_comp α β x))
    (funext fun t => funext fun s => congrArg (a.zoneRate t) (ExtSimplex.map_comp β α s))

/-- Restriction of tangles with beads along the identity changes nothing. -/
theorem BeadTangleSimplex.restrict_id (a : BeadTangleSimplex S c J p) :
    a.restrict OrderHom.id = a :=
  BeadTangleSimplex.ext' a.toFramedTangleSimplex.restrict_id
    (funext fun x => congrArg a.colour (overParam_id x))
    (funext fun x => congrArg a.height (overParam_id x))

/-- Restriction of tangles with beads in two steps is restriction along the composite. -/
theorem BeadTangleSimplex.restrict_comp (α : Fin (q + 1) →o Fin (p + 1))
    (β : Fin (r + 1) →o Fin (q + 1)) (a : BeadTangleSimplex S c J p) :
    a.restrict (α.comp β) = (a.restrict α).restrict β :=
  BeadTangleSimplex.ext' (a.toFramedTangleSimplex.restrict_comp α β)
    (funext fun x => congrArg a.colour (overParam_comp α β x))
    (funext fun x => congrArg a.height (overParam_comp α β x))

/-- The spread tube with beads under one with a tangle. -/
def BeadAlignedSimplex.toBeadSpread (a : BeadAlignedSimplex S c J p) :
    BeadSpreadSimplex S c J p where
  toFramedSpreadSimplex := a.toFramedAlignedSimplex.toFramedSpread
  rot_eq := a.rot_eq
  colour := a.colour
  height := a.height
  zoneRate := a.zoneRate
  isBeadTube := a.isBeadTube

/-- The tangle with beads of a spread tube with beads and a tangle. -/
def BeadAlignedSimplex.toBeadTangle (a : BeadAlignedSimplex S c J p) :
    BeadTangleSimplex S c J p where
  toFramedTangleSimplex := a.toFramedAlignedSimplex.toFramedTangle
  rot_eq := a.rot_eq
  colour := colourOn a.toAlignedSimplex.toTangle.points a.colour
  height := a.toAlignedSimplex.toTangle.points.indicator a.height
  isBead := by
    have hW := fun x (hx : x ∈ a.toAlignedSimplex.toTangle.points) =>
      a.toAlignedSimplex.mem_of_mem_points hx
    have hφ : ∀ x ∈ a.toAlignedSimplex.toTangle.points, a.φ x = 0 := fun x hx =>
      ((a.mem_iff _).1 hx).2
    have hz : ∀ x ∈ a.toAlignedSimplex.toTangle.points,
        Bead.IsMiddle c (a.toAlignedSimplex.toTangle.points.indicator a.height x) →
        ¬ (J.restrictParam a.param).InSlab 2 x ∧
          0 < sliceDeriv a.height x (rowCross (sliceDeriv a.φ x)) := by
      rintro x hx ⟨j, hj, e⟩
      rw [indicator_of_mem hx] at e
      obtain ⟨hs, hpos⟩ := a.isBeadTube.zone x (hW x hx)
        (by rw [hφ x hx, norm_zero]; exact (Real.exp_pos _).le) j hj
        (by rw [e, sub_self, abs_zero]; exact (zoneWidth_pos _).le)
      refine ⟨hs, ?_⟩
      have h₀ := hpos 0 ⟨le_rfl, zero_le_one⟩
      simp at h₀
      exact h₀
    refine ⟨fun x => ?_, fun x hx => ?_, fun x hx => indicator_of_notMem hx _,
      ⟨a.W, a.height, a.isSpreadTube.isOpen, hW, a.isBeadTube.smooth_height,
        fun x hx => (indicator_of_mem hx _).symm, fun x hx hm => ?_⟩, fun x hx hm hc => ?_⟩
    · show (colourOn a.toAlignedSimplex.toTangle.points a.colour x).isSome ↔
        x ∈ a.toAlignedSimplex.toTangle.points
      by_cases hx : x ∈ a.toAlignedSimplex.toTangle.points
      · rw [colourOn_of_mem _ hx]
        exact iff_of_true ((a.isBeadTube.isSome_iff x).2 (hW x hx)) hx
      · rw [colourOn_of_notMem _ hx]
        exact iff_of_false (by simp) hx
    · filter_upwards [nhdsWithin_le_nhds (a.isBeadTube.colour_eventually x (hW x hx)),
        self_mem_nhdsWithin] with y hy (hy' : y ∈ a.toAlignedSimplex.toTangle.points)
      rw [colourOn_of_mem _ hy',
        colourOn_of_mem _ (show x ∈ a.toAlignedSimplex.toTangle.points from hx)]
      exact hy
    · exact (a.aligned _ hx).symm.apply_rowCross_pos (hz x hx hm).2
    · obtain ⟨i, j, h⟩ := hc
      have hs : (J.restrictParam a.param).InSlab i x :=
        ⟨j, (congrArg (fun I => (I i).a j x.2) a.tangle_I).symm.trans_le h.1,
          h.2.trans_eq (congrArg (fun I => (I i).b j x.2) a.tangle_I)⟩
      have ht := (a.isSpreadTube.subset (hW x hx)).2
      fin_cases i
      · exact ht.1 hs
      · exact ht.2 hs
      · exact (hz x hx hm).1 hs

/-- The tangle with beads of a restriction is the restriction of the tangle with beads. -/
theorem BeadAlignedSimplex.toBeadTangle_restrict (α : Fin (q + 1) →o Fin (p + 1))
    (a : BeadAlignedSimplex S c J p) :
    (a.restrict α).toBeadTangle = a.toBeadTangle.restrict α :=
  BeadTangleSimplex.ext' (a.toFramedAlignedSimplex.toFramedTangle_restrict α)
    (colourOn_comp (overParam α) a.toAlignedSimplex.toTangle.points a.colour)
    (funext fun _ => (Set.indicator_comp_right (s := a.toAlignedSimplex.toTangle.points)
      (overParam α) (g := a.height)))

variable (S c J)

/-- The spread tubes with beads over the parameters of a cell, as a simplicial set. -/
def beadSpreadSSet : SSet.{0} where
  obj L := BeadSpreadSimplex S c J L.unop.len
  map f := TypeCat.ofHom (BeadSpreadSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The spread tubes with beads and tangles over the parameters of a cell, as a simplicial set. -/
def beadAlignedSSet : SSet.{0} where
  obj L := BeadAlignedSimplex S c J L.unop.len
  map f := TypeCat.ofHom (BeadAlignedSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact BeadAlignedSimplex.ext'
      (FramedAlignedSimplex.ext'
        (AlignedSimplex.ext' a.toSpreadSimplex.restrict_id
          (OrientedTangSimplex.spatial_id a.tangle))
        (rotOver_id a.rot) (funext fun x => congrArg a.frame (overParam_id x)))
      (funext fun x => congrArg a.colour (overParam_id x))
      (funext fun x => congrArg a.height (overParam_id x))
      (funext fun t => funext fun s => congrArg (a.zoneRate t) (ExtSimplex.map_id s))
  map_comp f g := by
    ext a : 3
    exact BeadAlignedSimplex.ext'
      (FramedAlignedSimplex.ext'
        (AlignedSimplex.ext'
          (a.toSpreadSimplex.restrict_comp f.unop.toOrderHom g.unop.toOrderHom)
          (OrientedTangSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom a.tangle))
        (rotOver_comp f.unop.toOrderHom g.unop.toOrderHom a.rot)
        (funext fun x => congrArg a.frame (overParam_comp f.unop.toOrderHom g.unop.toOrderHom x)))
      (funext fun x => congrArg a.colour (overParam_comp f.unop.toOrderHom g.unop.toOrderHom x))
      (funext fun x => congrArg a.height (overParam_comp f.unop.toOrderHom g.unop.toOrderHom x))
      (funext fun t => funext fun s => congrArg (a.zoneRate t)
        (ExtSimplex.map_comp g.unop.toOrderHom f.unop.toOrderHom s))

/-- The tangles with beads over the parameters of a cell, as a simplicial set. -/
def beadTangleSSet : SSet.{0} where
  obj L := BeadTangleSimplex S c J L.unop.len
  map f := TypeCat.ofHom (BeadTangleSimplex.restrict f.unop.toOrderHom)
  map_id L := by
    ext a : 3
    exact a.restrict_id
  map_comp f g := by
    ext a : 3
    exact a.restrict_comp f.unop.toOrderHom g.unop.toOrderHom

/-- The operator of a spread tube with beads. -/
def beadSpreadProj : beadSpreadSSet S c J ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

/-- The operator of a tangle with beads. -/
def beadTangleProj : beadTangleSSet S c J ⟶ Δ[J.dim] where
  app _ := TypeCat.ofHom fun a => paramSimplex J a.param
  naturality _ _ _ := rfl

/-- Forgetting the tangle of a spread tube with beads. -/
def beadAlignedToSpread : beadAlignedSSet S c J ⟶ beadSpreadSSet S c J where
  app _ := TypeCat.ofHom BeadAlignedSimplex.toBeadSpread
  naturality _ _ _ := rfl

/-- The tangle with beads of a spread tube with beads and a tangle. -/
def beadAlignedToTangle : beadAlignedSSet S c J ⟶ beadTangleSSet S c J where
  app _ := TypeCat.ofHom BeadAlignedSimplex.toBeadTangle
  naturality _ _ f := by
    ext a : 3
    exact BeadAlignedSimplex.toBeadTangle_restrict f.unop.toOrderHom a

/-- Forgetting the tangle and taking it are over the same parameters. -/
theorem beadAlignedToSpread_proj :
    beadAlignedToSpread S c J ≫ beadSpreadProj S c J =
      beadAlignedToTangle S c J ≫ beadTangleProj S c J :=
  rfl

end HigherFusion

end
