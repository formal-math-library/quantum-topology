import Canon.Bridge.Proofs.Skein.Ribbon.StraightLevels.MovedPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.ShowsInCube
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Horizontal shifts in the middle square of a slab

The middle square of a slab is the part of the plane of the drawing that the middle part of a slice
has at the heights of its elementary tangle. Two functions on the square shift the strands and the
coupons in it horizontally. When they agree at the ports to first order and the shifts keep what
is in the square apart, they move the graph.

## Main definitions

* `RibbonSkein.OtherBridge.squareChart`, `squareCoords`: the middle square and its coordinates.
* `RibbonSkein.OtherBridge.planeShift`: the shift of space by a function on the square.

## Main results

* `RibbonSkein.OtherBridge.exists_isMovedIn_shift`.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace RibbonSkein.OtherBridge

open Canon (TangleEnd ClosedEmbeddedRibbonGraph ManifoldOrientation CouponLabel)
open Canon.Skein (RibbonPicture SpacePicture IsPositiveEmbedding columnBox isCompact_columnBox)
open Canon.Skein.RibbonExamples (Space)
open RibbonGraphB (smoothStep contDiff_smoothStep smoothStep_of_le smoothStep_of_ge)

universe u v w

/-- The middle square of a slab. -/
def squareChart (a b : ℝ) (x : ℝ × ℝ) : Space := !₂[x.1 / 2, a + (b - a) * (1 / 2 + x.2 / 4), 0]

/-- The coordinates of the middle square, on all of space. -/
def squareCoords (a b : ℝ) (q : Space) : ℝ × ℝ := (2 * q 0, 4 * (q 1 - a) / (b - a) - 2)

/-- A neighbourhood of the middle square. -/
def squareBox (a b : ℝ) : Set Space :=
  {q | |q 2| ≤ 1 / 2 ∧ squareCoords a b q ∈ Icc (0 : ℝ × ℝ) 1}

/-- One near the plane of the drawing, zero away from it. -/
def depthCutoff (z : ℝ) : ℝ :=
  smoothStep (-(1 / 4)) (-(1 / 8)) z * (1 - smoothStep (1 / 8) (1 / 4) z)

/-- The shift along the first coordinate by a function on the middle square. -/
def planeShift (a b : ℝ) (h : ℝ × ℝ → ℝ) (s : ℝ) (q : Space) : Space :=
  q + (s * (depthCutoff (q 2) * (h (squareCoords a b q) / 2))) • EuclideanSpace.single 0 1

variable {a b : ℝ} {h : ℝ × ℝ → ℝ}

theorem squareCoords_squareChart (hab : a < b) (x : ℝ × ℝ) :
    squareCoords a b (squareChart a b x) = x := by
  have : b - a ≠ 0 := (sub_pos.2 hab).ne'
  refine Prod.ext ?_ ?_ <;> simp [squareCoords, squareChart]
  · ring
  · field_simp
    ring

theorem squareChart_mem (hab : a < b) {x : ℝ × ℝ} (hx : x ∈ Icc (0 : ℝ × ℝ) 1) :
    squareChart a b x ∈ squareBox a b :=
  ⟨by simp [squareChart], by rw [squareCoords_squareChart hab]; exact hx⟩

theorem squareBox_subset (hab : a < b) : squareBox a b ⊆ columnBox a b := by
  intro q ⟨hz, ⟨h0, h1⟩, h2, h3⟩
  have hba : 0 < b - a := sub_pos.2 hab
  simp only [squareCoords, Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h0 h1 h2 h3
  have h1' : 2 * (b - a) ≤ 4 * (q 1 - a) := (le_div_iff₀ hba).1 (by linarith)
  have h3' : 4 * (q 1 - a) ≤ 3 * (b - a) := (div_le_iff₀ hba).1 (by linarith)
  exact ⟨abs_le.2 ⟨by linarith, by linarith⟩, hz.trans (by norm_num), by linarith, by linarith⟩

theorem isClosed_squareBox (a b : ℝ) : IsClosed (squareBox a b) := by
  refine (isClosed_le (f := fun q : Space => |q 2|) (by fun_prop) continuous_const).inter
    (isClosed_Icc.preimage ?_)
  unfold squareCoords
  fun_prop

theorem isCompact_squareBox (hab : a < b) : IsCompact (squareBox a b) :=
  (isCompact_columnBox a b).of_isClosed_subset (isClosed_squareBox a b) (squareBox_subset hab)

theorem contDiff_planeShift (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ fun p : ℝ × Space => planeShift a b h p.1 p.2 := by
  have hc : ContDiff ℝ ∞ depthCutoff :=
    (contDiff_smoothStep _ _).mul (contDiff_const.sub (contDiff_smoothStep _ _))
  have hs : ContDiff ℝ ∞ fun p : ℝ × Space => squareCoords a b p.2 := by
    unfold squareCoords; fun_prop
  exact contDiff_snd.add ((contDiff_fst.mul ((hc.comp (by fun_prop)).mul
    ((hh.comp hs).div_const _))).smul contDiff_const)

theorem planeShift_zero (q : Space) : planeShift a b h 0 q = q := by simp [planeShift]

/-- Outside the neighbourhood of the square nothing moves. -/
theorem planeShift_of_notMem (h0 : ∀ x, x ∉ Icc (0 : ℝ × ℝ) 1 → h x = 0) (s : ℝ) {q : Space}
    (hq : q ∉ squareBox a b) : planeShift a b h s q = q := by
  by_cases hz : |q 2| ≤ 1 / 2
  · simp [planeShift, h0 _ fun hx => hq ⟨hz, hx⟩]
  · have : depthCutoff (q 2) = 0 := by
      rcases lt_abs.1 (not_le.1 hz) with h' | h'
      · rw [depthCutoff, smoothStep_of_ge (a := 1 / 8)
            (by norm_num) (by linarith), sub_self, mul_zero]
      · rw [depthCutoff, smoothStep_of_le (by norm_num) (by linarith), zero_mul]
    simp [planeShift, this]

theorem fderiv_planeShift_of_notMem (h0 : ∀ x, x ∉ Icc (0 : ℝ × ℝ) 1 → h x = 0) (s : ℝ) {q : Space}
    (hq : q ∉ squareBox a b) (v : Space) : fderiv ℝ (planeShift a b h s) q v = v := by
  have : planeShift a b h s =ᶠ[𝓝 q] id := by
    filter_upwards [(isClosed_squareBox a b).isOpen_compl.mem_nhds hq] with p hp
    exact planeShift_of_notMem h0 s hp
  rw [this.fderiv_eq, fderiv_id]
  rfl

theorem planeShift_squareChart (hab : a < b) (s : ℝ) (x : ℝ × ℝ) :
    planeShift a b h s (squareChart a b x) = squareChart a b (x.1 + s * h x, x.2) := by
  have h1 : depthCutoff 0 = 1 := by
    rw [depthCutoff, smoothStep_of_ge (by norm_num) (by norm_num),
      smoothStep_of_le (by norm_num) (by norm_num)]
    norm_num
  simp only [planeShift, squareCoords_squareChart hab]
  ext j
  fin_cases j <;> simp [squareChart, h1]
  ring

/-- On the square the shift is triangular. -/
theorem fderiv_planeShift (hab : a < b) (hh : ContDiff ℝ ∞ h) (s : ℝ) (x : ℝ × ℝ) (v : Space) :
    fderiv ℝ (planeShift a b h s) (squareChart a b x) v =
      v + (s / 2 * fderiv ℝ h x (2 * v 0, 4 * v 1 / (b - a))) • EuclideanSpace.single 0 1 := by
  set L : Space →L[ℝ] ℝ × ℝ := ((2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod
    ((4 / (b - a)) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))
  have hcoord : ∀ q : Space, squareCoords a b q = L q + (0, -4 * a / (b - a) - 2) := fun q => by
    refine Prod.ext ?_ ?_ <;> simp [squareCoords, L]
    ring
  have hev : planeShift a b h s =ᶠ[𝓝 (squareChart a b x)]
      fun q => q + (s / 2 * h (squareCoords a b q)) • EuclideanSpace.single 0 1 := by
    have hz : squareChart a b x ∈ {q : Space | |q 2| < 1 / 8} := by simp [squareChart]
    filter_upwards [(isOpen_lt (by fun_prop) continuous_const).mem_nhds hz] with q hq
    obtain ⟨h1, h2⟩ := abs_lt.1 hq
    have : depthCutoff (q 2) = 1 := by
      rw [depthCutoff, smoothStep_of_ge (by norm_num) (by linarith),
        smoothStep_of_le (by norm_num) (by linarith)]
      norm_num
    simp only [planeShift, this]
    congr 1
    ring_nf
  have hH : HasFDerivAt (fun q : Space => q + (s / 2 * h (squareCoords a b q)) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (ContinuousLinearMap.id ℝ Space + ((s / 2) • (fderiv ℝ h x).comp L).smulRight
        (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) (squareChart a b x) := by
    have h1 : HasFDerivAt (squareCoords a b) L (squareChart a b x) := by
      rw [funext hcoord]
      exact L.hasFDerivAt.add_const _
    have h2 : HasFDerivAt h (fderiv ℝ h x) (squareCoords a b (squareChart a b x)) := by
      rw [squareCoords_squareChart hab]
      exact (hh.differentiable (by simp) x).hasFDerivAt
    exact (hasFDerivAt_id _).add (((h2.comp _ h1).const_mul (s / 2)).smul_const _)
  rw [hev.fderiv_eq, hH.fderiv]
  have e : L v = (2 * v 0, 4 * v 1 / (b - a)) := by
    refine Prod.ext ?_ ?_ <;> simp [L]
    ring
  show v + (s / 2 * fderiv ℝ h x (L v)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) = _
  rw [e]

/-- A shift that does not turn back on the square is immersive there. -/
theorem injective_fderiv_planeShift (hab : a < b) (hh : ContDiff ℝ ∞ h) {s : ℝ} {x : ℝ × ℝ}
    (hpos : 0 < 1 + s * fderiv ℝ h x (1, 0)) :
    Injective (fderiv ℝ (planeShift a b h s) (squareChart a b x)) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_planeShift hab hh] at hv
  have h1 : v 1 = 0 := by simpa using congrArg (fun z : Space => z 1) hv
  have h2 : v 2 = 0 := by simpa using congrArg (fun z : Space => z 2) hv
  have h0 := congrArg (fun z : Space => z 0) hv
  have e : fderiv ℝ h x (2 * v 0, 4 * v 1 / (b - a)) = 2 * v 0 * fderiv ℝ h x (1, 0) := by
    rw [h1, mul_zero, zero_div, ← smul_eq_mul (2 * v 0), ← map_smul]
    simp
  have h0' : v 0 * (1 + s * fderiv ℝ h x (1, 0)) = 0 := by
    simp [e] at h0
    linarith
  have h0'' := (mul_eq_zero.1 h0').resolve_right hpos.ne'
  ext j
  fin_cases j <;> assumption

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {φ : Space → M}
  {T : ClosedEmbeddedRibbonGraph κ Coupon I M}

/-- The shift of a point of the square. -/
def shiftPoint (h : ℝ × ℝ → ℝ) (s : ℝ) (x : ℝ × ℝ) : ℝ × ℝ := (x.1 + s * h x, x.2)

/-- What is asked of a shift of the points `S` of the square. -/
structure IsShift (h : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ)) : Prop where
  contDiff : ContDiff ℝ ∞ h
  eq_zero : ∀ x, x ∉ Icc (0 : ℝ × ℝ) 1 → h x = 0
  pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, 0 < 1 + s * fderiv ℝ h x (1, 0)
  mem : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, shiftPoint h s x ∈ Icc (0 : ℝ × ℝ) 1
  injOn : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (shiftPoint h s) S

/-- Shifts move what lies in the square inside the neighbourhood, and fix the rest. -/
theorem IsShift.mem_or {S : Set (ℝ × ℝ)} (hh : IsShift h S) (hab : a < b) {A : Set Space}
    (hA : A ∩ squareBox a b ⊆ squareChart a b '' S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {q : Space}
    (hq : q ∈ A) :
    (q ∉ squareBox a b ∧ planeShift a b h s q = q) ∨
      ∃ x ∈ S, q = squareChart a b x ∧ planeShift a b h s q = squareChart a b (shiftPoint h s x) ∧
        planeShift a b h s q ∈ squareBox a b := by
  by_cases hb : q ∈ squareBox a b
  · obtain ⟨x, hx, rfl⟩ := hA ⟨hq, hb⟩
    exact Or.inr ⟨x, hx, rfl, planeShift_squareChart hab s x,
      planeShift_squareChart hab s x ▸ squareChart_mem hab (hh.mem s hs x hx)⟩
  · exact Or.inl ⟨hb, planeShift_of_notMem hh.eq_zero s hb⟩

theorem squareChart_injective (hab : a < b) : Injective (squareChart a b) :=
  LeftInverse.injective (squareCoords_squareChart hab)

/-- A shift is injective on points whose part near the square lies in the points shifted. -/
theorem IsShift.injOn_planeShift {S : Set (ℝ × ℝ)} (hh : IsShift h S) (hab : a < b) {A : Set Space}
    (hA : A ∩ squareBox a b ⊆ squareChart a b '' S) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    InjOn (planeShift a b h s) A := fun q hq q' hq' he => by
  rcases hh.mem_or hab hA hs hq with ⟨hb, e⟩ | ⟨x, hx, rfl, e, e'⟩ <;>
    rcases hh.mem_or hab hA hs hq' with ⟨hb', d⟩ | ⟨x', hx', rfl, d, d'⟩
  · rwa [e, d] at he
  · exact absurd (by rw [← e, he]; exact d') hb
  · exact absurd (by rw [← d, ← he]; exact e') hb'
  · rw [e, d] at he
    rw [hh.injOn s hs hx hx' (squareChart_injective hab he)]

/-- **Moving by shifts of the square.** -/
theorem exists_isMovedIn_shift [T2Space M] (hφ : IsPositiveEmbedding o φ) (hab : a < b)
    {f g : ℝ × ℝ → ℝ} {S W : Set (ℝ × ℝ)} (hf : IsShift f S) (hg : IsShift g W)
    (hS : strandSet φ T ∩ squareBox a b ⊆ squareChart a b '' S)
    (hW : couponSet φ T ∩ squareBox a b ⊆ squareChart a b '' W)
    (hcol : ∀ c, (∃ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b) →
      ∀ p ∈ Icc (0 : ℝ × ℝ) 1, T.1.coupon c p ∈ φ '' columnBox a b)
    (hapart : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ S, ∀ x' ∈ W, shiftPoint f s x = shiftPoint g s x' → x = x')
    (hport : ∀ c (p : (T.1.label c).Port) x, x ∈ Icc (0 : ℝ × ℝ) 1 →
      φ (squareChart a b x) = T.1.coupon c ((T.1.label c).portPoint p) →
        f x = g x ∧ fderiv ℝ f x = fderiv ℝ g x) :
    ∃ T', IsMovedIn φ (columnBox a b) T T' ∧ (spacePicture φ T').restrict (columnBox a b) =
      (movePoint (planeShift a b f 1) '' ((spacePicture φ T).restrict (columnBox a b)).ribbons,
        (fun c => (planeShift a b g 1 ∘ c.1, c.2)) ''
          ((spacePicture φ T).restrict (columnBox a b)).coupons) := by
  let m : SpaceMove φ T :=
    { strandFamily := fun s => planeShift a b f s
      couponFamily := fun s => planeShift a b g s
      supp := squareBox a b
      isCompact_supp := isCompact_squareBox hab
      smooth_strandFamily := contDiff_planeShift hf.contDiff
      smooth_couponFamily := contDiff_planeShift hg.contDiff
      strandFamily_zero := planeShift_zero
      couponFamily_zero := planeShift_zero
      strandFamily_of_notMem := fun s q hq => planeShift_of_notMem hf.eq_zero s hq
      couponFamily_of_notMem := fun s q hq => planeShift_of_notMem hg.eq_zero s hq
      immersed_strand := fun s hs q hq => by
        rcases hf.mem_or hab hS hs hq with ⟨hb, -⟩ | ⟨x, hx, rfl, -⟩
        · intro v v' he
          simpa only [fderiv_planeShift_of_notMem hf.eq_zero s hb] using he
        · exact injective_fderiv_planeShift hab hf.contDiff (hf.pos s hs x hx)
      immersed_coupon := fun s hs q hq => by
        rcases hg.mem_or hab hW hs hq with ⟨hb, -⟩ | ⟨x, hx, rfl, -⟩
        · intro v v' he
          simpa only [fderiv_planeShift_of_notMem hg.eq_zero s hb] using he
        · exact injective_fderiv_planeShift hab hg.contDiff (hg.pos s hs x hx)
      injOn_strand := fun s hs => hf.injOn_planeShift hab hS hs
      injOn_coupon := fun s hs => hg.injOn_planeShift hab hW hs
      eq_of_eq := fun s hs q hq q' hq' he => by
        rcases hf.mem_or hab hS hs hq with ⟨hb, e⟩ | ⟨x, hx, rfl, e, e'⟩ <;>
          rcases hg.mem_or hab hW hs hq' with ⟨hb', d⟩ | ⟨x', hx', rfl, d, d'⟩
        · rwa [e, d] at he
        · exact absurd (by rw [← e, he]; exact d') hb
        · exact absurd (by rw [← d, ← he]; exact e') hb'
        · rw [e, d] at he
          rw [hapart s hs x hx x' hx' (squareChart_injective hab he)]
      agree := fun s hs q c p hq => by
        by_cases hb : q ∈ squareBox a b
        · obtain ⟨x, -, rfl⟩ := hW ⟨mem_iUnion.2 ⟨c, _, CouponLabel.portPoint_mem _ p, hq.symm⟩, hb⟩
          obtain ⟨hv, hd⟩ := hport c p x (squareCoords_squareChart hab x ▸ hb.2) hq
          refine ⟨by rw [planeShift_squareChart hab, planeShift_squareChart hab, hv],
            fun v _ => ⟨1, one_pos, ?_⟩⟩
          rw [fderiv_planeShift hab hf.contDiff, fderiv_planeShift hab hg.contDiff, hd, one_smul]
        · refine ⟨by rw [planeShift_of_notMem hf.eq_zero s hb,
            planeShift_of_notMem hg.eq_zero s hb], fun v _ => ⟨1, one_pos, ?_⟩⟩
          rw [fderiv_planeShift_of_notMem hf.eq_zero s hb,
            fderiv_planeShift_of_notMem hg.eq_zero s hb, one_smul] }
  obtain ⟨T', hT', -, hpic⟩ := m.exists_isMovedIn hφ (squareBox_subset hab) (fun q hq hq' => by
      rcases hf.mem_or hab hS (right_mem_Icc.2 zero_le_one) hq with ⟨-, e⟩ | ⟨x, -, -, -, e⟩
      · show planeShift a b f 1 q ∈ columnBox a b
        rwa [e]
      · exact squareBox_subset hab e)
    fun c hc p hp => by
      obtain ⟨q, hq, he⟩ := hcol c hc p hp
      refine ⟨q, hq, he.symm, ?_⟩
      rcases hg.mem_or hab hW (right_mem_Icc.2 zero_le_one)
          (mem_iUnion.2 ⟨c, p, hp, he.symm⟩ : q ∈ couponSet φ T) with ⟨-, e⟩ | ⟨x, -, -, -, e⟩
      · show planeShift a b g 1 q ∈ columnBox a b
        rwa [e]
      · exact squareBox_subset hab e
  exact ⟨T', hT', hpic⟩

end RibbonSkein.OtherBridge
