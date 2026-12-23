/-
The drawing of an arch with a coupon on the bottom face.
-/
import Canon.Lemmas.DefectTQFT.FRS.ArcBall.Diagram

/-!
# The drawing of an arch over the bottom face

The tube of the cube turned upside down by `(x, y, z) ↦ (1 - x, y, 1 - z)` carries two bands that
go down to the bottom face from the two bases of a coupon in its middle, both directed away
from it.

## Main definitions

* `DefectTQFT.ArchExample.archTube`: the tube.
* `DefectTQFT.ArchExample.archDiagram`: the drawing.
-/

open CategoryTheory MonoidalCategory CGP.UnitBall RibbonGraphB Set Filter DefectTQFT.ArcBall
open scoped ContDiff Topology

noncomputable section

universe v u

namespace DefectTQFT.ArchExample

/-- The half turn of the cube about its middle line in the direction `y`. -/
def cubeTurn (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 - p.1, p.2.1, 1 - p.2.2)

/-- Its linear part. -/
def cubeTurnLin : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (-ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (-((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))

theorem cubeTurnLin_apply (p : ℝ × ℝ × ℝ) : cubeTurnLin p = (-p.1, p.2.1, -p.2.2) := rfl

theorem cubeTurn_cubeTurn (p : ℝ × ℝ × ℝ) : cubeTurn (cubeTurn p) = p := by
  simp [cubeTurn]

theorem cubeTurn_eq : cubeTurn = fun p => cubeTurnLin p + ((1, 0, 1) : ℝ × ℝ × ℝ) := by
  funext p
  simp [cubeTurn, cubeTurnLin_apply]
  constructor <;> ring

theorem hasFDerivAt_cubeTurn (p : ℝ × ℝ × ℝ) : HasFDerivAt cubeTurn cubeTurnLin p := by
  rw [cubeTurn_eq]
  exact cubeTurnLin.hasFDerivAt.add_const _

theorem contDiff_cubeTurn : ContDiff ℝ ∞ cubeTurn := by
  rw [cubeTurn_eq]
  exact cubeTurnLin.contDiff.add contDiff_const

theorem cubeTurn_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) : cubeTurn p ∈ openCube := by
  obtain ⟨⟨⟨a1, a2⟩, b1, b2⟩, c1, c2⟩ := hp
  exact ⟨⟨⟨show (0 : ℝ) < 1 - p.1 by linarith, show 1 - p.1 < 1 by linarith⟩, b1, b2⟩,
    show (0 : ℝ) < 1 - p.2.2 by linarith, show 1 - p.2.2 < 1 by linarith⟩

/-- The tube about the arch. -/
def archTube (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cubeTurn (cupTube p)

theorem contDiff_archTube : ContDiff ℝ ∞ archTube :=
  contDiff_cubeTurn.comp contDiff_cupTube

theorem fderiv_archTube (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ archTube p v = cubeTurnLin (fderiv ℝ cupTube p v) := by
  rw [show archTube = cubeTurn ∘ cupTube from rfl, fderiv_comp p
    (hasFDerivAt_cubeTurn _).differentiableAt (contDiff_cupTube.differentiable (by simp) p),
    (hasFDerivAt_cubeTurn _).fderiv]
  rfl

theorem fderiv_archTube_two (p : ℝ × ℝ × ℝ) : fderiv ℝ archTube p (0, 1, 0) = (0, 1, 0) := by
  simp [fderiv_archTube, fderiv_cupTube_two, cubeTurnLin_apply]

theorem det3_fderiv_archTube_pos {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    0 < det3 (fderiv ℝ archTube p (1, 0, 0)) (fderiv ℝ archTube p (0, 1, 0))
      (fderiv ℝ archTube p (0, 0, 1)) := by
  have h := det3_fderiv_cupTube_pos hp
  simp only [fderiv_archTube, cubeTurnLin_apply, det3] at h ⊢
  linarith

theorem injOn_archTube : InjOn archTube tubeDomain := fun _ hp _ hq h =>
  injOn_cupTube hp hq ((cubeTurn_cubeTurn _).symm.trans
    ((congrArg cubeTurn h).trans (cubeTurn_cubeTurn _)))

theorem archTube_mem_openCube {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : archTube p ∈ openCube :=
  cubeTurn_mem_openCube (cubeTube_mem_openCube (mem_tubeDomain_shift hp))

/-- A band, from the coupon at `s = 0` to the bottom face at `s = 1`. -/
def archBand (r : Fin 2) (s : ℝ) : ℝ × ℝ × ℝ :=
  cubeTurn (band r s)

theorem archBand_eq (r : Fin 2) (s : ℝ) : archBand r s = archTube (param r s, 0, 0) := rfl

theorem hasDerivAt_archBand (r : Fin 2) (s : ℝ) :
    HasDerivAt (archBand r)
      ((ribbonSign r * (3 / 4)) • fderiv ℝ archTube (param r s, 0, 0) (1, 0, 0)) s := by
  have h := (hasFDerivAt_cubeTurn (band r s)).comp_hasDerivAt s (hasDerivAt_band r s)
  rw [fderiv_archTube, ← map_smul]
  exact h

theorem archBand_of_ge (r : Fin 2) {s : ℝ} (hs : 4 / 5 ≤ s) (hs' : s ≤ 1) :
    archBand r s = (1 / 2 + ribbonSign r / 4, 1 / 2, 1 / 2 - shift (param r s) ^ 2 / 2) := by
  rw [archBand, band_of_ge r hs hs', cubeTurn]
  ext <;> simp <;> ring

theorem archBand_one (r : Fin 2) :
    archBand r 1 = (1 / 2 + ribbonSign r / 4, 1 / 2, 0) := by
  rw [archBand, band_one, cubeTurn]
  ext <;> simp
  ring

/-- The coupon, of width `1 / 16`, along the tube. -/
def archSquare (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  archTube (q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2))

theorem contDiff_archSquare : ContDiff ℝ ∞ archSquare :=
  contDiff_archTube.comp (by fun_prop)

theorem archSquare_bounds {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    |q.2 / 2 - 1 / 4| ≤ 1 / 4 ∧ |1 / 16 * (q.1 - 1 / 2)| ≤ 1 / 32 := by
  obtain ⟨⟨a0, a1⟩, b0, b1⟩ := hq
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem archSquare_mem {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ((q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2)) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
  obtain ⟨h1, h2⟩ := archSquare_bounds hq
  refine ⟨lt_of_le_of_lt h1 (by norm_num), ?_⟩
  show (0 : ℝ) ^ 2 + (1 / 16 * (q.1 - 1 / 2)) ^ 2 < (1 / 8) ^ 2
  nlinarith [abs_le.1 h2]

theorem fderiv_archSquare (q v : ℝ × ℝ) :
    fderiv ℝ archSquare q v = fderiv ℝ archTube
      (q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2)) (v.2 / 2, 0, 1 / 16 * v.1) := by
  have h : HasFDerivAt (fun q : ℝ × ℝ =>
      ((q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2)) : ℝ × ℝ × ℝ))
      (((2⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((0 : ℝ × ℝ →L[ℝ] ℝ).prod
        ((1 / 16 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ))) q :=
    (((hasFDerivAt_snd (𝕜 := ℝ) (p := q)).const_mul 2⁻¹).sub_const (1 / 4) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => by simp [div_eq_inv_mul])).prodMk
      ((hasFDerivAt_const (0 : ℝ) q).prodMk
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := q)).sub_const (1 / 2)).const_mul (1 / 16 : ℝ)))
  rw [show fderiv ℝ archSquare q = _ from
    (((contDiff_archTube.differentiable (by simp)) _).hasFDerivAt.comp q h).fderiv]
  simp [div_eq_inv_mul]

theorem fderiv_archSquare_fst (q : ℝ × ℝ) :
    fderiv ℝ archSquare q (1, 0) = (1 / 16 : ℝ) • fderiv ℝ archTube
      (q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2)) (0, 0, 1) := by
  rw [fderiv_archSquare, ← map_smul]
  simp

theorem fderiv_archSquare_snd (q : ℝ × ℝ) :
    fderiv ℝ archSquare q (0, 1) = (1 / 2 : ℝ) • fderiv ℝ archTube
      (q.2 / 2 - 1 / 4, 0, 1 / 16 * (q.1 - 1 / 2)) (1, 0, 0) := by
  rw [fderiv_archSquare, ← map_smul]
  simp

theorem archSquare_upward {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    0 < (fderiv ℝ archSquare q (0, 1)).2.2 := by
  obtain ⟨hu, hw⟩ := archSquare_bounds hq
  set u := q.2 / 2 - 1 / 4
  set w := 1 / 16 * (q.1 - 1 / 2)
  obtain ⟨u1, u2⟩ := abs_le.1 hu
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have ht : shift u < 0 := by unfold shift; nlinarith
  have hd : 0 ≤ deriv bendCap (shift u) := by
    have hm : MonotoneOn bendCap (Iic 0) := fun x hx y hy hxy => by
      rw [← bendCap_neg x, ← bendCap_neg y]
      exact antitoneOn_bendCap (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hy)))
        (mem_Ici.2 (neg_nonneg.2 (mem_Iic.1 hx))) (neg_le_neg hxy)
    have h := hm.derivWithin_nonneg (x := shift u)
    rwa [derivWithin_of_mem_nhds (Iic_mem_nhds ht)] at h
  rw [fderiv_archSquare_snd, fderiv_archTube, fderiv_cupTube_one,
    CGP.UnitBall.fderiv_cubeTube_one]
  simp only [cubeTurnLin_apply, Prod.smul_snd, smul_eq_mul]
  have hN : 0 < 1 + 4 / 5 * u := by linarith
  have hin : shift u - (1 / 4 + w) * deriv bendCap (shift u) < 0 := by nlinarith
  exact mul_pos one_half_pos (neg_pos.2 (mul_neg_of_pos_of_neg hN hin))

theorem archSquare_immersion {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ archSquare q) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [fderiv_archSquare] at hv
  have h0 := injective_of_det3_pos _ (det3_fderiv_archTube_pos (archSquare_mem hq))
    (hv.trans (map_zero _).symm)
  simp [Prod.ext_iff] at h0
  exact Prod.ext h0.2 h0.1

theorem archSquare_injective {q q' : ℝ × ℝ} (hq : q ∈ unitSquare) (hq' : q' ∈ unitSquare)
    (h : archSquare q = archSquare q') : q = q' := by
  have h' := injOn_archTube (archSquare_mem hq) (archSquare_mem hq') h
  simp [Prod.ext_iff] at h'
  exact Prod.ext (by linarith [h'.2]) (by linarith [h'.1])

theorem archBand_eq_archSquare {r : Fin 2} {s : ℝ} {q : ℝ × ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ unitSquare) (h : archBand r s = archSquare q) :
    s = 0 ∧ q.2 = level (decide (r = 0)) := by
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · subst h1
    have := (archTube_mem_openCube (archSquare_mem hq)).2.1
    rw [show archTube _ = archSquare q from rfl, ← h, archBand_one] at this
    exact absurd this (lt_irrefl _)
  · have e := injOn_archTube (param_mem r ⟨hs.1, h1⟩) (archSquare_mem hq) h
    simp [Prod.ext_iff] at e
    obtain ⟨-, b0, b1⟩ := hq
    obtain ⟨e1, -⟩ := e
    fin_cases r <;> simp [param, ribbonSign, level] at e1 ⊢ <;> constructor <;> linarith [hs.1]

/-- The graph: two bands leaving one coupon, the first from its top and the second from its
bottom base. -/
abbrev archGraph : RibbonGraphB where
  ribbons := 2
  coupons := 1
  dir _ := true
  annular _ := false
  legs _ top := if top then [((0 : Fin 2), false)] else [((1 : Fin 2), false)]
  legs_nodup _ top := by cases top <;> simp
  legs_disjoint c top c' top' h := by
    cases top <;> cases top' <;> simp_all [Subsingleton.elim c c']
  annular_not_leg r e c top h := absurd h (by simp)

theorem isFree_archGraph (b : Fin archGraph.ribbons × Bool) :
    archGraph.IsFree b ↔ b.2 = true := by
  obtain ⟨r, e⟩ := b
  constructor
  · rintro ⟨-, h⟩
    cases e
    · refine absurd ?_ (h (0 : Fin 1) (decide ((r : Fin 2) = 0)))
      revert r
      show ∀ r : Fin 2, _
      intro r
      fin_cases r <;> simp [archGraph]
    · rfl
  · rintro rfl
    exact ⟨rfl, fun c top h => by cases top <;> simp at h⟩

variable {C : Type u}

/-- The end of a band on the bottom face. -/
def footPoint (c : Fin 2 → C) (r : Fin 2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool :=
  ((1 / 2 + ribbonSign r / 4, 1 / 2), (0, 1), c r, false)

/-- The two ends on the bottom face. -/
def footPoints (c : Fin 2 → C) : Boundary C where
  pts := range (footPoint c)
  finite := finite_range _
  mem_openSquare := by
    rintro _ ⟨r, rfl⟩
    rcases ribbonSign_cases r with h | h <;>
      simp only [footPoint, h, openSquare, mem_prod, mem_Ioo] <;> norm_num
  framing_ne_zero := by
    rintro _ ⟨r, rfl⟩
    simp [footPoint]
  position_injective := by
    rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ h
    simp [footPoint] at h
    rw [ribbonSign_injective (a₁ := r) (a₂ := r') (by linarith)]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The drawing: the bands coloured by `c 0` and `c 1`, the coupon by `e`. -/
def archDiagram (c : Fin 2 → C) (e : (c 1)ᘁ ⟶ c 0) :
    Diagram (footPoints c) (Boundary.empty : Boundary C) where
  graph := archGraph
  colouring := ⟨c, fun _ => e⟩
  strand := archBand
  framing _ _ := (0, 1, 0)
  plaque _ := archSquare
  boundary_covered top a ha := by
    cases top
    · obtain ⟨r, rfl⟩ := ha
      exact ⟨(r, true), (isFree_archGraph _).2 rfl, archBand_one r⟩
    · simp [Boundary.empty] at ha
  plaque_upward _ q hq := archSquare_upward hq
  strand_contDiff r := contDiff_cubeTurn.comp (contDiff_band r)
  framing_contDiff _ := contDiff_const
  plaque_contDiff _ := contDiff_archSquare
  framing_independent r s hs := by
    have h := band_independent r hs
    rw [(hasDerivAt_band r s).deriv, LinearIndependent.pair_iff] at h
    rw [(hasDerivAt_archBand r s).deriv, fderiv_archTube, LinearIndependent.pair_iff]
    intro a b hab
    refine h a b ?_
    simp [cubeTurnLin_apply, Prod.ext_iff] at hab ⊢
    obtain ⟨h1, h2, h3⟩ := hab
    exact ⟨h1, h2, h3⟩
  plaque_immersion _ q hq := archSquare_immersion hq
  annular_periodic r hr := absurd hr (by simp)
  strand_injective r r' s s' hs hs' h :=
    have h' := band_ne_band hs hs' ((cubeTurn_cubeTurn _).symm.trans
      ((congrArg cubeTurn h).trans (cubeTurn_cubeTurn _)))
    ⟨h'.1, Or.inl h'.2⟩
  plaque_injective c' c'' q q' hq hq' h :=
    ⟨Subsingleton.elim (α := Fin 1) c' c'', archSquare_injective hq hq' h⟩
  strand_plaque r c' s q hs hq h := by
    obtain ⟨h1, h2⟩ := archBand_eq_archSquare hs hq h
    refine ⟨false, decide ((r : Fin 2) = 0), ?_, by simpa [level] using h1, h2⟩
    revert h2
    revert h
    revert r
    show ∀ r : Fin 2, _
    intro r _ _
    fin_cases r <;> simp [archGraph]
  legs_attached c' top := by
    refine ⟨[1 / 2], List.Pairwise.sortedLT (List.pairwise_singleton _ _), by simp; norm_num, ?_⟩
    have key : ∀ (r : Fin 2) (t : Bool), ribbonSign r = (if t then 1 else -1) →
        IsLegAt (archBand r) (fun _ => (0, 1, 0)) archSquare false t (1 / 2) := by
      intro r t hr
      have hpt : ((level t / 2 - 1 / 4, 0, 1 / 16 * (1 / 2 - 1 / 2)) : ℝ × ℝ × ℝ) =
          (param r 0, 0, 0) := by
        cases t <;> simp [param, hr, level]
        norm_num
      refine ⟨?_, ⟨0, 3 / 2, by norm_num, ?_⟩, ?_⟩
      · show archBand r (level false) = archSquare (1 / 2, level t)
        rw [archSquare, hpt]
        simp [archBand_eq, level]
      · rw [fderiv_archSquare_snd, hpt,
          show deriv (archBand r) (level false) = _ from (hasDerivAt_archBand r _).deriv]
        simp [level, outward, smul_smul, hr]
        cases t <;> simp <;> norm_num
      · show 0 < det3 _ _ ((0, 1, 0) : ℝ × ℝ × ℝ)
        rw [fderiv_archSquare_fst, fderiv_archSquare_snd, hpt]
        have hd := det3_fderiv_archTube_pos (param_mem r (show (0 : ℝ) ∈ Ico (0 : ℝ) 1 by simp))
        rw [fderiv_archTube_two] at hd
        simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hd ⊢
        linarith
    cases top
    · exact List.Forall₂.cons (key 1 false (by simp [ribbonSign])) List.Forall₂.nil
    · exact List.Forall₂.cons (key 0 true (by simp [ribbonSign])) List.Forall₂.nil
  strand_mem_openCube r s hs h := by
    have h1 : s ≠ 1 := h true ((isFree_archGraph (r, true)).2 rfl)
    exact cubeTurn_mem_openCube (band_mem_openCube r ⟨hs.1, lt_of_le_of_ne hs.2 h1⟩)
  plaque_mem_openCube _ q hq := archTube_mem_openCube (archSquare_mem hq)
  free_end b hb := by
    obtain ⟨r, e'⟩ := b
    obtain rfl : e' = true := (isFree_archGraph _).1 hb
    refine ⟨false, footPoint c r, mem_range_self (f := footPoint c) r, rfl, rfl,
      archBand_one r, rfl, ?_⟩
    have h1 : Ioi (4 / 5 : ℝ) ∈ 𝓝[Icc 0 1] (1 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (by norm_num))
    filter_upwards [h1, self_mem_nhdsWithin] with s hs hs'
    rw [archBand_of_ge r (le_of_lt hs) hs'.2]
    exact ⟨rfl, rfl, rfl⟩

end DefectTQFT.ArchExample

end
