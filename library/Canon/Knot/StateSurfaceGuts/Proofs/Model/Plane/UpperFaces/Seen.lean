/-
The node of the upper ball seen from a point next to the surface.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Levels
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Label
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Shell
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.UpperFaces.Corner

/-!
# The node of the upper ball seen from a point

Outside the body of the middle level a point next to the surface of cans and bands sees a node:
over the diamond of a box the corner of the band there, elsewhere the node of its projection.
Given nodes for the points of the plane next to the state curves that are constant off them and
give the two ways round each undercrossing arc one node each, the node seen is locally constant
near every point of the surface off the link.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.upperSeen`: the node seen from a point.
* `SkeinStructure.StateSurface.BoxSystem.IsNodeReading`: nodes of the plane next to the curves.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_upperSeen`
-/

open Real Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D) {Q : Type*}

open Classical in
/-- The node seen from a point: over a diamond a corner of its band, else the node below. -/
def upperSeen (r : ℝ) (Φ : EuclideanSpace ℝ (Fin 2) → Q) (val : D.crossings → Bool × Bool → Q)
    (P : EuclideanSpace ℝ (Fin 3)) : Q :=
  if h : ∃ A : D.crossings × ℝ × ℝ, |A.2.1| ≤ 1 ∧ |A.2.2| < 1 ∧ X.boxPlane A.1 A.2 = vertProj P then
    val h.choose.1 (sideCorner bandProfile r crossingWidth (h.choose.2.1, h.choose.2.2, P 2))
  else Φ (vertProj P)

/-- Nodes of the points of the plane next to the state curves: constant off the curves, with one
node each for the two ways round an undercrossing arc, and the corners of the bands their own. -/
structure IsNodeReading (Φ : EuclideanSpace ℝ (Fin 2) → Q)
    (val : D.crossings → Bool × Bool → Q) (N : Set (EuclideanSpace ℝ (Fin 2))) : Prop where
  isOpen : IsOpen N
  subset : X.stateCurves ⊆ N
  eventually_eq : ∀ q ∈ N, q ∉ X.stateCurves →
    (∀ x p t, |p| ≤ 1 → |t| < 1 → X.boxPlane x (p, t) ≠ q) → ∀ᶠ q' in 𝓝 q, Φ q' = Φ q
  /-- The wall beyond a state circle has the node of the way that ends there. -/
  seam : ∀ (x : D.crossings) (σ q : ℝ), |σ| = 1 → |q| < 1 → ∀ᶠ a : ℝ × ℝ in 𝓝 (σ, q),
    1 < |a.1| → Φ (X.boxPlane x a) = val x (decide (σ < 0), decide (σ < 0))
  corner : ∀ (x : D.crossings) (σ τ : ℝ), |σ| = 1 → |τ| = 1 → ∀ᶠ a : ℝ × ℝ in 𝓝 (σ, τ),
    |a.1| < 1 → 1 ≤ |a.2| → Φ (X.boxPlane x a) = val x (decide (0 < τ), decide (0 < σ))

variable {X} {Φ : EuclideanSpace ℝ (Fin 2) → Q} {val : D.crossings → Bool × Bool → Q}
  {N : Set (EuclideanSpace ℝ (Fin 2))} {r R : ℝ}

/-- Over a diamond the node seen is the corner. -/
theorem upperSeen_boxSpace (x : D.crossings) {p q z : ℝ} (hp : |p| ≤ 1) (hq : |q| < 1) :
    X.upperSeen r Φ val (X.boxSpace x (p, q, z)) =
      val x (sideCorner bandProfile r crossingWidth (p, q, z)) := by
  classical
  have h2 : X.boxSpace x (p, q, z) 2 = z := by simp [boxSpace, lift]
  have hv : vertProj (X.boxSpace x (p, q, z)) = X.boxPlane x (p, q) := vertProj_lift _ _
  unfold upperSeen
  rw [dif_pos ⟨(x, p, q), hp, hq, hv.symm⟩]
  generalize_proofs hA
  obtain ⟨a1, a2, e⟩ := hA.choose_spec
  obtain ⟨e1, e2⟩ := X.boxPlane_inj ⟨a1.trans one_le_two, a2.le.trans one_le_two⟩
    (b := (p, q)) ⟨hp.trans one_le_two, hq.le.trans one_le_two⟩ (e.trans hv)
  simp only [Prod.ext_iff] at e2
  simp only [e2.1, e2.2, h2]
  rw [e1]

/-- Outside the diamonds the node seen is that below. -/
theorem upperSeen_of_forall_ne {P : EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x p t, |p| ≤ 1 → |t| < 1 → X.boxPlane x (p, t) ≠ vertProj P) :
    X.upperSeen r Φ val P = Φ (vertProj P) := by
  classical
  unfold upperSeen
  rw [dif_neg fun ⟨A, a1, a2, e⟩ => h A.1 A.2.1 A.2.2 a1 a2 e]

/-- In a box, outside its diamond, the node seen is that below. -/
theorem upperSeen_boxSpace_of_not (x : D.crossings) {p q z : ℝ} (hp : |p| ≤ 2) (hq : |q| ≤ 2)
    (h : ¬(|p| ≤ 1 ∧ |q| < 1)) :
    X.upperSeen r Φ val (X.boxSpace x (p, q, z)) = Φ (X.boxPlane x (p, q)) := by
  have hv : vertProj (X.boxSpace x (p, q, z)) = X.boxPlane x (p, q) := vertProj_lift _ _
  rw [upperSeen_of_forall_ne fun y a b ha hb e => ?_, hv]
  obtain ⟨-, e'⟩ := X.boxPlane_inj (a := (a, b)) (b := (p, q))
    ⟨ha.trans one_le_two, hb.le.trans one_le_two⟩ ⟨hp, hq⟩ (e.trans hv)
  simp only [Prod.mk.injEq] at e'
  exact h ⟨e'.1 ▸ ha, e'.2 ▸ hb⟩

/-- A statement that holds next to a point of a box in coordinates holds next to it in space. -/
theorem eventually_boxSpace (x : D.crossings) {A : ℝ × ℝ × ℝ} (hp : |A.1| < 2) (hq : |A.2.1| < 2)
    {pr : EuclideanSpace ℝ (Fin 3) → Prop} (h : ∀ᶠ B in 𝓝 A, pr (X.boxSpace x B)) :
    ∀ᶠ P in 𝓝 (X.boxSpace x A), pr P :=
  (Filter.eventually_map.2 h).filter_mono (X.nhds_le_map_boxSpace x hp hq)

namespace StateDiscs

variable (S : X.StateDiscs)
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}

/-- Off the link the surface is made of walls under the plane, floors and bands less their
edges. -/
theorem wall_or_band_of_notMem
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun s => -bandProfile s)
    {f : EuclideanSpace ℝ (Fin 3)} (hf : f ∈ S.canSurface (1 / 4) one_pos)
    (hfL : f ∉ L.carrier) :
    f 2 ≤ -3 ∨ (vertProj f ∈ X.stateCurves ∧ f 2 < 0) ∨
      ∃ x, ∃ p ∈ Icc (-1 : ℝ) 1, ∃ u ∈ Ioo (-1 : ℝ) 1,
        f = X.boxSpace x (p, u * p, u * bandProfile p) := by
  have hlift : lift (vertProj f) (f 2) = f := liftHomeo.apply_symm_apply f
  have hband : ∀ x p u, p ∈ Icc (-1 : ℝ) 1 → u ∈ Icc (-1 : ℝ) 1 →
      f = X.boxSpace x (p, u * p, u * bandProfile p) → u ∈ Ioo (-1 : ℝ) 1 := by
    intro x p u hp hu e
    have h8 := (hbox x).2.2.2.2.2.2.2.2.2.2.2
    refine ⟨lt_of_le_of_ne hu.1 fun h => hfL ?_, lt_of_le_of_ne hu.2 fun h => hfL ?_⟩ <;> subst h
    · refine (h8.symm.subset (Or.inr ⟨-p, ⟨by linarith [hp.2], by linarith [hp.1]⟩, ?_⟩)).1
      rw [e]
      simp only [boxSpace, boxPlane, bandProfile, profile_neg]
      congr 2
      · ext <;> simp only <;> ring
      · ring
    · refine (h8.symm.subset (Or.inl ⟨p, hp, ?_⟩)).1
      rw [e]
      simp only [boxSpace, boxPlane]
      congr 2
      · ext <;> simp only <;> ring
      · ring
  rw [← hlift] at hf
  rcases (S.mem_canSurface_iff one_pos).1 hf with ⟨hq, hz⟩ | ⟨j, -, hz⟩ | ⟨x, h⟩
  · rcases hz.2.lt_or_eq with h0 | h0
    · exact Or.inr (Or.inl ⟨hq, h0⟩)
    rcases hq with ⟨hq, hout⟩ | hq
    · obtain ⟨i, ρ, e⟩ := mem_iUnion.1 hq
      refine absurd ?_ hfL
      rw [Knot.Link.carrier, mem_iUnion]
      refine ⟨i, ρ, ?_⟩
      rw [hflat i ρ fun x hx => hout (mem_iUnion.2 ⟨x, e ▸ hx⟩), e, ← h0, hlift]
    · obtain ⟨x, _, ⟨σ, w, hσ, hw, rfl⟩, e⟩ := mem_iUnion.1 hq
      have hσ1 : σ ∈ Icc (-1 : ℝ) 1 := by rcases hσ with rfl | rfl <;> norm_num
      have hu : 1 - 2 * w ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hw.2], by linarith [hw.1]⟩
      have hη : bandProfile σ = 0 := by
        rw [bandProfile, profile_eq_zero (by rcases hσ with rfl | rfl <;> norm_num), mul_zero]
      have ef : f = X.boxSpace x (σ, (1 - 2 * w) * σ, (1 - 2 * w) * bandProfile σ) := by
        rw [boxSpace, hη, mul_zero, ← h0]
        conv_lhs => rw [← hlift, ← e]
        simp only [boxPlane]
        congr 2
        ext <;> simp only <;> ring
      exact Or.inr (Or.inr ⟨x, σ, hσ1, _, hband x σ _ hσ1 hu ef, ef⟩)
  · exact Or.inl (by linarith [S.depth_nonneg j (vertProj f)])
  · obtain ⟨p, hp, u, hu, e⟩ := X.exists_boxSpace_of_mem_band x h
    rw [hlift] at e
    exact Or.inr (Or.inr ⟨x, p, hp, u, hband x p u hp hu e, e⟩)

variable {S}

/-- Over a box a point outside surface, plugs and body is off the middle leaf and the walls. -/
theorem notMem_midCut_of_outside (x : D.crossings) {A : ℝ × ℝ × ℝ} (hp : A.1 ∈ Icc (-1 : ℝ) 1)
    (h : X.boxSpace x A ∉
      S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r) :
    A ∉ midCut bandProfile r crossingWidth ∧
      (|A.1| = 1 → |A.2.1| ≤ 1 → -3 ≤ A.2.2 → ¬ A.2.2 ≤ 0) := by
  refine ⟨fun hc => ?_, fun h1 hq h3 hz => h (Or.inl (Or.inl ?_))⟩
  · rcases X.boxSpace_mem_of_midCut x (r := r) (R := R) (s := 0) (by norm_num) hp hc with
      (h' | h') | h'
    · exact h (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨x, h'⟩))))
    · exact h (Or.inr h')
    · exact h (Or.inl (Or.inr h'))
  · exact (S.mem_canSurface_iff one_pos).2
      (Or.inl ⟨X.boxPlane_mem_stateCurves x h1 hq, by linarith, hz⟩)

/-- The heights of the bands are positive inside and vanish at the state circles. -/
theorem bandProfile_sign :
    (∀ p, |p| = 1 → bandProfile p = 0) ∧ ∀ p, |p| < 1 → 0 < bandProfile p :=
  ⟨fun p h => by rw [bandProfile, profile_eq_zero h.ge, mul_zero],
    fun _ h => mul_pos (by norm_num) (profile_pos h)⟩

/-- Next to an inner point of a band the node seen is locally constant. -/
theorem eventually_upperSeen_band (hr : r ∈ Ioo 0 outer) (hΦ : X.IsNodeReading Φ val N)
    (x : D.crossings) {p u : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) (hu : u ∈ Ioo (-1 : ℝ) 1) :
    ∀ᶠ P in 𝓝 (X.boxSpace x (p, u * p, u * bandProfile p)),
      P ∈ S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r ∨
        ∀ᶠ P' in 𝓝 P, X.upperSeen r Φ val P' = X.upperSeen r Φ val P := by
  obtain ⟨hzero, hpos⟩ := bandProfile_sign
  have hp2 : |p| ≤ 1 := abs_le.2 hp
  have hq1 : |u * p| < 1 := by
    rw [abs_mul]
    nlinarith [abs_lt.2 ⟨hu.1, hu.2⟩, abs_nonneg p, abs_nonneg u]
  refine X.eventually_boxSpace x (by linarith) (hq1.trans one_lt_two) ?_
  set A₀ := (p, u * p, u * bandProfile p)
  have hbox : ∀ᶠ A : ℝ × ℝ × ℝ in 𝓝 A₀, |A.1| < 2 ∧ |A.2.1| < 1 ∧ -3 < A.2.2 := by
    refine ((show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.1|) A₀ by fun_prop).eventually
      (eventually_lt_nhds (show |p| < 2 by linarith))).and
      (((show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.2.1|) A₀ by fun_prop).eventually
        (eventually_lt_nhds hq1)).and
      ((show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.2.2) A₀ by fun_prop).eventually
        (eventually_gt_nhds ?_)))
    have : |u * bandProfile p| ≤ 1 / 4 := by
      rw [abs_mul, abs_of_nonneg (isHeight_bandProfile.nonneg p)]
      exact (mul_le_of_le_one_left (isHeight_bandProfile.nonneg p)
        (abs_le.2 ⟨hu.1.le, hu.2.le⟩)).trans (isHeight_bandProfile.le_quarter p)
    show (-3 : ℝ) < u * bandProfile p
    linarith [(abs_le.1 this).1]
  have hseam : ∀ᶠ A : ℝ × ℝ × ℝ in 𝓝 A₀, 1 ≤ |A.1| →
      (A.1 < 0 ↔ p < 0) ∧
        (1 < |A.1| → Φ (X.boxPlane x (A.1, A.2.1)) = val x (decide (p < 0), decide (p < 0))) := by
    rcases hp2.lt_or_eq with h | h
    · filter_upwards [(show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.1|) A₀ by fun_prop).eventually
        (eventually_lt_nhds h)] with A hA hA'
      exact absurd hA' hA.not_ge
    · have hc : Tendsto (fun A : ℝ × ℝ × ℝ => (A.1, A.2.1)) (𝓝 A₀) (𝓝 (p, u * p)) :=
        (show ContinuousAt (fun A : ℝ × ℝ × ℝ => (A.1, A.2.1)) A₀ by fun_prop).tendsto
      filter_upwards [hc.eventually (hΦ.seam x p (u * p) h hq1),
        (show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.1 * p) A₀ by fun_prop).eventually
          (eventually_gt_nhds (show 0 < p * p by nlinarith [sq_abs p]))] with A h' hsgn _
      refine ⟨⟨fun hA => ?_, fun h0 => ?_⟩, h'⟩ <;> nlinarith
  filter_upwards [(eventually_separated_band (c := crossingWidth) isHeight_bandProfile hr hzero
    hpos hp hu).eventually_nhds, hbox.eventually_nhds, hseam.eventually_nhds] with A hA hAb hAs
  refine or_iff_not_imp_left.2 fun hout => X.eventually_boxSpace x
    (by linarith [hAb.self_of_nhds.1])
    (by linarith [hAb.self_of_nhds.2.1]) ?_
  obtain ⟨hA1, hA2, hA3⟩ := hAb.self_of_nhds
  rcases le_or_gt |A.1| 1 with hin | hgt
  · obtain ⟨hcut, hwall⟩ := notMem_midCut_of_outside x (abs_le.1 hin) hout
    obtain ⟨hg, him, hturn, hval⟩ := hA.self_of_nhds (abs_le.1 hin) hcut
      fun e => hwall e.1 hA2.le hA3.le e.2
    have hev := eventually_sideCorner (c := crossingWidth) isHeight_bandProfile hr.2 hg him
      (hturn.imp_right Or.inl)
    filter_upwards [hev, hAb, hAs, continuousAt_fst.eventually_mem
      (show {v : ℝ | |A.1| < 1 → |v| < 1} ∈ 𝓝 A.1 by
        rcases hin.lt_or_eq with h | h
        · exact mem_of_superset ((isOpen_lt continuous_abs continuous_const).mem_nhds h)
            fun v hv _ => hv
        · exact univ_mem' fun v hv => absurd hv (by rw [h]; exact lt_irrefl 1))]
    with B hB hBb hBs hBin
    rw [upperSeen_boxSpace (r := r) x hin hA2]
    rcases le_or_gt |B.1| 1 with hB1 | hB1
    · rw [upperSeen_boxSpace (r := r) x hB1 hBb.2.1, hB]
    · have h1 : |A.1| = 1 := hin.lt_or_eq.resolve_left fun h => (hBin h).not_gt hB1
      rw [upperSeen_boxSpace_of_not x hBb.1.le (hBb.2.1.le.trans one_le_two)
        fun h => h.1.not_gt hB1, (hBs hB1.le).2 hB1, hval h1,
        show decide (A.1 < 0) = decide (p < 0) from
          decide_eq_decide.2 (hAs.self_of_nhds h1.ge).1]
  · filter_upwards [hAb, hAs, (continuous_abs.comp continuous_fst).continuousAt.eventually
      (eventually_gt_nhds hgt)] with B hBb hBs (hBgt : 1 < |B.1|)
    rw [upperSeen_boxSpace_of_not x hA1.le (hA2.le.trans one_le_two) fun h => h.1.not_gt hgt,
      upperSeen_boxSpace_of_not x hBb.1.le (hBb.2.1.le.trans one_le_two) fun h => h.1.not_gt hBgt,
      (hBs hBgt.le).2 hBgt, (hAs.self_of_nhds hgt.le).2 hgt]

/-- Next to a point of a wall under the plane at a box the node seen is locally constant. -/
theorem eventually_upperSeen_wall (hr : r ∈ Ioo 0 outer) (hΦ : X.IsNodeReading Φ val N)
    (x : D.crossings) {p q z : ℝ} (hp : |p| = 1) (hq : |q| ≤ 1) (hz : z < 0)
    (hz0 : SkeinStructure.Guts.BoxLeaf.floor 0 < z) :
    ∀ᶠ P in 𝓝 (X.boxSpace x (p, q, z)),
      P ∈ S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r ∨
        ∀ᶠ P' in 𝓝 P, X.upperSeen r Φ val P' = X.upperSeen r Φ val P := by
  obtain ⟨hzero, hpos⟩ := bandProfile_sign
  refine X.eventually_boxSpace x (show |p| < 2 by linarith) (show |q| < 2 by linarith) ?_
  set A₀ := (p, q, z)
  have hbox : ∀ᶠ A : ℝ × ℝ × ℝ in 𝓝 A₀, |A.1| < 2 ∧ |A.2.1| < 2 ∧ -3 < A.2.2 ∧ A.2.2 < 0 ∧
      SkeinStructure.Guts.BoxLeaf.floor 0 < A.2.2 := by
    have hz3 : (-3 : ℝ) < z := by
      simp only [SkeinStructure.Guts.BoxLeaf.floor, speed, abs_zero] at hz0
      linarith
    exact ((show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.1|) A₀ by fun_prop).eventually
      (eventually_lt_nhds (show |p| < 2 by linarith))).and
      (((show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.2.1|) A₀ by fun_prop).eventually
        (eventually_lt_nhds (show |q| < 2 by linarith))).and
      (((show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.2.2) A₀ by fun_prop).eventually
        (eventually_gt_nhds hz3)).and
      (((show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.2.2) A₀ by fun_prop).eventually
        (eventually_lt_nhds hz)).and
      ((show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.2.2) A₀ by fun_prop).eventually
        (eventually_gt_nhds hz0)))))
  have hc2 : Tendsto (fun A : ℝ × ℝ × ℝ => (A.1, A.2.1)) (𝓝 A₀) (𝓝 (p, q)) :=
    (show ContinuousAt (fun A : ℝ × ℝ × ℝ => (A.1, A.2.1)) A₀ by fun_prop).tendsto
  have hcorner : ∀ᶠ A : ℝ × ℝ × ℝ in 𝓝 A₀, |A.1| < 1 → 1 ≤ |A.2.1| →
      (0 < A.2.1 ↔ 0 < q) ∧
        Φ (X.boxPlane x (A.1, A.2.1)) = val x (decide (0 < q), decide (0 < p)) := by
    rcases hq.lt_or_eq with h | h
    · filter_upwards [(show ContinuousAt (fun A : ℝ × ℝ × ℝ => |A.2.1|) A₀ by fun_prop).eventually
        (eventually_lt_nhds h)] with A hA _ hA'
      exact absurd hA' hA.not_ge
    · filter_upwards [hc2.eventually (hΦ.corner x p q hp h),
        (show ContinuousAt (fun A : ℝ × ℝ × ℝ => A.2.1 * q) A₀ by fun_prop).eventually
          (eventually_gt_nhds (show 0 < q * q by nlinarith [sq_abs q]))] with A h' hsgn a1 a2
      exact ⟨⟨fun hA => by nlinarith, fun h0 => by nlinarith⟩, h' a1 a2⟩
  have hN : ∀ᶠ A : ℝ × ℝ × ℝ in 𝓝 A₀, X.boxPlane x (A.1, A.2.1) ∈ N :=
    ((X.continuous_boxPlane x).tendsto _ |>.comp hc2).eventually
      (hΦ.isOpen.mem_nhds (hΦ.subset (X.boxPlane_mem_stateCurves x hp hq)))
  filter_upwards [(eventually_separated_wall (c := crossingWidth) (q := q) isHeight_bandProfile hr
    hzero hpos hp hz hz0).eventually_nhds, hbox.eventually_nhds, hcorner.eventually_nhds, hN]
    with A hA hAb hAc hAN
  obtain ⟨hA1, hA2, hA3, hA4, hA5⟩ := hAb.self_of_nhds
  refine or_iff_not_imp_left.2 fun hout => X.eventually_boxSpace x hA1 hA2 ?_
  have hplane : |A.1| ≤ 1 → |A.2.1| ≤ 1 → |A.1| ≠ 1 := fun a1 a2 e =>
    (notMem_midCut_of_outside x (abs_le.1 a1) hout).2 e a2 hA3.le hA4.le
  rcases lt_or_ge |A.1| 1 with hin | hout1
  swap
  · -- beyond the circle only the node of the plane is seen
    by_cases hcur : X.boxPlane x (A.1, A.2.1) ∈ X.stateCurves
    · exfalso
      refine hout (Or.inl (Or.inl ?_))
      exact (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨hcur, by linarith, hA4.le⟩)
    have hne : ∀ {B : ℝ × ℝ × ℝ}, (1 < |B.1| ∨ 1 < |B.2.1|) → ¬(|B.1| ≤ 1 ∧ |B.2.1| < 1) :=
      fun {B} h h' => h.elim h'.1.not_gt h'.2.le.not_gt
    have hA' : 1 < |A.1| ∨ 1 < |A.2.1| := by
      by_contra hn
      push Not at hn
      exact hplane hn.1 hn.2 (le_antisymm hn.1 hout1)
    have hBout : ∀ᶠ B : ℝ × ℝ × ℝ in 𝓝 A, 1 < |B.1| ∨ 1 < |B.2.1| := by
      rcases hA' with h | h
      · exact ((show ContinuousAt (fun B : ℝ × ℝ × ℝ => |B.1|) A by fun_prop).eventually
          (eventually_gt_nhds h)).mono fun B => Or.inl
      · exact ((show ContinuousAt (fun B : ℝ × ℝ × ℝ => |B.2.1|) A by fun_prop).eventually
          (eventually_gt_nhds h)).mono fun B => Or.inr
    have hev := hΦ.eventually_eq _ hAN hcur fun y a b ha hb e => hne hA' (by
      obtain ⟨-, e'⟩ := X.boxPlane_inj (a := (a, b)) (b := (A.1, A.2.1))
        ⟨ha.trans one_le_two, hb.le.trans one_le_two⟩ ⟨hA1.le, hA2.le⟩ e
      simp only [Prod.mk.injEq] at e'
      exact ⟨e'.1 ▸ ha, e'.2 ▸ hb⟩)
    filter_upwards [hBout, hAb,
      ((show ContinuousAt (fun B : ℝ × ℝ × ℝ => X.boxPlane x (B.1, B.2.1)) A from
        ((X.continuous_boxPlane x).comp (by fun_prop)).continuousAt)).eventually hev]
      with B hB hBb hBΦ
    rw [upperSeen_boxSpace_of_not x hA1.le hA2.le (hne hA'),
      upperSeen_boxSpace_of_not x hBb.1.le hBb.2.1.le (hne hB), hBΦ]
  obtain ⟨hg, him, hhalf, hside, hval⟩ := hA.self_of_nhds hin
    (notMem_midCut_of_outside x (abs_le.1 hin.le) hout).1
  have hevC := eventually_sideCorner (c := crossingWidth) isHeight_bandProfile hr.2 hg him
    (Or.inr (Or.inr ⟨hhalf, hside⟩))
  have hBin : ∀ᶠ B : ℝ × ℝ × ℝ in 𝓝 A, |B.1| < 1 ∧ (1 < |A.2.1| → 1 < |B.2.1|) ∧
      (|A.2.1| < 1 → |B.2.1| < 1) := by
    refine (((show ContinuousAt (fun B : ℝ × ℝ × ℝ => |B.1|) A by fun_prop).eventually
      (eventually_lt_nhds hin))).and ?_
    have hc : ContinuousAt (fun B : ℝ × ℝ × ℝ => |B.2.1|) A := by fun_prop
    rcases lt_trichotomy |A.2.1| 1 with h | h | h
    · exact (hc.eventually (eventually_lt_nhds h)).mono fun B hB =>
        ⟨fun h' => absurd h' h.not_gt, fun _ => hB⟩
    · exact Eventually.of_forall fun B =>
        ⟨fun h' => absurd h' h.not_gt, fun h' => absurd h' h.not_lt⟩
    · exact (hc.eventually (eventually_gt_nhds h)).mono fun B hB =>
        ⟨fun _ => hB, fun h' => absurd h' h.not_gt⟩
  have hΦA : 1 ≤ |A.2.1| → X.upperSeen r Φ val (X.boxSpace x A) =
      val x (decide (0 < q), decide (0 < p)) := fun h => by
    rw [upperSeen_boxSpace_of_not x hA1.le hA2.le fun h' => h'.2.not_ge h,
      (hAc.self_of_nhds hin h).2]
  filter_upwards [hBin, hevC, hAb, hAc] with B ⟨hB1, hB2, hB3⟩ hBC hBb hBc
  rcases lt_trichotomy |A.2.1| 1 with h | h | h
  · rw [upperSeen_boxSpace (r := r) x hin.le h, upperSeen_boxSpace (r := r) x hB1.le (hB3 h), hBC]
  · rw [hΦA h.ge]
    rcases lt_or_ge |B.2.1| 1 with h' | h'
    · rw [upperSeen_boxSpace (r := r) x hB1.le h', hBC, hval]
      have hsgn : 0 < sideGap bandProfile r crossingWidth A ↔ 0 < q := by
        obtain ⟨-, hgp, hgn⟩ := sideGap_of_abs_eq_one (q := A.2.1) (z := A.2.2)
          isHeight_bandProfile hr hin (hpos _ hin) hA4.le hA5 h
        rw [← (hAc.self_of_nhds hin h.ge).1]
        rcases lt_trichotomy A.2.1 0 with h0 | h0 | h0
        · exact iff_of_false (hgn h0).not_gt h0.not_gt
        · simp [h0] at h
        · exact iff_of_true (hgp h0) h0
      rw [decide_eq_decide.2 hsgn]
    · rw [upperSeen_boxSpace_of_not x hBb.1.le hBb.2.1.le fun e => e.2.not_ge h',
        (hBc hB1 h').2]
  · rw [hΦA h.le, upperSeen_boxSpace_of_not x hBb.1.le hBb.2.1.le fun e => e.2.not_gt (hB2 h),
      (hBc hB1 (hB2 h).le).2]

/-- **Next to every point of the surface off the link the node seen is locally constant** outside
the surface, the plugs and the body of the middle level. -/
theorem eventually_upperSeen
    (hflat : ∀ i r, (∀ x : D.crossings, D i r ∉ X.box x '' square) → L i r = lift (D i r) 0)
    (hbox : ∀ x : D.crossings, IsCrossingBox L.carrier x (X.box x) bandProfile
      fun s => -bandProfile s)
    (hr : r ∈ Ioo 0 outer) (hR : S.IsDeep R)
    (hΦ : X.IsNodeReading Φ val N) {f : EuclideanSpace ℝ (Fin 3)}
    (hf : f ∈ S.canSurface (1 / 4) one_pos) (hfL : f ∉ L.carrier) :
    ∀ᶠ P in 𝓝 f, P ∈ S.canSurface (1 / 4) one_pos ∪ X.underBody r R 0 ∪ X.plugs r ∨
      ∀ᶠ P' in 𝓝 P, X.upperSeen r Φ val P' = X.upperSeen r Φ val P := by
  have hfl : SkeinStructure.Guts.BoxLeaf.floor (2 + 0) = -1 := by
    simp [SkeinStructure.Guts.BoxLeaf.floor, speed]
  have hfl0 : SkeinStructure.Guts.BoxLeaf.floor 0 < -1 := by
    norm_num [SkeinStructure.Guts.BoxLeaf.floor, speed]
  -- far below the plane is the body
  by_cases hlow : f 2 < -1
  · obtain ⟨h1, h2⟩ : ‖vertProj f‖ < R ∧ -R < f 2 := by
      have e : lift (vertProj f) (f 2) = f := liftHomeo.apply_symm_apply f
      rw [← e, S.mem_canSurface_iff one_pos] at hf
      rcases hf with ⟨hq, hz⟩ | ⟨j, hq, hz⟩ | ⟨x, s', -, u, hu, e'⟩
      · rw [← S.iUnion_eq] at hq
        obtain ⟨j, hj⟩ := mem_iUnion.1 hq
        obtain ⟨a, b⟩ := hR j _ (image_mono sphere_subset_closedBall hj)
        exact ⟨by linarith, by linarith [hz.1, S.depth_nonneg j (vertProj f)]⟩
      · obtain ⟨a, b⟩ := hR j _ hq
        exact ⟨by linarith, by linarith⟩
      · have := (abs_le.1 (abs_band_height_le (δ := 1 / 4) (s := s') (by norm_num) hu)).1
        have h2 := congrArg (· 2) e'
        simp [lift] at h2
        linarith
    filter_upwards [continuous_vertProj.norm.continuousAt.eventually (eventually_lt_nhds h1),
      (PiLp.continuous_apply 2 _ 2).continuousAt.eventually (eventually_lt_nhds hlow),
      (PiLp.continuous_apply 2 _ 2).continuousAt.eventually (eventually_gt_nhds h2)]
      with P p1 p2 p3
    exact Or.inl (Or.inl (Or.inr (Or.inl ⟨vertProj P, P 2,
      (liftHomeo.apply_symm_apply P).symm, by simpa using p1.le, by simpa using p3.le,
      by rw [hfl]; exact p2.le⟩)))
  rcases S.wall_or_band_of_notMem hflat hbox hf hfL with h | ⟨hq, hz⟩ | ⟨x, p, hp, u, hu, rfl⟩
  · linarith [not_lt.1 hlow]
  swap
  · exact eventually_upperSeen_band hr hΦ x hp hu
  by_cases hd : vertProj f ∈ X.diamonds
  · obtain ⟨x, ⟨p, q⟩, ⟨hp, hq'⟩, e⟩ := mem_iUnion.1 hd
    have hp1 : |p| = 1 := by
      refine le_antisymm (abs_le.2 hp) (not_lt.1 fun h => ?_)
      exact boxPlane_notMem_stateCurves X x h ((abs_le.2 hq').trans one_le_two) (e ▸ hq)
    have hfe : f = X.boxSpace x (p, q, f 2) := by
      rw [boxSpace, e]
      exact (liftHomeo.apply_symm_apply f).symm
    rw [hfe]
    exact eventually_upperSeen_wall hr hΦ x hp1 (abs_le.2 hq') hz
      (hfl0.trans_le (not_lt.1 hlow))
  -- a wall away from the boxes
  have h3 : (-3 : ℝ) < f 2 := by linarith [not_lt.1 hlow]
  filter_upwards [continuous_vertProj.continuousAt.preimage_mem_nhds
      (Filter.inter_mem (X.isCompact_diamonds.isClosed.isOpen_compl.mem_nhds hd)
        (hΦ.isOpen.mem_nhds (hΦ.subset hq))),
    (PiLp.continuous_apply 2 _ 2).continuousAt.eventually (eventually_lt_nhds hz),
    (PiLp.continuous_apply 2 _ 2).continuousAt.eventually (eventually_gt_nhds h3)]
    with P ⟨hPd, hPN⟩ hPz hP3
  by_cases hcur : vertProj P ∈ X.stateCurves
  · refine Or.inl (Or.inl (Or.inl ?_))
    rw [← show lift (vertProj P) (P 2) = P from liftHomeo.apply_symm_apply P]
    exact (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨hcur, by linarith, hPz.le⟩)
  refine Or.inr ?_
  have hne : ∀ {P' : EuclideanSpace ℝ (Fin 3)}, vertProj P' ∉ X.diamonds →
      ∀ y a b, |a| ≤ 1 → |b| < 1 → X.boxPlane y (a, b) ≠ vertProj P' :=
    fun {P'} h y a b ha hb e => h (mem_iUnion.2 ⟨y, _, ⟨abs_le.1 ha, abs_le.1 hb.le⟩, e⟩)
  filter_upwards [continuous_vertProj.continuousAt.preimage_mem_nhds
      (X.isCompact_diamonds.isClosed.isOpen_compl.mem_nhds hPd),
    continuous_vertProj.continuousAt.eventually (hΦ.eventually_eq _ hPN hcur (hne hPd))]
    with P' h1 h2
  rw [upperSeen_of_forall_ne (hne h1), upperSeen_of_forall_ne (hne hPd), h2]

end StateDiscs

end SkeinStructure.StateSurface.BoxSystem

end
