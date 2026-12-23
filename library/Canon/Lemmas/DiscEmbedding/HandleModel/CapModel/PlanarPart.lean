/-
The planar part of a cap against its children.
-/
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapBody
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.CapGlue
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.Outer
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterEdge
import Canon.Lemmas.DiscEmbedding.HandleModel.CapModel.OuterShadow

/-!
# The planar part against the children

With the sizes of the pieces of the model of a cap fixed, the planar part meets a pushed kinky
handle only on the rim of its hole, misses the fronts, and is in a sheared thin tube only behind
the plane and in the strip.

## Main definitions

* `DiscEmbedding.PlumbedDiscs.CornerPlan.CapSizes`: the sizes.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsPlanarPart`: a planar part of these sizes.

## Main results

* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsPlanarPart.exists_hole`: the holes.
* `DiscEmbedding.PlumbedDiscs.CornerPlan.IsPlanarPart.mem_strip`: the strip.
-/

open Set Metric Function Complex
open scoped Manifold ContDiff

noncomputable section

namespace DiscEmbedding

namespace PlumbedDiscs.CornerPlan

open CapModel StageHandle
open StageEmbedding (stageFibre)

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}
  {C : PlumbedDiscs J M ι} (P : C.CornerPlan)

/-- The sizes of the model of a cap: width `w` and level `η` of the sockets, plane `X₀`, side `k`
of the squares, thinness `e` of the rows and radius `R` of the shears. -/
structure CapSizes (w η X₀ k e R : ℝ) : Prop where
  /-- The rise works, with the strip of half-width `2 X₀`. -/
  rise : RiseSizes w η X₀ k (2 * X₀)
  /-- The rows have room. -/
  rowsIn : P.RowsIn (2 * R)
  /-- The shears are in the boxes. -/
  radius_le : 8 * R ≤ P.scale
  /-- The rise is where the shears shear. -/
  tube_le : 4 * (w * η) ≤ R
  /-- The rows are not lines. -/
  thin_pos : 0 < e
  /-- The rows are thin against the shears. -/
  thin_le : 6 * e ≤ R
  /-- The rows are thin against the plane. -/
  thin_plane : 16 * e ≤ X₀
  /-- The plane is where the shears shear. -/
  plane_le : X₀ ≤ R
  /-- The shadow is behind the plane. -/
  behind : P.IsBehind R e X₀

variable {P}

theorem CapSizes.six_le {w η X₀ k e R : ℝ} (h : P.CapSizes w η X₀ k e R) : 6 * e ≤ P.scale := by
  linarith [h.thin_le, h.radius_le, h.thin_pos]

variable (P)

/-- A planar part of the model of a cap on the disc `i` with the pairs numbered by `q`: a place
`Ψ` and a fibre `v` over the disc less the holes. -/
structure IsPlanarPart (i : ι) (r : Bool) {N : ℕ} (q : Fin N ≃ {pq // pq ∈ C.pairs ∧ pq.1.1 = i})
    (η e R S : ℝ) (Ψ : ℂ → ℂ) (v : ℂ → ℂ → ℂ) : Prop where
  /-- It is continuous. -/
  continuousOn : ContinuousOn (fun z : ℂ × ℂ => C.toFun i (Ψ z.1, v z.1 z.2))
    (outerDisc N ×ˢ closedBall 0 1)
  /-- It is injective. -/
  injOn : InjOn (fun z : ℂ × ℂ => C.toFun i (Ψ z.1, v z.1 z.2)) (outerDisc N ×ˢ closedBall 0 1)
  /-- It is over a disc less the windows. -/
  image : Ψ '' outerDisc N = closedBall 0 S \
    ⋃ j, (fun y => P.move i (rowMove (P.start (q j).1) P.scale P.len e y)) '' kinkFill
  /-- The disc is in the cap. -/
  le_one : S ≤ 1
  /-- The middle of a fibre is on the cap. -/
  zero : ∀ a ∈ outerDisc N, v a 0 = 0
  /-- Only the rim goes to the rim. -/
  rim_of_norm : ∀ a ∈ outerDisc N, ‖Ψ a‖ = S → ‖a‖ = 1
  /-- The fibres are thin. -/
  norm_le : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 → ‖v a b‖ ≤ η ∧ ‖v a b‖ < C.radius
  /-- Near the preimages of the double points they are as thin as the rows. -/
  near : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 → ∀ pq ∈ C.pairs,
    ‖Ψ a - pq.1.2‖ < C.radius ∨ ‖Ψ a - pq.2.2‖ < C.radius → ‖v a b‖ ≤ e / 4
  /-- Near the rows, too. -/
  rows : ∀ a ∈ outerDisc N, ∀ b : ℂ, ‖b‖ ≤ 1 → ∀ pq ∈ C.pairs, pq.1.1 = i →
    ∀ σ ∈ Icc (0 : ℝ) P.len, ∀ τ : ℝ, |τ| ≤ 2 * R →
      Ψ a = P.move pq.1.1 (P.start pq + ((σ : ℂ) + (τ : ℂ) * I)) → ‖v a b‖ ≤ e / 4
  /-- The rim. -/
  rim : ∀ a, ‖a‖ = 1 → Ψ a = S • a ∧ ∀ b, v a b = η • stageFibre (if r then -1 else 1) b
  /-- The rims of the holes. -/
  hole : ∀ j c, ‖c‖ = 1 →
    Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)) =
      P.move i (rowMove (P.start (q j).1) P.scale P.len e (kinkOutline c)) ∧
    ∀ b, C.toFun i (Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)),
        v (parallelDisc N j ((1 / 2 : ℝ) • c)) b) =
      P.rowPlumbing (q j).1 e r (kinkOutline c,
        pushBall (levelPush b) (kinkFrame (rowSense (C.sign (q j).1) r) c * levelBase b))

variable {P}
variable {i : ι} {r : Bool} {N : ℕ} {q : Fin N ≃ {pq // pq ∈ C.pairs ∧ pq.1.1 = i}}
  {w η X₀ k e R S : ℝ} {Ψ : ℂ → ℂ} {v : ℂ → ℂ → ℂ}

namespace IsPlanarPart

theorem norm_place_le (h : P.IsPlanarPart i r q η e R S Ψ v) {a : ℂ} (ha : a ∈ outerDisc N) :
    ‖Ψ a‖ ≤ S ∧ ∀ j, Ψ a ∉
      (fun y => P.move i (rowMove (P.start (q j).1) P.scale P.len e y)) '' kinkFill := by
  have := h.image.subset (mem_image_of_mem Ψ ha)
  exact ⟨mem_closedBall_zero_iff.1 this.1, fun j hj => this.2 (mem_iUnion.2 ⟨j, hj⟩)⟩

/-- The rim of a hole reads the kinky handle. -/
theorem hole_value (h : P.IsPlanarPart i r q η e R S Ψ v) (hs : P.CapSizes w η X₀ k e R)
    (j : Fin N) {c b : ℂ} (hc : ‖c‖ = 1) (hb : ‖b‖ ≤ 1) :
    parallelDisc N j ((1 / 2 : ℝ) • c) ∈ outerDisc N ∧
      (c, b) ∈ levelBody (rowSense (C.sign (q j).1) r) ∧
      C.toFun i (Ψ (parallelDisc N j ((1 / 2 : ℝ) • c)),
          v (parallelDisc N j ((1 / 2 : ℝ) • c)) b) =
        P.rowPlumbing (q j).1 e r (levelPlace (rowSense (C.sign (q j).1) r) (c, b)) := by
  have hK := P.isPlumbed_rowPlumbing hs.thin_pos
    (hs.thin_le.trans (by linarith [hs.thin_le, hs.thin_pos] : R ≤ 2 * R))
    (by linarith [hs.radius_le, P.scale_pos.1]) hs.rowsIn (q j).2.1 r
  obtain ⟨h1, h2⟩ := comp_levelPlace_edge (rowSense_eq (C.sign (q j).1) r) hK hc hb
  exact ⟨((capPlace_mem_outer_iff j (u := (c, b)) (mem_handle hc.le hb)).2 hc).1, h1,
    ((h.hole j c hc).2 b).trans h2.symm⟩

/-- **The planar part meets a pushed kinky handle only on the rim of its hole.** -/
theorem exists_hole (h : P.IsPlanarPart i r q η e R S Ψ v) (hs : P.CapSizes w η X₀ k e R)
    {a b : ℂ} (ha : a ∈ outerDisc N) (hb : ‖b‖ ≤ 1) (j : Fin N) {s : ℝ}
    (hs' : s ∈ Icc (0 : ℝ) (1 / 4)) {z : ℂ × ℂ}
    (hz : z ∈ kinkBody (rowSense (C.sign (q j).1) r))
    (heq : C.toFun i (Ψ a, v a b) = P.rowPlumbing (q j).1 e r
      (thicken s (kinkPlace (rowSense (C.sign (q j).1) r) z))) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ a = parallelDisc N j ((1 / 2 : ℝ) • c) ∧
      (c, b) ∈ levelBody (rowSense (C.sign (q j).1) r) ∧
      C.toFun i (Ψ a, v a b) =
        P.rowPlumbing (q j).1 e r (levelPlace (rowSense (C.sign (q j).1) r) (c, b)) := by
  obtain ⟨hj, hji⟩ := (q j).2
  obtain ⟨hle, hout⟩ := h.norm_place_le ha
  have hn := rowSense_eq (C.sign (q j).1) r
  have hs1 : s ∈ Ico (0 : ℝ) 1 := ⟨hs'.1, by linarith [hs'.2]⟩
  have hR : 2 * R ≤ P.scale := by linarith [hs.radius_le, P.scale_pos.1]
  obtain ⟨c, hc, hy⟩ := P.exists_kinkOutline_eq_of_rowPlumbing_eq hs.thin_pos
    (hs.thin_le.trans (by linarith [hs.thin_le, hs.thin_pos] : R ≤ 2 * R)) hR hs.rowsIn hj r
    (hle.trans h.le_one) (h.norm_le a ha b hb).2 (by rw [hji]; exact hout j)
    (fun pq' h' _ hnear => (h.near a ha b hb pq' h' hnear).trans (by linarith [hs.thin_pos]))
    (mapsTo_thicken hs1 (mem_domain_kinkPlace hn hz))
    (thicken_kinkPlace_fst_mem_closure hn hs1 hz) (by rw [hji]; exact heq)
  obtain ⟨ha₀, hbody, hval⟩ := h.hole_value hs j hc hb
  have he : a = parallelDisc N j ((1 / 2 : ℝ) • c) := by
    refine (Prod.ext_iff.1 (h.injOn (x₁ := (a, 0)) (x₂ := (parallelDisc N j ((1 / 2 : ℝ) • c), 0))
      ⟨ha, mem_closedBall_self zero_le_one⟩ ⟨ha₀, mem_closedBall_self zero_le_one⟩ ?_)).1
    dsimp only
    rw [h.zero a ha, h.zero _ ha₀, (h.hole j c hc).1, hy, hji]
  refine ⟨c, hc, he, hbody, ?_⟩
  rw [he]
  exact hval

/-- **The planar part misses the fronts.** -/
theorem ne_quadrant (h : P.IsPlanarPart i r q η e R S Ψ v) (hs : P.CapSizes w η X₀ k e R)
    {a b : ℂ} (ha : a ∈ outerDisc N) (hb : ‖b‖ ≤ 1) (j : Fin N) {y : (ℝ × ℝ) × ℂ}
    (hy : y ∈ P.quadrantDom (2 * R)) (h1 : 0 ≤ y.1.1) (h2 : 0 ≤ y.1.2) (h3 : |y.2.re| ≤ e / 8)
    (h4 : |y.2.im| ≤ e / 8) : P.quadrant (q j).1 y ≠ C.toFun i (Ψ a, v a b) := by
  obtain ⟨hj, hji⟩ := (q j).2
  obtain ⟨hle, hout⟩ := h.norm_place_le ha
  have := P.quadrant_ne_toFun (y := Ψ a) (v := v a b) hs.thin_pos hs.six_le
    (by linarith [hs.radius_le, P.scale_pos.1] : 2 * R ≤ P.scale) hs.rowsIn hj hy h1 h2 h3 h4
    (hle.trans h.le_one) (h.norm_le a ha b hb).2 (by rw [hji]; exact hout j)
    (fun pq' h' _ hnear => h.near a ha b hb pq' h' hnear)
  rwa [hji] at this

/-- **The planar part in a sheared thin tube** is behind the plane, in the strip. -/
theorem mem_strip (h : P.IsPlanarPart i r q η e R S Ψ v) (hs : P.CapSizes w η X₀ k e R)
    {pq : (ι × ℂ) × (ι × ℂ)} (hpq : pq ∈ C.pairs) (hi : pq.1.1 = i) {H : M → M}
    (hH : P.IsShearing H R pq) (hinj : Injective H) {a b : ℂ} (ha : a ∈ outerDisc N)
    (hb : ‖b‖ ≤ 1) {p : ℂ × ℂ} (h1 : w * |p.1.im| ≤ R) (h2 : w * ‖p.2‖ ≤ R / 2)
    (heq : H (C.toFun i (Ψ a, v a b)) = P.circle w pq p) :
    (circleFibre w p.2).re ≤ X₀ ∧ |(circleFibre w p.2).im| ≤ 2 * X₀ := by
  obtain ⟨X, Y, hX, hY, hv, hyl⟩ := hH.exists_eq_loop P hinj hs.rise.width_pos h1 h2 heq
  obtain ⟨g1, g2⟩ := P.le_of_toFun_eq_loop (c := e / 4) hs.radius_le
    (by linarith [hs.six_le, hs.thin_pos]) hs.rowsIn hpq
    ((abs_bandOffset_le hs.rise.width_pos _).trans h1) hX hY
    ((h.norm_place_le ha).1.trans h.le_one) (h.norm_le a ha b hb).2
    (fun pq' h' _ hnear => h.near a ha b hb pq' h' hnear) (h.rows a ha b hb pq hpq hi)
    (by rw [hi]; exact hyl)
  have he := hs.thin_plane
  have hp := hs.thin_pos
  refine ⟨by rw [hv]; show X ≤ X₀; linarith, ?_⟩
  rw [hv]
  show |Y - max X 0| ≤ 2 * X₀
  obtain ⟨y1, y2⟩ := abs_le.1 g2
  have : max X 0 ≤ X₀ := max_le (by linarith) (by linarith)
  rw [abs_le]
  constructor <;> linarith [le_max_right X 0]

end IsPlanarPart

end PlumbedDiscs.CornerPlan

end DiscEmbedding
