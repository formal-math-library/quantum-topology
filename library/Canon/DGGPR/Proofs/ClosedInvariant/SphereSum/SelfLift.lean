/-
The graph with two coupons pulled back to the piece of a non-separating cut.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.CollarTwins
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.ColumnPlace
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PictureCores
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.StraightRow

/-!
# The lift of a pair of coupons across a cut

A graph in a manifold cut along a non-separating sphere is pictured by a graph in space that runs
straight through a column, which the reading carries onto the collar of the first ball.  With two
coupons put into the column, the latter graph pictures, through the gluing, the graph of the piece
whose two coupons are pushed into the collars.

## Main definitions

* `DGGPR.SphereSum.IsColumnPicture`: a graph in space that pictures a cut graph across the column.
* `DGGPR.SphereSum.IsPushedCut`: the graph of the piece with the pushed coupons.
* `DGGPR.SphereSum.IsCouponPair`: a graph with two coupons in the column.

## Main results

* `DGGPR.SphereSum.IsColumnPicture.image_couponPair_subset`
* `DGGPR.SphereSum.IsSelfFigureCut.image_couponPair_eq`
* `DGGPR.SphereSum.IsSelfFigureCut.isPicturedAlong_couponPair`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Metric Filter Function Module RibbonGraphB
open DGGPR.Spanning Canon.CircleSurgery
open Canon (ClosedEmbeddedRibbonGraph CouponColour collarShell)
open Canon.Skein (RibbonPicture IsStraightRow IsFramedLeft closedBox columnBox flatCoupon rowSign
  Encircled.lane)
open RibbonSkein.OtherBridge (labelArrow frame3)
open scoped Manifold ContDiff Topology

namespace DGGPR.SphereSum

universe v u

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M N : BordismB.ClosedOrientedManifold 3} {φ₁ φ₂ : E3 → N.carrier} {e : N.carrier → M.carrier}
  {TX : InManifold C M.orientation} {T T' : InManifold C N.orientation}
  {row : List (C × Bool)} {hrow : row ≠ []} {u₀ : rowObj row ⟶ 𝟙_ C} {v₀ : 𝟙_ C ⟶ rowObj row}
  {f k : ℝ → ℝ} {FX : E3 → M.carrier}
  {G G' : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}

/-- Along `FX` the graph `G` pictures `TX`; it runs straight through the column at the lanes of
the row, and there and on the middle part of the column `FX` is the column of the first collar,
glued. -/
structure IsColumnPicture (φ₁ : E3 → N.carrier) (e : N.carrier → M.carrier)
    (TX : InManifold C M.orientation) (row : List (C × Bool)) (f k : ℝ → ℝ)
    (FX : E3 → M.carrier) (G : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3) :
    Prop where
  /-- The graph is pictured. -/
  pictured : IsPicturedAlong FX G TX
  /-- It runs straight through the column. -/
  straight : IsStraightRow (RibbonPicture.ofGraph G.1) row (Encircled.lane row.length)
    (-(3 / 2)) (3 / 2)
  /-- On the strands in the column and on its middle part the map is the glued column. -/
  germ : ∀ u : E3, u ∈ G.1.image ∩ columnBox (-(3 / 2)) (3 / 2) ∨ u ∈ columnBox (1 / 5) (4 / 5) →
    FX =ᶠ[𝓝 u] fun x => e (φ₁ (columnPlace f k x))
  /-- The map does not identify points of the graph. -/
  injOn : InjOn FX G.1.image
  /-- The map is differentiable at the points of the graph. -/
  mdifferentiableAt : ∀ u ∈ G.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) FX u

/-- `T'` is the graph `T` of the piece with the legs cut off at the radii of the heights `1/5`
and `4/5` of the column and the coupons `u₀` and `v₀` between the heights `1/5` and `2/5`, in the
first collar, and `3/5` and `4/5`, in the second. -/
structure IsPushedCut (φ₁ φ₂ : E3 → N.carrier) (e : N.carrier → M.carrier) (f k : ℝ → ℝ)
    (T T' : InManifold C N.orientation) {row : List (C × Bool)} (u₀ : rowObj row ⟶ 𝟙_ C)
    (v₀ : 𝟙_ C ⟶ rowObj row) : Prop where
  /-- The ribbons are those outside the removed balls. -/
  strands : T'.strands = {z ∈ T.strands | z.1 ∉ φ₁ '' ball 0 (heightRadius (k (1 / 5))) ∪
    φ₂ '' ball 0 (4 / heightRadius (k (4 / 5)))}
  /-- The coupons are the outer ones and the two in the collars. -/
  coupons : T'.coupons =
    {w ∈ T.coupons | ∀ q, w.1 q ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1} ∪
    {w | w.2 = Arrow.mk u₀ ∧ IsSameCoupon (fun q : unitSquare => φ₁ (columnPlace f k
      (flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (1 / 5) q))) w.1} ∪
    {w | w.2 = Arrow.mk v₀ ∧ IsSameCoupon (fun q : unitSquare => φ₂ (Canon.sphereTurn
      (columnPlace f k (flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (1 / 5) q)))) w.1}
  /-- The gluing does not identify points of the graph. -/
  injOn : InjOn e T'.carrier

/-- `G'` is `G` with the row ending, in the cube alone, at a square with the colour `f'` and
leaving again from one with the colour `g'`. -/
structure IsCouponPair (G G' : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    (row : List (C × Bool)) (f' : CouponColour C row []) (g' : CouponColour C [] row) :
    Prop where
  /-- Outside the cube nothing is changed. -/
  outside : (RibbonPicture.ofGraph G'.1).restrict closedBoxᶜ =
    (RibbonPicture.ofGraph G.1).restrict closedBoxᶜ
  /-- In the cube there are the two squares. -/
  coupons : ((RibbonPicture.ofGraph G'.1).restrict closedBox).coupons =
    {(fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), 1 / 5, 0] (3 / 4) (2 / 5 - 1 / 5) p,
        (⟨row, [], f'⟩ : Canon.CouponLabel C (CouponColour C))),
      (fun p : Icc (0 : ℝ × ℝ) 1 => flatCoupon !₂[-(3 / 8), 3 / 5, 0] (3 / 4) (4 / 5 - 3 / 5) p,
        ⟨[], row, g'⟩)}
  /-- In the cube the ribbons are the lanes outside the heights of the squares. -/
  cores : ((RibbonPicture.ofGraph G'.1).restrict closedBox).cores =
    {q | ∃ j, ∃ y ∈ Icc (-1) (1 / 5) ∪ Icc (4 / 5) 1, ∃ r : ℝ, 0 < r ∧
      q = (!₂[Encircled.lane row.length j, y, 0],
        ⟨!₂[Encircled.lane row.length j, y, 0], r • !₂[0, rowSign (row.get j), 0]⟩,
        (row.get j).1)}
  /-- They are framed to the left. -/
  framedLeft : ∀ d ∈ ((RibbonPicture.ofGraph G'.1).restrict closedBox).ribbons, IsFramedLeft d

variable {f' : CouponColour C row []} {g' : CouponColour C [] row}

/-- The vector of a point of the tangent bundle of space. -/
private abbrev vec (v : TangentBundle (𝓡 3) E3) : E3 := v.2

section Frames

variable {M₀ : Type*} [TopologicalSpace M₀] [ChartedSpace E3 M₀] {x : M₀}
  {o : _root_.Orientation ℝ (TangentSpace (𝓡 3) x) (Fin (finrank ℝ E3))}

/-- The second vector of a positive frame may be moved along the first and scaled positively. -/
private theorem isPositiveFrame_band {a b c : TangentSpace (𝓡 3) x} {l m : ℝ} (hl : 0 < l)
    (h : Canon.IsPositiveFrame o (frame3 a b c)) :
    Canon.IsPositiveFrame o (frame3 a (l • b + m • a) c) := by
  obtain ⟨f, hf, ho, hv⟩ := h
  refine ⟨f, hf, ho, ?_⟩
  set i₀ : Fin (finrank ℝ E3) := Fin.cast finrank_euclideanSpace_fin.symm 0
  set i₁ : Fin (finrank ℝ E3) := Fin.cast finrank_euclideanSpace_fin.symm 1
  have hne : i₁ ≠ i₀ := fun h => by simpa [i₀, i₁] using congrArg Fin.val h
  have hu : ∀ d, frame3 a d c = Function.update (frame3 a b c) i₁ d := fun d => by
    funext i
    obtain ⟨j, rfl⟩ : ∃ j, i = Fin.cast finrank_euclideanSpace_fin.symm j :=
      ⟨Fin.cast finrank_euclideanSpace_fin i, Fin.ext rfl⟩
    fin_cases j <;> simp [frame3, i₁, Function.update, Fin.ext_iff]
  have h0 : f (Function.update (frame3 a b c) i₁ a) = 0 := by
    refine f.map_eq_zero_of_eq _ ?_ hne
    simp [Function.update_of_ne hne.symm, frame3, i₀]
  rw [hu, f.map_update_add, f.map_update_smul, f.map_update_smul, h0, ← hu, smul_eq_mul]
  simp only [smul_zero, add_zero]
  positivity

end Frames

/-- The column lies in the collar. -/
private theorem columnPlace_mem_collarShell (f k : ℝ → ℝ) (u : E3) :
    columnPlace f k u ∈ collarShell := by
  obtain ⟨h2, h3⟩ := heightRadius_mem (k (u 1))
  refine ⟨?_, ?_⟩ <;> rw [norm_columnPlace] <;> linarith

section Balls

variable (hc : IsSelfJoined M.toOther N.toOther φ₁ φ₂ e)
include hc

private theorem ne_of_ball {v w : E3} (hv : ‖v‖ ≤ 4) (hw : ‖w‖ ≤ 4) : φ₁ v ≠ φ₂ w := fun e' =>
  disjoint_left.1 hc.disjoint ⟨v, mem_closedBall_zero_iff.2 hv, rfl⟩
    ⟨w, mem_closedBall_zero_iff.2 hw, e'.symm⟩

private theorem notMem_collar₁ {v : E3} (hv : v ∈ collarShell) :
    φ₁ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  rintro (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
  · exact (mem_closedBall_zero_iff.1 (hc.injective.1 e' ▸ hw)).not_gt hv.1
  · exact ne_of_ball hc hv.2.le ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) e'.symm

private theorem notMem_collar₂ {v : E3} (hv : v ∈ collarShell) :
    φ₂ v ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  rintro (⟨w, hw, e'⟩ | ⟨w, hw, e'⟩)
  · exact ne_of_ball hc ((mem_closedBall_zero_iff.1 hw).trans (by norm_num)) hv.2.le e'
  · exact (mem_closedBall_zero_iff.1 (hc.injective.2 e' ▸ hw)).not_gt hv.1

end Balls

/-- The two collars of a cut show twins. -/
private theorem isCollarPair
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀)) :
    IsCollarPair φ₁ φ₂ e e T.strands T.strands (capFigure row hrow u₀) (cupFigure row hrow v₀) where
  smooth₁ v := (h.cut.isLocalDiffeomorph.1 v).mdifferentiableAt (by simp)
  smooth₂ v := (h.cut.isLocalDiffeomorph.2 v).mdifferentiableAt (by simp)
  injective₁ := h.cut.injective.1
  injective₂ := h.cut.injective.2
  exterior₁ v hv := (h.cut.exterior.isLocalDiffeomorphAt _
    (notMem_collar₁ h.cut hv)).mdifferentiableAt (by simp)
  exterior₂ v hv := (h.cut.exterior.isLocalDiffeomorphAt _
    (notMem_collar₂ h.cut hv)).mdifferentiableAt (by simp)
  turn := h.cut.turn
  ball₁ := congrArg Prod.fst h.ball₁
  ball₂ := congrArg Prod.fst h.ball₂

section Removed

variable (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
  (hT : IsPushedCut φ₁ φ₂ e f k T T' u₀ v₀)
include h hT

/-- A point of the graph of the piece outside the balls is glued to one of the pushed graph,
unless it is on a leg between the two coupons. -/
private theorem exists_kept_or_middle
    {z : Σ x : N.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C} (hz : z ∈ T.strands)
    (hzB : z.1 ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1) :
    (∃ z' ∈ T'.strands, SamePush e e z z') ∨ ∃ (v : E3) (j : Fin row.length) (s : ℝ), 0 < s ∧
      v = s • !₂[legPlace row.length j - 1 / 2, -1, 0] ∧ e z.1 = e (φ₁ v) ∧
      ‖v‖ ∈ Ioo (heightRadius (k (4 / 5))) (heightRadius (k (1 / 5))) := by
  obtain ⟨h2, h3⟩ := heightRadius_mem (k (1 / 5))
  obtain ⟨h2', h3'⟩ := heightRadius_mem (k (4 / 5))
  have hR' : 0 < heightRadius (k (4 / 5)) := two_pos.trans h2'
  have h42 : 4 / heightRadius (k (4 / 5)) ≤ 4 := by
    rw [div_le_iff₀ hR']
    linarith
  by_cases hk : z.1 ∈ φ₁ '' ball 0 (heightRadius (k (1 / 5))) ∪
      φ₂ '' ball 0 (4 / heightRadius (k (4 / 5)))
  swap
  · exact .inl ⟨z, hT.strands.ge ⟨hz, hk⟩, rfl, rfl, rfl⟩
  rcases hk with ⟨v, hv, hzv⟩ | ⟨w, hw, hzw⟩
  · rw [mem_ball_zero_iff] at hv
    have hv1 : 1 < ‖v‖ := not_le.1 fun hle =>
      hzB (.inl ⟨v, mem_closedBall_zero_iff.2 hle, hzv⟩)
    have hcol : v ∈ collarShell := ⟨hv1, by linarith⟩
    obtain ⟨⟨j, s, hs, hvs⟩, z', hz', hz'v, hpush⟩ := (isCollarPair h).exists_twin₁ hz hcol hzv.symm
    rcases le_or_gt ‖v‖ (heightRadius (k (4 / 5))) with hle | hgt
    · refine .inl ⟨z', hT.strands.ge ⟨hz', ?_⟩, hpush⟩
      rw [hz'v]
      have hn := Canon.norm_sphereTurn v
      have hs4 := (Canon.sphereTurn_mem_collarShell hcol).2.le
      rintro (⟨y, hy, e'⟩ | ⟨y, hy, e'⟩)
      · exact ne_of_ball h.cut (by linarith [mem_ball_zero_iff.1 hy]) hs4 e'
      · rw [mem_ball_zero_iff, h.cut.injective.2 e', hn,
          div_lt_div_iff_of_pos_left (by norm_num) (by linarith) hR'] at hy
        linarith
    · exact .inr ⟨v, j, s, hs, hvs, congrArg e hzv.symm, hgt, hv⟩
  · rw [mem_ball_zero_iff] at hw
    have hw1 : 1 < ‖w‖ := not_le.1 fun hle =>
      hzB (.inr ⟨w, mem_closedBall_zero_iff.2 hle, hzw⟩)
    have hcol : w ∈ collarShell := ⟨hw1, by linarith⟩
    obtain ⟨⟨j, s, hs, hvs⟩, z', hz', hz'v, hpush⟩ := (isCollarPair h).exists_twin₂ hz hcol hzw.symm
    have hgt : heightRadius (k (4 / 5)) < ‖Canon.sphereTurn w‖ := by
      rw [Canon.norm_sphereTurn, lt_div_iff₀ (by linarith)]
      rw [lt_div_iff₀ hR'] at hw
      linarith
    rcases lt_or_ge ‖Canon.sphereTurn w‖ (heightRadius (k (1 / 5))) with hlt | hge
    · exact .inr ⟨_, j, s, hs, hvs, hpush.1.symm.trans (congrArg e hz'v), hgt, hlt⟩
    · refine .inl ⟨z', hT.strands.ge ⟨hz', ?_⟩, hpush⟩
      rw [hz'v]
      rintro (⟨y, hy, e'⟩ | ⟨y, hy, e'⟩)
      · rw [mem_ball_zero_iff, h.cut.injective.1 e'] at hy
        linarith
      · exact ne_of_ball h.cut (Canon.sphereTurn_mem_collarShell hcol).2.le
          (by linarith [mem_ball_zero_iff.1 hy]) e'.symm

/-- The points of the pushed graph are outside the unit balls. -/
private theorem notMem_of_mem_carrier {p : N.carrier}
    (hp' : p ∈ T'.carrier) : p ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 := by
  rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure] at hp'
  obtain ⟨z, hz, rfl⟩ | hp' := hp'
  · have hR : 1 < heightRadius (k (1 / 5)) := by linarith [(heightRadius_mem (k (1 / 5))).1]
    have hR' : 1 < 4 / heightRadius (k (4 / 5)) := by
      rw [lt_div_iff₀ (by linarith [(heightRadius_mem (k (4 / 5))).1])]
      linarith [(heightRadius_mem (k (4 / 5))).2]
    exact fun hB => (hT.strands.subset hz).2
      (hB.imp (fun h' => image_mono (closedBall_subset_ball hR) h')
        fun h' => image_mono (closedBall_subset_ball hR') h')
  obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp'
  rcases hT.coupons.subset hw with (⟨-, hw⟩ | ⟨-, ρ, hρ, -⟩) | ⟨-, ρ, hρ, -⟩
  · exact hw q
  · rw [hρ q]
    exact notMem_collar₁ h.cut (columnPlace_mem_collarShell f k _)
  · rw [hρ q]
    exact notMem_collar₂ h.cut (Canon.sphereTurn_mem_collarShell
      (columnPlace_mem_collarShell f k _))

end Removed

section Column

/-- The points of a straight row in the cube. -/
private theorem closedBox_subset_column : closedBox ⊆ columnBox (-(3 / 2)) (3 / 2) := fun z hz =>
  ⟨hz 0, hz 2, by linarith [(abs_le.1 (hz 1)).1], by linarith [(abs_le.1 (hz 1)).2]⟩

private theorem smul_mem_ribbons (S : Canon.EmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3)
    {d : Canon.Skein.RibbonPoint C (𝓡 3) E3} (hd : d ∈ (RibbonPicture.ofGraph S).ribbons)
    {c : ℝ} (hc : 0 < c) :
    (d.framed, (⟨d.framed.proj, c • vec d.direction⟩ : TangentBundle (𝓡 3) E3), d.colour) ∈
      (RibbonPicture.ofGraph S).ribbons := by
  obtain ⟨i, t, ht, r, hr, rfl⟩ := hd
  refine ⟨i, t, ht, c * r, mul_pos hc hr, ?_⟩
  show (_, (⟨_, c • r • S.velocity i t⟩ : TangentBundle (𝓡 3) E3), _) = _
  rw [smul_smul]
  rfl

variable (hG : IsColumnPicture φ₁ e TX row f k FX G)
include hG

/-- A ribbon point in the cube is on a lane, directed along it like its end. -/
private theorem exists_lane {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G.1).ribbons)
    (hb : d.framed.proj ∈ columnBox (-(3 / 2)) (3 / 2)) :
    ∃ j y, d.framed.proj = !₂[Encircled.lane row.length j, y, 0] ∧ y ∈ Icc (-(3 / 2) : ℝ) (3 / 2) ∧
      IsFramedLeft d ∧ d.colour = (row.get j).1 ∧
      ∃ c : ℝ, 0 < c ∧ vec d.direction = c • !₂[0, rowSign (row.get j), 0] := by
  obtain ⟨j, h0, h2, hleft, ⟨hcol, hend⟩, hd0, hd2⟩ := hG.straight.straight d hd hb
  refine ⟨j, d.framed.proj 1, ?_, hb.2.2, hleft, hcol,
    rowSign (row.get j) * Canon.Skein.coord 1 d.direction, ?_, ?_⟩
  · ext i
    fin_cases i
    exacts [h0.trans (by simp), by simp, h2.trans (by simp)]
  · unfold rowSign
    cases hb : (row.get j).2 <;> rw [hb] at hend <;> simp at hend ⊢ <;> linarith
  · ext i
    fin_cases i
    · simpa [Canon.Skein.coord] using hd0
    · unfold rowSign
      cases (row.get j).2 <;> simp [Canon.Skein.coord]
    · simpa [Canon.Skein.coord] using hd2

/-- The lanes lie on the graph, and go to the rays of the legs in the collar, glued. -/
private theorem exists_lane_point (hp : IsColumnProfile row.length f k) (j : Fin row.length)
    {y : ℝ} (hy : y ∈ Icc (-(3 / 2) : ℝ) (3 / 2)) :
    (!₂[Encircled.lane row.length j, y, 0] : E3) ∈ G.1.image ∧
      FX !₂[Encircled.lane row.length j, y, 0] = e (φ₁
        ((heightRadius (k y) / √(1 + (legPlace row.length j - 1 / 2) ^ 2)) •
          !₂[legPlace row.length j - 1 / 2, -1, 0])) := by
  have hm : (!₂[Encircled.lane row.length j, y, 0] : E3) ∈ G.1.image := by
    rw [← RibbonPicture.points_ofGraph]
    exact .inl (hG.straight.covered j y hy)
  refine ⟨hm, ?_⟩
  refine ((hG.germ _ (.inl ⟨hm, hG.straight.mem_columnBox j hy⟩)).self_of_nhds).trans ?_
  show e (φ₁ (columnPlace f k _)) = _
  rw [columnPlace_mid, hp.lane]

variable (hG' : IsCouponPair G G' row f' g')
include hG'

omit hG in
/-- No lane passes between the squares. -/
private theorem height_notMem {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G'.1).ribbons) (hb : d.framed.proj ∈ closedBox) :
    d.framed.proj 1 ∉ Ioo (1 / 5 : ℝ) (4 / 5) := by
  obtain ⟨j, y, hy, r, -, he⟩ := hG'.cores.subset ⟨d, ⟨hd, hb⟩, rfl⟩
  rw [show d.framed.proj = _ from congrArg Prod.fst he]
  rintro ⟨h1, h2⟩
  simp at h1 h2
  rcases hy with hy | hy <;> linarith [hy.1, hy.2]

/-- The ribbons of the graph with the squares are those of the graph. -/
private theorem exists_ribbon_of_pair {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G'.1).ribbons) :
    ∃ d₀ ∈ (RibbonPicture.ofGraph G.1).ribbons, d₀.framed.proj = d.framed.proj ∧
      vec d₀.direction = vec d.direction ∧ d₀.colour = d.colour := by
  by_cases hb : d.framed.proj ∈ closedBox
  · obtain ⟨j, y, hy, r, hr, he⟩ := hG'.cores.subset ⟨d, ⟨hd, hb⟩, rfl⟩
    have hy' : y ∈ Icc (-(3 / 2) : ℝ) (3 / 2) := by
      rcases hy with hy | hy <;> constructor <;> linarith [hy.1, hy.2]
    obtain ⟨d₀, hd₀, hp₀⟩ := hG.straight.covered j y hy'
    change d₀.framed.proj = _ at hp₀
    obtain ⟨i, y', hpy, -, -, hcol, c, hc, hdir⟩ :=
      exists_lane hG hd₀ (hp₀ ▸ hG.straight.mem_columnBox j hy')
    obtain rfl : j = i := hG.straight.strictMono.injective
      (by simpa using congrArg (fun v : E3 => v 0) (hp₀.symm.trans hpy))
    obtain ⟨he1, he2⟩ := Prod.mk.inj he
    obtain ⟨he2, he3⟩ := Prod.mk.inj he2
    refine ⟨_, smul_mem_ribbons G.1 hd₀ (div_pos hr hc), hp₀.trans he1.symm, ?_,
      hcol.trans he3.symm⟩
    show (r / c) • vec d₀.direction = vec d.direction
    rw [hdir, smul_smul, div_mul_cancel₀ _ hc.ne']
    exact (congrArg (fun v : TangentBundle (𝓡 3) E3 => (v.2 : E3)) he2).symm
  · exact ⟨d, ((congrArg RibbonPicture.ribbons hG'.outside).subset ⟨hd, hb⟩).1, rfl, rfl, rfl⟩

/-- Outside the squares the ribbons of the graph are ribbons of that with the squares, with bands
on the same sides. -/
private theorem exists_pair_of_ribbon {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G.1).ribbons)
    (hy : d.framed.proj ∈ closedBox → d.framed.proj 1 ∉ Ioo (1 / 5 : ℝ) (4 / 5)) :
    ∃ d' ∈ (RibbonPicture.ofGraph G'.1).ribbons, d'.framed.proj = d.framed.proj ∧
      vec d'.direction = vec d.direction ∧ d'.colour = d.colour ∧
      ∃ l m : ℝ, 0 < l ∧ vec d'.framed = l • vec d.framed + m • vec d.direction := by
  by_cases hb : d.framed.proj ∈ closedBox
  swap
  · exact ⟨d, ((congrArg RibbonPicture.ribbons hG'.outside).symm.subset ⟨hd, hb⟩).1, rfl, rfl,
      rfl, 1, 0, one_pos, by simp⟩
  obtain ⟨j, y, hpt, -, hleft, hcol, c, hc, hdir⟩ :=
    exists_lane hG hd (closedBox_subset_column hb)
  have hy1 : y ∈ Icc (-1 : ℝ) (1 / 5) ∪ Icc (4 / 5) 1 := by
    have h1 := abs_le.1 (hb 1)
    have h2 := hy hb
    rw [hpt] at h1 h2
    simp at h1 h2
    rcases le_or_gt y (1 / 5) with h | h
    · exact .inl ⟨h1.1, h⟩
    · exact .inr ⟨by simpa using h2 (by simpa using h), h1.2⟩
  obtain ⟨d', ⟨hd', hb'⟩, he⟩ := hG'.cores.symm.subset ⟨j, y, hy1, c, hc, rfl⟩
  obtain ⟨he1, he2⟩ := Prod.mk.inj he
  obtain ⟨he2, he3⟩ := Prod.mk.inj he2
  have hdir' : vec d'.direction = vec d.direction :=
    (congrArg (fun v : TangentBundle (𝓡 3) E3 => (v.2 : E3)) he2).trans hdir.symm
  refine ⟨d', hd', he1.trans hpt.symm, hdir', he3.trans hcol.symm, ?_⟩
  obtain ⟨ha2, ha⟩ := hG'.framedLeft d' ⟨hd', hb'⟩
  obtain ⟨hb2, hbp⟩ := hleft
  set a : E3 := vec d'.framed with hadef
  set b : E3 := vec d.framed with hbdef
  set v : E3 := vec d.direction with hvdef
  change a 2 = 0 at ha2
  change b 2 = 0 at hb2
  change 0 < vec d'.direction 0 * a 1 - vec d'.direction 1 * a 0 at ha
  change 0 < v 0 * b 1 - v 1 * b 0 at hbp
  obtain ⟨hv0, hv1, hv2⟩ : v 0 = 0 ∧ v 1 = c * rowSign (row.get j) ∧ v 2 = 0 := by
    rw [hdir]
    simp
  rw [show vec d'.direction = v from hdir', hv0, hv1] at ha
  rw [hv0, hv1] at hbp
  generalize rowSign (row.get j) = σ at ha hbp hv1
  have hσ : c * σ ≠ 0 := fun h0 => by rw [h0] at ha; simp at ha
  have hb0 : b 0 ≠ 0 := fun h0 => by rw [h0] at hbp; simp at hbp
  refine ⟨a 0 / b 0, (a 1 - a 0 / b 0 * b 1) / (c * σ), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hb0 with h0 | h0
    · refine div_pos_of_neg_of_neg ?_ h0
      by_contra hge
      nlinarith
    · refine div_pos ?_ h0
      by_contra hle
      nlinarith
  · ext i
    fin_cases i
    · simp [hv0, hb0]
    · obtain ⟨hc0, hσ0⟩ := mul_ne_zero_iff.1 hσ
      simp [hv1]
      field_simp
      ring
    · simp [ha2, hb2, hv2]

end Column

section Lift

variable (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
  (hp : IsColumnProfile row.length f k) (hG : IsColumnPicture φ₁ e TX row f k FX G)
  (hT : IsPushedCut φ₁ φ₂ e f k T T' u₀ v₀) (hG' : IsCouponPair G G' row f' g')

include h hp hG hT hG'

/-- A point of a strand of the pushed graph comes from a ribbon point of the lift. -/
private theorem exists_ribbon_of_strand
    {z : Σ x : N.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C}
    (hz : z ∈ T'.strands) :
    ∃ d ∈ (RibbonPicture.ofGraph G'.1).ribbons, e z.1 = FX d.framed.proj ∧
      dmap e z.1 z.2.1 = dmap FX d.framed.proj (vec d.direction) ∧ z.2.2.2 = d.colour ∧
      Canon.IsPositiveFrame (M.orientation.toFun (e z.1)) (frame3 (x := e z.1)
        (dmap e z.1 z.2.1) (dmap FX d.framed.proj (vec d.framed)) (dmap e z.1 z.2.2.1)) := by
  obtain ⟨hzT, hkept⟩ := hT.strands.subset hz
  have hzB : z.1 ∉ φ₁ '' closedBall 0 1 ∪ φ₂ '' closedBall 0 1 :=
    notMem_of_mem_carrier h hT (by
      rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
      exact .inl (mem_image_of_mem _ hz))
  obtain ⟨i, t, ht, r, hr, h1, h2, h3, h4⟩ :=
    hG.pictured.exists_strand _ (h.strands.ge (mem_image_of_mem _ ⟨hzT, hzB⟩))
  set d : Canon.Skein.RibbonPoint C (𝓡 3) E3 :=
    (G.1.band i t, ⟨G.1.curve i t, r • G.1.velocity i t⟩, G.1.strandColour i)
  have hd : d ∈ (RibbonPicture.ofGraph G.1).ribbons := ⟨i, t, ht, r, hr, rfl⟩
  have hy : d.framed.proj ∈ closedBox → d.framed.proj 1 ∉ Ioo (1 / 5 : ℝ) (4 / 5) := by
    rintro hb ⟨hy1, hy2⟩
    obtain ⟨j, y, hpt, hyI, -⟩ := exists_lane hG hd (closedBox_subset_column hb)
    rw [hpt] at hy1 hy2
    simp [-one_div] at hy1 hy2
    obtain ⟨-, hv⟩ := exists_lane_point hG hp j hyI
    set v := (heightRadius (k y) / √(1 + (legPlace row.length j - 1 / 2) ^ 2)) •
      (!₂[legPlace row.length j - 1 / 2, -1, 0] : E3) with hvdef
    have hvn : ‖v‖ = heightRadius (k y) := by
      rw [hvdef, norm_lowerRay (div_nonneg (by linarith [(heightRadius_mem (k y)).1])
        (Real.sqrt_nonneg _)), div_mul_cancel₀ _ (Real.sqrt_pos.2 (by positivity)).ne']
    have hvc : v ∈ collarShell :=
      ⟨by linarith [(heightRadius_mem (k y)).1], by linarith [(heightRadius_mem (k y)).2]⟩
    have he : e z.1 = e (φ₁ v) := h1.trans ((congrArg FX hpt).trans hv)
    have hlo : ‖v‖ < heightRadius (k (1 / 5)) := hvn ▸ hp.heightRadius_lt_iff.2 hy1
    have hhi : heightRadius (k (4 / 5)) < ‖v‖ := hvn ▸ hp.heightRadius_lt_iff.2 hy2
    rcases h.cut.eq_iff z.1 hzB (φ₁ v) (notMem_collar₁ h.cut hvc) he with h' | ⟨w, hw, h' | h'⟩
    · exact hkept (.inl ⟨v, mem_ball_zero_iff.2 hlo, h'.symm⟩)
    · exact ne_of_ball h.cut hvc.2.le (Canon.sphereTurn_mem_collarShell hw).2.le h'.2
    · obtain rfl := h.cut.injective.1 h'.1
      refine hkept (.inr ⟨_, mem_ball_zero_iff.2 ?_, h'.2.symm⟩)
      rw [Canon.norm_sphereTurn]
      exact div_lt_div_of_pos_left (by norm_num)
        (by linarith [(heightRadius_mem (k (4 / 5))).1]) hhi
  obtain ⟨d', hd', hpt, hdir, hcol, l, m, hl, hband⟩ := exists_pair_of_ribbon hG hG' hd hy
  refine ⟨d', hd', h1.trans (congrArg FX hpt.symm), ?_, h3.trans hcol.symm, ?_⟩
  · rw [hpt, hdir]
    exact h2
  · rw [hpt, hband]
    have e2 : dmap FX d.framed.proj (l • vec d.framed + m • vec d.direction) =
        l • dmap FX d.framed.proj (vec d.framed) + m • dmap e z.1 z.2.1 := by
      rw [show dmap e z.1 z.2.1 = dmap FX d.framed.proj (vec d.direction) from h2]
      rw [dmap_add, dmap_smul, dmap_smul]
    rw [e2]
    exact isPositiveFrame_band hl h4

/-- A ribbon point of the lift goes to a point of a strand of the pushed graph. -/
private theorem exists_strand_of_ribbon {d : Canon.Skein.RibbonPoint C (𝓡 3) E3}
    (hd : d ∈ (RibbonPicture.ofGraph G'.1).ribbons) :
    ∃ z ∈ T'.strands, e z.1 = FX d.framed.proj ∧
      dmap e z.1 z.2.1 = dmap FX d.framed.proj (vec d.direction) ∧ z.2.2.2 = d.colour := by
  obtain ⟨d₀, hd₀, hpt, hdir, hcol⟩ := exists_ribbon_of_pair hG hG' hd
  have hu : d₀.framed.proj ∈ G.1.image := by
    rw [← RibbonPicture.points_ofGraph]
    exact .inl (mem_image_of_mem _ hd₀)
  obtain ⟨i, t, ht, r, hr, rfl⟩ := hd₀
  obtain ⟨n, hn⟩ := hG.pictured.strand_mem i t ht r hr
  obtain ⟨z, ⟨hz, hzB⟩, he⟩ := h.strands.subset hn
  have he1 : e z.1 = FX d.framed.proj :=
    (congrArg Sigma.fst he).trans (congrArg FX hpt)
  have he2 : dmap e z.1 z.2.1 = dmap FX d.framed.proj (vec d.direction) := by
    rw [← hpt, ← hdir]
    exact congrArg (fun z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
      (z.2.1 : E3)) he
  have he3 : z.2.2.2 = d.colour :=
    (congrArg (fun z : Σ x : M.carrier, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C =>
      z.2.2.2) he).trans hcol
  rcases exists_kept_or_middle h hT hz hzB with ⟨z', hz', k1, k2, k3⟩ |
    ⟨v, j, s, hs, hvs, hev, hlo, hhi⟩
  · exact ⟨z', hz', k1.trans he1, k2.trans he2, k3.trans he3⟩
  exfalso
  have hcont : Continuous fun y => heightRadius (k y) := by
    have h0 : Continuous fun y : ℝ => ‖columnPlace f k !₂[0, y, 0]‖ :=
      (hp.contDiff.continuous.comp (by fun_prop)).norm
    simpa [norm_columnPlace] using h0
  obtain ⟨y, hy, hRy⟩ := intermediate_value_Ioo' (show (1 / 5 : ℝ) ≤ 4 / 5 by norm_num)
    hcont.continuousOn ⟨hlo, hhi⟩
  obtain ⟨hm, hv⟩ := exists_lane_point hG hp j
    (y := y) ⟨by linarith [hy.1], by linarith [hy.2]⟩
  dsimp only at hRy
  have hsv : heightRadius (k y) / √(1 + (legPlace row.length j - 1 / 2) ^ 2) = s := by
    rw [hRy, hvs, norm_lowerRay hs.le, mul_div_assoc,
      div_self (Real.sqrt_pos.2 (by positivity)).ne', mul_one]
  rw [hsv, ← hvs, ← hev, he1] at hv
  have hpt' := hG.injOn hm (hpt ▸ hu) hv
  have hlane : |Encircled.lane row.length j| < 1 := hG.straight.abs_lt j
  have hy0 : 0 < y := by linarith [hy.1]
  have hy1 : y ≤ 1 := by linarith [hy.2]
  have hb : d.framed.proj ∈ closedBox := fun i => by
    rw [← hpt']
    fin_cases i <;> simp [hlane.le, abs_of_pos hy0, hy1]
  refine height_notMem hG' hd hb ?_
  rw [← hpt']
  simpa using hy

omit h hp hT hG' in
/-- The squares of the lift and their values. -/
private theorem apply_square {a : ℝ} (ha : a = 1 / 5 ∨ a = 3 / 5) (q : unitSquare) :
    FX (flatCoupon !₂[-(3 / 8), a, 0] (3 / 4) (1 / 5) q) =
      e (φ₁ (columnPlace f k (flatCoupon !₂[-(3 / 8), a, 0] (3 / 4) (1 / 5) q))) := by
  refine (hG.germ _ (.inr ?_)).self_of_nhds
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  refine ⟨?_, by simp [flatCoupon], ?_⟩
  · simp [flatCoupon]
    rw [abs_le]
    constructor <;> linarith
  · simp [flatCoupon]
    rcases ha with rfl | rfl <;> constructor <;> linarith

variable (hf : labelArrow (⟨row, [], f'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk u₀)
  (hg : labelArrow (⟨[], row, g'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk v₀)
include hf hg

omit hp in
/-- A coupon of the pushed graph is, glued, one of the lift. -/
private theorem exists_coupon_of_coupon {w : (unitSquare → N.carrier) × Arrow C}
    (hw : w ∈ T'.coupons) :
    ∃ c, w.2 = labelArrow (G'.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => FX (G'.1.coupon c q)) (fun q => e (w.1 q)) := by
  have hsq : ∀ (l : Canon.CouponLabel C (CouponColour C)) (F : ℝ × ℝ → E3),
      ((fun p : Icc (0 : ℝ × ℝ) 1 => F p), l) ∈ (RibbonPicture.ofGraph G'.1).coupons →
      ∃ c, G'.1.label c = l ∧ ∀ q : unitSquare, G'.1.coupon c q = F q := by
    rintro l F ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc
    exact ⟨c, h2, fun q => congrFun h1 ⟨q.1, mem_Icc_of_unitSquare q⟩⟩
  rcases hT.coupons.subset hw with (⟨hwT, hout⟩ | ⟨hw2, hs⟩) | ⟨hw2, hs⟩
  · obtain ⟨c₀, h2, hs⟩ := hG.pictured.coupons_eq.subset
      (h.coupons.ge (show (e ∘ w.1, w.2) ∈ _ from ⟨w, hwT, hout, rfl, IsSameCoupon.refl _⟩))
    have hc₀ : ((fun p : Icc (0 : ℝ × ℝ) 1 => G.1.coupon c₀ p), G.1.label c₀) ∈
        (RibbonPicture.ofGraph G.1).coupons := ⟨c₀, rfl⟩
    have hmiss : G.1.coupon c₀ 0 ∉ closedBox := fun hb =>
      (eq_empty_iff_forall_notMem.1 hG.straight.coupons) _
        ⟨hc₀, ⟨0, by simp⟩, closedBox_subset_column hb⟩
    obtain ⟨c, hl, hq⟩ := hsq _ _ ((congrArg RibbonPicture.coupons hG'.outside).symm.subset
      ⟨hc₀, ⟨0, by simp⟩, hmiss⟩).1
    refine ⟨c, by rw [hl]; exact h2, ?_⟩
    simp only [hq]
    exact hs
  · obtain ⟨c, hl, hq⟩ := hsq _ _ (hG'.coupons.symm.subset (.inl rfl)).1
    refine ⟨c, by rw [hw2, hl, hf], ?_⟩
    simp only [hq, show (2 / 5 - 1 / 5 : ℝ) = 1 / 5 by norm_num] at hs ⊢
    simp only [apply_square hG (.inl rfl)]
    exact hs.comp_left e
  · obtain ⟨c, hl, hq⟩ := hsq _ _ (hG'.coupons.symm.subset (.inr rfl)).1
    refine ⟨c, by rw [hw2, hl, hg], ?_⟩
    simp only [hq, show (4 / 5 - 3 / 5 : ℝ) = 1 / 5 by norm_num] at hs ⊢
    simp only [apply_square hG (.inr rfl)]
    have hturn := fun u => h.cut.turn _ (columnPlace_mem_collarShell f k u)
    simp only [hturn]
    exact hs.comp_left e

omit hp in
/-- A coupon of the lift is, glued, one of the pushed graph. -/
private theorem exists_coupon_of_square (c : Fin G'.1.numCoupons) :
    ∃ w ∈ T'.coupons, w.2 = labelArrow (G'.1.label c) ∧
      IsSameCoupon (fun q : unitSquare => FX (G'.1.coupon c q)) (fun q => e (w.1 q)) := by
  have hc : ((fun p : Icc (0 : ℝ × ℝ) 1 => G'.1.coupon c p), G'.1.label c) ∈
      (RibbonPicture.ofGraph G'.1).coupons := ⟨c, rfl⟩
  by_cases hb : ∃ p : Icc (0 : ℝ × ℝ) 1, G'.1.coupon c p ∈ closedBox
  · have hturn := fun u => h.cut.turn _ (columnPlace_mem_collarShell f k u)
    rcases hG'.coupons.subset ⟨hc, hb⟩ with he | he <;>
      obtain ⟨h1, h2⟩ := Prod.mk.inj he <;>
      have hq : ∀ q : unitSquare, G'.1.coupon c q = _ := fun q =>
        congrFun h1 ⟨q.1, mem_Icc_of_unitSquare q⟩
    · refine ⟨(_, Arrow.mk u₀), hT.coupons.ge (.inl (.inr ⟨rfl, IsSameCoupon.refl _⟩)),
        by rw [h2, hf], ?_⟩
      simp only [hq, show (2 / 5 - 1 / 5 : ℝ) = 1 / 5 by norm_num]
      simp only [apply_square hG (.inl rfl)]
      exact IsSameCoupon.refl _
    · refine ⟨(_, Arrow.mk v₀), hT.coupons.ge (.inr ⟨rfl, IsSameCoupon.refl _⟩),
        by rw [h2, hg], ?_⟩
      simp only [hq, show (4 / 5 - 3 / 5 : ℝ) = 1 / 5 by norm_num]
      simp only [apply_square hG (.inr rfl), hturn]
      exact IsSameCoupon.refl _
  · push Not at hb
    obtain ⟨⟨c₀, hc₀⟩, -⟩ := (congrArg RibbonPicture.coupons hG'.outside).subset
      ⟨hc, ⟨0, by simp⟩, hb _⟩
    obtain ⟨h1, h2⟩ := Prod.mk.inj hc₀
    obtain ⟨w, hw, hout, hl, hs⟩ := h.coupons.subset (hG.pictured.coupons_eq.ge
      (show ((fun q : unitSquare => FX (G.1.coupon c₀ q)), labelArrow (G.1.label c₀)) ∈ _ from
        ⟨c₀, rfl, IsSameCoupon.refl _⟩))
    refine ⟨w, hT.coupons.ge (.inl (.inl ⟨hw, hout⟩)), by rw [← h2]; exact hl.symm, ?_⟩
    rw [show (fun q : unitSquare => FX (G'.1.coupon c q)) =
        fun q : unitSquare => FX (G.1.coupon c₀ q) from
      funext fun q => congrArg FX (congrFun h1 ⟨q.1, mem_Icc_of_unitSquare q⟩).symm]
    exact hs.symm

end Lift

/-- The points of the graph with the squares are points of the graph or lie in the middle part of
the column. -/
theorem IsColumnPicture.image_couponPair_subset (hG : IsColumnPicture φ₁ e TX row f k FX G)
    (hG' : IsCouponPair G G' row f' g') :
    G'.1.image ⊆ G.1.image ∪ columnBox (1 / 5) (4 / 5) := by
  intro u hu
  rw [← RibbonPicture.points_ofGraph] at hu ⊢
  obtain ⟨d, hd, rfl⟩ | hu := hu
  · obtain ⟨d₀, hd₀, hpt, -⟩ := exists_ribbon_of_pair hG hG' hd
    exact .inl (.inl ⟨d₀, hd₀, hpt⟩)
  obtain ⟨w, hw, p, rfl⟩ := mem_iUnion₂.1 hu
  by_cases hb : ∃ q, w.1 q ∈ closedBox
  · obtain ⟨⟨h1, h3⟩, h2, h4⟩ := p.2
    simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at h1 h2 h3 h4
    rcases hG'.coupons.subset ⟨hw, hb⟩ with rfl | rfl <;>
      refine .inr ⟨?_, by simp [flatCoupon], ?_⟩ <;> simp [flatCoupon, abs_le] <;>
      constructor <;> linarith
  · push Not at hb
    exact .inl (.inr (mem_iUnion₂.2
      ⟨w, ((congrArg RibbonPicture.coupons hG'.outside).subset ⟨hw, p, hb p⟩).1, p, rfl⟩))

/-- **The lift covers the pushed graph.** -/
theorem IsSelfFigureCut.image_couponPair_eq
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
    (hp : IsColumnProfile row.length f k) (hG : IsColumnPicture φ₁ e TX row f k FX G)
    (hT : IsPushedCut φ₁ φ₂ e f k T T' u₀ v₀) (hG' : IsCouponPair G G' row f' g')
    (hf : labelArrow (⟨row, [], f'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk u₀)
    (hg : labelArrow (⟨[], row, g'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk v₀) :
    FX '' G'.1.image = e '' T'.carrier := by
  have hcar : T'.carrier = Sigma.fst '' T'.strands ∪ ⋃ w ∈ T'.coupons, range w.1 := by
    rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨u, hu, rfl⟩
    rw [← RibbonPicture.points_ofGraph] at hu
    obtain ⟨d, hd, rfl⟩ | hu := hu
    · obtain ⟨z, hz, he, -⟩ := exists_strand_of_ribbon h hp hG hT hG' hd
      exact ⟨z.1, hcar.ge (.inl ⟨z, hz, rfl⟩), he⟩
    obtain ⟨_, ⟨c, rfl⟩, p, rfl⟩ := mem_iUnion₂.1 hu
    obtain ⟨w, hw, -, hs⟩ := exists_coupon_of_square h hG hT hG' hf hg c
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := p.2
    obtain ⟨q, hq⟩ := hs.range_eq.ge (mem_range_self
      (⟨p.1, ⟨h1, h3⟩, h2, h4⟩ : unitSquare))
    exact ⟨w.1 q, hcar.ge (.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)), hq⟩
  · rintro _ ⟨p, hp', rfl⟩
    obtain ⟨z, hz, rfl⟩ | hp' := hcar.subset hp'
    · obtain ⟨d, hd, he, -⟩ := exists_ribbon_of_strand h hp hG hT hG' hz
      exact ⟨_, RibbonPicture.points_ofGraph G'.1 ▸ .inl ⟨d, hd, rfl⟩, he.symm⟩
    obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 hp'
    obtain ⟨c, -, ρ, hρ, -⟩ := exists_coupon_of_coupon h hG hT hG' hf hg hw
    exact ⟨_, .inr (mem_iUnion.2 ⟨c, _, mem_Icc_of_unitSquare (ρ q), rfl⟩), (hρ q).symm⟩

/-- **The lift pictures the pushed graph.** -/
theorem IsSelfFigureCut.isPicturedAlong_couponPair
    (h : IsSelfFigureCut M N φ₁ φ₂ e TX T (capFigure row hrow u₀) (cupFigure row hrow v₀))
    (hp : IsColumnProfile row.length f k) (hG : IsColumnPicture φ₁ e TX row f k FX G)
    (hT : IsPushedCut φ₁ φ₂ e f k T T' u₀ v₀) (hG' : IsCouponPair G G' row f' g')
    (hf : labelArrow (⟨row, [], f'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk u₀)
    (hg : labelArrow (⟨[], row, g'⟩ : Canon.CouponLabel C (CouponColour C)) = Arrow.mk v₀)
    {FY : E3 → N.carrier} (hFY : ∀ u ∈ G'.1.image, FY u ∈ T'.carrier ∧
      (fun x => e (FY x)) =ᶠ[𝓝 u] FX ∧ ContinuousAt FY u) :
    IsPicturedAlong FY G' T' := by
  have hcar : T'.carrier = Sigma.fst '' T'.strands ∪ ⋃ w ∈ T'.coupons, range w.1 := by
    rw [← InManifold.support_eq_carrier, InManifold.support_eq_figure]
  have hval : ∀ u ∈ G'.1.image, e (FY u) = FX u := fun u hu => (hFY u hu).2.1.self_of_nhds
  have hcpn : ∀ c, ∀ q : unitSquare, G'.1.coupon c q ∈ G'.1.image := fun c q =>
    .inr (mem_iUnion.2 ⟨c, _, mem_Icc_of_unitSquare q, rfl⟩)
  refine isPicturedAlong_of_lift (oM := M.orientation) (FX := FX) (A := T'.carrier) hT.injOn
    (fun p hp' => h.cut.exterior.isLocalDiffeomorphAt p (notMem_of_mem_carrier h hT hp'))
    (fun p hp' => h.cut.exterior.positive p (notMem_of_mem_carrier h hT hp')) (fun d hd => ?_)
    (fun z hz => ⟨hcar.ge (.inl (mem_image_of_mem _ hz)),
      exists_ribbon_of_strand h hp hG hT hG' hz⟩)
    (fun d hd => exists_strand_of_ribbon h hp hG hT hG' hd) ?_
  · obtain ⟨d₀, hd₀, hpt, -⟩ := exists_ribbon_of_pair hG hG' hd
    obtain ⟨h1, h2, h3⟩ := hFY d.framed.proj
      (RibbonPicture.points_ofGraph G'.1 ▸ .inl ⟨d, hd, rfl⟩)
    exact ⟨h1, h2, h3,
      hG.mdifferentiableAt _ (RibbonPicture.points_ofGraph G.1 ▸ .inl ⟨d₀, hd₀, hpt⟩)⟩
  · ext w
    constructor
    · intro hw
      obtain ⟨c, hl, ρ, hρ, hb⟩ := exists_coupon_of_coupon h hG hT hG' hf hg hw
      exact ⟨c, hl, ρ, fun q => hT.injOn (hcar.ge (.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))
        (hFY _ (hcpn c (ρ q))).1 ((hρ q).trans (hval _ (hcpn c (ρ q))).symm), hb⟩
    · rintro ⟨c, hl, ρ, hρ, hb⟩
      obtain ⟨w₀, hw₀, hl₀, hs⟩ := exists_coupon_of_square h hG hT hG' hf hg c
      have hsame : IsSameCoupon (fun q => e (w₀.1 q)) fun q => e (w.1 q) := by
        refine hs.symm.trans ⟨ρ, fun q => ?_, hb⟩
        show e (w.1 q) = FX _
        rw [hρ q]
        exact hval _ (hcpn c (ρ q))
      obtain ⟨ρ', hρ', hb'⟩ := hsame
      refine T'.mem_coupons_of_isSameCoupon (w := w₀.1) (f := w.2)
        (by rw [hl, ← hl₀]; exact hw₀) ⟨ρ', fun q => ?_, hb'⟩
      refine hT.injOn ?_ (hcar.ge (.inr (mem_iUnion₂.2 ⟨w₀, hw₀, _, rfl⟩))) (hρ' q)
      rw [hρ q]
      exact (hFY _ (hcpn c (ρ q))).1

end DGGPR.SphereSum

end
