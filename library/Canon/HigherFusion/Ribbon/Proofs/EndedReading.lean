import Canon.HigherFusion.Ribbon.Proofs.RestedLevels
import Canon.Lemmas.HigherFusion.Ribbon.EndedSimplex

/-!
# Canonical simplices over the standard intervals are the edges of their readings

Where the rows of a simplex read along a path that does not move are canonical, they are the
canonical rows of the two fields it is read with.  So edges over the standard intervals are
determined by their families in the box and the fields on them, up to positive factors and
tangents, and the same holds for their ends and for their restrictions to one interval of heights.

## Main results

* `HigherFusion.Ribbon.IsNormalRows.canonicalRows_fields`: the rows are those of the fields.
* `HigherFusion.Ribbon.readFields_congr_slab`: fields read over a slab of heights depend only
  on the curves and rows there.
* `HigherFusion.Ribbon.IsRawFamily.tangleRows_toSimplex_eq`: the edge of a family has the rows of
  a simplex with the same fields.
* `HigherFusion.Ribbon.IsRawFamily.spatial_toSimplex_eq`: its ends.
-/

open CategoryTheory Simplicial Opposite Set Filter Topology Function HigherBord
open scoped Matrix

noncomputable section

namespace HigherFusion

attribute [local instance] inhabitedExtSimplexZero

namespace OrientedTangSimplex

open Ribbon

variable {k k' : Fin 3 → ℕ} {l : ℕ}

/-- Families with the same curves and the same rows are equal. -/
theorem eq_of_rows {σ τ : OrientedTangSimplex k l} (hI : σ.I = τ.I)
    (hM : ∀ x, x ∈ σ.M ↔ x ∈ τ.M) (hr : ∀ x ∈ σ.M, tangleRows σ x = tangleRows τ x) : σ = τ := by
  refine ext_normal (PBordSimplex.ext hI (Set.ext hM)) fun x hx => ?_
  refine ContinuousLinearMap.ext fun w => funext fun j => ?_
  rw [← tangleRows_dotProduct, ← tangleRows_dotProduct, hr x hx]

/-- Families that agree in the boxes of selected intervals have equal restrictions. -/
theorem reindex_congr {σ τ : OrientedTangSimplex k l}
    (g : ∀ i : Fin 3, Fin (k' i + 1) →o Fin (k i + 1)) (hI : σ.I = τ.I)
    (h : ∀ x : Total 0 3 l, x.2 ∈ boxFamily (fun i => (σ.I i).reindex (g i)) →
      (x ∈ σ.M ↔ x ∈ τ.M) ∧ (x ∈ σ.M → tangleRows σ x = tangleRows τ x)) :
    σ.reindex g = τ.reindex g := by
  refine eq_of_rows (funext fun i => congrArg (fun J => (J i).reindex (g i)) hI)
    (fun x => ?_) fun x hx => ?_
  · show x ∈ σ.M ∧ _ ↔ x ∈ τ.M ∧ _
    rw [← hI]
    exact and_congr_left fun hb => (h x hb).1
  · obtain ⟨hm, hr⟩ := h x hx.2
    have hx' : x ∈ (τ.reindex g).M := ⟨hm.1 hx.1, hI ▸ hx.2⟩
    rw [tangleRows_reindex g σ hx, tangleRows_reindex g τ hx', hr hx.1]

end OrientedTangSimplex

namespace Ribbon

/-- **The rows are those of the fields.**  Where the rows read along a path are canonical and the
path does not move the point or the rectangle, they are the canonical rows of the tangent and
the framing. -/
theorem IsNormalRows.canonicalRows_fields {k : Fin 3 → ℕ} {l : ℕ} {σ : PBordSimplex 0 1 3 k l}
    {r : Total 0 3 l → Fin 2 → Fin 3 → ℝ} {I : ∀ i, IntSimplex (k i) l} {D : PathChart l}
    (hr : IsNormalRows σ r) (hg : IsPathChart I D) (hI : I = σ.I) {y : EuclideanThree × ℝ}
    (hy : y ∈ chartFamily D σ.M) (hc : IsCanonicalRows (chartRow D r y))
    (hp : fderiv ℝ (fun p => (D.point p).1) (paramHeight y) (0, 1) = 0)
    (hl : fderiv ℝ D.level (paramHeight y) (0, 1) = D.speed (paramHeight y))
    (hw : ∀ j, fderiv ℝ (D.left j) (paramHeight y) (0, 1) = 0 ∧
      fderiv ℝ (D.width j) (paramHeight y) (0, 1) = 0) :
    canonicalRows (rowTangent D σ r y).ofLp (rowFraming D r y).ofLp = chartRow D r y := by
  obtain ⟨ht, h1⟩ := (hg.isCurveFamily hI).unitTangent_spec (hr.orientsFibres hg hI) hy
  set v := rowTangent D σ r y
  have hph : paramHeight (v, (0 : ℝ)) = v 2 • ((0, 1) : ℝ × ℝ) := by simp [paramHeight_apply]
  have h0 : ∀ j, chartRow D r y j ⬝ᵥ v.ofLp = 0 :=
    hr.rows_eq_zero hg hI hy ht (by rw [hph, map_smul, hp, smul_zero]) (.inl hl)
      fun j => ⟨by rw [hph, map_smul, (hw j).1, smul_zero],
        by rw [hph, map_smul, (hw j).2, smul_zero]⟩
  obtain ⟨g0, g1, -⟩ := hr.dot_rowFraming hg hI hy
  have hC := hr.cross_ne_zero hg hI hy
  obtain ⟨s, hs⟩ := exists_smul_cross_eq hC (h0 0) (h0 1)
  have hs1 : s * ((chartRow D r y 0 ⨯₃ chartRow D r y 1) ⬝ᵥ
      (chartRow D r y 0 ⨯₃ chartRow D r y 1)) = 1 := by
    have e : rowCovector D r y v = 1 := h1
    rw [rowCovector, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, ← hs, smul_dotProduct, smul_eq_mul] at e
    exact e
  have hspos : 0 < s := by
    have := dotProduct_self_pos hC
    nlinarith
  have hn : v.ofLp ⨯₃ (rowFraming D r y).ofLp ≠ 0 :=
    cross_ne_zero_of_forall_ne (fun h => hspos.ne' ((smul_eq_zero.1 (hs.trans h)).resolve_right hC))
      fun t h => hr.rowFraming_ne hg hI hy t (PiLp.ext fun i => by simpa using congrFun h i)
  refine (hc.eq_canonicalRows hn h0 g0 g1 (inv_pos.2 hspos) ?_).symm
  rw [← hs, inv_smul_smul₀ hspos.ne']

/-- Two simplices read along two paths as the same set with the same rows over an open set of
heights have the same fields there. -/
theorem readFields_congr_slab {k k' : Fin 3 → ℕ} {l m : ℕ} {σ : OrientedTangSimplex k l}
    {σ' : OrientedTangSimplex k' m} {D : PathChart l} {D' : PathChart m}
    (hD : IsPathChart σ.I D) (hD' : IsPathChart σ'.I D') {J : Set ℝ} (hJ : IsOpen J)
    (hmem : ∀ y : EuclideanThree × ℝ, height y.1 ∈ J →
      (y ∈ chartFamily D' σ'.M ↔ y ∈ chartFamily D σ.M))
    (hrows : ∀ y ∈ chartFamily D σ.M, height y.1 ∈ J →
      chartRow D' (tangleRows σ') y = chartRow D (tangleRows σ) y)
    {y : EuclideanThree × ℝ} (hy : y ∈ chartFamily D σ.M) (hyJ : height y.1 ∈ J) :
    readTangent σ' D' y = readTangent σ D y ∧ readFraming σ' D' y = readFraming σ D y := by
  have hc : rowCovector D' (tangleRows σ') y = rowCovector D (tangleRows σ) y := by
    simp only [rowCovector, hrows y hy hyJ]
  refine ⟨?_, by simp only [readFraming, rowFraming, hrows y hy hyJ]⟩
  have hr := isNormalRows_tangleRows σ
  have hr' := isNormalRows_tangleRows σ'
  obtain ⟨ht, h1⟩ := (hD.isCurveFamily rfl).unitTangent_spec (hr.orientsFibres hD rfl) hy
  refine ((hD'.isCurveFamily rfl).eq_unitTangent (hr'.orientsFibres hD' rfl)
    ((hmem y hyJ).2 hy) (fun c F hF => ?_) (hc.symm ▸ h1)).symm
  exact ht c F (hF.congr_inter (isOpen_height J hJ) hyJ
    (Set.ext fun z => and_congr_left fun hz => hmem z hz))

/-- A point of the boxes over a point of the interval of parameters is a point of the box. -/
theorem map_boxPoint (f : Fin 2 → Fin 1) (y : EuclideanThree × ℝ) :
    Total.map f (boxPoint y) = (0, y.1.ofLp, default) :=
  Prod.ext rfl (Prod.ext rfl (Subsingleton.elim _ _))

/-- An end of the interval of parameters. -/
theorem map_const_totalBox (b : Fin 2) (z : Total 0 3 0) :
    totalBox (Total.map (fun _ : Fin 1 => b) z) = (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) := by
  refine Prod.ext rfl ?_
  show (ExtSimplex.map (fun _ : Fin 1 => b) z.2.2).1 1 = _
  have h := z.2.2.2
  have h0 : z.2.2.1 0 = 1 := (Fin.sum_univ_one z.2.2.1).symm.trans h
  fin_cases b <;> simp [ExtSimplex.map, ExtSimplex.pushforward, h0]

namespace IsRawFamily

variable {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree}
  (hM : IsRawFamily M v ν)
include hM

/-- **The rows of the edge of a family** are those of a simplex with the same fields, up to
positive factors and tangents, where these are canonical and the path does not move. -/
theorem tangleRows_toSimplex_eq {k : Fin 3 → ℕ} {l : ℕ} {τ : OrientedTangSimplex k l}
    {D : PathChart l} (hD : IsPathChart τ.I D) {y z : EuclideanThree × ℝ} (hy : y ∈ M)
    (hz : z ∈ chartFamily D τ.M) (hc : IsCanonicalRows (chartRow D (tangleRows τ) z))
    (hp : fderiv ℝ (fun p => (D.point p).1) (paramHeight z) (0, 1) = 0)
    (hl : fderiv ℝ D.level (paramHeight z) (0, 1) = D.speed (paramHeight z))
    (hw : ∀ j, fderiv ℝ (D.left j) (paramHeight z) (0, 1) = 0 ∧
      fderiv ℝ (D.width j) (paramHeight z) (0, 1) = 0)
    (hv : ∃ c : ℝ, 0 < c ∧ v y = c • readTangent τ D z)
    (hν : ∃ s : ℝ, ν y = readFraming τ D z + s • readTangent τ D z) :
    tangleRows hM.toSimplex (boxPoint y) = chartRow D (tangleRows τ) z := by
  obtain ⟨c, hc0, ev⟩ := hv
  obtain ⟨s, eν⟩ := hν
  rw [hM.tangleRows_toSimplex (x := boxPoint y) hy, totalBox_boxPoint, ev, eν,
    ← (isNormalRows_tangleRows τ).canonicalRows_fields hD rfl hz hc hp hl hw]
  exact canonicalRows_smul_add hc0 s

/-- Along the standard path the same holds without conditions on the path. -/
theorem tangleRows_toSimplex_eq_box {τ : OrientedTangSimplex (fun _ => 1) 1}
    (hI : τ.I = constGrid endedGrid 1) {y : EuclideanThree × ℝ} (hy : y ∈ M)
    (hτ : boxPoint y ∈ τ.M) (hc : IsCanonicalRows (tangleRows τ (boxPoint y)))
    (hv : ∃ c : ℝ, 0 < c ∧ v y = c • readTangent τ boxChart y)
    (hν : ∃ s : ℝ, ν y = readFraming τ boxChart y + s • readTangent τ boxChart y) :
    tangleRows hM.toSimplex (boxPoint y) = tangleRows τ (boxPoint y) := by
  have hz : y ∈ chartFamily boxChart τ.M := by
    rw [chartFamily_boxChart τ.toPBordSimplex hI]
    exact hτ
  obtain ⟨-, hl, hp, hw⟩ := (isPathChart_boxChart.climb_or_wait y.2 _
    (chartFamily_boxChart τ.toPBordSimplex hI ▸ hz : y ∈ chartFamily boxChart τ.M).2).resolve_right
      fun h => one_ne_zero (α := ℝ) h.1
  rw [← chartRow_boxChart (tangleRows τ) y]
  exact hM.tangleRows_toSimplex_eq (hI ▸ isPathChart_boxChart) hy hz
    (by rwa [chartRow_boxChart]) hp hl hw hv hν

/-- **The ends of the edge.**  An end of the edge of a family is any canonical vertex whose
family, read along the standard path, has the same curves and fields over that parameter. -/
theorem spatial_toSimplex_eq {τ : OrientedTangSimplex (fun _ => 1) 0}
    (hI : τ.I = constGrid endedGrid 0) (hτ : ∀ z ∈ τ.M, IsCanonicalRows (tangleRows τ z))
    (b : Fin 2)
    (hmem : ∀ x : EuclideanThree, (x, ((b : ℕ) : ℝ)) ∈ M ↔
      (x, ((b : ℕ) : ℝ)) ∈ chartFamily boxChart (τ.spatial fun _ : Fin 2 => 0).M)
    (hfield : ∀ x : EuclideanThree, (x, ((b : ℕ) : ℝ)) ∈ M →
      (∃ c : ℝ, 0 < c ∧ v (x, ((b : ℕ) : ℝ)) =
        c • readTangent (τ.spatial fun _ : Fin 2 => 0) boxChart (x, ((b : ℕ) : ℝ))) ∧
      ∃ s : ℝ, ν (x, ((b : ℕ) : ℝ)) =
        readFraming (τ.spatial fun _ : Fin 2 => 0) boxChart (x, ((b : ℕ) : ℝ)) +
          s • readTangent (τ.spatial fun _ : Fin 2 => 0) boxChart (x, ((b : ℕ) : ℝ))) :
    hM.toSimplex.spatial (fun _ : Fin 1 => b) = τ := by
  set e := τ.spatial fun _ : Fin 2 => 0
  have heI : e.I = constGrid endedGrid 1 :=
    (congrArg (fun J : ∀ _ : Fin 3, IntSimplex 1 0 => fun i => (J i).spatial fun _ : Fin 2 => 0)
      hI).trans (constGrid_spatial endedGrid _)
  have hback : ∀ z : Total 0 3 0, Total.map (fun _ : Fin 2 => (0 : Fin 1))
      (boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ))) = z := fun z =>
    (map_boxPoint _ _).trans
      (Prod.ext (Subsingleton.elim _ _) (Prod.ext rfl (Subsingleton.elim _ _)))
  have hpt : ∀ z : Total 0 3 0, Total.map (fun _ : Fin 1 => b) z =
      boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) := fun z => by
    rw [← map_const_totalBox b z, boxPoint_totalBox]
  have hmem' : ∀ z : Total 0 3 0,
      Total.map (fun _ : Fin 1 => b) z ∈ hM.toSimplex.M ↔ z ∈ τ.M := fun z => by
    rw [hM.mem_toSimplex, map_const_totalBox, hmem, chartFamily_boxChart e.toPBordSimplex heI]
    show Total.map _ _ ∈ τ.M ↔ _
    rw [hback]
  refine OrientedTangSimplex.eq_of_rows ?_ hmem' fun z hz => ?_
  · rw [hI]
    exact constGrid_spatial endedGrid _
  have hzτ : z ∈ τ.M := (hmem' z).1 hz
  have hy : (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) ∈ M := map_const_totalBox b z ▸ hz
  have hem : boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ)) ∈ e.M := by
    show Total.map _ _ ∈ τ.M
    rw [hback]
    exact hzτ
  have her : tangleRows e (boxPoint (WithLp.toLp 2 z.2.1, ((b : ℕ) : ℝ))) = tangleRows τ z := by
    rw [tangleRows_spatial _ τ hem, hback]
  obtain ⟨hv, hν⟩ := hfield _ hy
  rw [tangleRows_spatial _ _ hz, hpt, hM.tangleRows_toSimplex_eq_box heI hy hem
    (her ▸ hτ z hzτ) hv hν, her]

end IsRawFamily

end Ribbon

end HigherFusion

end
