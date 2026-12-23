/-
The triangles at an edge of the shadow seen from the sheet of one of them.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.CornerTriangle
import Canon.Bridge.Proofs.PiecewiseLinear.Ends.EndsMatch

/-!
# The sides of an edge

In the sheet of a triangle an edge at the vertex either runs in the core, and then just one more
triangle is at it, in the sheet on the other side, or it runs along the rim, and then just one
more triangle is on each of the two graphs beside the sheet.

## Main results

* `Canon.ShadowRow.exists_weights_of_sheetTurn`: the coordinates next to a side of a triangle.
* `Canon.ShadowRow.IsSetting.exists_edgeSides`: the two cases.
-/

open Set Metric Filter Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
    Topology
open HandleCalculus HandleCalculus.LineField
open Canon.CraneYetter (sideSign)
open scoped ComplexConjugate

noncomputable section

namespace Canon.ShadowRow

/-- The turn of a combination is the weight of the corner off the base. -/
theorem sheetTurn_combination (a b c : ℂ) {x y z : ℝ} (h : x + y + z = 1) :
    sheetTurn a b (x • a + y • b + z • c) = z * sheetTurn a b c := by
  obtain rfl : x = 1 - y - z := by linarith
  simp [sheetTurn, Complex.mul_im]
  ring

/-- The turn from a point of the base towards a corner grows with the way. -/
theorem sheetTurn_toward (a b c : ℂ) (s τ : ℝ) :
    sheetTurn a b (((1 - s) • a + s • b) + τ • (c - ((1 - s) • a + s • b))) =
      τ * sheetTurn a b c := by
  rw [← sheetTurn_combination a b c (show (1 - τ) * (1 - s) + (1 - τ) * s + τ = 1 by ring)]
  congr 1
  module

/-- **Coordinates next to a side.**  Near an inner point of a side of a triangle the other two
barycentric coordinates are positive. -/
theorem exists_weights_of_sheetTurn {a b c : ℂ} (hD : sheetTurn a b c ≠ 0) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ u in 𝓝 ((1 - s) • a + s • b), ∃ x y : ℝ, 0 < x ∧ 0 < y ∧
      x + y + sheetTurn a b u / sheetTurn a b c = 1 ∧
        u = x • a + y • b + (sheetTurn a b u / sheetTurn a b c) • c := by
  set D := sheetTurn a b c
  have hx : Continuous fun u => sheetTurn u b c / D := by unfold sheetTurn; fun_prop
  have hy : Continuous fun u => sheetTurn a u c / D := by unfold sheetTurn; fun_prop
  have ex : sheetTurn ((1 - s) • a + s • b) b c / D = 1 - s := by
    rw [div_eq_iff hD]
    simp [D, sheetTurn, Complex.mul_im]
    ring
  have ey : sheetTurn a ((1 - s) • a + s • b) c / D = s := by
    rw [div_eq_iff hD]
    simp [D, sheetTurn, Complex.mul_im]
    ring
  filter_upwards [hx.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by
      rw [ex]; linarith [hs.2])),
    hy.continuousAt.eventually_mem (Ioi_mem_nhds (show (0 : ℝ) < _ by rw [ey]; exact hs.1))]
    with u hu hu'
  have hu0 : sheetTurn u b c + sheetTurn a u c + sheetTurn a b u = D := by
    simp [D, sheetTurn, Complex.mul_im]
    ring
  refine ⟨_, _, hu, hu', by rw [← add_div, ← add_div, hu0, div_self hD], ?_⟩
  have hD' : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hD
  simp only [Complex.real_smul, Complex.ofReal_div]
  field_simp
  apply Complex.ext <;> simp [D, sheetTurn, Complex.mul_im, Complex.mul_re] <;> ring

/-- Near a point of the sheet other than the meeting point the flat part of the model is the
sheet. -/
theorem eventually_sideFun_eq_zero {κ : Fin 3} {u : ℂ} (hu : sideFun κ u = 0)
    (hu0 : κ = 2 → u ≠ 0) :
    ∀ᶠ q in 𝓝 u, spacePart (sheetPoint q) ∈ sideModel κ → sideFun κ q = 0 := by
  by_cases hκ : κ = 2
  swap
  · exact Eventually.of_forall fun q hq =>
      (sideFun_eq_zero_of_mem_sideModel hκ hq (by simp [sheetPoint]) : _)
  subst hκ
  obtain ⟨h0, h1⟩ : 0 ≤ u.re ∧ 0 ≤ u.im := by
    rcases (sideFun_eq_zero_iff 2 u).1 hu with h | ⟨h, -⟩ | ⟨-, h⟩
    exacts [absurd h (by decide), absurd h (by decide), h]
  have hpos : 0 < u.re + u.im := (add_nonneg h0 h1).lt_of_ne fun e =>
    hu0 rfl (Complex.ext (by simp; linarith) (by simp; linarith))
  filter_upwards [(Complex.continuous_re.add Complex.continuous_im).continuousAt.eventually_mem
    (Ioi_mem_nhds hpos)] with q hq hqm
  by_contra hne
  obtain ⟨e, hneg⟩ := eq_and_neg_of_mem_sideModel_two hqm (by simp [sheetPoint])
    (by simpa using hne)
  simp [sheetPoint] at e hneg
  simp only [mem_Ioi, Pi.add_apply] at hq
  linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}
  {κ : Fin 3} {A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ} {v w x y y' : E} {s : ℝ}

/-- A positive combination of the corners of a triangle is inside it. -/
theorem combination_mem_openFace {p q r : E} (hc : ({p, q, r} : Finset E).card = 3) {l m n : ℝ}
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (h : l + m + n = 1) :
    l • p + m • q + n • r ∈ openFace ({p, q, r} : Finset E) := by
  have hpq : p ≠ q := fun e => by
    subst e; simp at hc; linarith [Finset.card_le_two (a := p) (b := r)]
  have hpr : p ≠ r := fun e => by
    subst e
    have : ({p, q, p} : Finset E) = {p, q} := by ext; simp; tauto
    rw [this] at hc
    linarith [Finset.card_le_two (a := p) (b := q)]
  have hqr : q ≠ r := fun e => by
    subst e; simp at hc; linarith [Finset.card_le_two (a := p) (b := q)]
  refine ⟨fun e => if e = p then l else if e = q then m else n, fun e _ => ?_, ?_, ?_⟩
  · beta_reduce; split_ifs <;> assumption
  all_goals
    rw [Finset.sum_insert (by simp [hpq, hpr]), Finset.sum_pair hqr]
    simp [hpq.symm, hpr.symm, hqr.symm, ← add_assoc, h]

omit [DecidableEq E] in
/-- A combination of three points lies in the hull of any set holding them. -/
theorem combination_mem {S : Set E} {p q r : E} (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) {l m n : ℝ}
    (hl : 0 ≤ l) (hm : 0 ≤ m) (hn : 0 ≤ n) (h : l + m + n = 1) :
    l • p + m • q + n • r ∈ convexHull ℝ S := by
  have := (convex_convexHull ℝ S).sum_mem (t := Finset.univ) (w := ![l, m, n]) (z := ![p, q, r])
    (fun i _ => by fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, h])
    (fun i _ => subset_convexHull ℝ _ (by fin_cases i <;> simpa))
  simpa [Fin.sum_univ_three] using this

namespace IsSetting

/-- The triangles at the vertex lie in the chart and in the shadow. -/
theorem triangle_subset (h : IsSetting oW X T K g)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) :
    convexHull ℝ (({v, w, y} : Finset E) : Set E) ⊆ g v '' Icc (-1) 1 ∧
      convexHull ℝ (({v, w, y} : Finset E) : Set E) ⊆ X :=
  ⟨h.convexHull_subset_image (hy.2 (by simp)) hy.1 (subset_convexHull ℝ _ (by simp)),
    fun _ hz => h.fullSet_eq.subset (mem_biUnion (x := _) hy hz)⟩

/-- The points of a triangle at the vertex are points of the model. -/
theorem inModel_cornerCoord (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) {z : E}
    (hz : z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E)) : InModel κ (cornerCoord A (g v) z) :=
  (hA.mem_iff_cornerCoord ((h.triangle_subset hy).1 hz)).1 ((h.triangle_subset hy).2 hz)

/-- The coordinates of a combination in a triangle at the vertex. -/
theorem cornerCoord_combination (h : IsSetting oW X T K g) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) {l m n : ℝ} (hl : 0 ≤ l) (hm : 0 ≤ m)
    (hn : 0 ≤ n) (h1 : l + m + n = 1) :
    l • v + m • w + n • y ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E) ∧
      cornerCoord A (g v) (l • v + m • w + n • y) =
          l • cornerCoord A (g v) v + m • cornerCoord A (g v) w + n • cornerCoord A (g v) y ∧
        LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y)) =
          l • LineField.planeCoord (cornerCoord A (g v) v) +
            m • LineField.planeCoord (cornerCoord A (g v) w) +
              n • LineField.planeCoord (cornerCoord A (g v) y) := by
  have hmem : l • v + m • w + n • y ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E) :=
    combination_mem (by simp) (by simp) (by simp) hl hm hn h1
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord (hy.2 (by simp)) A hy.1 (h.triangle_subset hy).1
  have he : cornerCoord A (g v) (l • v + m • w + n • y) = l • cornerCoord A (g v) v +
      m • cornerCoord A (g v) w + n • cornerCoord A (g v) y := by
    rw [ha hmem, ha (subset_convexHull ℝ _ (by simp : v ∈ (({v, w, y} : Finset E) : Set E))),
      ha (subset_convexHull ℝ _ (by simp : w ∈ (({v, w, y} : Finset E) : Set E))),
      ha (subset_convexHull ℝ _ (by simp : y ∈ (({v, w, y} : Finset E) : Set E)))]
    obtain rfl : l = 1 - m - n := by linarith
    have hdec : ∀ z, a z = a.linear z + a 0 := fun z => congrFun a.decomp z
    rw [hdec, hdec v, hdec w, hdec y]
    simp only [map_add, map_smul]
    module
  refine ⟨hmem, he, ?_⟩
  rw [← planeLinear_apply, he, map_add, map_add, map_smul, map_smul, map_smul]
  rfl

/-- The coordinates on the way from a point of the edge to a corner. -/
theorem cornerCoord_toward (h : IsSetting oW X T K g) (A : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) (hs : s ∈ Ioo (0 : ℝ) 1) {τ : ℝ}
    (hτ : τ ∈ Ioc (0 : ℝ) 1) :
    cornerCoord A (g v) (((1 - τ) * (1 - s)) • v + ((1 - τ) * s) • w + τ • y) =
        cornerCoord A (g v) ((1 - s) • v + s • w) +
          τ • (cornerCoord A (g v) y - cornerCoord A (g v) ((1 - s) • v + s • w)) ∧
      LineField.planeCoord (cornerCoord A (g v)
          (((1 - τ) * (1 - s)) • v + ((1 - τ) * s) • w + τ • y)) =
        ((1 - s) • LineField.planeCoord (cornerCoord A (g v) v) + s •
            LineField.planeCoord (cornerCoord A (g v) w)) + τ •
            (LineField.planeCoord (cornerCoord A (g v) y) - ((1 - s) •
            LineField.planeCoord (cornerCoord A (g v) v) + s •
            LineField.planeCoord (cornerCoord A (g v) w))) := by
  obtain ⟨-, e1, e2⟩ := h.cornerCoord_combination A hy
    (l := (1 - τ) * (1 - s)) (m := (1 - τ) * s) (n := τ)
    (mul_nonneg (by linarith [hτ.2]) (by linarith [hs.2]))
    (mul_nonneg (by linarith [hτ.2]) hs.1.le) hτ.1.le (by ring)
  have e0 := (h.cornerCoord_combination A hy (l := 1 - s) (m := s) (n := 0) (by linarith [hs.2])
    hs.1.le le_rfl (by ring)).2.1
  simp only [zero_smul, add_zero] at e0
  refine ⟨?_, ?_⟩
  · rw [e1, e0]; module
  · rw [e2]; module

/-- Equal coordinates inside two triangles at an edge make them equal. -/
theorem eq_of_cornerCoord_eq (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) (hyc : ({v, w, y} : Finset E).card = 3)
    (hy' : ({v, w, y'} : Finset E) ∈ (restrict K X).faces)
    (hyc' : ({v, w, y'} : Finset E).card = 3) {l m n l' m' n' : ℝ} (hl : 0 < l) (hm : 0 < m)
    (hn : 0 < n) (h1 : l + m + n = 1) (hl' : 0 < l') (hm' : 0 < m') (hn' : 0 < n')
    (h1' : l' + m' + n' = 1)
    (e : cornerCoord A (g v) (l • v + m • w + n • y) = cornerCoord A (g v) (l' • v + m' • w + n' •
        y')) : y = y' := by
  have e' := hA.injOn_cornerCoord
    ((h.triangle_subset hy).1 (h.cornerCoord_combination A hy hl.le hm.le hn.le h1).1)
    ((h.triangle_subset hy').1 (h.cornerCoord_combination A hy' hl'.le hm'.le hn'.le h1').1) e
  have hf := face_eq_of_mem_openFace hy.1 hy'.1 (combination_mem_openFace hyc hl hm hn h1)
    (e' ▸ combination_mem_openFace hyc' hl' hm' hn' h1')
  have hmem : y ∈ ({v, w, y'} : Finset E) := hf ▸ (by simp)
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · have : ({y, w, y} : Finset E) = {y, w} := by ext; simp; tauto
    rw [this] at hyc
    linarith [Finset.card_le_two (a := y) (b := w)]
  rcases Finset.mem_insert.1 hmem with rfl | hmem
  · have : ({v, y, y} : Finset E) = {v, y} := by ext; simp
    rw [this] at hyc
    linarith [Finset.card_le_two (a := v) (b := y)]
  exact Finset.mem_singleton.1 hmem

/-- A flat triangle next to one of the sheet turns. -/
theorem sheetTurn_ne_zero_of_flat (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces)
    (hsheet : ∀ z ∈ convexHull ℝ (({v, w, x} : Finset E) : Set E), InSheet κ
        (cornerCoord A (g v) z))
    (hturn : sheetTurn ((LineField.planeCoord (cornerCoord A (g v) v)))
        ((LineField.planeCoord (cornerCoord A (g v) w)))
        ((LineField.planeCoord (cornerCoord A (g v) x))) ≠ 0)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) (hyc : ({v, w, y} : Finset E).card = 3)
    (hs : s ∈ Ioo (0 : ℝ) 1) (h2 : cornerCoord A (g v) y 2 = 0) : sheetTurn
        ((LineField.planeCoord (cornerCoord A (g v) v)))
        ((LineField.planeCoord (cornerCoord A (g v) w)))
        ((LineField.planeCoord (cornerCoord A (g v) y))) ≠ 0 := by
  intro h0
  set u := (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
      (LineField.planeCoord (cornerCoord A (g v) w)) with hu
  have hc : Continuous fun τ : ℝ => u + τ • ((LineField.planeCoord (cornerCoord A (g v) y)) - u)
      := by fun_prop
  obtain ⟨τ, ⟨l, m, hl, hm, h1, e⟩, hτ⟩ := ((((hc.tendsto' 0 u (by simp)).eventually
    (exists_weights_of_sheetTurn hturn hs)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (Ioo_mem_nhdsGT one_pos)).exists
  rw [hu, sheetTurn_toward, h0, mul_zero, zero_div, add_zero] at h1
  rw [hu, sheetTurn_toward, h0, mul_zero, zero_div, zero_smul, add_zero] at e
  have hlt : 0 < (1 - τ) * (1 - s) := mul_pos (by linarith [hτ.2]) (by linarith [hs.2])
  have hmt : 0 < (1 - τ) * s := mul_pos (by linarith [hτ.2]) hs.1
  obtain ⟨hmy, e1, -⟩ := h.cornerCoord_combination A hy hlt.le hmt.le hτ.1.le (by ring)
  obtain ⟨-, e2⟩ := h.cornerCoord_toward A hy hs (Ioo_subset_Ioc_self hτ)
  obtain ⟨hlm, -, e3⟩ := h.cornerCoord_combination A ht hl.le hm.le le_rfl (by linarith)
  simp only [zero_smul, add_zero] at hlm e3
  have hv2 : cornerCoord A (g v) v 2 = 0 := (hsheet v (subset_convexHull ℝ _ (by simp))).1
  have hw2 : cornerCoord A (g v) w 2 = 0 := (hsheet w (subset_convexHull ℝ _ (by simp))).1
  have hz := h.inModel_cornerCoord hA hy hmy
  have hz2 : cornerCoord A (g v) (((1 - τ) * (1 - s)) • v + ((1 - τ) * s) • w + τ • y) 2 = 0 := by
    rw [e1]; simp [hv2, hw2, h2]
  have hq : cornerCoord A (g v) (((1 - τ) * (1 - s)) • v + ((1 - τ) * s) • w + τ • y) =
      cornerCoord A (g v) (l • v + m • w) := by
    rw [(hsheet _ hlm).eq_sheetPoint, e3, ← e, ← e2]
    ext i
    fin_cases i <;> simp [sheetPoint, LineField.planeCoord, hz2, hz.1]
  have heq := hA.injOn_cornerCoord ((h.triangle_subset hy).1 hmy) ((h.triangle_subset ht).1 hlm) hq
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed ht.1 (by intro z; simp; tauto) (by simp)
  have hsub := face_subset_of_mem hy.1 he (combination_mem_openFace hyc hlt hmt hτ.1 (by ring))
    (heq ▸ (convex_convexHull ℝ _).segment_subset (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ⟨l, m, hl.le, hm.le, h1, rfl⟩)
  have := Finset.card_le_card hsub
  linarith [Finset.card_le_two (a := v) (b := w)]

/-- A flat triangle that turns lies in the sheet. -/
theorem inSheet_of_flat (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces)
    (h2 : ∀ z ∈ ({v, w, y} : Finset E), cornerCoord A (g v) z 2 = 0)
    (hD : sheetTurn ((LineField.planeCoord (cornerCoord A (g v) v)))
        ((LineField.planeCoord (cornerCoord A (g v) w)))
        ((LineField.planeCoord (cornerCoord A (g v) y))) ≠ 0) :
    ∀ z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E), InSheet κ (cornerCoord A (g v) z) := by
  have hv : v ∈ X := hy.2 (by simp)
  have hsub := (h.triangle_subset hy).1
  obtain ⟨a, ha⟩ := h.exists_affine_cornerCoord hv A hy.1 hsub
  have hflat : ∀ z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E), cornerCoord A (g v) z 2 = 0 :=
      by
    intro z hz
    rw [ha hz]
    exact convexHull_min (fun c hc => show a c 2 = 0 by
      rw [← ha (subset_convexHull ℝ _ hc)]; exact h2 c hc)
      (((convex_singleton (0 : ℝ)).affine_preimage
        ((LinearMap.proj (2 : Fin 4) : (Fin 4 → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp a))) hz
  intro z hz
  refine ⟨hflat z hz, (h.inModel_cornerCoord hA hy hz).1, ?_⟩
  by_cases hκ : κ = 2
  swap
  · exact sideFun_eq_zero_of_mem_sideModel hκ (h.inModel_cornerCoord hA hy hz).2 (hflat z hz)
  subst hκ
  by_contra hne
  -- off the sheet the triangle would run along the diagonal
  have hdiag : ∀ c ∈ ({v, w, y} : Finset E), ((LineField.planeCoord (cornerCoord A (g v) c))).re =
      ((LineField.planeCoord (cornerCoord A (g v) c))).im := by
    intro c hc
    have hcm := subset_convexHull ℝ _ (Finset.mem_coe.2 hc)
    have hcont : Continuous fun τ : ℝ => sideFun 2
        (LineField.planeCoord (cornerCoord A (g v) z + τ • (cornerCoord A (g v) c -
            cornerCoord A (g v) z))) :=
      (continuous_sideFun 2).comp (LineField.continuous_planeCoord.comp (by fun_prop))
    obtain ⟨τ, hτ, hτI⟩ := (((hcont.continuousAt (x := (0 : ℝ))).eventually_ne
      (show _ ≠ (0 : ℝ) by simpa using hne)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))) |>.and (Ioc_mem_nhdsGT one_pos)).exists
    have hm := (convex_convexHull ℝ _).lineMap_mem hz hcm (Ioc_subset_Icc_self hτI)
    have e := h.cornerCoord_lineMap hv A hy.1 hsub hz hcm (Ioc_subset_Icc_self hτI)
    rw [← e] at hτ
    have e1 := (eq_and_neg_of_mem_sideModel_two (h.inModel_cornerCoord hA hy hm).2
      (hflat _ hm) hτ).1
    have e0 := (eq_and_neg_of_mem_sideModel_two (h.inModel_cornerCoord hA hy hz).2
      (hflat z hz) hne).1
    rw [e] at e1
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    show cornerCoord A (g v) c 0 = cornerCoord A (g v) c 1
    have h' : τ * (cornerCoord A (g v) c 0 - cornerCoord A (g v) c 1) = 0 := by
        linear_combination e1 + (τ - 1) * e0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h').resolve_left hτI.1.ne')
  refine hD ?_
  simp [sheetTurn, Complex.mul_im, hdiag v (by simp), hdiag w (by simp), hdiag y (by simp)]
  ring

/-- Two triangles on one side of the edge whose points near it are told apart by the plane point
are equal. -/
theorem eq_of_sameSide (h : IsSetting oW X T K g) (hA : IsSheetFrame X (g v) κ A)
    (hy : ({v, w, y} : Finset E) ∈ (restrict K X).faces) (hyc : ({v, w, y} : Finset E).card = 3)
    (hy' : ({v, w, y'} : Finset E) ∈ (restrict K X).faces)
    (hyc' : ({v, w, y'} : Finset E).card = 3) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hpos : 0 < sheetTurn ((LineField.planeCoord (cornerCoord A (g v) v)))
        ((LineField.planeCoord (cornerCoord A (g v) w)))
        ((LineField.planeCoord (cornerCoord A (g v) y))) * sheetTurn
        ((LineField.planeCoord (cornerCoord A (g v) v)))
        ((LineField.planeCoord (cornerCoord A (g v) w)))
        ((LineField.planeCoord (cornerCoord A (g v) y'))))
    (hdet : ∀ᶠ q in 𝓝 ((1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
        (LineField.planeCoord (cornerCoord A (g v) w))), ∀ l m n : ℝ, 0 < l → 0 < m → 0 < n →
      l + m + n = 1 → ∀ l' m' n' : ℝ, 0 < l' → 0 < m' → 0 < n' → l' + m' + n' = 1 →
        (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y))) = q →
            (LineField.planeCoord (cornerCoord A (g v) (l' • v + m' • w + n' • y'))) = q →
          cornerCoord A (g v) (l • v + m • w + n • y) = cornerCoord A (g v) (l' • v + m' • w + n'
              • y')) : y = y' := by
  have hD : sheetTurn ((LineField.planeCoord (cornerCoord A (g v) v)))
      ((LineField.planeCoord (cornerCoord A (g v) w)))
      ((LineField.planeCoord (cornerCoord A (g v) y'))) ≠ 0 := right_ne_zero_of_mul hpos.ne'
  set u := (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
      (LineField.planeCoord (cornerCoord A (g v) w)) with hu
  have hc : Continuous fun τ : ℝ => u + τ • ((LineField.planeCoord (cornerCoord A (g v) y)) - u)
      := by fun_prop
  obtain ⟨τ, ⟨⟨l, m, hl, hm, h1, e⟩, hdet'⟩, hτ⟩ := ((((hc.tendsto' 0 u (by simp)).eventually
    ((exists_weights_of_sheetTurn hD hs).and hdet)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (Ioo_mem_nhdsGT one_pos)).exists
  rw [hu, sheetTurn_toward] at h1 e
  have hn : 0 < τ * sheetTurn ((LineField.planeCoord (cornerCoord A (g v) v)))
      ((LineField.planeCoord (cornerCoord A (g v) w)))
      ((LineField.planeCoord (cornerCoord A (g v) y))) / sheetTurn
      ((LineField.planeCoord (cornerCoord A (g v) v)))
      ((LineField.planeCoord (cornerCoord A (g v) w)))
      ((LineField.planeCoord (cornerCoord A (g v) y'))) := by
    rcases mul_pos_iff.1 hpos with ⟨a, b⟩ | ⟨a, b⟩
    · exact div_pos (mul_pos hτ.1 a) b
    · exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hτ.1 a) b
  have hlt : 0 < (1 - τ) * (1 - s) := mul_pos (by linarith [hτ.2]) (by linarith [hs.2])
  have hmt : 0 < (1 - τ) * s := mul_pos (by linarith [hτ.2]) hs.1
  have e2 := (h.cornerCoord_toward A hy hs (Ioo_subset_Ioc_self hτ)).2
  exact h.eq_of_cornerCoord_eq hA hy hyc hy' hyc' hlt hmt hτ.1 (by ring) hl hm hn h1
    (hdet' _ _ _ hlt hmt hτ.1 (by ring) _ _ _ hl hm hn h1 e2
      ((h.cornerCoord_combination A hy' hl.le hm.le hn.le h1).2.2.trans e.symm))

/-- Some inner point of the edge is inside the cube of its end. -/
theorem exists_edgePoint (h : IsSetting oW X T K g)
    (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces) :
    ∃ s ∈ Ioo (0 : ℝ) 1,
      LineField.cubeCoord (g v) ((1 - s) • v + s • w) ∈ ball (0 : Fin 4 → ℝ) 1 := by
  have hv : v ∈ X := ht.2 (by simp)
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed ht.1 (by intro z; simp; tauto) (by simp)
  obtain ⟨pv, hpv, hgpv⟩ := h.exists_preimage v hv
  have hcv : LineField.cubeCoord (g v) v = pv := by
    conv_lhs => arg 2; rw [← hgpv]
    exact (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn
      (closedBall_zero_one_eq ▸ ball_subset_closedBall hpv)
  obtain ⟨α, hα⟩ := h.exists_affine v hv _ he
    ((convexHull_mono (by intro z; simp; tauto)).trans (h.triangle_subset ht).1)
  have hc : Continuous fun s : ℝ => α (AffineMap.lineMap v w s) :=
    (α.comp (AffineMap.lineMap v w)).continuous_of_finiteDimensional
  have h0 : α v = pv := by
    rw [← hcv]; exact (hα (subset_convexHull ℝ _ (by simp))).symm
  obtain ⟨s, h1, h2⟩ := ((((hc.tendsto' 0 pv (by simp [h0])).eventually
    (isOpen_ball.mem_nhds hpv)).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and
      (Ioo_mem_nhdsGT one_pos)).exists
  refine ⟨s, h2, ?_⟩
  have e : (1 - s) • v + s • w = AffineMap.lineMap v w s := (AffineMap.lineMap_apply_module v w
      s).symm
  have : LineField.cubeCoord (g v) (AffineMap.lineMap v w s) = α (AffineMap.lineMap v w s) :=
    hα ((convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) (Ioo_subset_Icc_self h2))
  rw [e, this]
  exact h1

/-- Points of the model next to the edge are in triangles at it. -/
theorem eventually_mem_edgeStar [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces)
    (hvw : v ≠ w) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hball : LineField.cubeCoord (g v) ((1 - s) • v + s • w) ∈ ball (0 : Fin 4 → ℝ) 1) :
    ∀ᶠ q in 𝓝 (cornerCoord A (g v) ((1 - s) • v + s • w)), InModel κ q →
      (∃ l m : ℝ, 0 ≤ l ∧ 0 ≤ m ∧ l + m = 1 ∧ cornerCoord A (g v) (l • v + m • w) = q) ∨
        ∃ y, ({v, w, y} : Finset E) ∈ (restrict K X).faces ∧ ({v, w, y} : Finset E).card = 3 ∧
          ∃ l m n : ℝ, 0 < l ∧ 0 < m ∧ 0 < n ∧ l + m + n = 1 ∧
            cornerCoord A (g v) (l • v + m • w + n • y) = q := by
  have hv : v ∈ X := ht.2 (by simp)
  have he : ({v, w} : Finset E) ∈ K.faces :=
    K.down_closed ht.1 (by intro z; simp; tauto) (by simp)
  set z₀ := (1 - s) • v + s • w
  obtain ⟨U, hU, hzU, hUsub⟩ := exists_star_nhds (x := z₀) h.isManifold.1 he (by
    refine ⟨fun e => if e = v then 1 - s else s, fun e _ => ?_, ?_, ?_⟩
    · beta_reduce; split_ifs <;> linarith [hs.1, hs.2]
    all_goals rw [Finset.sum_pair hvw]; simp [hvw.symm, z₀])
  let e := LinearMap.equivOfDetNeZero A hA.det_pos.ne'
  have hec : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have hp₀ : e.symm (cornerCoord A (g v) z₀) ∈ ball (0 : Fin 4 → ℝ) 1 := by
    show e.symm (e (LineField.cubeCoord (g v) z₀)) ∈ _
    rw [e.symm_apply_apply]
    exact hball
  have hgc : ContinuousAt (g v) (e.symm (cornerCoord A (g v) z₀)) :=
    ((h.isPositiveCube v hv).1.continuousOn.mono
      (closedBall_zero_one_eq ▸ ball_subset_closedBall)).continuousAt
        (isOpen_ball.mem_nhds hp₀)
  have hz₀im : z₀ ∈ g v '' Icc (-1) 1 := (h.triangle_subset ht).1 (by
    have := (h.cornerCoord_combination A ht (l := 1 - s) (m := s) (n := 0) (by linarith [hs.2])
      hs.1.le le_rfl (by ring)).1
    simpa [z₀] using this)
  have hgz : g v (e.symm (cornerCoord A (g v) z₀)) = z₀ := by
    show g v (e.symm (e (LineField.cubeCoord (g v) z₀))) = _
    rw [e.symm_apply_apply]
    exact (IsSetting.cubeCoord_spec hz₀im).2
  filter_upwards [hec.continuousAt.eventually_mem (isOpen_ball.mem_nhds hp₀),
    (ContinuousAt.comp' hgc hec.continuousAt).eventually_mem
      (hU.mem_nhds (show g v (e.symm (cornerCoord A (g v) z₀)) ∈ U from hgz.symm ▸ hzU))] with q
          hq hqU hqm
  have hpc : e.symm q ∈ Icc (-1 : Fin 4 → ℝ) 1 :=
    closedBall_zero_one_eq ▸ ball_subset_closedBall hq
  have hAe : A (e.symm q) = q := e.apply_symm_apply q
  have hξq : cornerCoord A (g v) (g v (e.symm q)) = q := by
    show A (LineField.cubeCoord (g v) (g v (e.symm q))) = q
    rw [LineField.cubeCoord, (h.isPositiveCube v hv).1.1.leftInvOn_invFunOn hpc, hAe]
  have hzX : g v (e.symm q) ∈ X := (hA.mem_iff _ hpc).2 (by rwa [hAe])
  have hzK : g v (e.symm q) ∈ K.space :=
    h.isSubdivision.space_eq.symm.subset (h.image_subset v hv (mem_image_of_mem _ hpc))
  obtain ⟨r, hr, her, hzr⟩ := hUsub _ ⟨hzK, hqU⟩
  have hrX : (r : Set E) ⊆ X := coe_subset_of_mem_openFace h.fullSet_eq hr hzr hzX
  obtain ⟨hr2, hr3⟩ : 2 ≤ r.card ∧ r.card ≤ 3 :=
    ⟨(Finset.card_pair hvw).symm.trans_le (Finset.card_le_card her), h.card_le r ⟨hr, hrX⟩⟩
  obtain ⟨hnn, -, hsum, hrep⟩ := bary_spec hr (openFace_subset_convexHull r hzr)
  rcases hr2.eq_or_lt with h2 | h2
  · left
    have hre : ({v, w} : Finset E) = r :=
      Finset.eq_of_subset_of_card_le her (by rw [Finset.card_pair hvw, ← h2])
    rw [← hre, Finset.sum_pair hvw] at hsum hrep
    refine ⟨_, _, hnn v, hnn w, hsum, ?_⟩
    rw [hrep]
    exact hξq
  right
  obtain ⟨y, rfl⟩ : ∃ y, r = {v, w, y} := by
    obtain ⟨y, hy⟩ : (r \ {v, w}).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_sdiff_of_subset her, Finset.card_pair hvw]; omega)
    rw [Finset.mem_sdiff] at hy
    refine ⟨y, (Finset.eq_of_subset_of_card_le (fun z hz => ?_) ?_).symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [her (by simp), her (by simp), hy.1]
    · have hy2 := hy.2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy2
      rw [Finset.card_insert_of_notMem (by simp [hvw, Ne.symm hy2.1]),
        Finset.card_pair (Ne.symm hy2.2)]
      omega
  have hyc : ({v, w, y} : Finset E).card = 3 := by omega
  have hwy : w ≠ y := fun e => by
    subst e; simp [Finset.card_pair hvw] at hyc
  have hvy : v ≠ y := fun e => by
    subst e
    have : ({v, w, v} : Finset E) = {v, w} := by ext; simp; tauto
    rw [this, Finset.card_pair hvw] at hyc; omega
  rw [Finset.sum_insert (by simp [hvw, hvy]), Finset.sum_pair hwy] at hsum hrep
  refine ⟨y, ⟨hr, hrX⟩, hyc, _, _, _, (bary_pos_iff hr hzr v).2 (by simp),
    (bary_pos_iff hr hzr w).2 (by simp), (bary_pos_iff hr hzr y).2 (by simp), by linarith, ?_⟩
  rw [← add_assoc] at hrep
  rw [hrep]
  exact hξq

/-- At an edge in the core one more triangle is there, in the sheet on the other side. -/
theorem exists_edgeCore [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces)
    (ht3 : ({v, w, x} : Finset E).card = 3)
    (hsheet : ∀ z ∈ convexHull ℝ (({v, w, x} : Finset E) : Set E), InSheet κ
        (cornerCoord A (g v) z))
    (hturn : sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x)) ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hball : LineField.cubeCoord (g v) ((1 - s) • v + s • w) ∈ ball (0 : Fin 4 → ℝ) 1)
    (hcore : (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
        (LineField.planeCoord (cornerCoord A (g v) w)) ∈ sheetCore κ) :
    ∃ y, ({v, w, y} : Finset E) ∈ (restrict K X).faces ∧ ({v, w, y} : Finset E).card = 3 ∧
      y ≠ x ∧ (∀ z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E), InSheet κ
          (cornerCoord A (g v) z)) ∧
      sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) x)) < 0 ∧
      ∀ y', ({v, w, y'} : Finset E) ∈ (restrict K X).faces →
        ({v, w, y'} : Finset E).card = 3 → y' = x ∨ y' = y := by
  have hvw : v ≠ w := fun e => by
    subst e; simp at ht3; linarith [Finset.card_le_two (a := v) (b := x)]
  obtain ⟨hz₀, -, huc⟩ := h.cornerCoord_combination A ht (l := 1 - s) (m := s) (n := 0)
    (by linarith [hs.2]) hs.1.le le_rfl (by ring)
  simp only [zero_smul, add_zero] at hz₀ huc
  set u := (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
      (LineField.planeCoord (cornerCoord A (g v) w)) with hu
  have hξ₀ : cornerCoord A (g v) ((1 - s) • v + s • w) = sheetPoint u := huc ▸
      (hsheet _ hz₀).eq_sheetPoint
  have hv2 : cornerCoord A (g v) v 2 = 0 := (hsheet v (subset_convexHull ℝ _ (by simp))).1
  have hw2 : cornerCoord A (g v) w 2 = 0 := (hsheet w (subset_convexHull ℝ _ (by simp))).1
  have hin : ∀ {y}, ({v, w, y} : Finset E) ∈ (restrict K X).faces →
      ({v, w, y} : Finset E).card = 3 →
        sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w))
            (LineField.planeCoord (cornerCoord A (g v) y)) ≠ 0 ∧
          ∀ z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E), InSheet κ (cornerCoord A (g v) z)
              := by
    intro y hy hyc
    have hlim : Tendsto (fun τ : ℝ => sheetPoint u + τ • (cornerCoord A (g v) y - sheetPoint u))
        (𝓝[>] 0)
        (𝓝 (sheetPoint u)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨τ, hτ, hτI⟩ := ((hlim.eventually (eventually_eq_zero_of_mem_sheetCore hcore)).and
      (Ioc_mem_nhdsGT one_pos)).exists
    have hm := h.inModel_cornerCoord hA hy (h.cornerCoord_combination A hy
      (l := (1 - τ) * (1 - s)) (m := (1 - τ) * s) (n := τ)
      (mul_nonneg (by linarith [hτI.2]) (by linarith [hs.2]))
      (mul_nonneg (by linarith [hτI.2]) hs.1.le) hτI.1.le (by ring)).1
    rw [(h.cornerCoord_toward A hy hs hτI).1, hξ₀] at hm
    have h' : (sheetPoint u + τ • (cornerCoord A (g v) y - sheetPoint u)) 2 = 0 := hτ.2 hm.2
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply] at h'
    have hy2 : cornerCoord A (g v) y 2 = 0 := by simpa [sheetPoint, hτI.1.ne'] using h'
    have hD := h.sheetTurn_ne_zero_of_flat hA ht hsheet hturn hy hyc hs hy2
    exact ⟨hD, h.inSheet_of_flat hA hy (by simp [hv2, hw2, hy2]) hD⟩
  have hsame : ∀ {y y'}, ({v, w, y} : Finset E) ∈ (restrict K X).faces →
      ({v, w, y} : Finset E).card = 3 → ({v, w, y'} : Finset E) ∈ (restrict K X).faces →
      ({v, w, y'} : Finset E).card = 3 →
      0 < sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y')) → y = y' :=
    fun {y y'} hy hyc hy' hyc' hpos => h.eq_of_sameSide hA hy hyc hy' hyc' hs hpos
      (Eventually.of_forall fun q l m n hl hm hn h1 l' m' n' hl' hm' hn' h1' e e' => by
        rw [((hin hy hyc).2 _ (h.cornerCoord_combination A hy hl.le hm.le hn.le
            h1).1).eq_sheetPoint,
          ((hin hy' hyc').2 _
            (h.cornerCoord_combination A hy' hl'.le hm'.le hn'.le h1').1).eq_sheetPoint, e, e'])
  have hc : Continuous fun τ : ℝ => u + τ • ((LineField.planeCoord (cornerCoord A (g v) x)) - u)
      := by fun_prop
  obtain ⟨τ, ⟨h1, h2⟩, hτ⟩ := (((((hc.tendsto' 0 u (by simp)).eventually
    ((isOpen_sheetCore κ).mem_nhds hcore)).and
      (((continuous_sheetPoint.comp hc).tendsto' 0 (cornerCoord A (g v) ((1 - s) • v + s • w)) (by
        simp [hξ₀])).eventually (h.eventually_mem_edgeStar hA ht hvw hs hball)))).filter_mono
    (nhdsWithin_le_nhds (s := Iio (0 : ℝ)))).and
      (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] (0 : ℝ)) |>.exists
  have hq : sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
      (LineField.planeCoord (cornerCoord A (g v) w)) (u + τ •
      ((LineField.planeCoord (cornerCoord A (g v) x)) - u)) * sheetTurn
      (LineField.planeCoord (cornerCoord A (g v) v))
      (LineField.planeCoord (cornerCoord A (g v) w))
      (LineField.planeCoord (cornerCoord A (g v) x)) < 0 := by
    rw [hu, sheetTurn_toward, mul_assoc]
    exact mul_neg_of_neg_of_pos hτ (mul_self_pos.2 hturn)
  have hqm : InModel κ (sheetPoint (u + τ • ((LineField.planeCoord (cornerCoord A (g v) x)) - u)))
      :=
    ⟨rfl, Or.inl (show |(0 : ℝ)| = -sideFun κ
        (u + τ • ((LineField.planeCoord (cornerCoord A (g v) x)) - u)) by
      rw [sideFun_eq_zero_of_mem_sheetCore h1, abs_zero, neg_zero])⟩
  rcases h2 hqm with ⟨l, m, hl, hm, h1', e⟩ | ⟨y, hy, hyc, l, m, n, hl, hm, hn, h1', e⟩
  · have e' := (h.cornerCoord_combination A ht (n := 0) hl hm le_rfl (by linarith)).2.2
    simp only [zero_smul, add_zero, e, Function.comp_apply, planeCoord_sheetPoint] at e'
    have h0 := sheetTurn_combination (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x)) (show l + m + (0 : ℝ) = 1 by linarith)
    simp only [zero_smul, add_zero, zero_mul] at h0
    rw [e', h0, zero_mul] at hq
    exact absurd hq (lt_irrefl 0)
  · have e' := (h.cornerCoord_combination A hy hl.le hm.le hn.le h1').2.2
    rw [e, Function.comp_apply, planeCoord_sheetPoint] at e'
    rw [e', sheetTurn_combination _ _ _ h1', mul_assoc] at hq
    have hneg := (pos_iff_neg_of_mul_neg hq).1 hn
    refine ⟨y, hy, hyc, fun e'' => ?_, (hin hy hyc).2, hneg, fun y' hy' hyc' => ?_⟩
    · rw [e''] at hneg
      exact absurd hneg (not_lt.2 (mul_self_nonneg _))
    · rcases (mul_ne_zero (hin hy' hyc').1 hturn).lt_or_gt with hlt | hgt
      · refine Or.inr (hsame hy' hyc' hy hyc ?_)
        nlinarith [mul_pos_of_neg_of_neg hlt hneg, mul_self_pos.2 hturn]
      · exact Or.inl (hsame hy' hyc' ht ht3 hgt)

/-- At a rim edge one more triangle is on each of the graphs beside the sheet. -/
theorem exists_edgeRim [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces)
    (ht3 : ({v, w, x} : Finset E).card = 3)
    (hsheet : ∀ z ∈ convexHull ℝ (({v, w, x} : Finset E) : Set E), InSheet κ
        (cornerCoord A (g v) z))
    (hturn : sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x)) ≠ 0) (hs : s ∈ Ioo (0 : ℝ) 1)
    (hball : LineField.cubeCoord (g v) ((1 - s) • v + s • w) ∈ ball (0 : Fin 4 → ℝ) 1)
    (hcore : (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
        (LineField.planeCoord (cornerCoord A (g v) w)) ∉ sheetCore κ) :
    ∃ side : Bool → E, (∀ b, ({v, w, side b} : Finset E) ∈ (restrict K X).faces ∧
        ({v, w, side b} : Finset E).card = 3 ∧ side b ≠ x ∧
        ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 < n → l + m + n = 1 →
          sideCoord κ (sideSign b) (cornerCoord A (g v) (l • v + m • w + n • side b)) = 0 ∧
            sideFun κ (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • side b))) <
                0) ∧
      ∀ y', ({v, w, y'} : Finset E) ∈ (restrict K X).faces →
        ({v, w, y'} : Finset E).card = 3 → y' = x ∨ ∃ b, y' = side b := by
  have hv : v ∈ X := ht.2 (by simp)
  have hvw : v ≠ w := fun e => by
    subst e; simp at ht3; linarith [Finset.card_le_two (a := v) (b := x)]
  obtain ⟨hz₀, -, huc⟩ := h.cornerCoord_combination A ht (l := 1 - s) (m := s) (n := 0)
    (by linarith [hs.2]) hs.1.le le_rfl (by ring)
  simp only [zero_smul, add_zero] at hz₀ huc
  set u := (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
      (LineField.planeCoord (cornerCoord A (g v) w)) with hu
  have hξ₀ : cornerCoord A (g v) ((1 - s) • v + s • w) = sheetPoint u := huc ▸
      (hsheet _ hz₀).eq_sheetPoint
  have hφu : sideFun κ u = 0 := huc ▸ (hsheet _ hz₀).2.2
  have hsv : InSheet κ (cornerCoord A (g v) v) := hsheet v (subset_convexHull ℝ _ (by simp))
  have hsw : InSheet κ (cornerCoord A (g v) w) := hsheet w (subset_convexHull ℝ _ (by simp))
  have hu0 : κ = 2 → u ≠ 0 := fun hκ e => by
    subst hκ
    have hq : ∀ z, InSheet 2 (cornerCoord A (g v) z) → 0 ≤
        (LineField.planeCoord (cornerCoord A (g v) z)).re ∧ 0 ≤
        (LineField.planeCoord (cornerCoord A (g v) z)).im := fun z hz => by
      rcases (sideFun_eq_zero_iff 2 _).1 hz.2.2 with h | ⟨h, -⟩ | ⟨-, h⟩
      exacts [absurd h (by decide), absurd h (by decide), h]
    obtain ⟨a0, a1⟩ := hq v hsv
    obtain ⟨b0, b1⟩ := hq w hsw
    rw [hu] at e
    have er := congrArg Complex.re e
    have ei := congrArg Complex.im e
    simp at er ei
    have hs1 : 0 < 1 - s := by linarith [hs.2]
    have z1 : (LineField.planeCoord (cornerCoord A (g v) v)).re = 0 := by nlinarith [hs.1]
    have z2 : (LineField.planeCoord (cornerCoord A (g v) v)).im = 0 := by nlinarith [hs.1]
    have z3 : (LineField.planeCoord (cornerCoord A (g v) w)).re = 0 := by nlinarith [hs.1]
    have z4 : (LineField.planeCoord (cornerCoord A (g v) w)).im = 0 := by nlinarith [hs.1]
    refine hvw (hA.injOn_cornerCoord ((h.triangle_subset ht).1 (subset_convexHull ℝ _ (by simp)))
      ((h.triangle_subset ht).1 (subset_convexHull ℝ _ (by simp))) ?_)
    rw [hsv.eq_sheetPoint, hsw.eq_sheetPoint]
    exact congrArg sheetPoint (Complex.ext (z1.trans z3.symm) (z2.trans z4.symm))
  -- flat points near the edge are in the sheet
  have hnearFlat : ∀ {y}, ({v, w, y} : Finset E) ∈ (restrict K X).faces → cornerCoord A (g v) y 2
      = 0 →
      ∀ᶠ q in 𝓝 u, ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 ≤ n → l + m + n = 1 →
        (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y))) = q →
          cornerCoord A (g v) (l • v + m • w + n • y) = sheetPoint q ∧ sideFun κ q = 0 := by
    intro y hy hy2
    filter_upwards [eventually_sideFun_eq_zero hφu hu0] with q hq l m n hl hm hn h1 e
    obtain ⟨hmem, e1, -⟩ := h.cornerCoord_combination A hy hl hm hn h1
    have hin := h.inModel_cornerCoord hA hy hmem
    have e2 : cornerCoord A (g v) (l • v + m • w + n • y) = sheetPoint q := by
      rw [← e]
      ext i
      fin_cases i
      · simp [sheetPoint, LineField.planeCoord]
      · simp [sheetPoint, LineField.planeCoord]
      · simp [sheetPoint, e1, hsv.1, hsw.1, hy2]
      · simpa [sheetPoint] using hin.1
    exact ⟨e2, hq (e2 ▸ hin.2)⟩
  -- no other triangle at the edge is flat
  have hoff : ∀ {y}, ({v, w, y} : Finset E) ∈ (restrict K X).faces →
      ({v, w, y} : Finset E).card = 3 → cornerCoord A (g v) y 2 = 0 → y = x := by
    intro y hy hyc hy2
    have hDy := h.sheetTurn_ne_zero_of_flat hA ht hsheet hturn hy hyc hs hy2
    rcases (mul_ne_zero hDy hturn).lt_or_gt with hlt | hgt
    swap
    · refine h.eq_of_sameSide hA hy hyc ht ht3 hs hgt ?_
      filter_upwards [hnearFlat hy hy2] with q hq l m n hl hm hn h1 l' m' n' hl' hm' hn' h1' e e'
      rw [(hq l m n hl.le hm.le hn.le h1 e).1,
        (hsheet _ (h.cornerCoord_combination A ht hl'.le hm'.le hn'.le h1').1).eq_sheetPoint, e']
    exfalso
    have hc : Continuous fun τ : ℝ => u - ⟨τ, τ⟩ :=
      continuous_const.sub ((Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_id)).congr fun τ => by apply Complex.ext <;> simp)
    obtain ⟨τ, ⟨hx', hy', hflat⟩, hτ⟩ := ((((hc.tendsto' 0 u
      (Complex.ext (by simp) (by simp))).eventually ((exists_weights_of_sheetTurn hturn hs).and
        ((exists_weights_of_sheetTurn hDy hs).and (hnearFlat hy hy2)))).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin).exists
    refine (sideFun_sub_diagonal_neg hcore hτ).ne ?_
    set q := u - (⟨τ, τ⟩ : ℂ)
    rcases le_or_gt 0 (sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w)) q * sheetTurn
        (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x))) with hge | hl'
    · obtain ⟨l, m, hl, hm, h1, e⟩ := hx'
      have hn : 0 ≤ sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w)) q / sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) x)) := by
        rw [show sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w)) q / sheetTurn
            (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w))
            (LineField.planeCoord (cornerCoord A (g v) x)) =
          sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w)) q * sheetTurn
              (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w))
              (LineField.planeCoord (cornerCoord A (g v) x)) /
              (sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w))
              (LineField.planeCoord (cornerCoord A (g v) x))) ^ 2 by
            field_simp]
        positivity
      obtain ⟨hmem, -, e'⟩ := h.cornerCoord_combination A ht hl.le hm.le hn h1
      rw [e, ← e']
      exact (hsheet _ hmem).2.2
    · obtain ⟨l, m, hl, hm, h1, e⟩ := hy'
      have hn : 0 ≤ sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w)) q / sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) := by
        rw [show sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w)) q / sheetTurn
            (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w))
            (LineField.planeCoord (cornerCoord A (g v) y)) =
          sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w)) q * sheetTurn
              (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w))
              (LineField.planeCoord (cornerCoord A (g v) x)) /
            (sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
                (LineField.planeCoord (cornerCoord A (g v) w))
                (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
                (LineField.planeCoord (cornerCoord A (g v) v))
                (LineField.planeCoord (cornerCoord A (g v) w))
                (LineField.planeCoord (cornerCoord A (g v) x))) by field_simp]
        exact (div_pos_of_neg_of_neg hl' hlt).le
      exact (hflat l m _ hl.le hm.le hn h1
        ((h.cornerCoord_combination A hy hl.le hm.le hn h1).2.2.trans e.symm)).2
  -- the sign of a triangle off the sheet
  have hside : ∀ {y}, ({v, w, y} : Finset E) ∈ (restrict K X).faces →
      ({v, w, y} : Finset E).card = 3 → y ≠ x →
      ∃ b : Bool, ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 < n → l + m + n = 1 →
        sideCoord κ (sideSign b) (cornerCoord A (g v) (l • v + m • w + n • y)) = 0 ∧
          sideFun κ (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y))) < 0 := by
    intro y hy hyc hyx
    have h2 : cornerCoord A (g v) y 2 ≠ 0 := fun e => hyx (hoff hy hyc e)
    refine ⟨if cornerCoord A (g v) y 2 < 0 then true else false, fun l m n hl hm hn h1 => ?_⟩
    obtain ⟨hmem, e, -⟩ := h.cornerCoord_combination A hy hl hm hn.le h1
    have hz2 : cornerCoord A (g v) (l • v + m • w + n • y) 2 = n * cornerCoord A (g v) y 2 := by
        rw [e]; simp [hsv.1, hsw.1]
    have hz₀' := (h.cornerCoord_combination A hy (l := 1 - s) (m := s) (n := 0)
      (by linarith [hs.2]) hs.1.le le_rfl (by ring)).1
    simp only [zero_smul, add_zero] at hz₀'
    have hm' : ∀ τ ∈ Ioc (0 : ℝ) 1,
        (sheetPoint u + τ • (cornerCoord A (g v) (l • v + m • w + n • y) - sheetPoint u)) 3 = 0 ∧
        spacePart (sheetPoint u + τ • (cornerCoord A (g v) (l • v + m • w + n • y) - sheetPoint
            u)) ∈
          sideModel κ := fun τ hτ => by
      rw [← hξ₀, ← h.cornerCoord_lineMap hv A hy.1 (h.triangle_subset hy).1 hz₀' hmem
        (Ioc_subset_Icc_self hτ)]
      exact h.inModel_cornerCoord hA hy
        ((convex_convexHull ℝ _).lineMap_mem hz₀' hmem (Ioc_subset_Icc_self hτ))
    rcases exists_side_of_ray hφu hcore hu0 hm' with ⟨e2, -⟩ | ⟨σ, hσ, hray⟩
    · exact absurd (by simpa [sheetPoint, hz2, hn.ne'] using e2) h2
    · obtain ⟨e1, e2⟩ := hray 1 ⟨one_pos, le_rfl⟩
      simp only [one_smul, add_sub_cancel] at e1 e2
      refine ⟨?_, e2⟩
      have hq2 := (sideCoord_eq_zero_iff.1 e1).1
      rw [hz2] at hq2
      rcases (abs_eq (zero_le_one (α := ℝ))).1 hσ with rfl | rfl
      · rw [if_pos (by nlinarith)]
        simpa [sideSign] using e1
      · rw [if_neg (by nlinarith)]
        simpa [sideSign] using e1
  have hexists : ∀ b : Bool, ∃ y, ({v, w, y} : Finset E) ∈ (restrict K X).faces ∧
      ({v, w, y} : Finset E).card = 3 ∧ y ≠ x ∧
        ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 < n → l + m + n = 1 →
          sideCoord κ (sideSign b) (cornerCoord A (g v) (l • v + m • w + n • y)) = 0 ∧
            sideFun κ (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y))) < 0 := by
    intro b
    have hσ : |sideSign b| = 1 := by cases b <;> simp [sideSign]
    have hc : Continuous fun τ : ℝ => graphPoint κ (sideSign b) (u - ⟨τ, τ⟩) :=
      (continuous_graphPoint κ _).comp (continuous_const.sub
        ((Complex.equivRealProdCLM.symm.continuous.comp
          (continuous_id.prodMk continuous_id)).congr fun τ => by apply Complex.ext <;> simp))
    have hc0 : graphPoint κ (sideSign b) (u - ⟨(0 : ℝ), 0⟩) =
        cornerCoord A (g v) ((1 - s) • v + s • w) := by
      rw [show u - (⟨(0 : ℝ), 0⟩ : ℂ) = u from Complex.ext (by simp) (by simp), hξ₀]
      simp [graphPoint, sheetPoint, hφu]
    obtain ⟨τ, hfz, hτ⟩ := (((hc.tendsto' 0 _ hc0).eventually
      (h.eventually_mem_edgeStar hA ht hvw hs hball)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and self_mem_nhdsWithin |>.exists
    have hφ : sideFun κ (u - (⟨τ, τ⟩ : ℂ)) < 0 := sideFun_sub_diagonal_neg hcore hτ
    rcases hfz ⟨rfl, spacePart_graphPoint_mem κ hσ _⟩ with
      ⟨l, m, hl, hm, h1, e⟩ | ⟨y, hy, hyc, l, m, n, hl, hm, hn, h1, e⟩
    · have hmem := (h.cornerCoord_combination A ht (n := 0) hl hm le_rfl (by linarith)).1
      simp only [zero_smul, add_zero] at hmem
      have := (hsheet _ hmem).2.2
      rw [e, planeCoord_graphPoint] at this
      exact absurd this hφ.ne
    have hyx : y ≠ x := fun e' => by
      have := (hsheet _ (h.cornerCoord_combination A ht hl.le hm.le hn.le h1).1).2.2
      rw [← e', e, planeCoord_graphPoint] at this
      exact hφ.ne this
    obtain ⟨b', hb'⟩ := hside hy hyc hyx
    obtain ⟨e1, hneg⟩ := hb' l m n hl.le hm.le hn h1
    have e2 : sideCoord κ (sideSign b) (cornerCoord A (g v) (l • v + m • w + n • y)) = 0 := by
      rw [e]; exact sideCoord_graphPoint κ _ _
    have := eq_of_sideCoord hneg.ne e1 e2
    obtain rfl : b' = b := by
      cases b <;> cases b' <;> simp [sideSign] at this <;> first | rfl | linarith
    exact ⟨y, hy, hyc, hyx, hb'⟩
  choose side hs1 hs2 hs3 hs4 using hexists
  refine ⟨side, fun b => ⟨hs1 b, hs2 b, hs3 b, hs4 b⟩, fun y' hy' hyc' => ?_⟩
  refine or_iff_not_imp_left.2 fun hne => ?_
  obtain ⟨b, hb⟩ := hside hy' hyc' hne
  refine ⟨b, ?_⟩
  -- both lie on the outer side of the edge
  have hout : ∀ {y}, ({v, w, y} : Finset E) ∈ (restrict K X).faces →
      (∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 < n → l + m + n = 1 →
        sideFun κ (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • y))) < 0) →
      sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) x)) < 0 := by
    intro y hy hneg
    by_contra hge
    push Not at hge
    have hc : Continuous fun τ : ℝ => u + τ • ((LineField.planeCoord (cornerCoord A (g v) y)) - u)
        := by fun_prop
    obtain ⟨τ, ⟨l, m, hl, hm, h1, e⟩, hτ⟩ := ((((hc.tendsto' 0 u (by simp)).eventually
      (exists_weights_of_sheetTurn hturn hs)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))).and (Ioo_mem_nhdsGT one_pos)).exists
    rw [hu, sheetTurn_toward] at h1 e
    have hn : 0 ≤ τ * sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) y)) / sheetTurn
        (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x)) := by
      rw [show τ * sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) / sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) x)) =
        τ * (sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w))
            (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
            (LineField.planeCoord (cornerCoord A (g v) v))
            (LineField.planeCoord (cornerCoord A (g v) w))
            (LineField.planeCoord (cornerCoord A (g v) x))) /
          (sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
              (LineField.planeCoord (cornerCoord A (g v) w))
              (LineField.planeCoord (cornerCoord A (g v) x))) ^ 2 by field_simp]
      exact div_nonneg (mul_nonneg hτ.1.le hge) (sq_nonneg _)
    have := hneg ((1 - τ) * (1 - s)) ((1 - τ) * s) τ
      (mul_nonneg (by linarith [hτ.2]) (by linarith [hs.2]))
      (mul_nonneg (by linarith [hτ.2]) hs.1.le) hτ.1 (by ring)
    obtain ⟨hmem, -, e'⟩ := h.cornerCoord_combination A ht hl.le hm.le hn h1
    rw [(h.cornerCoord_toward A hy hs (Ioo_subset_Ioc_self hτ)).2, e, ← e'] at this
    exact this.ne (hsheet _ hmem).2.2
  refine h.eq_of_sameSide hA hy' hyc' (hs1 b) (hs2 b) hs ?_ (Eventually.of_forall
    fun q l m n hl hm hn h1 l' m' n' hl' hm' hn' h1' e e' => ?_)
  · have A1 := hout hy' fun l m n a c d f => (hb l m n a c d f).2
    have A2 := hout (hs1 b) fun l m n a c d f => (hs4 b l m n a c d f).2
    nlinarith [mul_pos_of_neg_of_neg A1 A2, mul_self_pos.2 hturn]
  · rw [eq_graphPoint_of_sideCoord (hb l m n hl.le hm.le hn h1).1,
      eq_graphPoint_of_sideCoord (hs4 b l' m' n' hl'.le hm'.le hn' h1').1, e, e']

/-- **The sides of an edge.** -/
theorem exists_edgeSides [FiniteDimensional ℝ E] (h : IsSetting oW X T K g)
    (hA : IsSheetFrame X (g v) κ A) (ht : ({v, w, x} : Finset E) ∈ (restrict K X).faces)
    (ht3 : ({v, w, x} : Finset E).card = 3)
    (hsheet : ∀ z ∈ convexHull ℝ (({v, w, x} : Finset E) : Set E), InSheet κ
        (cornerCoord A (g v) z))
    (hturn : sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
        (LineField.planeCoord (cornerCoord A (g v) w))
        (LineField.planeCoord (cornerCoord A (g v) x)) ≠ 0) :
    (∃ y, ({v, w, y} : Finset E) ∈ (restrict K X).faces ∧ ({v, w, y} : Finset E).card = 3 ∧
      y ≠ x ∧ (∀ z ∈ convexHull ℝ (({v, w, y} : Finset E) : Set E), InSheet κ
          (cornerCoord A (g v) z)) ∧
      sheetTurn (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) y)) * sheetTurn
          (LineField.planeCoord (cornerCoord A (g v) v))
          (LineField.planeCoord (cornerCoord A (g v) w))
          (LineField.planeCoord (cornerCoord A (g v) x)) < 0 ∧
      ∀ y', ({v, w, y'} : Finset E) ∈ (restrict K X).faces →
        ({v, w, y'} : Finset E).card = 3 → y' = x ∨ y' = y) ∨
    ∃ side : Bool → E, (∀ b, ({v, w, side b} : Finset E) ∈ (restrict K X).faces ∧
        ({v, w, side b} : Finset E).card = 3 ∧ side b ≠ x ∧
        ∀ l m n : ℝ, 0 ≤ l → 0 ≤ m → 0 < n → l + m + n = 1 →
          sideCoord κ (sideSign b) (cornerCoord A (g v) (l • v + m • w + n • side b)) = 0 ∧
            sideFun κ (LineField.planeCoord (cornerCoord A (g v) (l • v + m • w + n • side b))) <
                0) ∧
      ∀ y', ({v, w, y'} : Finset E) ∈ (restrict K X).faces →
        ({v, w, y'} : Finset E).card = 3 → y' = x ∨ ∃ b, y' = side b := by
  obtain ⟨s, hs, hball⟩ := h.exists_edgePoint ht
  by_cases hcore : (1 - s) • (LineField.planeCoord (cornerCoord A (g v) v)) + s •
      (LineField.planeCoord (cornerCoord A (g v) w)) ∈ sheetCore κ
  · exact Or.inl (h.exists_edgeCore hA ht ht3 hsheet hturn hs hball hcore)
  · exact Or.inr (h.exists_edgeRim hA ht ht3 hsheet hturn hs hball hcore)

end IsSetting

end Canon.ShadowRow

end
