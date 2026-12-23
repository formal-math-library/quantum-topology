/-
The sides on which the listings of a frame run round their edges in a model.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Germs.Sheets

/-!
# The signs of the germs at a vertex

At a vertex of a triangulated model carried affinely into space, a frame lists the three triangles
at each germ in the positive order round its edge or in the negative one.  The germs at one vertex
of valence two or four all agree: the two have opposite edges and opposite listings, the four lie
on the rays of a tetrahedron, listed as a planar graph lists them.

## Main definitions

* `Canon.ShadowRow.germDet`: the determinant of an edge and two listed triangles at it.

## Main results

* `Canon.ShadowRow.IsStarChart.germDet_mul_pos`: the germs of a vertex have one sign.
-/

open Set Filter Topology SpineModel Geometry Geometry.SimplicialComplex Canon.Ends
  Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The determinant of the direction of the edge `v x` and of the `i`-th and next listed
triangles at it. -/
def germDet (P : E → Fin 3 → ℝ) {A : SimplicialComplex ℝ E} (F : A.GermFrame) (v x : E)
    (i : Fin 3) : ℝ :=
  tripleDet (P x - P v) (P (F.side v x i) - P v) (P (F.side v x (i + 1)) - P v)

/-- The triangles at a germ. -/
theorem germ_triangle {A : SimplicialComplex ℝ E} (F : A.GermFrame) {v x : E}
    (hx : A.IsSingularEdge v x) (i : Fin 3) :
    ({v, x, F.side v x i} : Finset E) ∈ A.faces ∧
      ({v, x, F.side v x i} : Finset E).card = 3 := by
  obtain ⟨hinj, hf⟩ := ((F.side_spec v x hx).2 _).2 ⟨i, rfl⟩
  have he : ({v, x, F.side v x i} : Finset E) = Finset.univ.image ![v, x, F.side v x i] := by
    ext; simp [Fin.exists_fin_succ, eq_comm]
  exact ⟨he ▸ hf, by rw [he, Finset.card_image_of_injective _ hinj]; simp⟩

/-- A bijection of three places keeps their cyclic order or reverses it. -/
theorem cyclic_cases : ∀ k : Fin 3 → Fin 3, Function.Injective k →
    (∀ i, k (i + 1) = k i + 1) ∨ ∀ i, k i = k (i + 1) + 1 := by
  decide

/-- In the planar graph each node is listed at each of the others. -/
theorem exists_planarTarget_eq : ∀ p i, ∃ j, planarTarget (planarTarget p i) j = p := by
  decide

theorem planarTarget_ne : ∀ p i, planarTarget p i ≠ p ∧
    planarTarget p (i + 1) ≠ p ∧ planarTarget p i ≠ planarTarget p (i + 1) := by
  decide

/-- The corners of the tetrahedron in integers. -/
def tetrahedronCornerCoord (p : Fin 4) : ℤ × ℤ × ℤ :=
  ![(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)] p

/-- The determinant of three corners. -/
def cornerDet (p q r : Fin 4) : ℤ :=
  let x := tetrahedronCornerCoord p
  let y := tetrahedronCornerCoord q
  let z := tetrahedronCornerCoord r
  x.1 * y.2.1 * z.2.2 - x.1 * y.2.2 * z.2.1 - x.2.1 * y.1 * z.2.2 + x.2.1 * y.2.2 * z.1 +
    x.2.2 * y.1 * z.2.1 - x.2.2 * y.2.1 * z.1

theorem tripleDet_eq_cornerDet (p q r : Fin 4) :
    tripleDet (tetrahedronCorner p) (tetrahedronCorner q) (tetrahedronCorner r) =
      (cornerDet p q r : ℝ) := by
  have h : ∀ s, tetrahedronCorner s =
      ![((tetrahedronCornerCoord s).1 : ℝ), (tetrahedronCornerCoord s).2.1,
        (tetrahedronCornerCoord s).2.2] := fun s ↦ by
    fin_cases s <;> simp [tetrahedronCorner, tetrahedronCornerCoord]
  simp [h, tripleDet_apply, cornerDet]

/-- For one naming of the corners all nodes of the planar graph turn alike. -/
theorem cornerDet_planarTarget : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → ∀ p i,
      cornerDet (![a, b, c, d] p) (![a, b, c, d] (planarTarget p i))
          (![a, b, c, d] (planarTarget p (i + 1))) =
        cornerDet a (![a, b, c, d] (planarTarget 0 0)) (![a, b, c, d] (planarTarget 0 1)) := by
  decide +kernel

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A family with as many values as places is injective. -/
theorem injective_of_ncard_range {n : ℕ} {f : Fin n → E} (h : (range f).ncard = n) :
    Function.Injective f := by
  rw [← image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset] at h
  exact fun a b e ↦ Finset.card_image_iff.1 (by simpa using h) (Finset.mem_univ a)
    (Finset.mem_univ b) e

/-- An edge in two of the sectors of the corners runs along a corner of both. -/
theorem corner_of_mem {e f : CornerPair} (hef : e ≠ f) {d : Fin 3 → ℝ} (hd : d ≠ 0)
    (he : d ∈ sheet quadrantQ (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2))
    (hf : d ∈ sheet quadrantQ (tetrahedronCorner f.1.1) (tetrahedronCorner f.1.2)) :
    ∃ (l : Fin 4) (u : ℝ), 0 < u ∧ d = u • tetrahedronCorner l ∧ (l = e.1.1 ∨ l = e.1.2) ∧
      (l = f.1.1 ∨ l = f.1.2) := by
  obtain ⟨u, s, ⟨hu, hs⟩, rfl⟩ := mem_sheet.1 he
  obtain ⟨u', s', ⟨hu', hs'⟩, heq⟩ := mem_sheet.1 hf
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hu hs hu' hs'
  have hcoef := pairCoeff_eq hu hs hu' hs' heq
  obtain ⟨⟨i, j⟩, hij⟩ := e
  obtain ⟨⟨k, l⟩, hkl⟩ := f
  dsimp only at *
  have hij' := ne_of_lt hij
  have hi := congrFun hcoef i
  have hj := congrFun hcoef j
  rw [(pairCoeff_apply hij' u s).1] at hi
  rw [(pairCoeff_apply hij' u s).2] at hj
  have hout : ∀ {z}, ¬(z = k ∨ z = l) → pairCoeff k l u' s' z = 0 := fun hz ↦ by
    rw [not_or] at hz
    simp [pairCoeff, hz.1, hz.2]
  by_cases hik : i = k ∨ i = l
  · by_cases hjk : j = k ∨ j = l
    · refine absurd (Subtype.ext ?_) hef
      rcases hik with rfl | rfl <;> rcases hjk with rfl | rfl
      · exact absurd rfl hij'
      · rfl
      · exact absurd hkl (lt_asymm hij)
      · exact absurd rfl hij'
    · refine ⟨i, u, hu.lt_of_ne fun h ↦ hd ?_, by simp [hj, hout hjk], .inl rfl, hik⟩
      simp [← h, hj, hout hjk]
  · by_cases hjk : j = k ∨ j = l
    · refine ⟨j, s, hs.lt_of_ne fun h ↦ hd ?_, by simp [hi, hout hik], .inr rfl, hjk⟩
      simp [← h, hi, hout hik]
    · exact absurd (by simp [hi, hj, hout hik, hout hjk]) hd

namespace IsStarChart

variable {A : SimplicialComplex ℝ E} {m : Set (Fin 3 → ℝ)} {P : E → Fin 3 → ℝ} {v : E}
  (hP : IsStarChart A m P v) (F : A.GermFrame)
include hP

/-- Two germs do not leave in one direction. -/
theorem eq_of_same_ray {x x' : E} (hx : A.IsSingularEdge v x) (hx' : A.IsSingularEdge v x')
    {c : ℝ} (hc : 0 < c) (he : P x' - P v = c • (P x - P v)) : x = x' := by
  obtain ⟨t, ht, htc, hvt, hxt⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hx.2)
  obtain ⟨t', ht', htc', hvt', hxt'⟩ := Set.encard_pos.1 (lt_of_lt_of_le (by norm_num) hx'.2)
  by_contra hne
  obtain ⟨r, hr, hr1, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ c * r ≤ 1 := by
    refine ⟨1 / (1 + c), by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]; linarith
    · rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hseg : ∀ {y : E} {t : Finset E} {s : ℝ}, t ∈ A.faces → v ∈ t → y ∈ t → 0 ≤ s → s ≤ 1 →
      v + s • (y - v) ∈ convexHull ℝ (({v, y} : Finset E) : Set E) ∧
      v + s • (y - v) ∈ convexHull ℝ (t : Set E) ∧
        P (v + s • (y - v)) = P v + s • (P y - P v) := by
    intro y t s ht hvt hyt hs hs1
    have hmem : v + s • (y - v) ∈ convexHull ℝ (({v, y} : Finset E) : Set E) :=
      (convex_convexHull ℝ _).add_smul_sub_mem (subset_convexHull ℝ _ (by simp))
        (subset_convexHull ℝ _ (by simp)) ⟨hs, hs1⟩
    have hmem' := convexHull_mono (Finset.coe_subset.2
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hyt))) hmem
    obtain ⟨α, hα⟩ := hP.affine t ht hvt
    refine ⟨hmem, hmem', ?_⟩
    rw [hα hmem', hα (subset_convexHull ℝ _ hvt), hα (subset_convexHull ℝ _ hyt),
      congrFun α.decomp, congrFun α.decomp v, congrFun α.decomp y]
    simp only [Pi.add_apply, map_add, map_smul, map_sub]
    module
  obtain ⟨ha, ha', hPa⟩ := hseg ht hvt hxt (s := c * r) (by positivity) hr2
  obtain ⟨hb, hb', hPb⟩ := hseg ht' hvt' hxt' hr.le hr1
  have hab := hP.injective t ht hvt t' ht' hvt' _ ha' _ hb' (by rw [hPa, hPb, he]; module)
  obtain ⟨u, hu, hau⟩ := exists_face_mem_openFace A (A.convexHull_subset_space ht ha')
  have he2 : ∀ {y : E} {t : Finset E}, t ∈ A.faces → v ∈ t → y ∈ t →
      ({v, y} : Finset E) ∈ A.faces :=
    fun ht hvt hyt ↦ A.down_closed ht
      (Finset.insert_subset hvt (Finset.singleton_subset_iff.2 hyt)) (by simp)
  have hu1 := face_subset_of_mem hu (he2 ht hvt hxt) hau ha
  have hu2 := face_subset_of_mem hu (he2 ht' hvt' hxt') hau (hab ▸ hb)
  have huv : u ⊆ {v} := fun z hz ↦ by
    have h1 := hu1 hz
    have h2 := hu2 hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl <;> simp_all
  have hv0 := convexHull_mono (Finset.coe_subset.2 huv) (openFace_subset_convexHull u hau)
  simp only [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff, add_eq_left,
    smul_eq_zero, sub_eq_zero] at hv0
  rcases hv0 with h | h
  · exact (mul_pos hc hr).ne' h
  · exact hx.1 h.symm

variable {κ : Type} [Finite κ] {a b : κ → Fin 3 → ℝ} {Q : Set (Fin 2 → ℝ)}

/-- The three triangles at a germ lie in sheets, not all in one. -/
theorem exists_germ_sheets (hfan : IsFan m (P v) a b Q) {x : E} (hx : A.IsSingularEdge v x) :
    ∃ k : Fin 3 → κ, (∀ i, InSheet P v a b Q (k i) {v, x, F.side v x i}) ∧
      ¬∀ i, k i = k 0 := by
  choose k hk using fun i ↦
    hP.exists_inSheet hfan (germ_triangle F hx i).1 (germ_triangle F hx i).2
  exact ⟨k, hk, fun h ↦ hP.not_three_inSheet hfan (F.side_spec v x hx).1
    (fun i ↦ (germ_triangle F hx i).1) (fun i ↦ (germ_triangle F hx i).2)
    fun i ↦ h i ▸ hk i⟩

omit hP [Finite κ] in
/-- In a model of one plane no edge is singular. -/
theorem no_germ_plane (hP : IsStarChart A m P v) {a b : Fin 3 → ℝ}
    (hfan : IsFan m (P v) (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ) (F : A.GermFrame) {x : E} :
    ¬A.IsSingularEdge v x := fun hx ↦ by
  obtain ⟨k, -, hk⟩ := hP.exists_germ_sheets F hfan hx
  exact hk fun i ↦ Subsingleton.elim _ _

section Line

variable {e : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} (hD : tripleDet e (w 0) (w 1) ≠ 0)
  (hw : w 0 + w 1 + w 2 = 0) (hfan : IsFan m (P v) (fun _ : Fin 3 ↦ e) w halfQ)
include hD hw hfan

omit hP hfan [Finite κ] in
/-- Two of the half planes share the line only. -/
theorem eq_axis_of_mem {j k : Fin 3} (hjk : j ≠ k) {d : Fin 3 → ℝ}
    (hj : d ∈ sheet halfQ e (w j)) (hk : d ∈ sheet halfQ e (w k)) : ∃ u : ℝ, d = u • e := by
  obtain ⟨u, s, -, rfl⟩ := mem_sheet.1 hj
  obtain ⟨u', s', -, he⟩ := mem_sheet.1 hk
  have hdet := (line_sheets hD hw).1
  have h : s * tripleDet e (w j) (w k) = 0 := by
    have h0 : tripleDet e (u • e + s • w j) (w k) = tripleDet e (u' • e + s' • w k) (w k) := by
      rw [he]
    simp only [tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
    linear_combination h0
  have hne : tripleDet e (w j) (w k) ≠ 0 := by
    rcases eq_add_one_or j k hjk with rfl | rfl
    · exact hdet j ▸ hD
    · rw [show tripleDet e (w (k + 1)) (w k) = -tripleDet e (w k) (w (k + 1)) by
        simp only [tripleDet_apply]; ring, neg_ne_zero]
      exact hdet k ▸ hD
  exact ⟨u, by simp [(mul_eq_zero.1 h).resolve_right hne]⟩

/-- A germ at a point of a line of three half planes runs along it, one triangle in each. -/
theorem exists_line_germ {x : E} (hx : A.IsSingularEdge v x) :
    ∃ (u : ℝ) (k : Fin 3 → Fin 3) (c s : Fin 3 → ℝ), u ≠ 0 ∧ P x - P v = u • e ∧
      Function.Injective k ∧ (∀ i, InSheet P v (fun _ ↦ e) w halfQ (k i) {v, x, F.side v x i}) ∧
      ∀ i, 0 < s i ∧ P (F.side v x i) - P v = c i • e + s i • w (k i) := by
  obtain ⟨k, hk, hne⟩ := hP.exists_germ_sheets F hfan hx
  simp only [not_forall] at hne
  obtain ⟨i₀, hi₀⟩ := hne
  obtain ⟨u, hu⟩ := eq_axis_of_mem hD hw hi₀ (hk i₀ x (by simp)) (hk 0 x (by simp))
  have hli := fun i ↦ hP.linearIndependent (germ_triangle F hx i).1 (germ_triangle F hx i).2
  have hu0 : u ≠ 0 := fun h ↦ (hli 0).ne_zero 0 (by simp [hu, h])
  have hy : ∀ i, ∃ c s : ℝ, 0 < s ∧ P (F.side v x i) - P v = c • e + s • w (k i) := fun i ↦ by
    obtain ⟨c, s, hs, he⟩ := mem_sheet.1 (hk i (F.side v x i) (by simp))
    refine ⟨c, s, lt_of_le_of_ne hs fun h ↦ ?_, he⟩
    have := (LinearIndependent.pair_iff.1 (hli i) (c / u) (-1)
      (by rw [hu, he, ← h, smul_smul, div_mul_cancel₀ c hu0]; simp)).2
    norm_num at this
  choose c s hs he using hy
  refine ⟨u, k, c, s, hu0, hu, fun i j hij ↦ ?_, hk, fun i ↦ ⟨hs i, he i⟩⟩
  by_contra hne
  refine hP.not_sameSide (germ_triangle F hx i).1 (germ_triangle F hx i).2 (germ_triangle F hx j).1
    (germ_triangle F hx j).2 ((F.side_spec v x hx).1.ne hne)
    (s := (c j - s j / s i * c i) / u) (div_pos (hs j) (hs i)) ?_
  rw [hu, he i, he j, ← hij]
  have := (hs i).ne'
  match_scalars <;> field_simp
  ring

/-- The germs at a point of a line of three half planes have one sign. -/
theorem germDet_mul_pos_line (hval : (A.branches v).ncard = 2 ∨ (A.branches v).ncard = 4)
    {x x' : E} (hx : A.IsSingularEdge v x) (hx' : A.IsSingularEdge v x') (i j : Fin 3) :
    0 < germDet P F v x i * germDet P F v x' j := by
  have hdata := fun z (hz : A.IsSingularEdge v z) ↦ hP.exists_line_germ F hD hw hfan hz
  -- the sign of a germ
  have hdet : ∀ z (hz : A.IsSingularEdge v z) (u : ℝ) (k : Fin 3 → Fin 3) (c s : Fin 3 → ℝ),
      P z - P v = u • e →
      (∀ i, 0 < s i ∧ P (F.side v z i) - P v = c i • e + s i • w (k i)) → ∀ i,
      germDet P F v z i = u * (s i * s (i + 1)) * tripleDet e (w (k i)) (w (k (i + 1))) := by
    intro z _ u k c s hu hy i
    rw [germDet, hu, (hy i).2, (hy (i + 1)).2]
    simp only [tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨hD3, -, -⟩ := line_sheets hD hw
  have hor : ∀ k : Fin 3 → Fin 3, Function.Injective k →
      ∃ ε : ℝ, ε ≠ 0 ∧ ∀ i, tripleDet e (w (k i)) (w (k (i + 1))) = ε := fun k hk ↦ by
    rcases cyclic_cases k hk with h | h
    · exact ⟨_, hD, fun i ↦ by rw [h i, hD3]⟩
    · refine ⟨_, neg_ne_zero.2 hD, fun i ↦ ?_⟩
      rw [show tripleDet e (w (k i)) (w (k (i + 1))) =
        -tripleDet e (w (k (i + 1))) (w (k i)) by simp only [tripleDet_apply]; ring, h i, hD3]
  -- at most one germ on each side
  have hside : ∀ z z', A.IsSingularEdge v z → A.IsSingularEdge v z' → ∀ u u' : ℝ,
      P z - P v = u • e → P z' - P v = u' • e → 0 < u * u' → z = z' :=
    fun z z' hz hz' u u' hu hu' h ↦
    hP.eq_of_same_ray hz hz' (c := u' / u) (by
      have : u ≠ 0 := left_ne_zero_of_mul h.ne'
      rw [show u' / u = u * u' / (u * u) by field_simp]
      exact div_pos h (mul_self_pos.2 this))
      (by rw [hu, hu', smul_smul, div_mul_cancel₀ _ (left_ne_zero_of_mul h.ne')])
  rcases hval with h2 | h4
  · obtain ⟨hr, hc⟩ := F.pair_spec v h2
    set n := F.pairNumbering v
    have hn : ∀ l, A.IsSingularEdge v (n l) := fun l ↦ hr.subset ⟨l, rfl⟩
    have hne : n 0 ≠ n 1 := fun h ↦ by
      have h1 : A.branches v = {n 0} := by
        rw [← hr]; ext z; simp [Fin.exists_fin_two, ← h, eq_comm]
      rw [h1, ncard_singleton] at h2
      omega
    obtain ⟨u₀, k₀, c₀, s₀, hu₀, he₀, hk₀, hs₀, hy₀⟩ := hdata _ (hn 0)
    obtain ⟨u₁, k₁, c₁, s₁, hu₁, he₁, -, hs₁, hy₁⟩ := hdata _ (hn 1)
    have hopp : u₀ * u₁ < 0 := (mul_ne_zero hu₀ hu₁).lt_or_gt.resolve_right fun h ↦
      hne (hside _ _ (hn 0) (hn 1) _ _ he₀ he₁ h)
    have hthick : ∀ l l' d, l ≠ l' → d ∈ sheet halfQ e (w l) → d ∈ sheet halfQ e (w l') → d ≠ 0 →
        ∃ r d', r ≠ l ∧ r ≠ l' ∧ d ∈ sheet halfQ e (w r) ∧ d' ∈ sheet halfQ e (w r) ∧
          LinearIndependent ℝ ![d, d'] := fun l l' d hll hd hd' hd0 ↦ by
      obtain ⟨u, rfl⟩ := eq_axis_of_mem hD hw hll hd hd'
      obtain ⟨r, hr1, hr2⟩ : ∃ r, r ≠ l ∧ r ≠ l' := by clear * -; revert l l'; decide
      refine ⟨r, w r, hr1, hr2, mem_sheet.2 ⟨u, 0, by simp [halfQ], by simp⟩,
        mem_sheet.2 ⟨0, 1, by simp [halfQ], by simp⟩, LinearIndependent.pair_iff.2 fun p q h ↦ ?_⟩
      have h' := (line_sheets hD hw).2.1 r (a₁ := ![p * u, q]) (a₂ := 0)
        (by simp [planeMap_apply, ← h, smul_smul])
      have hu : u ≠ 0 := fun h0 ↦ hd0 (by simp [h0])
      exact ⟨(mul_eq_zero.1 (show p * u = 0 from congrFun h' 0)).resolve_right hu, congrFun h' 1⟩
    have hk : ∀ l, k₁ l.rev = k₀ l := fun l ↦
      hP.inSheet_unique hfan (germ_triangle F (hn 1) l.rev).1 (germ_triangle F (hn 1) l.rev).2
        (hs₁ l.rev) (hP.inSheet_of_sameCorner hfan hthick (hc l) (germ_triangle F (hn 0) l).1
          (germ_triangle F (hn 0) l).2 (by simp) (hs₀ l))
    obtain ⟨ε, hε, hε₀⟩ := hor k₀ hk₀
    have hε₁ : ∀ l, tripleDet e (w (k₁ l)) (w (k₁ (l + 1))) = -ε := fun l ↦ by
      have h : ∀ l : Fin 3, l.rev = (l + 1).rev + 1 := by decide
      have hk' : ∀ r, k₁ r = k₀ r.rev := fun r ↦ by simpa using hk r.rev
      rw [hk', hk', ← hε₀ (l + 1).rev, ← h l]
      simp only [tripleDet_apply]; ring
    have hsign : ∀ z, A.IsSingularEdge v z → ∀ l, 0 < germDet P F v z l * (u₀ * ε) := by
      intro z hz l
      obtain ⟨q, rfl⟩ := hr.symm.subset hz
      rcases (show q = 0 ∨ q = 1 by omega) with rfl | rfl
      · rw [hdet (n 0) (hn 0) u₀ k₀ c₀ s₀ he₀ hy₀ l, hε₀ l]
        have := mul_self_pos.2 (mul_ne_zero hu₀ hε)
        have := mul_pos (mul_pos (hy₀ l).1 (hy₀ (l + 1)).1) this
        linarith
      · rw [hdet (n 1) (hn 1) u₁ k₁ c₁ s₁ he₁ hy₁ l, hε₁ l]
        have := mul_pos (mul_pos (hy₁ l).1 (hy₁ (l + 1)).1)
          (mul_pos (neg_pos.2 hopp) (mul_self_pos.2 hε))
        linarith
    have h := mul_pos (hsign x hx i) (hsign x' hx' j)
    have h' : 0 < germDet P F v x i * germDet P F v x' j * (u₀ * ε * (u₀ * ε)) := by linarith
    exact pos_of_mul_pos_left h' (mul_self_nonneg _)
  · obtain ⟨hr, -⟩ := F.quad_spec v h4
    have hn : ∀ l, A.IsSingularEdge v (F.quadNumbering v l) := fun l ↦ hr.subset ⟨l, rfl⟩
    choose u k c s hu he hk hs hy using fun l ↦ hdata _ (hn l)
    obtain ⟨l, l', hll, h⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun l ↦ decide (0 < u l)) (by simp)
    have hinj : Function.Injective (F.quadNumbering v) :=
      injective_of_ncard_range (hr ▸ h4)
    refine absurd (hinj (hside _ _ (hn l) (hn l') _ _ (he l) (he l') ?_)) hll
    rcases (hu l).lt_or_gt with h1 | h1 <;> rcases (hu l').lt_or_gt with h2 | h2
    · exact mul_pos_of_neg_of_neg h1 h2
    · simp [h1.not_gt, h2] at h
    · simp [h2.not_gt, h1] at h
    · exact mul_pos h1 h2

end Line

section Vertex

variable (hfan : IsFan m (P v) (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
  (fun e ↦ tetrahedronCorner e.1.2) quadrantQ)
include hfan

/-- A germ at a point of the vertex model runs along the ray of a corner, its triangles towards
the other three. -/
theorem exists_vertex_germ {x : E} (hx : A.IsSingularEdge v x) :
    ∃ (q : Fin 4) (u : ℝ) (l : Fin 3 → Fin 4) (c s : Fin 3 → ℝ), 0 < u ∧
      P x - P v = u • tetrahedronCorner q ∧ Function.Injective l ∧ (∀ i, l i ≠ q) ∧
      (∀ i, ∃ e : CornerPair, (e.1 = (q, l i) ∨ e.1 = (l i, q)) ∧
        InSheet P v (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
          (fun e ↦ tetrahedronCorner e.1.2) quadrantQ e {v, x, F.side v x i}) ∧
      ∀ i, 0 < s i ∧
        P (F.side v x i) - P v = c i • tetrahedronCorner q + s i • tetrahedronCorner (l i) := by
  obtain ⟨k, hk, hne⟩ := hP.exists_germ_sheets F hfan hx
  simp only [not_forall] at hne
  obtain ⟨i₀, hi₀⟩ := hne
  have hli := fun i ↦ hP.linearIndependent (germ_triangle F hx i).1 (germ_triangle F hx i).2
  obtain ⟨q, u, hu, he, -, -⟩ :=
    corner_of_mem (d := P x - P v) hi₀ ((hli 0).ne_zero 0) (hk i₀ x (by simp)) (hk 0 x (by simp))
  have hsum : ∀ i, ∃ (l : Fin 4) (c s : ℝ), l ≠ q ∧
      ((k i).1 = (q, l) ∨ (k i).1 = (l, q)) ∧ 0 < s ∧
      P (F.side v x i) - P v = c • tetrahedronCorner q + s • tetrahedronCorner l := fun i ↦ by
    obtain ⟨a, b, hab, hx'⟩ := mem_sheet.1 (hk i x (by simp))
    obtain ⟨c, d, hcd, hy⟩ := mem_sheet.1 (hk i (F.side v x i) (by simp))
    simp only [quadrantQ, mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hab hcd
    obtain ⟨l, hl⟩ : ∃ l, l ≠ q := ⟨q + 1, by simp⟩
    have hq := congrFun (pairCoeff_eq hu.le le_rfl hab.1 hab.2
      (i := q) (j := l) (by rw [← hx', he]; simp)) q
    rw [(pairCoeff_apply hl.symm u 0).1] at hq
    have hpos : ∀ {s c : ℝ} {z : Fin 4}, 0 ≤ s →
        P (F.side v x i) - P v = c • tetrahedronCorner q + s • tetrahedronCorner z → 0 < s := by
      intro s c z hs hy
      refine hs.lt_of_ne fun h ↦ ?_
      have := (LinearIndependent.pair_iff.1 (hli i) (c / u) (-1) (by
        rw [he, hy, ← h, smul_smul, div_mul_cancel₀ c hu.ne']; simp)).2
      norm_num at this
    generalize hki : k i = e at *
    obtain ⟨⟨e₁, e₂⟩, hlt⟩ := e
    have hne := ne_of_lt hlt
    dsimp only at *
    by_cases h1 : q = e₁
    · subst h1
      exact ⟨e₂, c, d, hne.symm, .inl rfl, hpos hcd.2 hy, hy⟩
    by_cases h2 : q = e₂
    · subst h2
      exact ⟨e₁, d, c, hne, .inr rfl, hpos hcd.1 (hy.trans (add_comm _ _)),
        hy.trans (add_comm _ _)⟩
    simp [pairCoeff, h1, h2] at hq
    linarith
  choose l c s hl hkl hs hy using hsum
  refine ⟨q, u, l, c, s, hu, he, fun i j hij ↦ ?_, hl, fun i ↦ ⟨k i, hkl i, hk i⟩,
    fun i ↦ ⟨hs i, hy i⟩⟩
  by_contra hne
  refine hP.not_sameSide (germ_triangle F hx i).1 (germ_triangle F hx i).2 (germ_triangle F hx j).1
    (germ_triangle F hx j).2 ((F.side_spec v x hx).1.ne hne)
    (s := (c j - s j / s i * c i) / u) (div_pos (hs j) (hs i)) ?_
  rw [he, hy i, hy j, ← hij]
  have := (hs i).ne'
  have := hu.ne'
  match_scalars <;> field_simp
  ring

/-- The germs at a point of the vertex model have one sign. -/
theorem germDet_mul_pos_vertex (hval : (A.branches v).ncard = 2 ∨ (A.branches v).ncard = 4)
    {x x' : E} (hx : A.IsSingularEdge v x) (hx' : A.IsSingularEdge v x') (i j : Fin 3) :
    0 < germDet P F v x i * germDet P F v x' j := by
  have hdata := fun z (hz : A.IsSingularEdge v z) ↦ hP.exists_vertex_germ F hfan hz
  -- corners share sectors
  have hthick : ∀ (e f : CornerPair) d, e ≠ f →
      d ∈ sheet quadrantQ (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2) →
      d ∈ sheet quadrantQ (tetrahedronCorner f.1.1) (tetrahedronCorner f.1.2) → d ≠ 0 →
        ∃ (g : CornerPair) (d' : Fin 3 → ℝ), g ≠ e ∧ g ≠ f ∧
          d ∈ sheet quadrantQ (tetrahedronCorner g.1.1) (tetrahedronCorner g.1.2) ∧
          d' ∈ sheet quadrantQ (tetrahedronCorner g.1.1) (tetrahedronCorner g.1.2) ∧
          LinearIndependent ℝ ![d, d'] := fun e f d hef he hf hd ↦ by
    obtain ⟨l, u, hu, rfl, hle, hlf⟩ := corner_of_mem hef hd he hf
    obtain ⟨g, hge, hgf, hlg⟩ : ∃ g : CornerPair, g ≠ e ∧ g ≠ f ∧ (l = g.1.1 ∨ l = g.1.2) := by
      clear * -; revert l e f; decide
    have hli : ∀ {p q : Fin 3 → ℝ}, Function.Injective (planeMap p q) →
        LinearIndependent ℝ ![u • p, q] ∧ LinearIndependent ℝ ![u • q, p] := fun {p q} hinj ↦ by
      refine ⟨LinearIndependent.pair_iff.2 fun s t h ↦ ?_,
        LinearIndependent.pair_iff.2 fun s t h ↦ ?_⟩
      · have h' := hinj (a₁ := ![s * u, t]) (a₂ := 0) (by simp [planeMap_apply, ← h, smul_smul])
        exact ⟨(mul_eq_zero.1 (show s * u = 0 from congrFun h' 0)).resolve_right hu.ne',
          congrFun h' 1⟩
      · have h' := hinj (a₁ := ![t, s * u]) (a₂ := 0)
          (by simp [planeMap_apply, ← h, smul_smul, add_comm])
        exact ⟨(mul_eq_zero.1 (show s * u = 0 from congrFun h' 1)).resolve_right hu.ne',
          congrFun h' 0⟩
    rcases hlg with rfl | rfl
    · exact ⟨g, tetrahedronCorner g.1.2, hge, hgf,
        mem_sheet.2 ⟨u, 0, by simp [quadrantQ, hu.le], by simp⟩,
        mem_sheet.2 ⟨0, 1, by simp [quadrantQ], by simp⟩, (hli (hfan.injective g)).1⟩
    · exact ⟨g, tetrahedronCorner g.1.1, hge, hgf,
        mem_sheet.2 ⟨0, u, by simp [quadrantQ, hu.le], by simp⟩,
        mem_sheet.2 ⟨1, 0, by simp [quadrantQ], by simp⟩, (hli (hfan.injective g)).2⟩
  -- at most one germ on each ray
  have hray : ∀ z z', A.IsSingularEdge v z → A.IsSingularEdge v z' → ∀ (q : Fin 4) (u u' : ℝ),
      P z - P v = u • tetrahedronCorner q → P z' - P v = u' • tetrahedronCorner q → 0 < u → 0 < u' →
      z = z' := fun z z' hz hz' q u u' he he' hu hu' ↦
    hP.eq_of_same_ray hz hz' (div_pos hu' hu)
      (by rw [he, he', smul_smul, div_mul_cancel₀ _ hu.ne'])
  -- linked triangles give one pair of corners
  have hpair : ∀ (z z' : E) (r r' : Fin 3) (q q' a a' : Fin 4) (e e' : CornerPair),
      A.IsSingularEdge v z → A.IsSingularEdge v z' →
      A.SameCorner v {v, z, F.side v z r} {v, z', F.side v z' r'} →
      (e.1 = (q, a) ∨ e.1 = (a, q)) → (e'.1 = (q', a') ∨ e'.1 = (a', q')) →
      InSheet P v (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
        (fun e ↦ tetrahedronCorner e.1.2) quadrantQ e {v, z, F.side v z r} →
      InSheet P v (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
        (fun e ↦ tetrahedronCorner e.1.2) quadrantQ e' {v, z', F.side v z' r'} →
      q ≠ q' → a = q' := by
    intro z z' r r' q q' a a' e e' hz hz' hc he he' hs hs' hqq
    obtain rfl : e' = e := hP.inSheet_unique hfan (germ_triangle F hz' r').1
      (germ_triangle F hz' r').2 hs' (hP.inSheet_of_sameCorner hfan hthick hc
        (germ_triangle F hz r).1 (germ_triangle F hz r).2 (by simp) hs)
    rcases he with h | h <;> rcases he' with h' | h' <;> rw [h, Prod.mk.injEq] at h'
    · exact absurd h'.1 hqq
    · exact h'.2
    · exact h'.1
    · exact absurd h'.2 hqq
  rcases hval with h2 | h4
  · -- two germs do not fit the vertex model
    exfalso
    obtain ⟨hr, hc⟩ := F.pair_spec v h2
    set n := F.pairNumbering v
    have hn : ∀ l, A.IsSingularEdge v (n l) := fun l ↦ hr.subset ⟨l, rfl⟩
    choose q u l c s hu he hl hlq hsheet hy using fun t ↦ hdata _ (hn t)
    have hqq : q 0 ≠ q 1 := fun h ↦ by
      have := injective_of_ncard_range (hr ▸ h2)
        (hray _ _ (hn 0) (hn 1) (q 0) _ _ (he 0) (h ▸ he 1) (hu 0) (hu 1))
      exact absurd this (by decide)
    choose e hel hes using hsheet
    have h := fun r ↦ hpair _ _ r r.rev _ _ (l 0 r) (l 1 r.rev) (e 0 r) (e 1 r.rev) (hn 0) (hn 1)
      (hc r) (hel 0 r) (hel 1 r.rev) (hes 0 r) (hes 1 r.rev) hqq
    exact absurd (hl 0 ((h 0).trans (h 1).symm)) (by decide)
  · obtain ⟨hr, hc⟩ := F.quad_spec v h4
    set n := F.quadNumbering v
    have hn : ∀ t, A.IsSingularEdge v (n t) := fun t ↦ hr.subset ⟨t, rfl⟩
    choose q u l c s hu he hl hlq hsheet hy using fun t ↦ hdata _ (hn t)
    choose e hel hes using hsheet
    have hqinj : Function.Injective q := fun t t' h ↦ injective_of_ncard_range (hr ▸ h4)
      (hray _ _ (hn t) (hn t') (q t) _ _ (he t) (h ▸ he t') (hu t) (hu t'))
    have hlt : ∀ p r, l p r = q (planarTarget p r) := fun p r ↦ by
      obtain ⟨r', hr'⟩ := exists_planarTarget_eq p r
      exact hpair _ _ r r' _ _ (l p r) (l _ r') (e p r) (e _ r') (hn p) (hn _)
        (hc p _ r r' rfl hr') (hel p r) (hel _ r') (hes p r) (hes _ r')
        (hqinj.ne (planarTarget_ne p r).1.symm)
    set D : ℝ := ((cornerDet (q 0) (q (planarTarget 0 0)) (q (planarTarget 0 1)) : ℤ) : ℝ)
    have hsign : ∀ z, A.IsSingularEdge v z → ∀ r, 0 < germDet P F v z r * D := by
      intro z hz r
      obtain ⟨p, rfl⟩ := hr.symm.subset hz
      obtain ⟨h1, h2, h3⟩ := planarTarget_ne p r
      have hc4 := cornerDet_planarTarget (q 0) (q 1) (q 2) (q 3) (hqinj.ne (by decide))
        (hqinj.ne (by decide)) (hqinj.ne (by decide)) (hqinj.ne (by decide))
        (hqinj.ne (by decide)) (hqinj.ne (by decide)) p r
      rw [show ![q 0, q 1, q 2, q 3] = q by ext t; fin_cases t <;> rfl] at hc4
      have hD' : D = tripleDet (tetrahedronCorner (q p)) (tetrahedronCorner (q (planarTarget p r)))
          (tetrahedronCorner (q (planarTarget p (r + 1)))) := by
        rw [tripleDet_eq_cornerDet, hc4]
      have hD : D ≠ 0 := by
        rw [hD']
        exact tripleDet_corners _ _ _ (hqinj.ne h1.symm) (hqinj.ne h2.symm) (hqinj.ne h3)
      have hval : germDet P F v (n p) r = u p * (s p r * s p (r + 1)) * D := by
        rw [hD', germDet, he p, (hy p r).2, (hy p (r + 1)).2, hlt, hlt]
        simp only [tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hval, mul_assoc]
      exact mul_pos (mul_pos (hu p) (mul_pos (hy p r).1 (hy p (r + 1)).1)) (mul_self_pos.2 hD)
    have h := mul_pos (hsign x hx i) (hsign x' hx' j)
    have h' : 0 < germDet P F v x i * germDet P F v x' j * (D * D) := by linarith
    exact pos_of_mul_pos_left h' (mul_self_nonneg _)

end Vertex

omit [Finite κ] in
/-- **The germs at a vertex have one sign.** -/
theorem germDet_mul_pos
    (hm : m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ)))) (hv : P v ∈ m)
    (hval : (A.branches v).ncard = 2 ∨ (A.branches v).ncard = 4)
    {x x' : E} (hx : A.IsSingularEdge v x) (hx' : A.IsSingularEdge v x') (i j : Fin 3) :
    0 < germDet P F v x i * germDet P F v x' j := by
  rcases exists_fan hm hv hP.norm_lt with ⟨a, b, hfan⟩ | ⟨e, w, hD, hw, hfan⟩ | hfan
  · exact absurd hx (hP.no_germ_plane hfan F)
  · exact hP.germDet_mul_pos_line F hD hw hfan hval hx hx' i j
  · exact hP.germDet_mul_pos_vertex F hfan hval hx hx' i j

end IsStarChart

end Canon.ShadowRow

end
