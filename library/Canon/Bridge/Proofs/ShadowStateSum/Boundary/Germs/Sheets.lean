/-
The triangles at a vertex of a triangulated model lie in its sheets.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Germs.Fan
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Level
import Canon.Topology.PiecewiseLinear.Shadow.GermFrame

/-!
# Triangles in sheets

Let a complex be carried near one of its vertices by a map, affine on each face there, onto a
neighbourhood in a model.  Then each triangle at the vertex lies in one sheet of the fan there,
two of a sheet that share an edge lie on opposite sides of it, and triangles in one corner lie in
one sheet.

## Main definitions

* `Canon.ShadowRow.IsStarChart`: such maps;
* `Canon.ShadowRow.InSheet`: a set of points lies in a sheet.

## Main results

* `Canon.ShadowRow.IsStarChart.exists_inSheet`: triangles lie in sheets;
* `Canon.ShadowRow.IsStarChart.not_three_inSheet`: no three at one edge in one sheet;
* `Canon.ShadowRow.IsStarChart.inSheet_of_sameCorner`: corners lie in sheets.
-/

open Set Filter Topology Geometry Geometry.SimplicialComplex Canon.Ends Canon.GluingSpines

noncomputable section

namespace Canon.ShadowRow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]

/-- The map `P` carries the star of `v` in `A` affinely on each face, injectively, onto a
neighbourhood of the point of `v` in the model `m`, inside the unit ball. -/
structure IsStarChart (A : SimplicialComplex ℝ E) (m : Set (Fin 3 → ℝ)) (P : E → Fin 3 → ℝ)
    (v : E) : Prop where
  /-- The faces have at most three vertices. -/
  card_le : ∀ t ∈ A.faces, t.card ≤ 3
  /-- The point of the vertex is inside. -/
  norm_lt : ‖P v‖ < 1
  /-- The star goes into the model. -/
  mem : ∀ t ∈ A.faces, v ∈ t → ∀ x ∈ convexHull ℝ (t : Set E), P x ∈ m
  /-- It goes affinely on each face. -/
  affine : ∀ t ∈ A.faces, v ∈ t →
    ∃ a : E →ᵃ[ℝ] Fin 3 → ℝ, EqOn P a (convexHull ℝ (t : Set E))
  /-- It goes injectively. -/
  injective : ∀ s ∈ A.faces, v ∈ s → ∀ t ∈ A.faces, v ∈ t → ∀ x ∈ convexHull ℝ (s : Set E),
    ∀ y ∈ convexHull ℝ (t : Set E), P x = P y → x = y
  /-- Near a point inside an edge it covers the model by the faces on the edge. -/
  cover : ∀ z, ({v, z} : Finset E) ∈ A.faces → ∀ x ∈ openFace ({v, z} : Finset E),
    ∀ᶠ q in 𝓝[m] (P x), ∃ u ∈ A.faces, {v, z} ⊆ u ∧ ∃ y ∈ openFace u, P y = q

/-- The directions of the points of `t` from `v` lie in the sheet `k`. -/
def InSheet (P : E → Fin 3 → ℝ) (v : E) {κ : Type} (a b : κ → Fin 3 → ℝ) (Q : Set (Fin 2 → ℝ))
    (k : κ) (t : Finset E) : Prop :=
  ∀ u ∈ t, P u - P v ∈ sheet Q (a k) (b k)

namespace IsStarChart

variable {A : SimplicialComplex ℝ E} {m : Set (Fin 3 → ℝ)} {P : E → Fin 3 → ℝ} {v : E}
  (hP : IsStarChart A m P v)
include hP

/-- The point of a combination of a triangle at the vertex. -/
theorem apply_combo {y z : E} (ht : ({v, y, z} : Finset E) ∈ A.faces) {s t : ℝ} (hs : 0 ≤ s)
    (ht0 : 0 ≤ t) (hst : s + t ≤ 1) :
    v + s • (y - v) + t • (z - v) ∈ convexHull ℝ (({v, y, z} : Finset E) : Set E) ∧
      P (v + s • (y - v) + t • (z - v)) = P v + s • (P y - P v) + t • (P z - P v) := by
  have hc : v + s • (y - v) + t • (z - v) = ∑ i, ![1 - s - t, s, t] i • ![v, y, z] i := by
    simp [Fin.sum_univ_three]; module
  have hmem : ∀ i, ![v, y, z] i ∈ convexHull ℝ (({v, y, z} : Finset E) : Set E) := fun i ↦
    subset_convexHull ℝ _ (by fin_cases i <;> simp)
  have hw : ∀ i, 0 ≤ ![1 - s - t, s, t] i := fun i ↦ by fin_cases i <;> simp <;> linarith
  have hw1 : ∑ i, ![1 - s - t, s, t] i = 1 := by simp [Fin.sum_univ_three]; ring
  have hx : v + s • (y - v) + t • (z - v) ∈ convexHull ℝ (({v, y, z} : Finset E) : Set E) :=
    hc ▸ (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hw1 fun i _ ↦ hmem i
  refine ⟨hx, ?_⟩
  obtain ⟨α, hα⟩ := hP.affine _ ht (Finset.mem_insert_self _ _)
  rw [hα hx, hα (x := v) (hmem 0), hα (x := y) (hmem 1), hα (x := z) (hmem 2),
    congrFun α.decomp, congrFun α.decomp v, congrFun α.decomp y, congrFun α.decomp z]
  simp only [Pi.add_apply, map_add, map_smul, map_sub]
  module

omit hP in
/-- The coefficients of a combination of the vertices of a triangle are unique. -/
theorem combo_unique {y z : E} (ht : ({v, y, z} : Finset E) ∈ A.faces)
    (hc : ({v, y, z} : Finset E).card = 3) {s t : ℝ} (h : s • (y - v) + t • (z - v) = 0) :
    s = 0 ∧ t = 0 := by
  have hvy : v ≠ y := fun e ↦ by
    subst e; simp at hc; linarith [Finset.card_le_two (a := v) (b := z)]
  have hvz : v ≠ z := fun e ↦ by
    subst e
    rw [show ({v, y, v} : Finset E) = {v, y} by ext; simp; tauto] at hc
    linarith [Finset.card_le_two (a := v) (b := y)]
  have hyz : y ≠ z := fun e ↦ by
    subst e
    rw [show ({v, y, y} : Finset E) = {v, y} by simp] at hc
    linarith [Finset.card_le_two (a := v) (b := y)]
  have hinj : Function.Injective (![v, y, z] : Fin 3 → E) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hind : AffineIndependent ℝ (![v, y, z] : Fin 3 → E) :=
    (A.indep ht).comp_embedding
      (⟨fun i ↦ ⟨![v, y, z] i, by fin_cases i <;> simp⟩,
        fun i j e ↦ hinj (congrArg Subtype.val e)⟩ : Fin 3 ↪ ({v, y, z} : Finset E))
  have h' := hind.eq_zero_of_sum_eq_zero (s := Finset.univ) (w := ![-s - t, s, t])
    (by simp [Fin.sum_univ_three]; ring) (by
      simp [Fin.sum_univ_three]; linear_combination (norm := module) h)
  exact ⟨h' 1 (Finset.mem_univ _), h' 2 (Finset.mem_univ _)⟩

/-- The two edges of a triangle at the vertex go to independent directions. -/
theorem linearIndependent {y z : E} (ht : ({v, y, z} : Finset E) ∈ A.faces)
    (hc : ({v, y, z} : Finset E).card = 3) : LinearIndependent ℝ ![P y - P v, P z - P v] := by
  rw [LinearIndependent.pair_iff]
  intro s t h
  obtain ⟨r, hr, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r * (|s| + |t|) ≤ 1 / 4 :=
    ⟨1 / (4 * (|s| + |t| + 1)), by positivity, by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [abs_nonneg s, abs_nonneg t]⟩
  have hs := abs_le.1 (show |r * s| ≤ 1 / 4 by
    rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg t])
  have ht' := abs_le.1 (show |r * t| ≤ 1 / 4 by
    rw [abs_mul, abs_of_pos hr]; nlinarith [abs_nonneg s])
  have h4 : |r * s + r * t| ≤ 1 / 4 := by
    rw [← mul_add, abs_mul, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left (abs_add_le s t) hr.le).trans hrs
  obtain ⟨hx, hPx⟩ := hP.apply_combo ht (s := 1 / 4) (t := 1 / 4) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨hy, hPy⟩ := hP.apply_combo ht (s := 1 / 4 + r * s) (t := 1 / 4 + r * t)
    (by linarith) (by linarith) (by linarith [abs_le.1 h4])
  have he := hP.injective _ ht (Finset.mem_insert_self _ _) _ ht (Finset.mem_insert_self _ _)
    _ hy _ hx (by rw [hPx, hPy]; linear_combination (norm := module) r • h)
  obtain ⟨h1, h2⟩ := combo_unique ht hc (s := r * s) (t := r * t)
    (by linear_combination (norm := module) he)
  exact ⟨(mul_eq_zero.1 h1).resolve_left hr.ne', (mul_eq_zero.1 h2).resolve_left hr.ne'⟩

variable {κ : Type} {a b : κ → Fin 3 → ℝ} {Q : Set (Fin 2 → ℝ)}
  (hfan : IsFan m (P v) a b Q)
include hfan

/-- A triangle at the vertex lies in a sheet. -/
theorem exists_inSheet [Finite κ] {y z : E} (ht : ({v, y, z} : Finset E) ∈ A.faces)
    (hc : ({v, y, z} : Finset E).card = 3) : ∃ k, InSheet P v a b Q k {v, y, z} := by
  obtain ⟨k, hy, hz⟩ := hfan.exists_sheet (hP.linearIndependent ht hc) fun s t hs ht' ↦ by
    have hlim : ∀ᶠ r in 𝓝[>] (0 : ℝ), r * (s + t) < 1 :=
      (((continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (by simp)).eventually
        (eventually_lt_nhds one_pos)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hlim, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    obtain ⟨hx, hPx⟩ := hP.apply_combo ht (s := r * s) (t := r * t) (by positivity)
      (by positivity) (by linarith)
    rw [show P v + r • (s • (P y - P v) + t • (P z - P v)) =
      P v + (r * s) • (P y - P v) + (r * t) • (P z - P v) by module, ← hPx]
    exact hP.mem _ ht (Finset.mem_insert_self _ _) _ hx
  refine ⟨k, fun u hu ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl
  · simpa using hfan.combo_mem hy hz le_rfl le_rfl
  · exact hy
  · exact hz

/-- A triangle lies in one sheet only. -/
theorem inSheet_unique {y z : E} (ht : ({v, y, z} : Finset E) ∈ A.faces)
    (hc : ({v, y, z} : Finset E).card = 3) {j k : κ} (hj : InSheet P v a b Q j {v, y, z})
    (hk : InSheet P v a b Q k {v, y, z}) : j = k :=
  hfan.sheet_unique (hj y (by simp)) (hj z (by simp)) (hk y (by simp)) (hk z (by simp))
    (hP.linearIndependent ht hc)

omit hfan in
/-- Two triangles on one edge are not on one side of it. -/
theorem not_sameSide {w y y' : E} (ht : ({v, w, y} : Finset E) ∈ A.faces)
    (hc : ({v, w, y} : Finset E).card = 3) (ht' : ({v, w, y'} : Finset E) ∈ A.faces)
    (hc' : ({v, w, y'} : Finset E).card = 3) (hne : y ≠ y') {s μ : ℝ} (hμ : 0 < μ)
    (he : P y' - P v = s • (P w - P v) + μ • (P y - P v)) : False := by
  set N := |s| + 1
  have hN : 0 < N + s := by linarith [neg_abs_le s]
  have hN' : 0 < N := by positivity
  obtain ⟨r, hr, hr1⟩ : ∃ r : ℝ, 0 < r ∧ r * (N + s + μ) < 1 ∧ r * (N + 1) < 1 := by
    refine ⟨1 / (2 * (N + |s| + μ + 1)), by positivity, ?_, ?_⟩ <;>
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)] <;> linarith [le_abs_self s, abs_nonneg s]
  obtain ⟨hx, hPx⟩ := hP.apply_combo ht (s := r * (N + s)) (t := r * μ) (by positivity)
    (by positivity) (by linarith)
  obtain ⟨hy, hPy⟩ := hP.apply_combo ht' (s := r * N) (t := r) (by positivity) hr.le (by linarith)
  have hxy := hP.injective _ ht (Finset.mem_insert_self _ _) _ ht' (Finset.mem_insert_self _ _)
    _ hx _ hy (by rw [hPx, hPy, he]; module)
  -- the common point is inside both triangles
  obtain ⟨u, hu, hxu⟩ := exists_face_mem_openFace A (A.convexHull_subset_space ht hx)
  have hut' : u ⊆ {v, w, y'} := face_subset_of_mem hu ht' hxu (hxy ▸ hy)
  have hut : u ⊆ {v, w, y} := face_subset_of_mem hu ht hxu hx
  have huvw : u ⊆ {v, w} := fun z hz ↦ by
    have h1 := hut hz
    have h2 := hut' hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl | rfl <;> simp_all
  obtain ⟨l, hl0, hl1, hle⟩ := Finset.mem_convexHull'.1
    (convexHull_mono (Finset.coe_subset.2 huvw) (openFace_subset_convexHull u hxu))
  have hvw : v ≠ w := fun e ↦ by
    subst e; simp at hc; linarith [Finset.card_le_two (a := v) (b := y)]
  rw [Finset.sum_pair hvw] at hl1 hle
  obtain ⟨-, h0⟩ := combo_unique ht hc (s := r * (N + s) - l w) (t := r * μ) (by
    rw [show l v = 1 - l w by linarith] at hle
    linear_combination (norm := module) -hle)
  exact (mul_pos hr hμ).ne' h0

/-- No three triangles on one edge lie in one sheet. -/
theorem not_three_inSheet {w : E} {y : Fin 3 → E} (hy : Function.Injective y)
    (ht : ∀ i, ({v, w, y i} : Finset E) ∈ A.faces)
    (hc : ∀ i, ({v, w, y i} : Finset E).card = 3) {k : κ}
    (hk : ∀ i, InSheet P v a b Q k {v, w, y i}) : False := by
  have key : ∀ i j, i ≠ j → ∃ s μ : ℝ, μ < 0 ∧
      P (y j) - P v = s • (P w - P v) + μ • (P (y i) - P v) := fun i j hij ↦ by
    obtain ⟨s, μ, he⟩ := hfan.exists_eq_combo (hk i w (by simp)) (hk i (y i) (by simp))
      (hk j (y j) (by simp)) (hP.linearIndependent (ht i) (hc i))
    refine ⟨s, μ, lt_of_not_ge fun h ↦ ?_, he⟩
    rcases h.lt_or_eq with h | h
    · exact hP.not_sameSide (ht i) (hc i) (ht j) (hc j) (hy.ne hij) h he
    · have := (LinearIndependent.pair_iff.1 (hP.linearIndependent (ht j) (hc j)) s (-1)
        (by rw [he, ← h]; module)).2
      norm_num at this
  obtain ⟨s, μ, hμ, he⟩ := key 0 1 (by decide)
  obtain ⟨s', μ', hμ', he'⟩ := key 0 2 (by decide)
  refine hP.not_sameSide (ht 1) (hc 1) (ht 2) (hc 2) (hy.ne (by decide))
    (div_pos_of_neg_of_neg hμ' hμ) (s := s' - μ' / μ * s) ?_
  rw [he', he]
  match_scalars <;> field_simp [hμ.ne] <;> ring

/-- Triangles in one corner lie in one sheet, if wherever two sheets share a direction a third
has it too. -/
theorem inSheet_of_sameCorner [Finite κ]
    (hthick : ∀ j k x, j ≠ k → x ∈ sheet Q (a j) (b j) → x ∈ sheet Q (a k) (b k) → x ≠ 0 →
      ∃ l d, l ≠ j ∧ l ≠ k ∧ x ∈ sheet Q (a l) (b l) ∧ d ∈ sheet Q (a l) (b l) ∧
        LinearIndependent ℝ ![x, d])
    {s t : Finset E} (hst : A.SameCorner v s t) (hs : s ∈ A.faces) (hsc : s.card = 3) (hvs : v ∈ s)
    {k : κ} (hk : InSheet P v a b Q k s) : InSheet P v a b Q k t := by
  suffices h : InSheet P v a b Q k t ∧ t ∈ A.faces ∧ t.card = 3 ∧ v ∈ t from h.1
  induction hst with
  | refl => exact ⟨hk, hs, hsc, hvs⟩
  | @tail p q _ hpq ih =>
    obtain ⟨hkp, hp, hpc, hvp⟩ := ih
    obtain ⟨-, hq, -, hqc, z, hpqz, hvz, hns⟩ := hpq
    have hz : {v, z} ⊆ p ∧ {v, z} ⊆ q :=
      ⟨hpqz ▸ Finset.inter_subset_left, hpqz ▸ Finset.inter_subset_right⟩
    have htri : ∀ u ∈ A.faces, u.card = 3 → {v, z} ⊆ u → ∃ y, u = {v, z, y} := fun u _ huc hsub ↦ by
      obtain ⟨y, hy⟩ := Finset.card_eq_one.1 (show (u \ {v, z}).card = 1 by
        rw [Finset.card_sdiff_of_subset hsub, huc, Finset.card_pair hvz])
      refine ⟨y, ?_⟩
      rw [← Finset.union_sdiff_of_subset hsub, hy]
      ext; simp
    obtain ⟨y₁, rfl⟩ := htri p hp hpc hz.1
    obtain ⟨y₂, rfl⟩ := htri q hq hqc hz.2
    obtain ⟨j, hj⟩ := hP.exists_inSheet hfan hq hqc
    refine ⟨?_, hq, hqc, Finset.mem_insert_self _ _⟩
    rcases eq_or_ne j k with rfl | hjk
    · exact hj
    have hz0 : P z - P v ≠ 0 := (hP.linearIndependent hp hpc).ne_zero 0
    obtain ⟨l, d, hlj, hlk, hzl, hdl, hzd⟩ :=
      hthick j k _ hjk (hj z (by simp)) (hkp z (by simp)) hz0
    -- the third sheet has a triangle on the edge
    exfalso
    have he : ({v, z} : Finset E) ∈ A.faces := A.down_closed hp hz.1 (by simp)
    obtain ⟨r, hev, hr0, hr1⟩ := ((hfan.eventually_mem l _ hzl _ hdl).and
      (Ioo_mem_nhdsGT one_pos)).exists
    set x := v + r • (z - v)
    have hx : x ∈ openFace ({v, z} : Finset E) := by
      refine ⟨fun u ↦ if u = v then 1 - r else r, fun u _ ↦ ?_, ?_, ?_⟩
      · dsimp only
        split_ifs <;> linarith
      · simp [Finset.sum_pair hvz, hvz.symm]
      · simp [Finset.sum_pair hvz, hvz.symm, x]
        module
    have hPx : P x = P v + r • (P z - P v) := by
      simpa [x] using (hP.apply_combo hp (s := r) (t := 0) hr0.le le_rfl (by linarith)).2
    set f : ℝ → Fin 3 → ℝ := fun η ↦ P v + r • ((1 - η) • (P z - P v) + η • d)
    have hlim : Tendsto f (𝓝[>] 0) (𝓝[m] P x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) _ _
        (by simp [f, hPx])).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with η hη
      exact hev _ _ (by linarith [hη.2]) hη.1.le (by linarith)
    obtain ⟨η, ⟨u, hu, hzu, y, hy, hyf⟩, hη0, hη1⟩ :=
      ((hlim.eventually (hP.cover z he x hx)).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    have hli : LinearIndependent ℝ ![P z - P v, P y - P v] := by
      rw [LinearIndependent.pair_iff] at hzd ⊢
      intro c c' h0
      obtain ⟨h1, h2⟩ := hzd (c + c' * r * (1 - η)) (c' * r * η) (by
        rw [← h0, hyf]; simp only [f]; module)
      have hc' : c' = 0 := by simpa [hr0.ne', hη0.ne'] using h2
      simpa [hc'] using h1
    have hyl : P y - P v ∈ sheet Q (a l) (b l) := by
      rw [hyf, show f η - P v = (r * (1 - η)) • (P z - P v) + (r * η) • d by
        simp only [f]; module]
      exact hfan.combo_mem hzl hdl (mul_nonneg hr0.le (by linarith)) (mul_nonneg hr0.le hη0.le)
    have hu2 : 2 ≤ u.card := Finset.card_pair hvz ▸ Finset.card_le_card hzu
    have hu3 : u.card = 3 := le_antisymm (hP.card_le u hu) (by
      by_contra hcon
      obtain rfl : {v, z} = u :=
        Finset.eq_of_subset_of_card_le hzu (by rw [Finset.card_pair hvz]; omega)
      obtain ⟨w, hw, hcc, rfl⟩ := hy
      rw [Finset.sum_pair hvz] at hcc
      simp only [Finset.sum_pair hvz] at hli hyf hyl
      set c := w v
      set c' := w z
      have hc0 : 0 < c := hw v (by simp)
      have hc'0 : 0 < c' := hw z (by simp)
      have hyy : P (c • v + c' • z) - P v = c' • (P z - P v) := by
        rw [show c • v + c' • z = v + c' • (z - v) + (0 : ℝ) • (y₁ - v) by
          rw [show c = 1 - c' by linarith]; module,
          (hP.apply_combo hp (s := c') (t := 0) hc'0.le le_rfl (by linarith)).2]
        module
      exact hc'0.ne' (neg_eq_zero.1
        (LinearIndependent.pair_iff.1 hli (-c') 1 (by rw [hyy]; module)).1))
    obtain ⟨y₃, rfl⟩ := htri u hu hu3 hzu
    obtain ⟨i, hi⟩ := hP.exists_inSheet hfan hu hu3
    have hyi : P y - P v ∈ sheet Q (a i) (b i) := by
      obtain ⟨c, hc0, hc1, rfl⟩ := Finset.mem_convexHull'.1 (openFace_subset_convexHull _ hy)
      have hvy : v ≠ y₃ := fun e ↦ by
        subst e
        rw [show ({v, z, v} : Finset E) = {v, z} by ext; simp; tauto,
          Finset.card_pair hvz] at hu3
        omega
      have hzy : z ≠ y₃ := fun e ↦ by
        subst e; simp [Finset.card_pair hvz] at hu3
      rw [Finset.sum_insert (by simp [hvz, hvy]), Finset.sum_pair hzy] at hc1 ⊢
      rw [show c v • v + (c z • z + c y₃ • y₃) = v + c z • (z - v) + c y₃ • (y₃ - v) by
        rw [show c v = 1 - c z - c y₃ by linarith]; module,
        (hP.apply_combo hu (hc0 z (by simp)) (hc0 y₃ (by simp))
          (by linarith [hc0 v (by simp)])).2,
        show P v + c z • (P z - P v) + c y₃ • (P y₃ - P v) - P v =
          c z • (P z - P v) + c y₃ • (P y₃ - P v) by module]
      exact hfan.combo_mem (hi z (by simp)) (hi y₃ (by simp)) (hc0 z (by simp)) (hc0 y₃ (by simp))
    obtain rfl := hfan.sheet_unique (hi z (by simp)) hyi hzl hyl hli
    -- so three triangles are on the edge
    refine hns ⟨hvz, ?_⟩
    have hsub : {{v, z, y₁}, {v, z, y₂}, {v, z, y₃}} ⊆
        {t | t ∈ A.faces ∧ t.card = 3 ∧ v ∈ t ∧ z ∈ t} := by
      rintro t (rfl | rfl | rfl)
      exacts [⟨hp, hpc, by simp, by simp⟩, ⟨hq, hqc, by simp, by simp⟩, ⟨hu, hu3, by simp, by simp⟩]
    have h12 : ({v, z, y₁} : Finset E) ≠ {v, z, y₂} := fun e ↦
      hjk (hP.inSheet_unique hfan hq hqc hj (e ▸ hkp))
    have h13 : ({v, z, y₁} : Finset E) ≠ {v, z, y₃} := fun e ↦
      hlk (hP.inSheet_unique hfan hu hu3 hi (e ▸ hkp))
    have h23 : ({v, z, y₂} : Finset E) ≠ {v, z, y₃} := fun e ↦
      hlj (hP.inSheet_unique hfan hu hu3 hi (e ▸ hj))
    refine le_trans (le_of_eq ?_) (Set.encard_le_encard hsub)
    rw [encard_insert_of_notMem (by simp [h12, h13]), encard_pair h23]
    norm_num

end IsStarChart

end Canon.ShadowRow

end
