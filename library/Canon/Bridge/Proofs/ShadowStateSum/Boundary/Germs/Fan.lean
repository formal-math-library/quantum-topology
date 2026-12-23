/-
The cones of directions of the models of a simple polyhedron at their points.
-/
import Canon.Lemmas.HandleCalculus.LineField.SideModel
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The fans of the models

The directions into a model from one of its points form a fan: finitely many plane cones in
different planes, a whole plane, three half planes on one line, or the six sectors on the four
rays to the corners of a tetrahedron.  Two directions with all their positive combinations in a
fan lie in one of its cones.

## Main definitions

* `Canon.ShadowRow.IsFan`: a fan is the set of directions into a set at a point;
* `Canon.ShadowRow.tripleDet`: the determinant of three vectors of space.

## Main results

* `Canon.ShadowRow.IsFan.exists_sheet`: two such directions lie in one cone;
* `Canon.ShadowRow.exists_fan`: the three fans of the models.
-/

open Set Filter Topology SpineModel
open HandleCalculus.LineField (mem_tripleLine_iff_of_norm_lt mem_vertexCone_iff_of_norm_lt)

noncomputable section

namespace Canon.ShadowRow

/-- The determinant of three vectors of space. -/
def tripleDet (x y z : Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of ![x, y, z])

theorem tripleDet_apply (x y z : Fin 3 → ℝ) : tripleDet x y z =
    x 0 * y 1 * z 2 - x 0 * y 2 * z 1 - x 1 * y 0 * z 2 + x 1 * y 2 * z 0 + x 2 * y 0 * z 1 -
      x 2 * y 1 * z 0 := by
  simp [tripleDet, Matrix.det_fin_three]

theorem tripleDet_smul (r s t : ℝ) (x y z : Fin 3 → ℝ) :
    tripleDet (r • x) (s • y) (t • z) = r * s * t * tripleDet x y z := by
  simp only [tripleDet_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Adding multiples of the first vector to the others keeps the determinant. -/
theorem tripleDet_add_smul (s t : ℝ) (x y z : Fin 3 → ℝ) :
    tripleDet x (y + s • x) (z + t • x) = tripleDet x y z := by
  simp only [tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The linear map of the plane with the given values on the two unit vectors. -/
def planeMap (a b : Fin 3 → ℝ) : (Fin 2 → ℝ) →ₗ[ℝ] Fin 3 → ℝ :=
  (LinearMap.proj 0).smulRight a + (LinearMap.proj 1).smulRight b

theorem planeMap_apply (a b : Fin 3 → ℝ) (x : Fin 2 → ℝ) :
    planeMap a b x = x 0 • a + x 1 • b := by
  simp [planeMap]

/-- The cone `Q` of the plane carried to space by the vectors `a` and `b`. -/
def sheet (Q : Set (Fin 2 → ℝ)) (a b : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  planeMap a b '' Q

/-- The half plane. -/
def halfQ : Set (Fin 2 → ℝ) := {x | 0 ≤ x 1}

/-- The quadrant. -/
def quadrantQ : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

theorem mem_sheet {Q : Set (Fin 2 → ℝ)} {a b d : Fin 3 → ℝ} :
    d ∈ sheet Q a b ↔ ∃ s t : ℝ, ![s, t] ∈ Q ∧ d = s • a + t • b := by
  refine ⟨fun ⟨x, hx, e⟩ ↦ ⟨x 0, x 1, ?_, by rw [← e, planeMap_apply]⟩,
    fun ⟨s, t, h, e⟩ ↦ ⟨![s, t], h, by rw [e, planeMap_apply]; simp⟩⟩
  convert hx using 1
  ext i; fin_cases i <;> rfl

/-- The sheets on the vectors `a` and `b` are the cones, in different planes, of the directions
into `m` at `p`. -/
structure IsFan (m : Set (Fin 3 → ℝ)) (p : Fin 3 → ℝ) {κ : Type} (a b : κ → Fin 3 → ℝ)
    (Q : Set (Fin 2 → ℝ)) : Prop where
  /-- The vectors of a sheet are independent. -/
  injective : ∀ k, Function.Injective (planeMap (a k) (b k))
  /-- The cone is closed. -/
  isClosed : IsClosed Q
  /-- It is a convex cone. -/
  combo : ∀ x ∈ Q, ∀ y ∈ Q, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s • x + t • y ∈ Q
  /-- Different sheets lie in different planes. -/
  plane : ∀ j k, LinearMap.range (planeMap (a j) (b j)) = LinearMap.range (planeMap (a k) (b k)) →
    j = k
  /-- Short steps in the direction of a point of the set go to the sheets. -/
  exists_mem : ∀ d, (∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • d ∈ m) → ∃ k, d ∈ sheet Q (a k) (b k)
  /-- Short triangles in a sheet are in the set. -/
  eventually_mem : ∀ k, ∀ d ∈ sheet Q (a k) (b k), ∀ d' ∈ sheet Q (a k) (b k),
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → p + r • (s • d + t • d') ∈ m

namespace IsFan

variable {m : Set (Fin 3 → ℝ)} {p x y z : Fin 3 → ℝ} {κ : Type} {a b : κ → Fin 3 → ℝ}
  {Q : Set (Fin 2 → ℝ)} (hfan : IsFan m p a b Q)
include hfan

theorem isClosed_sheet (k : κ) : IsClosed (sheet Q (a k) (b k)) :=
  (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (hfan.injective k))).isClosedMap _ hfan.isClosed

theorem combo_mem {k : κ} (hx : x ∈ sheet Q (a k) (b k)) (hy : y ∈ sheet Q (a k) (b k))
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : s • x + t • y ∈ sheet Q (a k) (b k) := by
  obtain ⟨u, hu, rfl⟩ := hx
  obtain ⟨v, hv, rfl⟩ := hy
  exact ⟨_, hfan.combo u hu v hv s t hs ht, by simp⟩

/-- Two independent vectors of a plane span it. -/
theorem range_eq_span {k : κ} (hx : x ∈ LinearMap.range (planeMap (a k) (b k)))
    (hy : y ∈ LinearMap.range (planeMap (a k) (b k))) (hxy : LinearIndependent ℝ ![x, y]) :
    LinearMap.range (planeMap (a k) (b k)) = Submodule.span ℝ (range ![x, y]) := by
  refine (Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 ?_) ?_).symm
  · rintro _ ⟨i, rfl⟩
    fin_cases i <;> assumption
  · rw [finrank_span_eq_card hxy, LinearMap.finrank_range_of_inj (hfan.injective k)]
    simp

/-- In a sheet a third vector is a combination of two independent ones. -/
theorem exists_eq_combo {k : κ} (hx : x ∈ sheet Q (a k) (b k)) (hy : y ∈ sheet Q (a k) (b k))
    (hz : z ∈ sheet Q (a k) (b k)) (hxy : LinearIndependent ℝ ![x, y]) :
    ∃ s t : ℝ, z = s • x + t • y := by
  have hr : ∀ {w}, w ∈ sheet Q (a k) (b k) → w ∈ LinearMap.range (planeMap (a k) (b k)) :=
    fun ⟨u, _, e⟩ ↦ ⟨u, e⟩
  have h := hfan.range_eq_span (hr hx) (hr hy) hxy ▸ hr hz
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty,
    Set.singleton_union, Submodule.mem_span_pair] at h
  obtain ⟨s, t, h⟩ := h
  exact ⟨s, t, h.symm⟩

/-- Two independent vectors lie together in one sheet at most. -/
theorem sheet_unique {j k : κ} (hxj : x ∈ sheet Q (a j) (b j)) (hyj : y ∈ sheet Q (a j) (b j))
    (hxk : x ∈ sheet Q (a k) (b k)) (hyk : y ∈ sheet Q (a k) (b k))
    (hxy : LinearIndependent ℝ ![x, y]) : j = k := by
  have hr : ∀ {i w}, w ∈ sheet Q (a i) (b i) → w ∈ LinearMap.range (planeMap (a i) (b i)) :=
    fun ⟨u, _, e⟩ ↦ ⟨u, e⟩
  exact hfan.plane j k ((hfan.range_eq_span (hr hxj) (hr hyj) hxy).trans
    (hfan.range_eq_span (hr hxk) (hr hyk) hxy).symm)

/-- Two independent directions all whose positive combinations go into the set lie in one
sheet. -/
theorem exists_sheet [Finite κ] (hxy : LinearIndependent ℝ ![x, y])
    (h : ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • (s • x + t • y) ∈ m) :
    ∃ k, x ∈ sheet Q (a k) (b k) ∧ y ∈ sheet Q (a k) (b k) := by
  classical
  set f : ℝ → Fin 3 → ℝ := fun s ↦ (1 - s) • x + s • y
  set A : κ → Set ℝ := fun k ↦ Icc 0 1 ∩ f ⁻¹' sheet Q (a k) (b k)
  have hcov : Icc (0 : ℝ) 1 ⊆ ⋃ k, A k := fun s hs ↦ by
    obtain ⟨k, hk⟩ := hfan.exists_mem _ (h (1 - s) s (by linarith [hs.2]) hs.1)
    exact mem_iUnion.2 ⟨k, hs, hk⟩
  -- a sheet meeting the segment twice has both ends in its plane
  have hspan : ∀ k, ∀ s ∈ A k, ∀ t ∈ A k, s ≠ t → x ∈ LinearMap.range (planeMap (a k) (b k)) ∧
      y ∈ LinearMap.range (planeMap (a k) (b k)) := by
    intro k s hs t ht hst
    obtain ⟨u, -, hu⟩ := hs.2
    obtain ⟨v, -, hv⟩ := ht.2
    have hne : t - s ≠ 0 := sub_ne_zero.2 hst.symm
    refine ⟨⟨(t / (t - s)) • u - (s / (t - s)) • v, ?_⟩,
      ⟨((1 - s) / (t - s)) • v - ((1 - t) / (t - s)) • u, ?_⟩⟩ <;>
    · simp only [map_sub, map_smul, hu, hv, f]
      match_scalars <;> field_simp <;> ring
  obtain ⟨k, hk⟩ : ∃ k, (A k).Infinite := by
    by_contra hcon
    simp only [not_exists, Set.not_infinite] at hcon
    exact Icc_infinite zero_lt_one ((finite_iUnion hcon).subset hcov)
  obtain ⟨s, hs, t, ht, hst⟩ := hk.nontrivial
  obtain ⟨hkx, hky⟩ := hspan k s hs t ht hst
  have hfew : ∀ j, j ≠ k → (A j).Subsingleton := fun j hj s' hs' t' ht' ↦ by
    by_contra hne
    obtain ⟨hjx, hjy⟩ := hspan j s' hs' t' ht' hne
    exact hj (hfan.plane j k ((hfan.range_eq_span hjx hjy hxy).trans
      (hfan.range_eq_span hkx hky hxy).symm))
  set F : Set ℝ := ⋃ j ∈ {j | j ≠ k}, A j
  have hF : F.Finite := (Set.toFinite _).biUnion fun j hj ↦ (hfew j hj).finite
  have hAc : IsClosed (A k) :=
    isClosed_Icc.inter ((hfan.isClosed_sheet k).preimage (by fun_prop))
  have hall : Icc (0 : ℝ) 1 ⊆ A k := by
    rw [← closure_Ioo zero_ne_one]
    refine closure_minimal ?_ hAc
    refine ((dense_univ.sdiff_finite hF).open_subset_closure_inter
      isOpen_Ioo).trans (closure_minimal ?_ hAc)
    rintro r ⟨hr, -, hrF⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov (Ioo_subset_Icc_self hr))
    rcases eq_or_ne j k with rfl | hjk
    · exact hj
    · exact absurd (mem_biUnion (show j ∈ {j | j ≠ k} from hjk) hj) hrF
  exact ⟨k, by simpa [f] using (hall (left_mem_Icc.2 zero_le_one)).2,
    by simpa [f] using (hall (right_mem_Icc.2 zero_le_one)).2⟩

end IsFan

theorem injective_planeMap {x y z : Fin 3 → ℝ} (h : tripleDet x y z ≠ 0) :
    Function.Injective (planeMap x y) := by
  refine LinearMap.ker_eq_bot.1 (LinearMap.ker_eq_bot'.2 fun u hu ↦ ?_)
  rw [planeMap_apply] at hu
  have h0 : ∀ v : Fin 3 → ℝ, u 0 * tripleDet x v z + u 1 * tripleDet y v z = 0 := fun v ↦ by
    have e : tripleDet (u 0 • x + u 1 • y) v z = 0 := by
      rw [hu]; simp [tripleDet_apply]
    rw [← e]
    simp only [tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h1 := h0 y
  have h2 := h0 x
  have hyy : tripleDet y y z = 0 := by simp only [tripleDet_apply]; ring
  have hxx : tripleDet x x z = 0 := by simp only [tripleDet_apply]; ring
  have hyx : tripleDet y x z = -tripleDet x y z := by simp only [tripleDet_apply]; ring
  rw [hyy, mul_zero, add_zero] at h1
  rw [hxx, hyx, mul_zero, zero_add] at h2
  ext i
  fin_cases i
  · exact (mul_eq_zero.1 h1).resolve_right h
  · exact (mul_eq_zero.1 h2).resolve_right (neg_ne_zero.2 h)

/-- A vector off a plane is not in it. -/
theorem notMem_range_planeMap {x y z : Fin 3 → ℝ} (h : tripleDet x y z ≠ 0) :
    z ∉ LinearMap.range (planeMap x y) := by
  rintro ⟨u, rfl⟩
  refine h ?_
  simp only [planeMap_apply, tripleDet_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- A model near the point, seen as closed sheets, has exactly the directions of those through
it. -/
theorem eventually_notMem {S : Set (Fin 3 → ℝ)} (hS : IsClosed S) {p : Fin 3 → ℝ} (hp : p ∉ S)
    (d : Fin 3 → ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • d ∉ S := by
  have h : Tendsto (fun r : ℝ ↦ p + r • d) (𝓝 0) (𝓝 p) := by
    simpa using (continuous_const.add (continuous_id.smul continuous_const)).tendsto
      (X := ℝ) (f := fun r : ℝ ↦ p + r • d) 0
  exact (h.eventually (hS.isOpen_compl.mem_nhds hp)).filter_mono nhdsWithin_le_nhds

/-- Short triangles at a point of norm less than one keep it so. -/
theorem eventually_norm_lt {p : Fin 3 → ℝ} (hp : ‖p‖ < 1) (d d' : Fin 3 → ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      ‖p + r • (s • d + t • d')‖ < 1 := by
  have h : Tendsto (fun r : ℝ ↦ ‖p‖ + r * (‖d‖ + ‖d'‖)) (𝓝 0) (𝓝 ‖p‖) := by
    simpa using (continuous_const.add (continuous_id.mul continuous_const)).tendsto
      (X := ℝ) (f := fun r : ℝ ↦ ‖p‖ + r * (‖d‖ + ‖d'‖)) 0
  filter_upwards [(h.eventually (eventually_lt_nhds hp)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r) s t hs ht hst
  refine lt_of_le_of_lt ((norm_add_le _ _).trans (add_le_add_right ?_ _)) hr
  rw [norm_smul, Real.norm_of_nonneg hr0.le]
  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) hr0.le
  rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg d) (by linarith))
    (mul_le_of_le_one_left (norm_nonneg d') (by linarith))

theorem eventually_norm_lt' {p : Fin 3 → ℝ} (hp : ‖p‖ < 1) (d : Fin 3 → ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ‖p + r • d‖ < 1 :=
  (eventually_norm_lt hp d d).mono fun r hr ↦ by simpa using hr 1 0 zero_le_one le_rfl (by norm_num)

/-- Coefficients at the corners that are nowhere negative and somewhere zero are determined. -/
theorem corner_coord_unique {f g : Fin 4 → ℝ} (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (hf0 : ∃ i, f i = 0) (hg0 : ∃ i, g i = 0)
    (h : ∑ i, f i • tetrahedronCorner i = ∑ i, g i • tetrahedronCorner i) : f = g := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [Fin.sum_univ_four, tetrahedronCorner] at h0 h1 h2
  have hd : ∀ i, f i - g i = f 0 - g 0 := by
    intro i; fin_cases i <;> simp <;> linarith
  funext i
  obtain ⟨j, hj⟩ := hf0
  obtain ⟨k, hk⟩ := hg0
  have := hd i; have := hd j; have := hd k
  have := hg j; have := hf k
  linarith

/-- If short steps from `p` in a direction stay in finitely many closed sets, one of these
contains `p` and such a step. -/
theorem exists_piece {ι : Type*} [Finite ι] {S : ι → Set (Fin 3 → ℝ)} (hS : ∀ i, IsClosed (S i))
    {p d : Fin 3 → ℝ} (h : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ i, p + r • d ∈ S i) :
    ∃ i, p ∈ S i ∧ ∃ r : ℝ, 0 < r ∧ p + r • d ∈ S i := by
  have hno : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, p ∉ S i → p + r • d ∉ S i :=
    eventually_all.2 fun i ↦ by
      by_cases hi : p ∈ S i
      · exact Eventually.of_forall fun _ h' ↦ absurd hi h'
      · exact (eventually_notMem (hS i) hi d).mono fun _ hr _ ↦ hr
  obtain ⟨r, ⟨i, hi⟩, hr, hr0⟩ := (h.and (hno.and self_mem_nhdsWithin)).exists
  exact ⟨i, by_contra fun hp ↦ hr i hp hi, r, hr0, hi⟩

/-- A positive number stays so under short moves bounded by given ones. -/
theorem eventually_nonneg {α : ℝ} (hα : 0 < α) (u v : ℝ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 → 0 ≤ α + r * (s * u + t * v) := by
  have h : Tendsto (fun r : ℝ ↦ α - r * (|u| + |v|)) (𝓝 0) (𝓝 α) := by
    simpa using (continuous_const.sub (continuous_id.mul continuous_const)).tendsto
      (X := ℝ) (f := fun r : ℝ ↦ α - r * (|u| + |v|)) 0
  filter_upwards [(h.eventually (eventually_gt_nhds hα)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with r hr (hr0 : 0 < r) s t hs ht hst
  have hu : -|u| ≤ s * u := by nlinarith [neg_abs_le u, abs_nonneg u]
  have hv : -|v| ≤ t * v := by nlinarith [neg_abs_le v, abs_nonneg v]
  nlinarith

/-- The cones of a fan. -/
theorem combo_cones : (∀ x ∈ halfQ, ∀ y ∈ halfQ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t →
      s • x + t • y ∈ halfQ) ∧
    ∀ x ∈ quadrantQ, ∀ y ∈ quadrantQ, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s • x + t • y ∈ quadrantQ := by
  refine ⟨fun x hx y hy s t hs ht ↦ ?_, fun x hx y hy s t hs ht ↦ ⟨?_, ?_⟩⟩ <;>
    simp only [halfQ, quadrantQ, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  · positivity
  all_goals
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    positivity

theorem isClosed_halfQ : IsClosed halfQ :=
  isClosed_le continuous_const (continuous_apply 1)

theorem isClosed_quadrantQ : IsClosed quadrantQ :=
  (isClosed_le continuous_const (continuous_apply 0)).inter
    (isClosed_le continuous_const (continuous_apply 1))

/-- A fan of one plane. -/
theorem isFan_plane {m : Set (Fin 3 → ℝ)} {p a b c : Fin 3 → ℝ} (h : tripleDet a b c ≠ 0)
    (hmem : ∀ d, (∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • d ∈ m) → ∃ s t : ℝ, d = s • a + t • b)
    (hev : ∀ u v u' v' : ℝ, ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t ≤ 1 →
      p + r • (s • (u • a + v • b) + t • (u' • a + v' • b)) ∈ m) :
    IsFan m p (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ where
  injective _ := injective_planeMap h
  isClosed := isClosed_univ
  combo := by simp
  plane j k _ := Subsingleton.elim j k
  exists_mem d hd := by
    obtain ⟨s, t, e⟩ := hmem d hd
    exact ⟨0, mem_sheet.2 ⟨s, t, mem_univ _, e⟩⟩
  eventually_mem k d hd d' hd' := by
    obtain ⟨u, v, -, rfl⟩ := mem_sheet.1 hd
    obtain ⟨u', v', -, rfl⟩ := mem_sheet.1 hd'
    exact hev u v u' v'

theorem eq_add_one_or : ∀ j k : Fin 3, j ≠ k → k = j + 1 ∨ j = k + 1 := by decide

/-- Three vectors with sum zero and a fourth off their plane give three half planes in different
planes on one line. -/
theorem line_sheets {a : Fin 3 → ℝ} {w : Fin 3 → Fin 3 → ℝ} (hD : tripleDet a (w 0) (w 1) ≠ 0)
    (hw : w 0 + w 1 + w 2 = 0) : (∀ k, tripleDet a (w k) (w (k + 1)) = tripleDet a (w 0) (w 1)) ∧
      (∀ k, Function.Injective (planeMap a (w k))) ∧
      ∀ j k, LinearMap.range (planeMap a (w j)) = LinearMap.range (planeMap a (w k)) → j = k := by
  have h2 : w 2 = -w 0 - w 1 := by linear_combination (norm := module) hw
  have hk : ∀ k, tripleDet a (w k) (w (k + 1)) = tripleDet a (w 0) (w 1) := fun k ↦ by
    fin_cases k <;> simp [h2, tripleDet_apply] <;> ring
  refine ⟨hk, fun k ↦ injective_planeMap (hk k ▸ hD), fun j k e ↦ ?_⟩
  by_contra hne
  have hmem : w k ∈ LinearMap.range (planeMap a (w j)) :=
    e ▸ ⟨![0, 1], by simp [planeMap_apply]⟩
  rcases eq_add_one_or j k hne with rfl | rfl
  · exact notMem_range_planeMap (hk j ▸ hD) hmem
  · refine notMem_range_planeMap (hk k ▸ hD) ?_
    exact e ▸ ⟨![0, 1], by simp [planeMap_apply]⟩

/-- The fans of the triple line. -/
theorem exists_fan_tripleLine {p : Fin 3 → ℝ} (hp : p ∈ tripleLine) (hp1 : ‖p‖ < 1) :
    (∃ a b, IsFan tripleLine p (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ) ∨
      ∃ a w, tripleDet a (w 0) (w 1) ≠ 0 ∧ w 0 + w 1 + w 2 = 0 ∧
        IsFan tripleLine p (fun _ : Fin 3 ↦ a) w halfQ := by
  obtain ⟨T, k, S, hS, rfl⟩ := (mem_tripleLine_iff_of_norm_lt hp1).1 hp
  set e : Fin 3 → ℝ := ![1, 0, 0]
  have hD : tripleDet e (wingEnd 0) (wingEnd 1) ≠ 0 := by simp [e, wingEnd, tripleDet_apply]
  have hsum : wingEnd 0 + wingEnd 1 + wingEnd 2 = 0 := by
    ext i; fin_cases i <;> simp [wingEnd]
  obtain ⟨hdet, hinj, hplane⟩ := line_sheets hD hsum
  have hin : ∀ {r : ℝ} {d : Fin 3 → ℝ} {j : Fin 3} {u v : ℝ}, 0 ≤ v →
      ‖T • e + S • wingEnd k + r • d‖ < 1 →
      T • e + S • wingEnd k + r • d = u • e + v • wingEnd j →
      T • e + S • wingEnd k + r • d ∈ tripleLine := fun {r d j u v} hv hn he ↦
    (mem_tripleLine_iff_of_norm_lt hn).2 ⟨u, j, v, hv, he⟩
  rcases hS.eq_or_lt with h0 | h0
  · subst h0
    refine .inr ⟨e, wingEnd, hD, hsum, hinj, isClosed_halfQ, combo_cones.1, hplane,
      fun d hd ↦ ?_, fun j d hd d' hd' ↦ ?_⟩
    · obtain ⟨r, ⟨hr, hn⟩, hr0⟩ := ((hd.and (eventually_norm_lt' hp1 d)).and
        self_mem_nhdsWithin).exists
      obtain ⟨u, j, v, hv, he⟩ := (mem_tripleLine_iff_of_norm_lt hn).1 hr
      refine ⟨j, mem_sheet.2 ⟨(u - T) / r, v / r,
        (show (0 : ℝ) ≤ v / r from div_nonneg hv (le_of_lt hr0)), ?_⟩⟩
      rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he]
      match_scalars <;> field_simp
      all_goals ring
    · obtain ⟨u, v, hv, rfl⟩ := mem_sheet.1 hd
      obtain ⟨u', v', hv', rfl⟩ := mem_sheet.1 hd'
      replace hv : (0 : ℝ) ≤ v := hv
      replace hv' : (0 : ℝ) ≤ v' := hv'
      filter_upwards [eventually_norm_lt hp1 (u • e + v • wingEnd j) (u' • e + v' • wingEnd j),
        self_mem_nhdsWithin] with r hn (hr0 : 0 < r) s t hs ht hst
      exact hin (show (0 : ℝ) ≤ r * (s * v + t * v') by positivity) (hn s t hs ht hst)
        (show _ = (T + r * (s * u + t * u')) • e + _ • wingEnd j by module)
  · refine .inl ⟨e, wingEnd k, isFan_plane (hdet k ▸ hD) (fun d hd ↦ ?_) fun u v u' v' ↦ ?_⟩
    · obtain ⟨j, hpj, r, hr0, hrj⟩ := exists_piece (S := fun j ↦ sheet halfQ e (wingEnd j))
        (fun j ↦ (LinearMap.isClosedEmbedding_of_injective
          (LinearMap.ker_eq_bot.2 (hinj j))).isClosedMap _ isClosed_halfQ)
        (p := T • e + S • wingEnd k) (d := d) (by
          filter_upwards [hd, eventually_norm_lt' hp1 d] with r hr hn
          obtain ⟨u, j, v, hv, he⟩ := (mem_tripleLine_iff_of_norm_lt hn).1 hr
          exact ⟨j, mem_sheet.2 ⟨u, v, hv, he⟩⟩)
      obtain ⟨u, v, hv, he⟩ := mem_sheet.1 hrj
      obtain rfl : j = k := by
        obtain ⟨u₀, v₀, -, he₀⟩ := mem_sheet.1 hpj
        by_contra hne
        have hk : wingEnd k ∈ LinearMap.range (planeMap e (wingEnd j)) := by
          refine ⟨![(u₀ - T) / S, v₀ / S], ?_⟩
          rw [planeMap_apply, ← inv_smul_smul₀ (ne_of_gt h0) (wingEnd k),
            eq_sub_of_add_eq' he₀]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
          match_scalars <;> field_simp
        rcases eq_add_one_or j k hne with rfl | rfl
        · exact notMem_range_planeMap (hdet j ▸ hD) hk
        · refine notMem_range_planeMap (z := wingEnd k) ?_ hk
          rw [show tripleDet e (wingEnd (k + 1)) (wingEnd k) =
            -tripleDet e (wingEnd k) (wingEnd (k + 1)) by simp only [tripleDet_apply]; ring,
            neg_ne_zero]
          exact hdet k ▸ hD
      refine ⟨(u - T) / r, (v - S) / r, ?_⟩
      rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he]
      match_scalars <;> field_simp
    · filter_upwards [eventually_norm_lt hp1 (u • e + v • wingEnd k) (u' • e + v' • wingEnd k),
        eventually_nonneg h0 v v'] with r hn hnn s t hs ht hst
      exact hin (hnn s t hs ht hst) (hn s t hs ht hst)
        (show _ = (T + r * (s * u + t * u')) • e + _ • wingEnd k by module)

/-- The pairs of corners. -/
abbrev CornerPair : Type :=
  {e : Fin 4 × Fin 4 // e.1 < e.2}

/-- The coefficient vector of two corners. -/
def pairCoeff (i j : Fin 4) (u v : ℝ) : Fin 4 → ℝ :=
  Pi.single i u + Pi.single j v

theorem sum_pairCoeff (i j : Fin 4) (u v : ℝ) :
    ∑ l, pairCoeff i j u v l • tetrahedronCorner l =
      u • tetrahedronCorner i + v • tetrahedronCorner j := by
  simp [pairCoeff, add_smul, Finset.sum_add_distrib, Pi.single_apply, ite_smul]

theorem exists_eq_pairCoeff {i j : Fin 4} {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∀ l, 0 ≤ pairCoeff i j u v l) ∧ ∃ l, pairCoeff i j u v l = 0 := by
  refine ⟨fun l ↦ ?_, ?_⟩
  · simp only [pairCoeff, Pi.add_apply, Pi.single_apply]
    split_ifs <;> positivity
  · obtain ⟨l, hli, hlj⟩ : ∃ l, l ≠ i ∧ l ≠ j := by revert i j; decide
    exact ⟨l, by simp [pairCoeff, hli, hlj]⟩

/-- A point of two sectors has equal coefficients in both. -/
theorem pairCoeff_eq {i j i' j' : Fin 4} {u v u' v' : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hu' : 0 ≤ u')
    (hv' : 0 ≤ v') (h : u • tetrahedronCorner i + v • tetrahedronCorner j =
      u' • tetrahedronCorner i' + v' • tetrahedronCorner j') :
    pairCoeff i j u v = pairCoeff i' j' u' v' :=
  corner_coord_unique (exists_eq_pairCoeff hu hv).1 (exists_eq_pairCoeff hu' hv').1
    (exists_eq_pairCoeff hu hv).2 (exists_eq_pairCoeff hu' hv').2
    (by rw [sum_pairCoeff, sum_pairCoeff, h])

theorem tripleDet_corners :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      tripleDet (tetrahedronCorner i) (tetrahedronCorner j) (tetrahedronCorner k) ≠ 0 := by
  intro i j k hij hik hjk
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | norm_num [tetrahedronCorner, tripleDet_apply, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]

/-- The sectors of two corners are closed, in planes of their own. -/
theorem corner_sheets :
    (∀ e : CornerPair, Function.Injective
      (planeMap (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2))) ∧
    (∀ e : CornerPair, IsClosed
      (sheet quadrantQ (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2))) ∧
    ∀ e f : CornerPair,
      LinearMap.range (planeMap (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2)) =
        LinearMap.range (planeMap (tetrahedronCorner f.1.1) (tetrahedronCorner f.1.2)) → e = f := by
  have hinj : ∀ e : CornerPair, Function.Injective
      (planeMap (tetrahedronCorner e.1.1) (tetrahedronCorner e.1.2)) := fun ⟨⟨i, j⟩, h⟩ ↦ by
    obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by clear h; revert i j; decide
    exact injective_planeMap (tripleDet_corners i j k (ne_of_lt h) hki.symm hkj.symm)
  refine ⟨hinj, fun e ↦ (LinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 (hinj e))).isClosedMap _ isClosed_quadrantQ, ?_⟩
  rintro ⟨⟨i, j⟩, hij⟩ ⟨⟨k, l⟩, hkl⟩ he
  by_contra hne
  rcases (show k ≠ i ∧ k ≠ j ∨ l ≠ i ∧ l ≠ j from by
    by_contra hcon
    simp only [not_or, not_and_or, not_not] at hcon
    refine hne (Subtype.ext (Prod.ext ?_ ?_)) <;> dsimp only <;>
      rcases hcon.1 with e | e <;> rcases hcon.2 with e' | e' <;> subst e <;> subst e' <;>
      first | rfl | exact absurd hkl (lt_irrefl _) | exact absurd hkl (lt_asymm hij)) with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact notMem_range_planeMap (tripleDet_corners i j k (ne_of_lt hij) h1.symm h2.symm)
      (he ▸ ⟨![1, 0], by simp [planeMap_apply]⟩)
  · exact notMem_range_planeMap (tripleDet_corners i j l (ne_of_lt hij) h1.symm h2.symm)
      (he ▸ ⟨![0, 1], by simp [planeMap_apply]⟩)

/-- A point of the vertex model near its centre, in an ordered sector. -/
theorem exists_ordered_sector {x : Fin 3 → ℝ} (hx : x ∈ vertexCone) (hx1 : ‖x‖ < 1) :
    ∃ (e : CornerPair) (u v : ℝ), 0 ≤ u ∧ 0 ≤ v ∧
      x = u • tetrahedronCorner e.1.1 + v • tetrahedronCorner e.1.2 := by
  obtain ⟨i, j, hij, u, v, hu, hv, he⟩ := (mem_vertexCone_iff_of_norm_lt hx1).1 hx
  rcases lt_or_gt_of_ne hij with h | h
  · exact ⟨⟨(i, j), h⟩, u, v, hu, hv, he⟩
  · exact ⟨⟨(j, i), h⟩, v, u, hv, hu, he.trans (add_comm _ _)⟩

/-- Two numbers from the coefficients of two distinct corners. -/
theorem pairCoeff_apply {i j : Fin 4} (hij : i ≠ j) (u v : ℝ) :
    pairCoeff i j u v i = u ∧ pairCoeff i j u v j = v := by
  simp [pairCoeff, hij, hij.symm]

/-- The wings at a point of the ray of a corner. -/
theorem exists_wings (i : Fin 4) : ∃ c : Fin 3 → Fin 4,
    (∀ k, c k ≠ i) ∧ (∀ j, j ≠ i → ∃ k, c k = j) ∧ c 0 ≠ c 1 ∧
      (∀ x : Fin 4 → Fin 3 → ℝ, x (c 0) + x (c 1) + x (c 2) + x i = ∑ l, x l) := by
  refine ⟨![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] i, ?_, ?_, ?_, fun x ↦ ?_⟩
  · revert i; decide
  · revert i; decide
  · revert i; decide
  · fin_cases i <;> simp [Fin.sum_univ_four] <;> abel

/-- The fans of the vertex model. -/
theorem exists_fan_vertexCone {p : Fin 3 → ℝ} (hp : p ∈ vertexCone) (hp1 : ‖p‖ < 1) :
    (∃ a b, IsFan vertexCone p (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ) ∨
      (∃ a w, tripleDet a (w 0) (w 1) ≠ 0 ∧ w 0 + w 1 + w 2 = 0 ∧
        IsFan vertexCone p (fun _ : Fin 3 ↦ a) w halfQ) ∨
      IsFan vertexCone p (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
        (fun e ↦ tetrahedronCorner e.1.2) quadrantQ := by
  obtain ⟨i, j, hij, A, B, hA, hB, rfl⟩ := (mem_vertexCone_iff_of_norm_lt hp1).1 hp
  obtain ⟨hinj, hclosed, hplane⟩ := corner_sheets
  set p := A • tetrahedronCorner i + B • tetrahedronCorner j with hp_def
  have hin : ∀ {x : Fin 3 → ℝ} {l l' : Fin 4} {u v : ℝ}, ‖x‖ < 1 → l ≠ l' → 0 ≤ u → 0 ≤ v →
      x = u • tetrahedronCorner l + v • tetrahedronCorner l' → x ∈ vertexCone :=
    fun hn hl hu hv he ↦ (mem_vertexCone_iff_of_norm_lt hn).2 ⟨_, _, hl, _, _, hu, hv, he⟩
  -- short steps use the sectors through the point
  have hstep : ∀ d, (∀ᶠ r in 𝓝[>] (0 : ℝ), p + r • d ∈ vertexCone) →
      ∃ (e : CornerPair) (r u v u₀ v₀ : ℝ), 0 < r ∧ 0 ≤ u ∧ 0 ≤ v ∧
        p + r • d = u • tetrahedronCorner e.1.1 + v • tetrahedronCorner e.1.2 ∧
        pairCoeff i j A B = pairCoeff e.1.1 e.1.2 u₀ v₀ := fun d hd ↦ by
    obtain ⟨e, hpe, r, hr0, hre⟩ := exists_piece hclosed (p := p) (d := d) (by
      filter_upwards [hd, eventually_norm_lt' hp1 d] with r hr hn
      obtain ⟨e, u, v, hu, hv, he⟩ := exists_ordered_sector hr hn
      exact ⟨e, mem_sheet.2 ⟨u, v, ⟨hu, hv⟩, he⟩⟩)
    obtain ⟨u, v, huv, he⟩ := mem_sheet.1 hre
    obtain ⟨u₀, v₀, huv₀, he₀⟩ := mem_sheet.1 hpe
    exact ⟨e, r, u, v, u₀, v₀, hr0, huv.1, huv.2, he, pairCoeff_eq hA hB huv₀.1 huv₀.2 he₀⟩
  rcases hA.lt_or_eq with hA0 | hA0 <;> rcases hB.lt_or_eq with hB0 | hB0
  · -- inside a sector
    obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by clear * -; revert i j; decide
    refine .inl ⟨tetrahedronCorner i, tetrahedronCorner j,
      isFan_plane (tripleDet_corners i j k hij hki.symm hkj.symm) (fun d hd ↦ ?_) ?_⟩
    · obtain ⟨e, r, u, v, u₀, v₀, hr0, hu, hv, he, heq⟩ := hstep d hd
      have hmem : ∀ l, l = i ∨ l = j → l = e.1.1 ∨ l = e.1.2 := fun l hl ↦ by
        by_contra hcon
        rw [not_or] at hcon
        have h := congrFun heq l
        have h' : pairCoeff e.1.1 e.1.2 u₀ v₀ l = 0 := by
          simp [pairCoeff, hcon.1, hcon.2]
        rw [h'] at h
        rcases hl with rfl | rfl
        · rw [(pairCoeff_apply hij A B).1] at h; linarith
        · rw [(pairCoeff_apply hij A B).2] at h; linarith
      obtain ⟨⟨l, l'⟩, hlt⟩ := e
      rcases hmem i (.inl rfl) with rfl | rfl <;> rcases hmem j (.inr rfl) with rfl | rfl
      · exact absurd rfl hij
      · refine ⟨(u - A) / r, (v - B) / r, ?_⟩
        rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he, hp_def]
        match_scalars <;> field_simp
      · refine ⟨(v - A) / r, (u - B) / r, ?_⟩
        rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he, hp_def]
        match_scalars <;> field_simp
      · exact absurd rfl hij
    · intro u v u' v'
      filter_upwards [eventually_norm_lt hp1 (u • tetrahedronCorner i + v • tetrahedronCorner j)
        (u' • tetrahedronCorner i + v' • tetrahedronCorner j), eventually_nonneg hA0 u u',
        eventually_nonneg hB0 v v'] with r hn hi hj s t hs ht hst
      exact hin (hn s t hs ht hst) hij (hi s t hs ht hst) (hj s t hs ht hst) (by module)
  rotate_right
  · -- at the centre
    refine .inr (.inr ⟨hinj, isClosed_quadrantQ, combo_cones.2, hplane, fun d hd ↦ ?_,
      fun e d hd d' hd' ↦ ?_⟩)
    · obtain ⟨e, r, u, v, -, -, hr0, hu, hv, he, -⟩ := hstep d hd
      refine ⟨e, mem_sheet.2 ⟨u / r, v / r, ⟨div_nonneg hu hr0.le, div_nonneg hv hr0.le⟩, ?_⟩⟩
      rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he, hp_def, ← hA0, ← hB0]
      match_scalars <;> field_simp <;> ring
    · obtain ⟨u, v, huv, rfl⟩ := mem_sheet.1 hd
      obtain ⟨u', v', huv', rfl⟩ := mem_sheet.1 hd'
      have := huv.1; have := huv.2; have := huv'.1; have := huv'.2
      filter_upwards [eventually_norm_lt hp1
        (u • tetrahedronCorner e.1.1 + v • tetrahedronCorner e.1.2)
        (u' • tetrahedronCorner e.1.1 + v' • tetrahedronCorner e.1.2),
        self_mem_nhdsWithin] with r hn (hr0 : 0 < r) s t hs ht hst
      refine hin (hn s t hs ht hst) (ne_of_lt e.2)
        (show (0 : ℝ) ≤ r * (s * u + t * u') by simp at this; positivity)
        (show (0 : ℝ) ≤ r * (s * v + t * v') by positivity) ?_
      rw [hp_def, ← hA0, ← hB0]
      module
  all_goals
    -- on the ray of one corner
    obtain ⟨a, α, hα, hpa, hcoef⟩ : ∃ a α, 0 < α ∧ p = α • tetrahedronCorner a ∧
        ∀ l, pairCoeff i j A B l = if l = a then α else 0 := by
      first
      | exact ⟨i, A, hA0, by simp [hp_def, ← hB0],
          fun l ↦ by simp [pairCoeff, ← hB0, Pi.single_apply]⟩
      | exact ⟨j, B, hB0, by simp [hp_def, ← hA0],
          fun l ↦ by simp [pairCoeff, ← hA0, Pi.single_apply]⟩
    obtain ⟨c, hca, hcsurj, hc01, hcsum⟩ := exists_wings a
    set w : Fin 3 → Fin 3 → ℝ :=
      fun k ↦ tetrahedronCorner (c k) + (1 / 3 : ℝ) • tetrahedronCorner a
    have hsum : w 0 + w 1 + w 2 = 0 := by
      have h0 : ∑ l, tetrahedronCorner l = 0 := by
        ext m; fin_cases m <;> simp [tetrahedronCorner, Fin.sum_univ_four]
      rw [← h0, ← hcsum tetrahedronCorner]
      simp only [w]
      module
    have hD : tripleDet (tetrahedronCorner a) (w 0) (w 1) ≠ 0 := by
      simp only [w, tripleDet_add_smul]
      exact tripleDet_corners a (c 0) (c 1) (hca 0).symm (hca 1).symm hc01
    obtain ⟨-, hwinj, hwplane⟩ := line_sheets hD hsum
    refine .inr (.inl ⟨tetrahedronCorner a, w, hD, hsum, hwinj, isClosed_halfQ, combo_cones.1,
      hwplane, fun d hd ↦ ?_, fun k d hd d' hd' ↦ ?_⟩)
    · obtain ⟨e, r, u, v, u₀, v₀, hr0, hu, hv, he, heq⟩ := hstep d hd
      obtain ⟨l, u', v', hla, hv', he'⟩ : ∃ (l : Fin 4) (u' v' : ℝ), l ≠ a ∧ 0 ≤ v' ∧
          p + r • d = u' • tetrahedronCorner a + v' • tetrahedronCorner l := by
        have h := congrFun heq a
        rw [hcoef, if_pos rfl] at h
        by_cases h1 : a = e.1.1
        · exact ⟨e.1.2, u, v, h1 ▸ (ne_of_lt e.2).symm, hv, h1 ▸ he⟩
        by_cases h2 : a = e.1.2
        · exact ⟨e.1.1, v, u, h2 ▸ ne_of_lt e.2, hu, h2 ▸ (he.trans (add_comm _ _))⟩
        simp [pairCoeff, h1, h2] at h
        linarith
      obtain ⟨k, rfl⟩ := hcsurj l hla
      refine ⟨k, mem_sheet.2 ⟨(u' - α) / r - v' / r / 3, v' / r,
        (show (0 : ℝ) ≤ v' / r from div_nonneg hv' hr0.le), ?_⟩⟩
      rw [← inv_smul_smul₀ (ne_of_gt hr0) d, eq_sub_of_add_eq' he', hpa]
      simp only [w]
      match_scalars <;> field_simp
      all_goals ring
    · obtain ⟨u, v, hv, rfl⟩ := mem_sheet.1 hd
      obtain ⟨u', v', hv', rfl⟩ := mem_sheet.1 hd'
      replace hv : (0 : ℝ) ≤ v := hv
      replace hv' : (0 : ℝ) ≤ v' := hv'
      filter_upwards [eventually_norm_lt hp1 (u • tetrahedronCorner a + v • w k)
        (u' • tetrahedronCorner a + v' • w k), eventually_nonneg hα (u + v / 3) (u' + v' / 3),
        self_mem_nhdsWithin] with r hn hnn (hr0 : 0 < r) s t hs ht hst
      refine hin (hn s t hs ht hst) (hca k).symm (hnn s t hs ht hst)
        (show (0 : ℝ) ≤ r * (s * v + t * v') by positivity) ?_
      rw [hpa]
      simp only [w]
      module

/-- The fan of a disc. -/
theorem exists_fan_disc {p : Fin 3 → ℝ} (hp : p ∈ disc) (hp1 : ‖p‖ < 1) :
    ∃ a b, IsFan disc p (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ := by
  refine ⟨![1, 0, 0], ![0, 1, 0], isFan_plane (c := ![0, 0, 1]) (by simp [tripleDet_apply])
    (fun d hd ↦ ?_) fun u v u' v' ↦ ?_⟩
  · obtain ⟨r, hr, hr0⟩ := (hd.and self_mem_nhdsWithin).exists
    refine ⟨d 0, d 1, ?_⟩
    have h2 : r * d 2 = 0 := by simpa [hp.1] using hr.1
    ext l
    fin_cases l <;> simp [(mul_eq_zero.1 h2).resolve_left (ne_of_gt hr0)]
  · filter_upwards [eventually_norm_lt hp1 (u • ![1, 0, 0] + v • ![0, 1, 0])
      (u' • ![1, 0, 0] + v' • ![0, 1, 0])] with r hn s t hs ht hst
    have h := hn s t hs ht hst
    exact ⟨by simp [hp.1], (norm_le_pi_norm _ 0).trans h.le, (norm_le_pi_norm _ 1).trans h.le⟩

/-- **The fans of the models.**  At a point of a model inside the unit ball the directions into it
make a plane, three half planes on one line, or the sectors of the vertex model. -/
theorem exists_fan {m : Set (Fin 3 → ℝ)}
    (hm : m ∈ ({disc, tripleLine, vertexCone} : Set (Set (Fin 3 → ℝ)))) {p : Fin 3 → ℝ}
    (hp : p ∈ m) (hp1 : ‖p‖ < 1) :
    (∃ a b, IsFan m p (fun _ : Fin 1 ↦ a) (fun _ ↦ b) univ) ∨
      (∃ a w, tripleDet a (w 0) (w 1) ≠ 0 ∧ w 0 + w 1 + w 2 = 0 ∧
        IsFan m p (fun _ : Fin 3 ↦ a) w halfQ) ∨
      IsFan m p (fun e : CornerPair ↦ tetrahedronCorner e.1.1)
        (fun e ↦ tetrahedronCorner e.1.2) quadrantQ := by
  rcases hm with rfl | rfl | rfl
  · exact .inl (exists_fan_disc hp hp1)
  · exact (exists_fan_tripleLine hp hp1).imp id .inl
  · exact exists_fan_vertexCone hp hp1

end Canon.ShadowRow

end
