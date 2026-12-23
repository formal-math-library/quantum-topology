import Canon.Lemmas.BordismPresentation.StringNet.Cells.Germ
import Canon.Lemmas.BordismPresentation.StringNet.Chain.Layout
import Canon.Lemmas.BordismPresentation.StringNet.Planar.SphereCells
import Canon.Lemmas.CombinatorialMap.MoveExamples
import Canon.Lemmas.StringNet.Walk

/-!
# The sphere cut along two opposite meridians

The meridians of the octahedral sphere through the two ends of the first axis cut it into two
halves.  With both poles as vertices they are two edges, with the northern pole alone one loop.

## Main definitions and results

* `BordismPresentation.StringNets.Octahedron.half`: the two halves as discs.
* `BordismPresentation.StringNets.Octahedron.loopCells`: the decomposition with one vertex.
* `BordismPresentation.StringNets.Octahedron.luneCells`: the decomposition with two vertices.
-/

namespace BordismPresentation.StringNets.Octahedron

open Set Filter Topology CombinatorialMapB
open _root_.BordismPresentation.StringNet
open scoped Manifold

/-- A piecewise-linear path run at another constant speed is one. -/
theorem isPLPath_affine {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {γ : ℝ → S} (hγ : IsPLPath γ) (a c : ℝ)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, a + c * t ∈ Icc (0 : ℝ) 1) : IsPLPath fun t => γ (a + c * t) := by
  let τ : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 := fun q => ⟨a + c * q.1, h _ q.2⟩
  have hτ : Continuous τ :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  refine ⟨hγ.1.comp hτ, fun e he q hq => ?_⟩
  refine PL.IsAffineSelectionAt.comp (κ := (Subtype.val : Icc (0 : ℝ) 1 → ℝ))
    (hγ.2 e he (τ q) hq) ?_ hτ.continuousAt
  exact PL.isAffineSelectionAt_of_eventually_eq_affine
    (AffineMap.const ℝ ℝ a + c • AffineMap.id ℝ ℝ) (Eventually.of_forall fun y => by simp [τ])

/-- The square laid on the diamond, its first corner on the right. -/
noncomputable def rightDiamond : ℂ →ᵃ[ℝ] ℂ :=
  (LinearMap.mulLeft ℝ Complex.I).toAffineMap.comp (diamondMap 1)

/-- The values of `rightDiamond`. -/
theorem rightDiamond_apply (z : ℂ) : rightDiamond z = ⟨1 - (z.re + z.im), z.re - z.im⟩ := by
  apply Complex.ext <;> simp [rightDiamond, diamondMap_apply]

/-- The laying keeps the orientation. -/
theorem det_rightDiamond_pos : 0 < LinearMap.det rightDiamond.linear := by
  rw [rightDiamond, AffineMap.comp_linear, LinearMap.det_comp]
  refine mul_pos ?_ (det_diamondMap_pos one_ne_zero)
  rw [LinearMap.toAffineMap_linear, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]

/-- The square is laid inside the diamond. -/
theorem size_rightDiamond_le {y : ℂ} (hy : y ∈ unitSquare) : size (rightDiamond y) ≤ 1 := by
  have h := size_diamondMap_le hy
  rw [diamondMap_apply, size] at h
  rw [rightDiamond_apply, size, add_comm]
  simpa [abs_sub_comm] using h

/-- The half of the sphere on one side of the two meridians. -/
noncomputable def half (b : Bool) : ℂ → Octahedron :=
  liftPoint (1, b) ∘ rightDiamond

/-- Each half is a disc in the sphere. -/
theorem isEmbeddedDisc_half (b : Bool) : IsEmbeddedDisc orientation univ (half b) :=
  isEmbeddedDisc_liftPoint _ _ det_rightDiamond_pos fun _ => size_rightDiamond_le

/-- The coordinates of a point of a half. -/
theorem half_val (b : Bool) {z : ℂ} (hz : z ∈ unitSquare) :
    (half b z).1 = ![sgn b * (z.re - z.im),
      sgn b * (1 - |1 - (z.re + z.im)| - |z.re - z.im|), 1 - (z.re + z.im)] := by
  show (liftPoint (1, b) (rightDiamond z)).1 = _
  rw [liftPoint_val _ (size_rightDiamond_le hz), rightDiamond_apply]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [lift]

/-- Inside the square a half is off the plane of the meridians, on its own side. -/
theorem half_side (b : Bool) {z : ℂ} (hz : z ∈ openUnitSquare) : 0 < sgn b * (half b z).1 1 := by
  obtain ⟨⟨h0, h1⟩, h2, h3⟩ := hz
  rw [half_val b ⟨⟨h0.le, h1.le⟩, h2.le, h3.le⟩]
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ← mul_assoc, sgn_mul_self, one_mul]
  rcases abs_cases (1 - (z.re + z.im)) with ⟨p, _⟩ | ⟨p, _⟩ <;>
    rcases abs_cases (z.re - z.im) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] <;> linarith

/-- The open halves cover what is off the plane of the meridians. -/
theorem exists_half_eq {b : Bool} {v : Octahedron} (hv : 0 < sgn b * v.1 1) :
    ∃ z ∈ openUnitSquare, half b z = v := by
  have hsum := v.2
  have h1 : |v.1 1| = sgn b * v.1 1 := by rw [← abs_of_pos hv, abs_mul, abs_sgn, one_mul]
  have hs := sgn_mul_self b
  have h0 : |sgn b * v.1 0| = |v.1 0| := by rw [abs_mul, abs_sgn, one_mul]
  have hlt : |sgn b * v.1 0| + |v.1 2| < 1 := by rw [h0]; linarith
  set x := sgn b * v.1 0 with hx
  have a1 := le_abs_self x
  have a2 := neg_abs_le x
  have a3 := le_abs_self (v.1 2)
  have a4 := neg_abs_le (v.1 2)
  set z : ℂ := ⟨(1 - v.1 2 + x) / 2, (1 - v.1 2 - x) / 2⟩ with hz
  have hzo : z ∈ openUnitSquare := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [hz] <;> linarith
  refine ⟨z, hzo, Subtype.ext ?_⟩
  rw [half_val b ⟨⟨hzo.1.1.le, hzo.1.2.le⟩, hzo.2.1.le, hzo.2.2.le⟩]
  have e1 : z.re - z.im = x := by simp only [hz]; ring
  have e2 : 1 - (z.re + z.im) = v.1 2 := by simp only [hz]; ring
  rw [e1, e2]
  refine funext (forall_cyclic 0 ?_ ?_ ?_)
  · simp only [Matrix.cons_val_zero, hx, ← mul_assoc, hs, one_mul]
  · simp only [zero_add, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [h0, show 1 - |v.1 2| - |v.1 0| = |v.1 1| by linarith, h1, ← mul_assoc, hs, one_mul]
  · simp

/-- The rim run backwards is its mirror image in the diagonal. -/
theorem rim_one_sub {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : rim (1 - t) = ⟨(rim t).im, (rim t).re⟩ := by
  obtain ⟨h0, h1⟩ := ht
  simp only [rim]
  split_ifs <;> apply Complex.ext <;> simp <;> linarith

/-- On the rim both halves run along the meridians, in opposite directions. -/
theorem half_rim_val (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (half b (rim t)).1 =
      ![sgn b * ((rim t).re - (rim t).im), 0, 1 - ((rim t).re + (rim t).im)] := by
  rw [half_val b (StringNets.rim_mem ht).1]
  have : 1 - |1 - ((rim t).re + (rim t).im)| - |(rim t).re - (rim t).im| = 0 := by
    obtain ⟨h0, h1⟩ := ht
    unfold rim
    split_ifs with h h' h'' <;> simp only
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  rw [this, mul_zero]

/-- The circle of the two meridians, from the northern pole. -/
noncomputable def circle (t : ℝ) : Octahedron :=
  half true (rim t)

/-- The rim of the second half is the circle run backwards. -/
theorem half_false_rim {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : half false (rim t) = circle (1 - t) := by
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine Subtype.ext ?_
  rw [circle, half_rim_val _ ht, half_rim_val _ ht', rim_one_sub ht]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [sgn, add_comm]

/-- The circle begins in the northern pole. -/
theorem circle_zero : circle 0 = north := by
  refine Subtype.ext ?_
  rw [circle, half_rim_val _ ⟨le_rfl, zero_le_one⟩, north_val, RimLoop.rim_zero]
  simp

/-- The circle ends in the northern pole. -/
theorem circle_one : circle 1 = north := by
  have h := half_false_rim (t := 0) ⟨le_rfl, zero_le_one⟩
  rw [sub_zero] at h
  rw [← h]
  refine Subtype.ext ?_
  rw [half_rim_val _ ⟨le_rfl, zero_le_one⟩, north_val, RimLoop.rim_zero]
  simp

/-- Half way the circle is in the southern pole. -/
theorem circle_half : circle (1 / 2) = south := by
  refine Subtype.ext ?_
  rw [circle, half_rim_val _ ⟨by norm_num, by norm_num⟩, south_eq]
  refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> norm_num [rim]

/-- The circle lies in the plane of the meridians. -/
theorem circle_val_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (circle t).1 1 = 0 := by
  rw [circle, half_rim_val _ ht]
  rfl

/-- The circle is run once. -/
theorem injOn_circle : InjOn circle (Ico 0 1) := fun _ hs _ ht h =>
  rim_injOn hs ht ((isEmbeddedDisc_half true).injOn (StringNets.rim_mem (Ico_subset_Icc_self hs)).1
    (StringNets.rim_mem (Ico_subset_Icc_self ht)).1 h)

/-- The circle covers the plane of the meridians. -/
theorem exists_circle_eq {v : Octahedron} (hv : v.1 1 = 0) : ∃ t ∈ Ico (0 : ℝ) 1, circle t = v := by
  have hsum := v.2
  rw [hv, abs_zero, add_zero] at hsum
  have a1 := le_abs_self (v.1 0)
  have a2 := neg_abs_le (v.1 0)
  have a3 := le_abs_self (v.1 2)
  have a4 := neg_abs_le (v.1 2)
  have hz : (⟨(1 - v.1 2 + v.1 0) / 2, (1 - v.1 2 - v.1 0) / 2⟩ : ℂ) ∈
      unitSquare \ openUnitSquare := by
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, fun ⟨⟨h0, h1⟩, h2, h3⟩ => ?_⟩
    iterate 4 (simp only; linarith)
    simp only at h0 h1 h2 h3
    rcases abs_cases (v.1 0) with ⟨p, _⟩ | ⟨p, _⟩ <;>
      rcases abs_cases (v.1 2) with ⟨q, _⟩ | ⟨q, _⟩ <;> rw [p, q] at hsum <;> linarith
  obtain ⟨t, ht, e⟩ := StringNets.exists_rim_eq hz
  refine ⟨t, ht, Subtype.ext ?_⟩
  rw [circle, half_rim_val _ (Ico_subset_Icc_self ht), e]
  refine funext (forall_cyclic 0 ?_ ?_ ?_)
  · simp [sgn]; ring
  · simp [hv]
  · simp; ring

/-- The circle is piecewise linear. -/
theorem isPLPath_circle : IsPLPath circle :=
  isPLPath_comp (isEmbeddedDisc_half true) RimLoop.isPLPath_rim
    fun _ ht => (StringNets.rim_mem ht).1

/-- Off the plane of the meridians there is no point of the circle. -/
theorem half_ne_circle (b : Bool) {z : ℂ} (hz : z ∈ openUnitSquare) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : half b z ≠ circle t := fun h => by
  have := half_side b hz
  rw [h, circle_val_one ht, mul_zero] at this
  exact lt_irrefl _ this

/-- The open halves do not meet. -/
theorem half_disjoint {b b' : Bool} (h : b ≠ b') {z z' : ℂ} (hz : z ∈ openUnitSquare)
    (hz' : z' ∈ openUnitSquare) : half b z ≠ half b' z' := fun e => by
  have h1 := half_side b hz
  have h2 := half_side b' hz'
  rw [e] at h1
  cases b <;> cases b' <;> simp [sgn] at h h1 h2 <;> linarith

/-- The two halves and the circle cover the sphere. -/
theorem exists_cell (v : Octahedron) : (∃ t ∈ Ico (0 : ℝ) 1, circle t = v) ∨
    ∃ f : Fin 2, ∃ z ∈ openUnitSquare, half (f = 0) z = v := by
  rcases lt_trichotomy (v.1 1) 0 with h | h | h
  · exact .inr ⟨1, exists_half_eq (b := decide ((1 : Fin 2) = 0)) (by simpa [sgn] using h)⟩
  · exact .inl (exists_circle_eq h)
  · exact .inr ⟨0, exists_half_eq (b := decide ((0 : Fin 2) = 0)) (by simpa [sgn] using h)⟩

/-- The first sides of the two faces of the loop. -/
def loopBase : {b : Fin 2 → Fin 2 // ∀ f, loopSphere.face (b f) = f} :=
  ⟨id, by decide⟩

/-- The sides of the faces of the loop. -/
theorem walk_loopBase (f : Fin 2) : _root_.StringNet.walk loopSphere (loopBase.1 f) = [f] := by
  fin_cases f
  all_goals
    rw [_root_.StringNet.walk_eq_iterate (n := 1) loopSphere one_pos (by decide) (by omega)]
    decide

/-- The time on the circle of a time on a dart of the loop. -/
def loopTime (d : Fin 2) (t : ℝ) : ℝ :=
  if d = 0 then t else 1 - t

/-- The times on the circle are those of a path. -/
theorem loopTime_mem (d : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    loopTime d t ∈ Icc (0 : ℝ) 1 := by
  unfold loopTime
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

/-- Inside a dart of the loop the circle is away from its ends. -/
theorem loopTime_mem_Ioo (d : Fin 2) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    loopTime d t ∈ Ioo (0 : ℝ) 1 := by
  unfold loopTime
  split_ifs <;> constructor <;> linarith [ht.1, ht.2]

/-- **The sphere cut along a circle** with one vertex. -/
noncomputable def loopCells : CellDecomposition orientation loopSphere loopBase where
  point _ := north
  arc d t := circle (loopTime d t)
  cell f := half (f = 0)
  point_injective _ _ _ := Subsingleton.elim _ _
  isPLPath d := by
    by_cases hd : d = 0
    · simpa [loopTime, hd] using isPLPath_circle
    · simpa [loopTime, hd] using isPLPath_reverse isPLPath_circle
  arc_flip d t _ := by
    have h0 : loopSphere.flip (0 : Fin 2) = 1 := rfl
    have h1 : loopSphere.flip (1 : Fin 2) = 0 := rfl
    fin_cases d <;> simp [loopTime, h0, h1]
  arc_zero d := by
    by_cases hd : d = 0 <;> simp [loopTime, hd, circle_zero, circle_one]
  arc_injOn d s hs t ht h := by
    have := injOn_circle (Ioo_subset_Ico_self (loopTime_mem_Ioo d hs))
      (Ioo_subset_Ico_self (loopTime_mem_Ioo d ht)) h
    unfold loopTime at this
    split_ifs at this <;> linarith
  arc_notMem d t ht := by
    rintro ⟨_, h⟩
    have h' := loopTime_mem_Ioo d ht
    exact h'.1.ne (injOn_circle ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self h') (circle_zero.trans h))
  arc_disjoint d d' h := absurd (Subsingleton.elim _ _) h
  isPLMap_cell f := (isEmbeddedDisc_half _).isPLMap
  cell_injOn f := (isEmbeddedDisc_half _).injOn.mono fun _ (hz : _ ∈ openUnitSquare) =>
    (⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩ : _ ∈ unitSquare)
  cell_positive f := (isEmbeddedDisc_half _).positive
  cell_rim f := by
    rw [walk_loopBase]
    rintro ⟨j, hj⟩ t ht
    obtain rfl : j = 0 := by simpa using hj
    simp only [List.length_cons, List.length_nil, List.get_eq_getElem]
    fin_cases f
    · norm_num [loopTime, circle]
    · norm_num [loopTime, half_false_rim ht]
  cell_notMem f z hz := by
    rintro (⟨i, hi⟩ | h)
    · exact half_ne_circle _ hz ⟨le_rfl, zero_le_one⟩ (hi.symm.trans circle_zero.symm)
    · obtain ⟨d, t, ht, hd⟩ := mem_iUnion.1 h
      exact half_ne_circle _ hz (loopTime_mem d ht) hd.symm
  cell_disjoint f f' h z hz z' hz' := by
    refine half_disjoint (fun e => h ?_) hz hz'
    revert f f'
    decide
  cover v := by
    rcases exists_cell v with ⟨t, ht, h⟩ | ⟨f, z, hz, h⟩
    · exact .inl (.inr (mem_iUnion.2 ⟨0, t, Ico_subset_Icc_self ht, h⟩))
    · exact .inr (mem_iUnion.2 ⟨f, z, hz, h⟩)

/-- The first sides of the two faces: the darts that run south. -/
def luneBase : {b : Fin 2 → Fin 4 // ∀ f, bigonSphere.face (b f) = f} :=
  ⟨![0, 1], by decide⟩

/-- The sides of the two faces. -/
theorem walk_luneBase (f : Fin 2) :
    _root_.StringNet.walk bigonSphere (luneBase.1 f) = ![[0, 3], [1, 2]] f := by
  fin_cases f
  all_goals
    rw [_root_.StringNet.walk_eq_iterate (n := 2) bigonSphere two_pos (by decide) (by decide)]
    decide

/-- The time on the circle of a time on a dart of the two edges. -/
noncomputable def luneTime (d : Fin 4) (t : ℝ) : ℝ :=
  (![0, 1, 1 / 2, 1 / 2] : Fin 4 → ℝ) d + (![1 / 2, -1 / 2, -1 / 2, 1 / 2] : Fin 4 → ℝ) d * t

/-- The times on the circle of the two edges are those of a path. -/
theorem luneTime_mem (d : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    luneTime d t ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  fin_cases d <;> simp only [luneTime] <;> constructor <;> simp <;> linarith

/-- Each edge takes one half of the circle. -/
theorem luneTime_mem_Ioo (d : Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    luneTime d t ∈ if bigonSphere.edge d = 0 then Ioo (0 : ℝ) (1 / 2) else Ioo (1 / 2 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  have he : bigonSphere.edge = ![0, 1, 0, 1] := rfl
  fin_cases d <;> simp [luneTime, he] <;> constructor <;> linarith

/-- Inside the two edges the circle is away from its ends. -/
theorem luneTime_mem_Ioo' (d : Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    luneTime d t ∈ Ioo (0 : ℝ) 1 := by
  have h := luneTime_mem_Ioo d ht
  split_ifs at h
  exacts [⟨h.1, h.2.trans (by norm_num)⟩, ⟨lt_trans (by norm_num) h.1, h.2⟩]

/-- **The sphere cut along two meridians** from pole to pole. -/
noncomputable def luneCells : CellDecomposition orientation bigonSphere luneBase where
  point := ![north, south]
  arc d t := circle (luneTime d t)
  cell f := half (f = 0)
  point_injective i j h := by
    fin_cases i <;> fin_cases j <;> simp [north_ne_south, north_ne_south.symm] at h ⊢
  isPLPath d := isPLPath_affine isPLPath_circle _ _ fun _ => luneTime_mem d
  arc_flip d t _ := by
    have hf : bigonSphere.flip d = (![2, 3, 0, 1] : Fin 4 → Fin 4) d := rfl
    rw [hf]
    congr 1
    fin_cases d <;> simp [luneTime] <;> ring
  arc_zero d := by
    have hv : bigonSphere.vert d = (![0, 0, 1, 1] : Fin 4 → Fin 2) d := rfl
    rw [hv]
    fin_cases d <;> simp [luneTime, circle_zero, circle_one, ← circle_half]
  arc_injOn d s hs t ht h := by
    have := injOn_circle (Ioo_subset_Ico_self (luneTime_mem_Ioo' d hs))
      (Ioo_subset_Ico_self (luneTime_mem_Ioo' d ht)) h
    fin_cases d <;> simp [luneTime] at this <;> linarith
  arc_notMem d t ht := by
    rintro ⟨i, h⟩
    have h0 := luneTime_mem_Ioo d ht
    have h1 := luneTime_mem_Ioo' d ht
    fin_cases i
    · exact h1.1.ne (injOn_circle ⟨le_rfl, one_pos⟩ (Ioo_subset_Ico_self h1) (circle_zero.trans h))
    · have := injOn_circle ⟨by norm_num, by norm_num⟩ (Ioo_subset_Ico_self h1) (circle_half.trans h)
      rw [← this] at h0
      split_ifs at h0
      exacts [lt_irrefl _ h0.2, lt_irrefl _ h0.1]
  arc_disjoint d d' h t ht t' ht' e := by
    have := injOn_circle (Ioo_subset_Ico_self (luneTime_mem_Ioo' d ht))
      (Ioo_subset_Ico_self (luneTime_mem_Ioo' d' ht')) e
    have h0 := luneTime_mem_Ioo d ht
    have h1 := luneTime_mem_Ioo d' ht'
    rw [← this] at h1
    split_ifs at h0 h1 with p q q
    exacts [h (p.trans q.symm), lt_asymm h0.2 h1.1, lt_asymm h1.2 h0.1, h (by omega)]
  isPLMap_cell f := (isEmbeddedDisc_half _).isPLMap
  cell_injOn f := (isEmbeddedDisc_half _).injOn.mono fun _ (hz : _ ∈ openUnitSquare) =>
    (⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩ : _ ∈ unitSquare)
  cell_positive f := (isEmbeddedDisc_half _).positive
  cell_rim f := by
    rw [walk_luneBase]
    fin_cases f
    · rintro ⟨j, hj⟩ t ht
      have : j < 2 := hj
      interval_cases j <;> simp [luneTime, circle] <;> congr 2 <;> ring
    · rintro ⟨j, hj⟩ t ht
      have : j < 2 := hj
      have h2 : ((j : ℝ) + t) / 2 ∈ Icc (0 : ℝ) 1 := by
        have : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 this
        exact ⟨by linarith [ht.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)], by linarith [ht.2]⟩
      interval_cases j <;> simp [luneTime] at h2 ⊢ <;> rw [half_false_rim h2] <;> congr 1 <;> ring
  cell_notMem f z hz := by
    rintro (⟨i, hi⟩ | h)
    · fin_cases i
      · exact half_ne_circle _ hz ⟨le_rfl, zero_le_one⟩ (hi.symm.trans circle_zero.symm)
      · exact half_ne_circle _ hz ⟨by norm_num, by norm_num⟩ (hi.symm.trans circle_half.symm)
    · obtain ⟨d, t, ht, hd⟩ := mem_iUnion.1 h
      exact half_ne_circle _ hz (luneTime_mem d ht) hd.symm
  cell_disjoint f f' h z hz z' hz' := by
    refine half_disjoint (fun e => h ?_) hz hz'
    revert f f'
    decide
  cover v := by
    rcases exists_cell v with ⟨t, ht, h⟩ | ⟨f, z, hz, h⟩
    · refine .inl (.inr (mem_iUnion.2 ?_))
      rcases le_total t (1 / 2) with h' | h'
      · exact ⟨0, 2 * t, ⟨by linarith [ht.1], by linarith⟩,
          (congrArg circle (by simp [luneTime])).trans h⟩
      · refine ⟨3, 2 * t - 1, ⟨by linarith, by linarith [ht.2]⟩, ?_⟩
        rw [← h]
        refine congrArg circle ?_
        simp [luneTime]
        ring
    · exact .inr (mem_iUnion.2 ⟨f, z, hz, h⟩)

/-- The loop begins, in both directions, with an edge from pole to pole. -/
theorem loopCells_arc (x : Fin 2) : ∃ φ : ℝ → ℝ, φ 0 = 0 ∧ StrictMonoOn φ (Icc 0 1) ∧
    ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      loopCells.arc x (φ t) = luneCells.arc ((![0, 1] : Fin 2 → Fin 4) x) t := by
  refine ⟨fun t => t / 2, zero_div _, fun s _ t _ h => ?_, by fun_prop, fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun t _ => congrArg circle ?_⟩
  · simp only; linarith
  · fin_cases x <;> simp [loopTime, luneTime] <;> ring

/-- The first half of the circle is the meridian in front. -/
theorem circle_val {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 2) :
    (circle s).1 = ![1 - |1 - 4 * s|, 0, 1 - 4 * s] := by
  rw [circle, half_rim_val _ ⟨h0, by linarith⟩, rim]
  by_cases h : s ≤ 1 / 4
  · simp only [if_pos h, abs_of_nonneg (show 0 ≤ 1 - 4 * s by linarith)]
    refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [sgn]
  · simp only [if_neg h, if_pos h1, abs_of_neg (show 1 - 4 * s < 0 by linarith)]
    refine funext (forall_cyclic 0 ?_ ?_ ?_) <;> simp [sgn]

/-- The one meridian is one of the two. -/
theorem meridianCells_arc (x : Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    meridianCells.arc x t = luneCells.arc ((![0, 2] : Fin 2 → Fin 4) x) t := by
  refine Subtype.ext ((meridianArc_val x ht).trans ?_)
  have h : luneTime ((![0, 2] : Fin 2 → Fin 4) x) t = (1 - meridianTime x t) / 2 := by
    fin_cases x <;> simp [luneTime, meridianTime] <;> ring
  have hm := meridianTime_mem x ht
  rw [show luneCells.arc ((![0, 2] : Fin 2 → Fin 4) x) t = circle _ from rfl, h,
    circle_val (by linarith [hm.2]) (by linarith [hm.1])]
  ring_nf

/-- The two meridians are the edges of a decomposition with any first sides. -/
theorem exists_luneCells (base : {b : Fin 2 → Fin 4 // ∀ f, bigonSphere.face (b f) = f}) :
    ∃ Δ : CellDecomposition orientation bigonSphere base, ∀ x, ∀ t ∈ Icc (0 : ℝ) 1,
      meridianCells.arc x t = Δ.arc ((![0, 2] : Fin 2 → Fin 4) x) t := by
  obtain ⟨L, hL⟩ := exists_layout_of_decomposition luneCells
  obtain ⟨Δ, hΔ⟩ := L.exists_decomposition base
  exact ⟨Δ, fun x t ht => (meridianCells_arc x ht).trans ((hΔ _ t ht).trans (hL _ t ht)).symm⟩

/-- Erasing one of two edges between two vertices of the sphere leaves a segment. -/
theorem bigonSphere_isEdgeErasure_meridianMap :
    bigonSphere.IsEdgeErasure meridianMap ![0, 2] 3 :=
  IsEdgeErasure.of_checks _ _ _ _ 2 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide)

end BordismPresentation.StringNets.Octahedron
