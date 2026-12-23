/-
The grid circles on the torus of two angles and the open squares that they cut out.
-/
import Canon.Lemmas.HeegaardFloer.CurveFamily
import Canon.Lemmas.RiemannSurface.AngleTorusSurface
import Canon.Manifold3.PointedHeegaardDiagram

/-!
# Grid circles on the torus of two angles

For a grid number `n` the point of grid coordinates `(x, y)` of the torus of two angles has the
angles `2π x / n` and `2π y / n`.  The horizontal circles are the lines of integral second
coordinate and the vertical circles those of integral first coordinate.  They cut the torus into
`n²` open squares, and these are its regions.

## Main results

* `FloerAnalysis.Grid.isCurveFamily_horizontal`, `FloerAnalysis.Grid.isCurveFamily_vertical`,
  `FloerAnalysis.Grid.crosses_horizontal_vertical`: two crossing families of smooth circles.
* `FloerAnalysis.Grid.connectedComponentIn_eq_openSquare`: the regions are the open squares.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open scoped Manifold ContDiff Real Topology

variable {n : ℕ}

/-- The point of the circle of grid coordinate `x`. -/
def gridAngle (n : ℕ) (x : ℝ) : Circle :=
  Circle.exp (2 * π * x / n)

/-- The point of the torus of grid coordinates `(x, y)`. -/
def gridPoint (n : ℕ) (x : ℝ × ℝ) : AngleTorus :=
  AngleTorus.mk (gridAngle n x.1) (gridAngle n x.2)

/-- The horizontal grid circle of height `j`. -/
def horizontal (n : ℕ) (j : Fin n) (u : Circle) : AngleTorus :=
  AngleTorus.mk u (gridAngle n j)

/-- The vertical grid circle of abscissa `i`. -/
def vertical (n : ℕ) (i : Fin n) (u : Circle) : AngleTorus :=
  AngleTorus.mk (gridAngle n i) u

/-- The open square of column `i` and row `j`. -/
def openSquare (n : ℕ) (i j : Fin n) : Set AngleTorus :=
  gridPoint n '' (Ioo (i : ℝ) (i + 1) ×ˢ Ioo (j : ℝ) (j + 1))

/-- Two grid coordinates give the same point of the circle exactly when they differ by a
multiple of the grid number. -/
theorem gridAngle_eq_iff (hn : n ≠ 0) {x y : ℝ} :
    gridAngle n x = gridAngle n y ↔ ∃ m : ℤ, x = y + m * n := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  rw [gridAngle, gridAngle, Circle.exp_eq_exp]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · field_simp at h
    linarith
  · rw [h]
    field_simp

/-- On one period the grid coordinate is determined by the point of the circle. -/
theorem gridAngle_injOn : Set.InjOn (gridAngle n) (Ico 0 n) := by
  intro x hx y hy h
  rcases eq_or_ne n 0 with rfl | hn
  · simp at hx
  obtain ⟨m, hm⟩ := (gridAngle_eq_iff hn).1 h
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  have h1 : (m : ℝ) < 1 := by nlinarith [hx.2, hy.1]
  have h2 : (-1 : ℝ) < m := by nlinarith [hx.1, hy.2]
  have : m = 0 := by
    have h1' : m < 1 := by exact_mod_cast h1
    have h2' : -1 < m := by exact_mod_cast h2
    omega
  simpa [this] using hm

/-- The integral coordinates of one period give distinct points. -/
theorem gridAngle_natCast_injective :
    Function.Injective fun i : Fin n => gridAngle n (i : ℝ) := by
  intro i j h
  have := gridAngle_injOn (n := n) ⟨Nat.cast_nonneg _, Nat.cast_lt.2 i.2⟩
    ⟨Nat.cast_nonneg _, Nat.cast_lt.2 j.2⟩ h
  exact Fin.ext (by exact_mod_cast this)

/-- Every point of the circle has a grid coordinate in one period. -/
theorem exists_gridAngle_eq (hn : n ≠ 0) (u : Circle) : ∃ x ∈ Ico (0 : ℝ) n, gridAngle n x = u := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have hpos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
  refine ⟨toIcoMod hpos 0 (θ * n / (2 * π)), by simpa using toIcoMod_mem_Ico hpos 0 _, ?_⟩
  have h : gridAngle n (θ * n / (2 * π)) = Circle.exp θ := by
    rw [gridAngle]
    congr 1
    field_simp
  rw [← h, gridAngle_eq_iff hn]
  refine ⟨-toIcoDiv hpos 0 (θ * n / (2 * π)), ?_⟩
  have := toIcoMod_add_toIcoDiv_zsmul hpos 0 (θ * n / (2 * π))
  rw [zsmul_eq_mul] at this
  push_cast
  linarith

/-- The grid coordinate map of the circle is continuous. -/
theorem continuous_gridAngle : Continuous (gridAngle n) := by
  unfold gridAngle
  fun_prop

/-- The grid coordinate map of the circle is open. -/
theorem isOpenMap_gridAngle (hn : n ≠ 0) : IsOpenMap (gridAngle n) := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  have h : gridAngle n = Circle.exp ∘ Homeomorph.mulLeft₀ (2 * π / n)
      (div_ne_zero (by positivity) hn') := by
    funext x
    simp [gridAngle, mul_div_right_comm]
  rw [h]
  exact Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp (Homeomorph.isOpenMap _)

/-- The grid coordinate map of the torus is continuous. -/
theorem continuous_gridPoint : Continuous (gridPoint n) :=
  AngleTorus.continuous_mk (continuous_gridAngle.comp continuous_fst)
    (continuous_gridAngle.comp continuous_snd)

/-- The grid coordinate map of the torus is open. -/
theorem isOpenMap_gridPoint (hn : n ≠ 0) : IsOpenMap (gridPoint n) :=
  (isOpenMap_gridAngle hn).prodMap (isOpenMap_gridAngle hn)

/-- On one period the grid coordinates are determined by the point of the torus. -/
theorem gridPoint_injOn : Set.InjOn (gridPoint n) (Ico 0 (n : ℝ) ×ˢ Ico 0 (n : ℝ)) :=
  fun _ hx _ hy h => Prod.ext (gridAngle_injOn hx.1 hy.1 (congrArg Prod.fst h))
    (gridAngle_injOn hx.2 hy.2 (congrArg Prod.snd h))

/-- A point is on a horizontal circle exactly when its second angle is that of the circle. -/
theorem mem_range_horizontal {j : Fin n} {p : AngleTorus} :
    p ∈ range (horizontal n j) ↔ p.2 = gridAngle n j :=
  ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨p.1, Prod.ext rfl h.symm⟩⟩

/-- A point is on a vertical circle exactly when its first angle is that of the circle. -/
theorem mem_range_vertical {i : Fin n} {p : AngleTorus} :
    p ∈ range (vertical n i) ↔ p.1 = gridAngle n i :=
  ⟨by rintro ⟨u, rfl⟩; rfl, fun h => ⟨p.2, Prod.ext h.symm rfl⟩⟩

/-- Distinct horizontal circles are disjoint. -/
theorem pairwise_disjoint_horizontal :
    Pairwise (Function.onFun Disjoint (range ∘ horizontal n)) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ hp hp' => hne (gridAngle_natCast_injective
    ((mem_range_horizontal.1 hp).symm.trans (mem_range_horizontal.1 hp')))

/-- Distinct vertical circles are disjoint. -/
theorem pairwise_disjoint_vertical :
    Pairwise (Function.onFun Disjoint (range ∘ vertical n)) := fun _ _ hne =>
  Set.disjoint_left.2 fun _ hp hp' => hne (gridAngle_natCast_injective
    ((mem_range_vertical.1 hp).symm.trans (mem_range_vertical.1 hp')))

/-- The horizontal circles run with velocity one. -/
theorem velocity_horizontal (j : Fin n) (s : Circle) : velocity (horizontal n j) s = 1 :=
  AngleTorus.deriv_chartAt_fst _ s

/-- The vertical circles run with velocity `i`. -/
theorem velocity_vertical (i : Fin n) (s : Circle) : velocity (vertical n i) s = Complex.I :=
  AngleTorus.deriv_chartAt_snd _ s

/-- The horizontal circles are smooth, simple and disjoint. -/
theorem isCurveFamily_horizontal : CurveFamily.IsCurveFamily (horizontal n) where
  injective _ _ _ h := congrArg Prod.fst h
  disjoint := pairwise_disjoint_horizontal
  contMDiff j := (AngleTorus.contMDiff_fst _).of_le (WithTop.coe_le_coe.2 le_top)
  velocity_ne_zero j s := by simp [velocity_horizontal]

/-- The vertical circles are smooth, simple and disjoint. -/
theorem isCurveFamily_vertical : CurveFamily.IsCurveFamily (vertical n) where
  injective _ _ _ h := congrArg Prod.snd h
  disjoint := pairwise_disjoint_vertical
  contMDiff i := (AngleTorus.contMDiff_snd _).of_le (WithTop.coe_le_coe.2 le_top)
  velocity_ne_zero i s := by simp [velocity_vertical]

/-- The horizontal and the vertical circles cross. -/
theorem crosses_horizontal_vertical : CurveFamily.Crosses (horizontal n) (vertical n) :=
  fun i j s t _ => by simp [velocity_horizontal, velocity_vertical]

/-- The union of all grid circles, written by coordinates. -/
theorem mem_circleSet_horizontal {p : AngleTorus} :
    p ∈ Manifold3.circleSet (horizontal n) ↔ ∃ j : Fin n, p.2 = gridAngle n j := by
  rw [Manifold3.circleSet, mem_iUnion]
  exact exists_congr fun _ => mem_range_horizontal

/-- The union of the vertical grid circles, written by coordinates. -/
theorem mem_circleSet_vertical {p : AngleTorus} :
    p ∈ Manifold3.circleSet (vertical n) ↔ ∃ i : Fin n, p.1 = gridAngle n i := by
  rw [Manifold3.circleSet, mem_iUnion]
  exact exists_congr fun _ => mem_range_vertical

/-- A grid coordinate strictly between two consecutive integers of one period is not that of a
circle. -/
theorem gridAngle_ne_of_mem_Ioo {i k : Fin n} {x : ℝ} (hx : x ∈ Ioo (i : ℝ) (i + 1)) :
    gridAngle n x ≠ gridAngle n k := by
  intro h
  have hi : (i : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  have hk : x = k := gridAngle_injOn ⟨le_trans (Nat.cast_nonneg _) hx.1.le, hx.2.trans_le hi⟩
    ⟨Nat.cast_nonneg _, Nat.cast_lt.2 k.2⟩ h
  obtain ⟨h1, h2⟩ := hx
  rw [hk] at h1 h2
  norm_cast at h1 h2
  omega

/-- The open squares lie off the circles. -/
theorem openSquare_subset_compl (i j : Fin n) :
    openSquare n i j ⊆
      (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))ᶜ := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ (h | h)
  · obtain ⟨k, hk⟩ := mem_circleSet_horizontal.1 h
    exact gridAngle_ne_of_mem_Ioo hy hk
  · obtain ⟨k, hk⟩ := mem_circleSet_vertical.1 h
    exact gridAngle_ne_of_mem_Ioo hx hk

/-- A coordinate of one period that is no circle lies between two consecutive ones. -/
theorem exists_mem_Ioo_of_ne {x : ℝ} (hx : x ∈ Ico (0 : ℝ) n)
    (h : ∀ k : Fin n, gridAngle n x ≠ gridAngle n k) : ∃ i : Fin n, x ∈ Ioo (i : ℝ) (i + 1) := by
  have hlt : ⌊x⌋₊ < n := (Nat.floor_lt hx.1).2 hx.2
  refine ⟨⟨⌊x⌋₊, hlt⟩, lt_of_le_of_ne (Nat.floor_le hx.1) fun he => ?_, ?_⟩
  · exact h ⟨⌊x⌋₊, hlt⟩ (congrArg _ he.symm)
  · exact Nat.lt_floor_add_one x

/-- The open squares cover the complement of the circles. -/
theorem exists_mem_openSquare (hn : n ≠ 0) {p : AngleTorus}
    (hp : p ∉ Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n)) :
    ∃ i j, p ∈ openSquare n i j := by
  simp only [mem_union, mem_circleSet_horizontal, mem_circleSet_vertical, not_or, not_exists] at hp
  obtain ⟨x, hx, hxp⟩ := exists_gridAngle_eq hn p.1
  obtain ⟨y, hy, hyp⟩ := exists_gridAngle_eq hn p.2
  obtain ⟨i, hi⟩ := exists_mem_Ioo_of_ne hx fun k hk => hp.2 k (hxp.symm.trans hk)
  obtain ⟨j, hj⟩ := exists_mem_Ioo_of_ne hy fun k hk => hp.1 k (hyp.symm.trans hk)
  exact ⟨i, j, (x, y), ⟨hi, hj⟩, Prod.ext hxp hyp⟩

/-- A point lies in at most one open square. -/
theorem eq_of_mem_openSquare {i j i' j' : Fin n} {p : AngleTorus} (h : p ∈ openSquare n i j)
    (h' : p ∈ openSquare n i' j') : i = i' ∧ j = j' := by
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩ := h
  obtain ⟨⟨x', y'⟩, ⟨hx', hy'⟩, he⟩ := h'
  have key : ∀ {a b : Fin n} {s t : ℝ}, s ∈ Ioo (a : ℝ) (a + 1) → t ∈ Ioo (b : ℝ) (b + 1) →
      gridAngle n t = gridAngle n s → a = b := by
    intro a b s t hs ht hst
    have ha : (a : ℝ) + 1 ≤ n := by exact_mod_cast a.2
    have hb : (b : ℝ) + 1 ≤ n := by exact_mod_cast b.2
    have := gridAngle_injOn ⟨le_trans (Nat.cast_nonneg _) ht.1.le, ht.2.trans_le hb⟩
      ⟨le_trans (Nat.cast_nonneg _) hs.1.le, hs.2.trans_le ha⟩ hst
    subst this
    have h1 : (a : ℝ) < (b : ℝ) + 1 := hs.1.trans ht.2
    have h2 : (b : ℝ) < (a : ℝ) + 1 := ht.1.trans hs.2
    norm_cast at h1 h2
    exact Fin.ext (by omega)
  exact ⟨key hx hx' (congrArg Prod.fst he), key hy hy' (congrArg Prod.snd he)⟩

/-- The open squares are open. -/
theorem isOpen_openSquare (hn : n ≠ 0) (i j : Fin n) : IsOpen (openSquare n i j) :=
  isOpenMap_gridPoint hn _ (isOpen_Ioo.prod isOpen_Ioo)

/-- The open squares are connected. -/
theorem isPreconnected_openSquare (i j : Fin n) : IsPreconnected (openSquare n i j) :=
  (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ continuous_gridPoint.continuousOn

/-- The centre of a square lies in it. -/
theorem gridPoint_mem_openSquare (i j : Fin n) {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) : gridPoint n (i + s, j + t) ∈ openSquare n i j :=
  ⟨_, ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩, rfl⟩

/-- The region of a point of an open square is that square. -/
theorem connectedComponentIn_eq_openSquare (hn : n ≠ 0) {i j : Fin n} {p : AngleTorus}
    (hp : p ∈ openSquare n i j) :
    connectedComponentIn
      (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))ᶜ p =
      openSquare n i j := by
  set C := (Manifold3.circleSet (horizontal n) ∪ Manifold3.circleSet (vertical n))ᶜ
  have hsub : openSquare n i j ⊆ C := openSquare_subset_compl i j
  refine subset_antisymm ?_ ((isPreconnected_openSquare i j).subset_connectedComponentIn hp hsub)
  let O : Set AngleTorus := ⋃ (a : Fin n × Fin n) (_ : a ≠ (i, j)), openSquare n a.1 a.2
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (isOpen_openSquare hn i j) (isOpen_biUnion fun (a : Fin n × Fin n) _ => isOpen_openSquare hn a.1 a.2 : IsOpen O) ?_ ?_
    ⟨p, mem_connectedComponentIn (hsub hp), hp⟩
  · refine Set.disjoint_left.2 fun q hq hq' => ?_
    obtain ⟨a, ha, hqa⟩ := Set.mem_iUnion₂.1 hq'
    exact ha (Prod.ext (eq_of_mem_openSquare hqa hq).1 (eq_of_mem_openSquare hqa hq).2)
  · intro q hq
    obtain ⟨a, b, hab⟩ := exists_mem_openSquare hn (connectedComponentIn_subset _ _ hq)
    by_cases h : (a, b) = (i, j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact Or.inl hab
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨(a, b), h, hab⟩)

end FloerAnalysis.Grid
