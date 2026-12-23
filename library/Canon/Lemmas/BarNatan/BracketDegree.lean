/-
The differentials of the Khovanov bracket within `Kob` are homogeneous of degree `-1`.
-/
import Canon.BarNatan.Bracket
import Canon.Lemmas.BarNatan.GradedCube

/-!
# The degree of the differentials of the Khovanov bracket

Every entry of a differential of the Khovanov bracket of an oriented tangle diagram, regarded
within `Kob`, is a signed saddle or zero, hence homogeneous of degree `-1`
(`BarNatan.toKob_khovanovBracket_d_mem_homogeneous`).  The chain objects of the bracket are
empty formal sums outside the range of heights of the cube
(`BarNatan.isEmpty_toKob_khovanovBracket_X`), and the number of positive and the number of
negative crossings add up to the number of crossings
(`BarNatan.OrientedTangleDiagram.card_crossing_eq`).
-/

open CategoryTheory

namespace BarNatan

variable {s : List Bool}

/-- The differential out of degree `r` of the Khovanov bracket within `Kob` is the matrix of
the classes of the signed edge maps of the cube. -/
theorem toKob_khovanovBracket_d (T : OrientedTangleDiagram s) (lo : LinearOrder T.Crossing)
    (so : LinearOrder T.State) (r : ℤ) :
    ((toKob s.length).obj (khovanovBracket T lo so)).obj.d r (r + 1) =
      (Cob3l.quotient s.length).mapMat_.map (cubeD T.cubeFreeMap lo so T.numNegative r) := by
  change (Cob3l.quotient s.length).mapMat_.map ((khovanovBracket T lo so).obj.d r (r + 1)) = _
  exact congrArg _ (CochainComplex.of_d _ _ _)

/-- Every entry of a differential of the Khovanov bracket within `Kob` is homogeneous of degree
`-1`: it is a saddle up to sign, or zero. -/
theorem toKob_khovanovBracket_d_mem_homogeneous (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (r : ℤ)
    (a : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X r).ι)
    (b : (((toKob s.length).obj (khovanovBracket T lo so)).obj.X (r + 1)).ι) :
    ((toKob s.length).obj (khovanovBracket T lo so)).obj.d r (r + 1) a b ∈
      Cob3l.homogeneous
        ((((toKob s.length).obj (khovanovBracket T lo so)).obj.X r).X a).smoothing
        ((((toKob s.length).obj (khovanovBracket T lo so)).obj.X (r + 1)).X b).smoothing (-1) := by
  rw [toKob_khovanovBracket_d]
  change (Cob3l.quotient s.length).map
    (cubeEdge T.cubeFreeMap lo (cubeVertex so T.numNegative r a)
      (cubeVertex so T.numNegative (r + 1) b)) ∈
    Cob3l.homogeneous (T.smoothing (cubeVertex so T.numNegative r a))
      (T.smoothing (cubeVertex so T.numNegative (r + 1) b)) (-1)
  unfold cubeEdge
  split_ifs with h
  · rw [Functor.map_zsmul]
    refine zsmul_mem ?_ _
    have hd : (T.cubeCob (cubeVertex so T.numNegative r a)
        (cubeVertex so T.numNegative (r + 1) b)).degree = -1 := by
      rw [T.degree_cubeCob_of_isCubeEdge h, h.2]
      push_cast
      exact sub_add_cancel_left _ _
    rw [← hd]
    exact Cob3l.homMk_mem_homogeneous _
  · rw [Functor.map_zero]
    exact zero_mem _

/-- The chain objects of the Khovanov bracket within `Kob` have no summands in the degrees
below minus the number of negative crossings and above the number of crossings minus the
number of negative crossings. -/
theorem isEmpty_toKob_khovanovBracket_X (T : OrientedTangleDiagram s)
    (lo : LinearOrder T.Crossing) (so : LinearOrder T.State) (r : ℤ)
    (hr : r < -(T.numNegative : ℤ) ∨ (Fintype.card T.Crossing : ℤ) - T.numNegative < r) :
    IsEmpty (((toKob s.length).obj (khovanovBracket T lo so)).obj.X r).ι := by
  change IsEmpty (Fin (cubeLayer T.Crossing T.numNegative r).card)
  have hempty : cubeLayer T.Crossing T.numNegative r = ∅ := by
    ext t
    simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    have := cubeHeight_le t
    omega
  rw [hempty, Finset.card_empty]
  infer_instance

/-- Every crossing of an oriented tangle diagram is positive or negative: the numbers of
positive and of negative crossings add up to the number of crossings. -/
theorem OrientedTangleDiagram.card_crossing_eq (T : OrientedTangleDiagram s) :
    Fintype.card T.Crossing = T.numPositive + T.numNegative := by
  unfold OrientedTangleDiagram.numPositive OrientedTangleDiagram.numNegative
  rw [← Finset.card_union_of_disjoint]
  · rw [← Finset.card_univ]
    congr 1
    ext c
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    unfold OrientedTangleDiagram.sign
    split_ifs <;> simp
  · rw [Finset.disjoint_filter]
    intro c _ h1 h2
    rw [h1] at h2
    exact absurd h2 (by decide)

section Cube

variable {ι : Type} [Fintype ι]

/-- The vertex of the cube with all coordinates `0` has height `0`. -/
theorem cubeHeight_false : cubeHeight (fun _ : ι => false) = 0 := by
  simp [cubeHeight]

/-- The vertex of the cube with all coordinates `1` has the number of coordinates as height. -/
theorem cubeHeight_true : cubeHeight (fun _ : ι => true) = Fintype.card ι := by
  simp [cubeHeight]

/-- A vertex of the cube of height `0` has all its coordinates equal to `0`. -/
theorem eq_false_of_cubeHeight_eq_zero {t : ι → Bool} (h : cubeHeight t = 0) :
    t = fun _ => false :=
  (eq_of_le_of_cubeHeight_le (s := fun _ => false) (fun _ hi => Bool.noConfusion hi)
    (by rw [h, cubeHeight_false])).symm

/-- A vertex of the cube whose height is the number of coordinates has all its coordinates
equal to `1`. -/
theorem eq_true_of_cubeHeight_eq_card {t : ι → Bool} (h : cubeHeight t = Fintype.card ι) :
    t = fun _ => true :=
  eq_of_le_of_cubeHeight_le (fun _ _ => rfl) (by rw [h, cubeHeight_true])

variable [DecidableEq ι]

/-- The lowest layer of the cube consists of the vertex with all coordinates `0`. -/
theorem cubeLayer_neg (n : ℤ) : cubeLayer ι n (-n) = {fun _ => false} := by
  ext t
  rw [mem_cubeLayer_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact eq_false_of_cubeHeight_eq_zero (by omega)
  · rintro rfl
    rw [cubeHeight_false]
    simp

/-- The highest layer of the cube consists of the vertex with all coordinates `1`. -/
theorem cubeLayer_card_sub (n : ℤ) :
    cubeLayer ι n ((Fintype.card ι : ℤ) - n) = {fun _ => true} := by
  ext t
  rw [mem_cubeLayer_iff, Finset.mem_singleton]
  constructor
  · intro h
    exact eq_true_of_cubeHeight_eq_card (by omega)
  · rintro rfl
    rw [cubeHeight_true]
    exact le_antisymm (sub_le_iff_le_add.1 le_rfl) (le_sub_iff_add_le.1 le_rfl)

/-- The cube `{0,1}^ι` has `|ι|` choose `h` vertices of height `h`. -/
theorem card_filter_cubeHeight_eq (h : ℕ) :
    (Finset.univ.filter fun t : ι → Bool => cubeHeight t = h).card =
      (Fintype.card ι).choose h := by
  rw [← Finset.card_univ (α := ι), ← Finset.card_powersetCard h Finset.univ]
  refine Finset.card_bij (fun t _ => Finset.univ.filter fun i => t i = true) ?_ ?_ ?_
  · intro t ht
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, (Finset.mem_filter.1 ht).2⟩
  · intro t _ t' _ hEq
    funext i
    have hi := Finset.ext_iff.1 hEq i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    cases ht : t i <;> cases ht' : t' i <;> simp_all
  · intro S hS
    have hfilter : (Finset.univ.filter fun i => decide (i ∈ S) = true) = S := by
      ext i
      simp
    refine ⟨fun i => decide (i ∈ S), ?_, hfilter⟩
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold cubeHeight
    rw [hfilter]
    exact (Finset.mem_powersetCard.1 hS).2

/-- The layer of the cube placed in degree `j` has `|ι|` choose `j + shift` vertices, when
`j + shift` is not negative. -/
theorem card_cubeLayer (shift j : ℤ) (hj : 0 ≤ j + shift) :
    (cubeLayer ι shift j).card = (Fintype.card ι).choose (j + shift).toNat := by
  rw [← card_filter_cubeHeight_eq]
  congr 1
  ext t
  simp only [cubeLayer, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

end Cube

end BarNatan
