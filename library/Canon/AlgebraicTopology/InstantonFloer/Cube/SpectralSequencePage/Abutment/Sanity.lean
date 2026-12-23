import Canon.AlgebraicTopology.InstantonFloer.Cube.SpectralSequencePage.Abutment

namespace InstantonFloer.AbutmentSanity

/-- The differential `d(a, b) = (0, 2a)` on `ℤ²`. -/
def twoDiff : ℤ × ℤ →+ ℤ × ℤ where
  toFun x := (0, 2 * x.1)
  map_zero' := by simp
  map_add' x y := by ext <;> simp [mul_add]

/-- `d ∘ d = 0` for `d(a, b) = (0, 2a)`. -/
theorem twoDiff_comp_self : twoDiff.comp twoDiff = 0 := by
  ext <;> simp [twoDiff]

/-- The filtration `F_p = 0` for `p < 0` and `F_p = ℤ²` for `p ≥ 0`. -/
def stepFiltration (p : ℤ) : AddSubgroup (ℤ × ℤ) := if p < 0 then ⊥ else ⊤

/-- The cycle `(0, 1)` of `d(a, b) = (0, 2a)`. -/
def cycleOne : twoDiff.ker := ⟨(0, 1), by simp [AddMonoidHom.mem_ker, twoDiff]⟩

/-- The cycle `(0, 2)` of `d(a, b) = (0, 2a)`, the boundary of `(1, 0)`. -/
def cycleTwo : twoDiff.ker := ⟨(0, 2), by simp [AddMonoidHom.mem_ker, twoDiff]⟩

/-- `[(0, 1)] ≠ 0` in `H = ker d / im d = ℤ/2`: `(0, 1)` is no boundary, since `1` is odd. -/
theorem mk_cycleOne_ne_zero : (QuotientAddGroup.mk cycleOne : twoDiff.Abutment) ≠ 0 := by
  intro h
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at h
  obtain ⟨x, hx⟩ := h
  have h2 := congrArg Prod.snd hx
  simp [twoDiff, cycleOne] at h2
  omega

/-- `[(0, 2)] = 0` in `H`: `(0, 2) = d(1, 0)`; a reading of `H` as the cycles alone fails here. -/
theorem mk_cycleTwo_eq_zero : (QuotientAddGroup.mk cycleTwo : twoDiff.Abutment) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact ⟨(1, 0), by simp [twoDiff, cycleTwo]⟩

/-- `[(0, 1)] ∈ F_0H`. -/
theorem mk_cycleOne_mem_zero :
    (QuotientAddGroup.mk cycleOne : twoDiff.Abutment) ∈
      twoDiff.abutmentFiltration stepFiltration 0 :=
  twoDiff.mk_mem_abutmentFiltration stepFiltration cycleOne (by simp [stepFiltration])

/-- `[(0, 1)] ∉ F_{-1}H`: the only cycle of filtration `-1` is `0`. -/
theorem mk_cycleOne_not_mem_neg_one :
    (QuotientAddGroup.mk cycleOne : twoDiff.Abutment) ∉
      twoDiff.abutmentFiltration stepFiltration (-1) := by
  rw [AddMonoidHom.mem_abutmentFiltration_iff]
  rintro ⟨x, hx, hxe⟩
  have hx0 : x = 0 := Subtype.ext (by simpa [stepFiltration] using hx)
  rw [hx0, QuotientAddGroup.mk_zero] at hxe
  exact mk_cycleOne_ne_zero hxe.symm

/-- The class of `[(0, 1)]` in `F_0H / F_{-1}H` is nonzero: the graded piece is `ℤ/2`. -/
theorem graded_cycleOne_ne_zero :
    (QuotientAddGroup.mk ⟨_, mk_cycleOne_mem_zero⟩ :
      twoDiff.AbutmentGraded stepFiltration 0) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact mk_cycleOne_not_mem_neg_one

/-- The class of `[(0, 2)]` in `F_0H / F_{-1}H` is zero, `(0, 2)` being a boundary; a reading of
the graded piece as cycles of filtration `0` modulo cycles of filtration `-1` fails here. -/
theorem graded_cycleTwo_eq_zero :
    (QuotientAddGroup.mk ⟨_, twoDiff.mk_mem_abutmentFiltration stepFiltration cycleTwo
      (by simp [stepFiltration])⟩ : twoDiff.AbutmentGraded stepFiltration 0) = 0 := by
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  change (QuotientAddGroup.mk cycleTwo : twoDiff.Abutment) ∈ _
  rw [mk_cycleTwo_eq_zero]
  exact zero_mem _

/-- The vertex groups `C_v = ℤ` of a one-crossing cube. -/
abbrev oneCube : (Fin 1 → ℤ) → Type := fun _ => ℤ

/-- The vertex `1 ∈ {0,1}^1`. -/
def vertexOne : Finset.Icc (0 : Fin 1 → ℤ) 1 :=
  ⟨1, Finset.mem_Icc.2 ⟨fun _ => zero_le_one, le_rfl⟩⟩

/-- With all cube maps `m̆_vu = 0` the cube differential is `0`. -/
theorem fullCubeDifferential_zero :
    fullCubeDifferential oneCube (fun _ _ => 0) = 0 := by
  refine DirectSum.addHom_ext fun v x => ?_
  simp [fullCubeDifferential, cubeComplexMap, signAdjustedCubeMap]

/-- The generator at the vertex `1`, a cycle of the zero cube differential. -/
noncomputable def topCycle : (fullCubeDifferential oneCube (fun _ _ => 0)).ker :=
  ⟨DirectSum.of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => oneCube w) vertexOne 1, by
    rw [AddMonoidHom.mem_ker, fullCubeDifferential_zero, AddMonoidHom.zero_apply]⟩

/-- The generator at the vertex `1` (`|v|₁ = 1`) has no class in `F_0H`: a reading of the
filtration as decreasing (`|v|₁ ≥ p`) fails here. -/
theorem topCycle_not_mem_zero :
    (QuotientAddGroup.mk topCycle : CubeAbutment oneCube (fun _ _ => 0)) ∉
      cubeAbutmentFiltration oneCube (fun _ _ => 0) 0 := by
  rw [cubeAbutmentFiltration, AddMonoidHom.mem_abutmentFiltration_iff]
  rintro ⟨y, hy, hye⟩
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hye
  obtain ⟨z, hz⟩ := hye
  have h0 : ((-y + topCycle : _) : FullCubeComplexGroup oneCube) = 0 := by
    rw [← hz, fullCubeDifferential_zero]
    rfl
  have hyv : (y : FullCubeComplexGroup oneCube) vertexOne = 0 :=
    hy vertexOne (by simp [vertexOne, l1Norm])
  have h := DFunLike.congr_fun h0 vertexOne
  have h1 : (topCycle : FullCubeComplexGroup oneCube) vertexOne = 1 := DirectSum.of_eq_same _ _
  rw [AddSubgroup.coe_add, AddSubgroup.coe_neg, DirectSum.add_apply, DFinsupp.neg_apply, hyv,
    h1, DirectSum.zero_apply] at h
  simp at h

/-- The generator at the vertex `1` has its class in `F_1H = H`. -/
theorem topCycle_mem_one :
    (QuotientAddGroup.mk topCycle : CubeAbutment oneCube (fun _ _ => 0)) ∈
      cubeAbutmentFiltration oneCube (fun _ _ => 0) 1 := by
  rw [cubeAbutmentFiltration_eq_top oneCube _ (by simp)]
  exact AddSubgroup.mem_top _

/-- The class of the generator at the vertex `1` in `F_1H / F_0H` is nonzero. -/
theorem graded_topCycle_ne_zero :
    (QuotientAddGroup.mk ⟨_, topCycle_mem_one⟩ :
      CubeAbutmentGraded oneCube (fun _ _ => 0) 1) ≠ 0 := by
  rw [Ne, QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  exact topCycle_not_mem_zero

/-- The page `E^2_1` of the one-crossing cube with zero maps is nonzero: by the abutment it is
`F_1H / F_0H`, which holds the class of the generator at the vertex `1`. -/
theorem cubeSpectralPage_two_one_nontrivial :
    Nontrivial (CubeSpectralPage oneCube (fun _ _ => 0) 2 1) := by
  obtain ⟨e⟩ :=
    nonempty_cubeSpectralPage_addEquiv_cubeAbutmentGraded oneCube (fun _ _ => 0) 2 (by norm_num) 1
  refine ⟨⟨e.symm (QuotientAddGroup.mk ⟨_, topCycle_mem_one⟩), 0, fun h => ?_⟩⟩
  apply graded_topCycle_ne_zero
  simpa using congrArg e h

/-- `F_{-1}H = 0` for the one-crossing cube, a degree below the cube. -/
theorem cubeAbutmentFiltration_neg_one :
    cubeAbutmentFiltration oneCube (fun _ _ => 0) (-1) = ⊥ :=
  cubeAbutmentFiltration_eq_bot oneCube _ (by norm_num)

/-- The vertex `0 ∈ {0,1}^1`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.2, equation (39)
(pdf p. 90).

Catalogue: qt-con-abutment-of-the-cube-of-resolutions-spectral-sequence. -/
def vertexZero : Finset.Icc (0 : Fin 1 → ℤ) 1 :=
  ⟨0, Finset.mem_Icc.2 ⟨le_rfl, fun _ => zero_le_one⟩⟩

/-- The cube maps of one crossing with the edge map the identity: `m̆_vu = id` for `v ≠ u` (only
`m̆_{(1),(0)}` enters the differential) and `m̆_vv = 0`.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.2, after Theorem 6.8
(pdf pp. 90–91).

Catalogue: qt-con-abutment-of-the-cube-of-resolutions-spectral-sequence. -/
def edgeMaps (v u : Fin 1 → ℤ) : oneCube v →+ oneCube u :=
  if v = u then 0 else AddMonoidHom.id ℤ

/-- The cube differential of the identity-edge cube: `F(x) = -x₁` at the vertex `0` (the sign is
`(-1)^{s((1),(0))} = -1`).
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.2, after Theorem 6.8
(pdf pp. 90–91).
Catalogue: qt-con-abutment-of-the-cube-of-resolutions-spectral-sequence. -/
theorem edge_fullCubeDifferential (x : FullCubeComplexGroup oneCube) :
    fullCubeDifferential oneCube edgeMaps x =
      DirectSum.of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => oneCube w) vertexZero
        (-(x vertexOne)) := by
  have hcases : ∀ w : Finset.Icc (0 : Fin 1 → ℤ) 1, w = vertexZero ∨ w = vertexOne := by
    rintro ⟨w, hw⟩
    have h := Finset.mem_Icc.1 hw
    have h0 : 0 ≤ w 0 := h.1 0
    have h1 : w 0 ≤ 1 := h.2 0
    rcases (show w 0 = 0 ∨ w 0 = 1 by omega) with h | h
    · exact Or.inl (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h))
    · exact Or.inr (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h))
  have hne : vertexZero ≠ vertexOne := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    simp [vertexZero, vertexOne] at this
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy => rw [map_add, hx, hy, DirectSum.add_apply, neg_add, map_add]
  | of v y =>
    simp only [fullCubeDifferential, cubeComplexMap, DirectSum.toAddMonoid_of,
      AddMonoidHom.finsetSum_apply, AddMonoidHom.comp_apply]
    rcases hcases v with rfl | rfl
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne), neg_zero, map_zero]
      refine Finset.sum_eq_zero fun u hu => ?_
      rcases hcases u with rfl | rfl
      · simp [signAdjustedCubeMap, edgeMaps]
      · have := (Finset.mem_filter.1 hu).2 0
        simp [vertexZero, vertexOne] at this
    · rw [DirectSum.of_eq_same]
      rw [Finset.sum_eq_single vertexZero]
      · have hne' : (vertexOne : Fin 1 → ℤ) ≠ vertexZero := fun h => hne (Subtype.ext h).symm
        have hs : signFunction (vertexOne : Fin 1 → ℤ) vertexZero = 1 := by
          simp [signFunction, vertexOne, vertexZero]
        rw [signAdjustedCubeMap, edgeMaps, if_neg hne', hs]
        simp
      · intro b _ hb
        rcases hcases b with rfl | rfl
        · exact absurd rfl hb
        · simp [signAdjustedCubeMap, edgeMaps]
      · intro h
        exact absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [vertexZero, vertexOne]⟩) h

/-- `F ∘ F = 0` for the identity-edge cube: the example lies in the print's regime.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.2, before equation (39)
(pdf p. 90).
Catalogue: qt-con-abutment-of-the-cube-of-resolutions-spectral-sequence. -/
theorem edge_fullCubeDifferential_comp_self :
    (fullCubeDifferential oneCube edgeMaps).comp (fullCubeDifferential oneCube edgeMaps) = 0 := by
  have hne : vertexOne ≠ vertexZero := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    simp [vertexZero, vertexOne] at this
  refine AddMonoidHom.ext fun x => ?_
  rw [AddMonoidHom.comp_apply, edge_fullCubeDifferential, edge_fullCubeDifferential,
    DirectSum.of_eq_of_ne _ _ _ hne, neg_zero, map_zero]
  rfl

/-- The identity-edge cube of one crossing has zero abutment, `H(C, F) = 0`. Here `(C, F)` is
the one-crossing cube whose single edge map is the identity of `ℤ` (the source's case
`|v − u|₁ = 1` of Theorem 6.8).
The cycle at the vertex `0` is nonzero in `C` and is a boundary. Reading `H` as the cycles alone
(`ℤ` here), or as `⨁ C_v` (`ℤ²`), fails in this case.
See more: Kronheimer–Mrowka, Khovanov homology is an unknot-detector, §6.2, Theorem 6.8 and the
paragraph after it (pdf pp. 90–91).
Catalogue: qt-con-abutment-of-the-cube-of-resolutions-spectral-sequence. -/
theorem edgeCube_abutment_subsingleton : Subsingleton (CubeAbutment oneCube edgeMaps) := by
  have hcases : ∀ w : Finset.Icc (0 : Fin 1 → ℤ) 1, w = vertexZero ∨ w = vertexOne := by
    rintro ⟨w, hw⟩
    have h := Finset.mem_Icc.1 hw
    have h0 : 0 ≤ w 0 := h.1 0
    have h1 : w 0 ≤ 1 := h.2 0
    rcases (show w 0 = 0 ∨ w 0 = 1 by omega) with h | h
    · exact Or.inl (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h))
    · exact Or.inr (Subtype.ext (funext fun i => by rw [Subsingleton.elim i 0]; exact h))
  have hne : vertexOne ≠ vertexZero := fun h => by
    have := congrFun (congrArg Subtype.val h) 0
    simp [vertexZero, vertexOne] at this
  refine ⟨fun a b => ?_⟩
  suffices h : ∀ c : CubeAbutment oneCube edgeMaps, c = 0 by rw [h a, h b]
  intro c
  induction c using QuotientAddGroup.induction_on with | H x => ?_
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
  obtain ⟨x, hx⟩ := x
  have hx1 : x vertexOne = 0 := by
    rw [AddMonoidHom.mem_ker, edge_fullCubeDifferential] at hx
    have := DFunLike.congr_fun hx vertexZero
    rw [DirectSum.of_eq_same, DirectSum.zero_apply] at this
    exact neg_eq_zero.1 this
  refine ⟨DirectSum.of (fun w : Finset.Icc (0 : Fin 1 → ℤ) 1 => oneCube w) vertexOne
    (-(x vertexZero)), ?_⟩
  rw [edge_fullCubeDifferential, DirectSum.of_eq_same, neg_neg]
  refine DFinsupp.ext fun w => ?_
  rcases hcases w with rfl | rfl
  · rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ hne]
    exact hx1.symm

end InstantonFloer.AbutmentSanity
