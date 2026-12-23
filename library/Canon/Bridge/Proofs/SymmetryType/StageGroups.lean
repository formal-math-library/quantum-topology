/-
The groups of the stages of the stable symmetry type of a stabilization.
-/
import Canon.Bridge.Proofs.SymmetryType.StableSymmetry
import Canon.Other.Proofs.StableHomotopy.SymmetryHom

/-!
# The groups of the stages

For a stabilization of a symmetry type in dimension `n` with stable symmetry type `P`, the group
`H_{n+j+3}` is the group of `P` over the coordinates below `n + 3 + j`, with the coordinates
reordered.  So `Ĥ_{n+j}` is the extended group of the `j`-th stage, compatibly with stabilization,
the lift of the reflection goes to the splitting, and `H_{n+j-1}` is the group of the stage
without the last original coordinate.

## Main definitions

* `SymmetryType.Stabilization.stageCoordinate n j c`: the reordering.
* `SymmetryType.Stabilization.extendedStageEquiv T j`: `Ĥ_{n+j}` is the extended group of the
  stage.
* `SymmetryType.Stabilization.lowerStageEquiv T j`: `H_{n+j-1}` is the group of the stage without
  the last original coordinate.
-/

noncomputable section

open Matrix
open Canon.StableHomotopy (SupportedOn StableSymmetryType extendMatrix)
open Canon.StableHomotopy.StableSymmetryType (bound lt_bound bound_mono stageCoords auxiliary)

namespace SymmetryType.Stabilization

variable {n : ℕ}

/-- The coordinate of `ℝ^{n+j+3}` that is the `c`-th coordinate of the `j`-th stage: the first
`n + 3` go last and the others in front, backwards. -/
def stageCoordinate (n j c : ℕ) : ℕ :=
  if c < n + 3 then j + c else n + 2 + j - c

theorem stageCoordinate_lt {j c : ℕ} (hc : c < n + 3 + j) :
    stageCoordinate n j c < n + (j + 3) := by
  unfold stageCoordinate; split_ifs <;> omega

theorem exists_stageCoordinate_eq {j p : ℕ} (hp : p < n + (j + 3)) :
    ∃ c < n + 3 + j, stageCoordinate n j c = p := by
  by_cases h : j ≤ p
  · exact ⟨p - j, by omega, by unfold stageCoordinate; split_ifs <;> omega⟩
  · exact ⟨n + 2 + j - p, by omega, by unfold stageCoordinate; split_ifs <;> omega⟩

theorem stageCoordinate_inj {j c d : ℕ} (hc : c < n + 3 + j) (hd : d < n + 3 + j)
    (h : stageCoordinate n j c = stageCoordinate n j d) : c = d := by
  unfold stageCoordinate at h; split_ifs at h <;> omega

/-- The coordinates used at a stage, auxiliary ones included, are those below `n + 3 + j`. -/
theorem bound_stageCoords (n j : ℕ) : bound (stageCoords n j ∪ auxiliary n) = n + 3 + j := by
  refine le_antisymm (Finset.sup_le fun i hi => ?_) ?_
  · simp only [stageCoords, auxiliary, Finset.mem_union, Finset.mem_range, Finset.mem_Ico,
      Finset.mem_insert, Finset.mem_singleton] at hi
    omega
  · have h : n + 2 + j ∈ stageCoords n j ∪ auxiliary n := by
      simp only [stageCoords, auxiliary, Finset.mem_union, Finset.mem_range, Finset.mem_Ico,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    have := lt_bound h
    omega

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType n H} (T : S.Stabilization)

theorem inclLE_mem_stage {j l : ℕ} (hl : n + 3 + j = l) (x : T.group (j + 3)) :
    SupportedOn (coordinateSet n l l)
      (T.ρ (l + 3) (T.inclLE (j + 3) (l + 3) (by omega) x) :
        Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ) := fun a b hab => by
  rw [T.ρ_inclLE_apply, dif_neg]
  rintro ⟨ha, hb⟩
  have hmem : ∀ p : Fin (n + (l + 3)), l + 3 - (j + 3) ≤ (p : ℕ) →
      (p : ℕ) ∈ coordinateSet n l l := fun p hp => by
    by_cases h : l ≤ (p : ℕ)
    · exact ⟨(p : ℕ) - l, by omega, by unfold coordinate; split_ifs <;> omega⟩
    · exact ⟨l + n + 2 - (p : ℕ), by omega, by unfold coordinate; split_ifs <;> omega⟩
  exact hab.elim (fun h => h (hmem a ha)) fun h => h (hmem b hb)

/-- The homomorphism `H_{n+j+3} → G_l`, for `n + 3 + j = l`. -/
def stageHom (j : ℕ) {l : ℕ} (hl : n + 3 + j = l) :
    T.group (j + 3) →* T.toStableSymmetryType.G l where
  toFun x := ⟨T.inclLE (j + 3) (l + 3) (by omega) x, T.inclLE_mem_stage hl x⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

theorem bijective_stageHom (j : ℕ) {l : ℕ} (hl : n + 3 + j = l) :
    Function.Bijective (T.stageHom j hl) := by
  refine ⟨fun x y h => T.inclLE_injective (by omega) (congrArg Subtype.val h), ?_⟩
  rintro ⟨g, hg⟩
  obtain ⟨x, hx⟩ := T.exists_inclLE_eq_of_supportedFrom (show j + 3 ≤ l + 3 by omega) g
    fun a b hab => hg a b (hab.imp
      (fun ha ⟨c, hc, he⟩ => by unfold coordinate at he; split_ifs at he <;> omega)
      fun hb ⟨c, hc, he⟩ => by unfold coordinate at he; split_ifs at he <;> omega)
  exact ⟨x, Subtype.ext hx⟩

theorem continuous_stageHom (j : ℕ) {l : ℕ} (hl : n + 3 + j = l) :
    Continuous (T.stageHom j hl) := by
  refine Continuous.subtype_mk ?_ _
  have hc : ∀ a b (hab : a ≤ b), Continuous (T.inclLE a b hab) := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => rw [inclLE_self]; exact continuous_id
    | succ b hab ih => rw [T.inclLE_succ hab]; exact (T.continuous_incl b).comp ih
  exact hc _ _ _

/-- The matrix in `O(l)` of an element of `H_{n+j+3}` is its matrix in the reordered
coordinates. -/
theorem matrix_stageHom (j : ℕ) {l : ℕ} (hl : n + 3 + j = l) (x : T.group (j + 3)) (a b : Fin l) :
    T.toStableSymmetryType.matrix l (T.stageHom j hl x) a b =
      (T.ρ (j + 3) x : Matrix (Fin (n + (j + 3))) (Fin (n + (j + 3))) ℝ)
        ⟨stageCoordinate n j a, stageCoordinate_lt (by omega)⟩
        ⟨stageCoordinate n j b, stageCoordinate_lt (by omega)⟩ := by
  change (T.ρ (l + 3) (T.inclLE (j + 3) (l + 3) _ x) :
    Matrix (Fin (n + (l + 3))) (Fin (n + (l + 3))) ℝ) (coordinateEmb n l a)
        (coordinateEmb n l b) = _
  have hpos : ∀ c : Fin l, (coordinateEmb n l c : ℕ) =
      stageCoordinate n j c + (l + 3 - (j + 3)) := fun c => by
    show coordinate n l c = _
    unfold coordinate stageCoordinate; split_ifs <;> omega
  rw [T.ρ_inclLE_apply, dif_pos ⟨by rw [hpos]; omega, by rw [hpos]; omega⟩]
  exact congrArg₂ (T.ρ (j + 3) x : Matrix (Fin (n + (j + 3))) (Fin (n + (j + 3))) ℝ)
    (Fin.ext (show _ - _ = stageCoordinate n j a by rw [hpos]; omega))
    (Fin.ext (show _ - _ = stageCoordinate n j b by rw [hpos]; omega))

/-- The identifications of the stages commute with stabilization. -/
theorem incl_stageHom {i j l l' : ℕ} (h : i ≤ j) (hl : n + 3 + i = l) (hl' : n + 3 + j = l')
    (hll : l ≤ l') (x : T.group (i + 3)) :
    T.toStableSymmetryType.incl hll (T.stageHom i hl x) =
      T.stageHom j hl' (T.inclLE (i + 3) (j + 3) (by omega) x) := by
  refine Subtype.ext ?_
  change T.inclLE (l + 3) (l' + 3) _ (T.inclLE (i + 3) (l + 3) _ x) =
    T.inclLE (j + 3) (l' + 3) _ (T.inclLE (i + 3) (j + 3) _ x)
  rw [DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h),
    DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h)]

/-! ### The extended groups -/

/-- The matrix at a stage of an element of the extended group, in reordered coordinates. -/
theorem matrix_stageHom_extendedFst (j : ℕ) {l : ℕ} (hl : n + 3 + j = l) (x : T.extendedGroup j)
    (a b : Fin l) :
    T.toStableSymmetryType.matrix l (T.stageHom j hl (T.extendedFst j x)) a b =
      blockDiagThree ((T.extendedHom j x).2 : Matrix (Fin (n + j)) (Fin (n + j)) ℝ)
        (((T.extendedHom j x).1 : ℤ) : ℝ)
        ⟨stageCoordinate n j a, stageCoordinate_lt (by omega)⟩
        ⟨stageCoordinate n j b, stageCoordinate_lt (by omega)⟩ := by
  rw [matrix_stageHom, T.ρ_extendedFst]
  rfl

theorem stageCoordinate_auxiliary {j k : ℕ} (hk : k ∈ auxiliary n) :
    ∃ r : Fin 3, stageCoordinate n j k = n + j + r := by
  simp only [auxiliary, Finset.mem_insert, Finset.mem_singleton] at hk
  refine ⟨⟨k - n, by omega⟩, ?_⟩
  show stageCoordinate n j k = n + j + (k - n)
  unfold stageCoordinate; split_ifs <;> omega

theorem extendedToStage_mem (j : ℕ) (x : T.extendedGroup j) :
    ((T.extendedHom j x).1, T.stageHom j (bound_stageCoords n j).symm (T.extendedFst j x)) ∈
      T.toStableSymmetryType.extended (stageCoords n j) n := by
  refine ⟨fun a b hab => ?_, fun k hk b => ?_⟩
  · have hall : ∀ a : Fin (bound (stageCoords n j ∪ auxiliary n)),
        (a : ℕ) ∈ stageCoords n j ∪ auxiliary n := fun a => by
      have ha : (a : ℕ) < n + 3 + j := lt_of_lt_of_eq a.2 (bound_stageCoords n j)
      simp only [stageCoords, auxiliary, Finset.mem_union, Finset.mem_range, Finset.mem_Ico,
        Finset.mem_insert, Finset.mem_singleton]
      omega
    exact absurd hab (by rintro (h | h) <;> exact h (Finset.mem_coe.2 (hall _)))
  · rw [matrix_stageHom_extendedFst]
    obtain ⟨r, hr⟩ := stageCoordinate_auxiliary (j := j) hk
    have hrow : (⟨stageCoordinate n j k, stageCoordinate_lt (by
        have := bound_stageCoords n j; omega)⟩ : Fin (n + j + 3)) = Fin.natAdd (n + j) r :=
      Fin.ext hr
    change blockDiagThree _ _ (⟨stageCoordinate n j k, _⟩ : Fin (n + j + 3)) _ = _
    rw [hrow]
    have hiff : k = b ↔ (Fin.natAdd (n + j) r : Fin (n + j + 3)) =
        ⟨stageCoordinate n j b, stageCoordinate_lt (by have := bound_stageCoords n j; omega)⟩ := by
      rw [← hrow]
      refine ⟨fun e => Fin.ext (by rw [e]), fun e => Fin.ext (stageCoordinate_inj ?_ ?_
        (congrArg Fin.val e))⟩ <;>
        exact lt_of_lt_of_eq (Fin.is_lt _) (bound_stageCoords n j)
    generalize (⟨stageCoordinate n j b, _⟩ : Fin (n + j + 3)) = q at hiff ⊢
    induction q using Fin.addCases with
    | left q =>
      rw [blockDiagThree_natAdd_castAdd, if_neg fun e => by
        have h2 := congrArg Fin.val (hiff.1 e)
        simp at h2
        omega]
    | right q =>
      rw [blockDiagThree_natAdd_natAdd]
      exact if_congr ⟨fun e => hiff.2 (by rw [e]),
          fun e => Fin.natAdd_injective 3 (n + j) (hiff.1 e)⟩
        rfl rfl

/-- The homomorphism from `Ĥ_{n+j}` to the extended group of the stage. -/
def extendedToStage (j : ℕ) :
    T.extendedGroup j →* T.toStableSymmetryType.extended (stageCoords n j) n where
  toFun x := ⟨_, T.extendedToStage_mem j x⟩
  map_one' := Subtype.ext (Prod.ext (congrArg Prod.fst (map_one (T.extendedHom j)) :)
    (by simp))
  map_mul' x y := Subtype.ext (Prod.ext (congrArg Prod.fst (map_mul (T.extendedHom j) x y) :)
    (by simp))

theorem bijective_extendedToStage (j : ℕ) : Function.Bijective (T.extendedToStage j) := by
  refine ⟨fun x y h => T.extendedFst_injective j ((T.bijective_stageHom j _).1
    (congrArg (fun g : T.toStableSymmetryType.extended (stageCoords n j) n => g.1.2) h)), ?_⟩
  rintro ⟨⟨ε, g⟩, hg⟩
  obtain ⟨y, rfl⟩ := (T.bijective_stageHom j (bound_stageCoords n j).symm).2 g
  let M : Matrix (Fin (n + j + 3)) (Fin (n + j + 3)) ℝ := (T.ρ (j + 3) y).1
  have hMM : M * Mᵀ = 1 := (mem_orthogonalGroup_iff _ ℝ).1 (T.ρ (j + 3) y).2
  have hrow : ∀ (r : Fin 3) (q : Fin (n + j + 3)),
      M (Fin.natAdd (n + j) r) q = if Fin.natAdd (n + j) r = q then ((ε : ℤ) : ℝ) else 0 := by
    intro r q
    obtain ⟨c, hc, hcq⟩ := exists_stageCoordinate_eq (n := n) (j := j) (p := q) (by omega)
    have hk : n + r.1 < n + 3 + j := by omega
    have e1 : stageCoordinate n j (n + r) = n + j + r := by
      unfold stageCoordinate; split_ifs <;> omega
    have key := hg.2 ⟨n + r, lt_of_lt_of_eq hk (bound_stageCoords n j).symm⟩
      (by simp [auxiliary]; omega) ⟨c, lt_of_lt_of_eq hc (bound_stageCoords n j).symm⟩
    rw [matrix_stageHom] at key
    have e2 : (⟨stageCoordinate n j (n + r), stageCoordinate_lt hk⟩ : Fin (n + j + 3)) =
        Fin.natAdd (n + j) r := Fin.ext e1
    have e3 : (⟨stageCoordinate n j c, stageCoordinate_lt hc⟩ : Fin (n + j + 3)) = q := Fin.ext hcq
    change M ⟨stageCoordinate n j (n + r), _⟩ ⟨stageCoordinate n j c, _⟩ = _ at key
    rw [e2, e3] at key
    rw [key]
    refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
    · rw [← e3, ← e2]
      exact Fin.ext (congrArg (stageCoordinate n j) (congrArg Fin.val e))
    · exact Fin.ext (stageCoordinate_inj hk hc (by
        rw [e1, hcq]; exact congrArg Fin.val e))
  have hcol : ∀ (q : Fin (n + j + 3)) (r : Fin 3),
      M q (Fin.natAdd (n + j) r) = if q = Fin.natAdd (n + j) r then ((ε : ℤ) : ℝ) else 0 :=
    fun q r => StableSymmetryType.column_eq hMM (hrow r) q
  let A : Matrix (Fin (n + j)) (Fin (n + j)) ℝ := M.submatrix (Fin.castAdd 3) (Fin.castAdd 3)
  have hM : M = blockDiagThree A ((ε : ℤ) : ℝ) := by
    ext p q
    induction p using Fin.addCases with
    | left p =>
      induction q using Fin.addCases with
      | left q => rw [blockDiagThree_castAdd_castAdd]; rfl
      | right q =>
        rw [blockDiagThree_castAdd_natAdd, hcol, if_neg]
        simp [Fin.ext_iff]; omega
    | right p =>
      induction q using Fin.addCases with
      | left q =>
        rw [blockDiagThree_natAdd_castAdd, hrow, if_neg]
        simp [Fin.ext_iff]; omega
      | right q =>
        rw [blockDiagThree_natAdd_natAdd, hrow]
        exact if_congr (Fin.natAdd_injective 3 (n + j)).eq_iff rfl rfl
  have hA : A ∈ orthogonalGroup (Fin (n + j)) ℝ := by
    rw [mem_orthogonalGroup_iff]
    ext p q
    have h := congrFun (congrFun hMM (Fin.castAdd 3 p)) (Fin.castAdd 3 q)
    rw [hM, ← blockDiagThree_transpose, ← blockDiagThree_mul,
      blockDiagThree_castAdd_castAdd] at h
    rw [h]
    simp [Matrix.one_apply, Fin.ext_iff]
  refine ⟨⟨(y, ε, ⟨A, hA⟩), Subtype.ext ?_⟩, rfl⟩
  exact hM

/-- `Ĥ_{n+j}` is the extended group of the stage `j`. -/
def extendedStageEquiv (j : ℕ) :
    T.extendedGroup j ≃* T.toStableSymmetryType.extended (stageCoords n j) n :=
  MulEquiv.ofBijective _ (T.bijective_extendedToStage j)

/-- The identification keeps the sign. -/
@[simp]
theorem sign_extendedStageEquiv (j : ℕ) (x : T.extendedGroup j) :
    T.toStableSymmetryType.sign (stageCoords n j) n (T.extendedStageEquiv j x) =
      (T.extendedHom j x).1 :=
  rfl

theorem stageCoordinate_lt_of_mem {j c : ℕ} (hc : c ∈ stageCoords n j) :
    stageCoordinate n j c < n + j := by
  simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at hc
  unfold stageCoordinate; split_ifs <;> omega

/-- The identification lies over the reordering of the coordinates of `ℝ^{n+j}`. -/
theorem extendedRho_extendedStageEquiv (j : ℕ) (x : T.extendedGroup j) (a b : stageCoords n j) :
    (T.toStableSymmetryType.extendedRho (stageCoords n j) n
        (StableSymmetryType.disjoint_stageCoords n j) (T.extendedStageEquiv j x) :
      Matrix (stageCoords n j) (stageCoords n j) ℝ) a b =
      ((T.extendedHom j x).2 : Matrix (Fin (n + j)) (Fin (n + j)) ℝ)
        ⟨stageCoordinate n j a, stageCoordinate_lt_of_mem a.2⟩
        ⟨stageCoordinate n j b, stageCoordinate_lt_of_mem b.2⟩ := by
  refine (T.matrix_stageHom_extendedFst j _ x _ _).trans ?_
  exact blockDiagThree_castAdd_castAdd _ _ ⟨_, stageCoordinate_lt_of_mem a.2⟩
    ⟨_, stageCoordinate_lt_of_mem b.2⟩

theorem exists_mem_stageCoords_eq {j : ℕ} (p : Fin (n + j)) :
    ∃ c ∈ stageCoords n j, stageCoordinate n j c = p := by
  obtain ⟨c, hc, he⟩ := exists_stageCoordinate_eq (n := n) (j := j) (p := p) (by omega)
  refine ⟨c, ?_, he⟩
  simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
  unfold stageCoordinate at he
  split_ifs at he <;> omega

/-- The matching of the coordinates of a stage with those of `ℝ^{n+j}`. -/
def stageIndexEquiv (n j : ℕ) : stageCoords n j ≃ Fin (n + j) :=
  Equiv.ofBijective (fun c => ⟨stageCoordinate n j c, stageCoordinate_lt_of_mem c.2⟩) <| by
    refine ⟨fun c d h => Subtype.ext ?_, fun p => ?_⟩
    · have hl : ∀ c : stageCoords n j, (c : ℕ) < n + 3 + j := fun c => by
        have := c.2
        simp only [stageCoords, Finset.mem_union, Finset.mem_range, Finset.mem_Ico] at this
        omega
      exact stageCoordinate_inj (hl c) (hl d) (congrArg Fin.val h)
    · obtain ⟨c, hc, he⟩ := exists_mem_stageCoords_eq p
      exact ⟨⟨c, hc⟩, Fin.ext he⟩

@[simp]
theorem coe_stageIndexEquiv (j : ℕ) (c : stageCoords n j) :
    (stageIndexEquiv n j c : ℕ) = stageCoordinate n j c :=
  rfl

theorem continuous_extendedToStage (j : ℕ) : Continuous (T.extendedToStage j) :=
  Continuous.subtype_mk ((continuous_fst.comp (T.continuous_extendedHom j)).prodMk
    ((T.continuous_stageHom j _).comp (T.continuous_extendedFst j))) _

/-- The identification is a homeomorphism. -/
theorem isHomeomorph_extendedStageEquiv (j : ℕ) : IsHomeomorph (T.extendedStageEquiv j) :=
  isHomeomorph_iff_continuous_bijective.2
    ⟨T.continuous_extendedToStage j, T.bijective_extendedToStage j⟩

/-- The identifications commute with stabilization. -/
theorem extendedStageEquiv_extendedIncl (j : ℕ) (x : T.extendedGroup j) :
    T.extendedStageEquiv (j + 1) (T.extendedIncl j x) =
      T.toStableSymmetryType.extendedMap n
        (StableSymmetryType.stageCoords_mono n (Nat.le_succ j)) (T.extendedStageEquiv j x) := by
  refine Subtype.ext (Prod.ext (congrArg Prod.fst (T.extendedHom_extendedIncl j x) :) ?_)
  change T.stageHom (j + 1) _ (T.extendedFst (j + 1) (T.extendedIncl j x)) =
    T.toStableSymmetryType.incl _ (T.stageHom j _ (T.extendedFst j x))
  rw [T.extendedFst_extendedIncl,
    T.incl_stageHom (Nat.le_succ j) _ (bound_stageCoords n (j + 1)).symm]
  refine congrArg _ ?_
  rw [T.inclLE_succ le_rfl, inclLE_self]
  rfl

end SymmetryType.Stabilization

namespace SymmetryType.Stabilization

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

theorem ReflectionLift.extendedFst_element (L : T.ReflectionLift) : ∀ j,
    T.extendedFst j (L.element j) = T.inclLE 3 (j + 3) (by omega) L.liftFst
  | 0 => by rw [inclLE_self]; rfl
  | j + 1 => by
    change T.incl (j + 3) (T.extendedFst j (L.element j)) = _
    rw [L.extendedFst_element j]
    exact (DFunLike.congr_fun (T.inclLE_succ (show 3 ≤ j + 3 by omega)) L.liftFst).symm

/-- The last original coordinate as a singleton among the coordinates of a stage. -/
theorem singleton_subset_stageCoords (m j : ℕ) : {m + 1 - 1} ⊆ stageCoords (m + 1) j :=
  Finset.singleton_subset_iff.2 (StableSymmetryType.last_mem_stageCoords (Nat.succ_pos m) j)

/-- The lift of the reflection goes to the element of the splitting. -/
theorem extendedStageEquiv_element (L : T.ReflectionLift) (j : ℕ) :
    T.extendedStageEquiv j (L.element j) =
      T.toStableSymmetryType.extendedMap (m + 1) (singleton_subset_stageCoords m j)
        L.toSplitting.element := by
  refine Subtype.ext (Prod.ext (congrArg Prod.fst (L.extendedHom_element j) :) ?_)
  change T.stageHom j _ (T.extendedFst j (L.element j)) = _
  rw [L.extendedFst_element]
  refine Subtype.ext ?_
  refine (DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h) _ _ L.liftFst).trans ?_
  exact (DirectedSystem.map_map (f := fun _ _ h => T.inclLE _ _ h) _ _ L.liftFst).symm

variable (T)

/-- The homomorphism from the group of the stage without the last original coordinate to
`Ĥ_{n+j}`. -/
def stageLowerHom (j : ℕ) :
    T.toStableSymmetryType.pullback ((stageCoords (m + 1) j).erase m) →* T.extendedGroup j :=
  (T.extendedStageEquiv j).symm.toMonoidHom.comp
    ((T.toStableSymmetryType.toExtended _ _
        (StableSymmetryType.disjoint_stageCoords (m + 1) j)).comp
      (T.toStableSymmetryType.pullbackMap (Finset.erase_subset _ _)))

theorem extendedStageEquiv_stageLowerHom (j : ℕ)
    (g : T.toStableSymmetryType.pullback ((stageCoords (m + 1) j).erase m)) :
    T.extendedStageEquiv j (T.stageLowerHom j g) =
      T.toStableSymmetryType.toExtended _ _ (StableSymmetryType.disjoint_stageCoords (m + 1) j)
        (T.toStableSymmetryType.pullbackMap (Finset.erase_subset _ _) g) :=
  (T.extendedStageEquiv j).apply_symm_apply _

theorem stageLowerHom_mem (j : ℕ)
    (g : T.toStableSymmetryType.pullback ((stageCoords (m + 1) j).erase m)) :
    T.stageLowerHom j g ∈ T.lowerGroup j := by
  have hx := T.extendedStageEquiv_stageLowerHom j g
  have hsign : (T.extendedHom j (T.stageLowerHom j g)).1 = 1 :=
    congrArg (fun x : T.toStableSymmetryType.extended (stageCoords (m + 1) j) (m + 1) => x.1.1) hx
  refine ⟨hsign, fun a b hab => ?_⟩
  obtain ⟨ca, hca, hea⟩ := exists_stageCoordinate_eq (n := m + 1) (j := j) (p := a) (by omega)
  obtain ⟨cb, hcb, heb⟩ := exists_stageCoordinate_eq (n := m + 1) (j := j) (p := b) (by omega)
  have hout : ∀ (p : Fin (m + 1 + j)) (c : ℕ), stageCoordinate (m + 1) j c = p → m + j ≤ (p : ℕ) →
      c ∉ (↑((stageCoords (m + 1) j).erase m) : Set ℕ) := fun p c he hp hc => by
    simp only [Finset.mem_coe, Finset.mem_erase, stageCoords, Finset.mem_union, Finset.mem_range,
      Finset.mem_Ico] at hc
    unfold stageCoordinate at he
    split_ifs at he <;> omega
  have key := T.matrix_stageHom_extendedFst j (bound_stageCoords (m + 1) j).symm
    (T.stageLowerHom j g) ⟨ca, lt_of_lt_of_eq hca (bound_stageCoords (m + 1) j).symm⟩
    ⟨cb, lt_of_lt_of_eq hcb (bound_stageCoords (m + 1) j).symm⟩
  have h2 : T.stageHom j (bound_stageCoords (m + 1) j).symm
      (T.extendedFst j (T.stageLowerHom j g)) = _ :=
    congrArg (fun x : T.toStableSymmetryType.extended (stageCoords (m + 1) j) (m + 1) => x.1.2) hx
  rw [h2] at key
  have hsupp := (T.toStableSymmetryType.supportedOn_incl (Set.Subset.refl _) (bound_mono
    (Finset.subset_union_left (s₂ := auxiliary (m + 1)))) (T.toStableSymmetryType.supportedOn_incl
      (Set.Subset.refl _) (bound_mono (Finset.erase_subset m (stageCoords (m + 1) j)))
      (T.toStableSymmetryType.supportedOn_of_mem_pullback g.2)))
    ⟨ca, lt_of_lt_of_eq hca (bound_stageCoords (m + 1) j).symm⟩
    ⟨cb, lt_of_lt_of_eq hcb (bound_stageCoords (m + 1) j).symm⟩
    (hab.imp (hout a ca hea) (hout b cb heb))
  have key' : blockDiagThree ((T.extendedHom j (T.stageLowerHom j g)).2 :
      Matrix (Fin (m + 1 + j)) (Fin (m + 1 + j)) ℝ)
          (((T.extendedHom j (T.stageLowerHom j g)).1 : ℤ) : ℝ)
      (Fin.castAdd 3 a) (Fin.castAdd 3 b) = if ca = cb then 1 else 0 := by
    refine Eq.trans ?_ ((key.symm.trans hsupp).trans (if_congr Fin.ext_iff rfl rfl))
    exact congrArg₂ (blockDiagThree _ _) (Fin.ext hea.symm) (Fin.ext heb.symm)
  rw [blockDiagThree_castAdd_castAdd] at key'
  rw [key']
  exact if_congr ⟨fun e => Fin.ext (by rw [← hea, ← heb, e]), fun e =>
    stageCoordinate_inj hca hcb (by rw [hea, heb, e])⟩ rfl rfl

theorem bijective_stageLowerHom (j : ℕ) :
    Function.Bijective fun g => (⟨T.stageLowerHom j g, T.stageLowerHom_mem j g⟩
        : T.lowerGroup j) := by
  have hinj : Function.Injective (T.stageLowerHom j) := by
    intro g g' h
    have h' := congrArg (T.extendedStageEquiv j) h
    rw [T.extendedStageEquiv_stageLowerHom, T.extendedStageEquiv_stageLowerHom] at h'
    have h2 := congrArg
      (fun x : T.toStableSymmetryType.extended (stageCoords (m + 1) j) (m + 1) => x.1.2) h'
    exact Subtype.ext (T.toStableSymmetryType.incl_injective _
      (T.toStableSymmetryType.incl_injective _ h2))
  refine ⟨fun g g' h => hinj (congrArg Subtype.val h), fun x => ?_⟩
  set U := (stageCoords (m + 1) j).erase m with hU
  set e := T.stageHom j (bound_stageCoords (m + 1) j).symm (T.extendedFst j x.1) with he
  have hUs : U ⊆ stageCoords (m + 1) j ∪ auxiliary (m + 1) :=
    (Finset.erase_subset _ _).trans Finset.subset_union_left
  have hsupp : SupportedOn (U : Set ℕ) (T.toStableSymmetryType.matrix _ e) := by
    intro a b hab
    rw [he, T.matrix_stageHom_extendedFst, x.2.1, Units.val_one, Int.cast_one]
    have hlow : ∀ c : Fin (bound (stageCoords (m + 1) j ∪ auxiliary (m + 1))),
        (c : ℕ) ∉ (U : Set ℕ) → m + j ≤ stageCoordinate (m + 1) j c := fun c hc => by
      have hcl := lt_of_lt_of_eq c.2 (bound_stageCoords (m + 1) j)
      simp only [hU, Finset.mem_coe, Finset.mem_erase, stageCoords, Finset.mem_union,
        Finset.mem_range, Finset.mem_Ico] at hc
      unfold stageCoordinate
      split_ifs <;> omega
    refine (supportedBelow_blockDiagThree x.2.2 _ _ (hab.imp (hlow a) (hlow b))).trans ?_
    refine if_congr ⟨fun e => Fin.ext (stageCoordinate_inj ?_ ?_ (congrArg Fin.val e)),
      fun e => by rw [e]⟩ rfl rfl <;>
      exact lt_of_lt_of_eq (Fin.is_lt _) (bound_stageCoords (m + 1) j)
  obtain ⟨y, hy⟩ := T.toStableSymmetryType.exists_incl_eq (bound_mono hUs) e fun a b hab =>
    hsupp a b (hab.imp (fun h hc => h (lt_bound hc)) fun h hc => h (lt_bound hc))
  have hyU : y ∈ T.toStableSymmetryType.pullback U := fun a b hab => by
    have h := T.toStableSymmetryType.matrix_incl (bound_mono hUs) y
    rw [hy] at h
    have h' := congrFun (congrFun h ⟨a, a.2.trans_le (bound_mono hUs)⟩)
      ⟨b, b.2.trans_le (bound_mono hUs)⟩
    rw [hsupp _ _ hab] at h'
    simpa [extendMatrix, Fin.ext_iff] using h'.symm
  refine ⟨⟨y, hyU⟩, Subtype.ext ((T.extendedStageEquiv j).injective ?_)⟩
  rw [T.extendedStageEquiv_stageLowerHom]
  refine Subtype.ext (Prod.ext x.2.1.symm ?_)
  change T.toStableSymmetryType.incl _ (T.toStableSymmetryType.incl _ y) = e
  rw [T.toStableSymmetryType.incl_trans, ← hy]

/-- `H_{n+j-1}` is the group of the stage without the last original coordinate. -/
def lowerStageEquiv (j : ℕ) :
    T.toStableSymmetryType.pullback ((stageCoords (m + 1) j).erase m) ≃* T.lowerGroup j :=
  MulEquiv.ofBijective ((T.stageLowerHom j).codRestrict _ (T.stageLowerHom_mem j))
    (T.bijective_stageLowerHom j)

theorem stageIndex_lt {j : ℕ} (c : ((stageCoords (m + 1) j).erase m : Finset ℕ)) :
    stageCoordinate (m + 1) j c < m + j := by
  have hc := c.2
  simp only [Finset.mem_erase, stageCoords, Finset.mem_union, Finset.mem_range,
      Finset.mem_Ico] at hc
  unfold stageCoordinate
  split_ifs <;> omega

/-- The matching of the coordinates of a stage other than the last original one with those of
`ℝ^{m+j}`, for `n = m + 1`. -/
def lowerIndexEquiv (m j : ℕ) :
    ((stageCoords (m + 1) j).erase m : Finset ℕ) ≃ Fin (m + j) :=
  Equiv.ofBijective (fun c => ⟨stageCoordinate (m + 1) j c, stageIndex_lt c⟩) <| by
    refine ⟨fun c d h => Subtype.ext (congrArg Subtype.val ((stageIndexEquiv (m + 1) j).injective
      (a₁ := ⟨c, Finset.mem_of_mem_erase c.2⟩) (a₂ := ⟨d, Finset.mem_of_mem_erase d.2⟩)
      (Fin.ext (congrArg Fin.val h :))) :), fun p => ?_⟩
    obtain ⟨c, hc, he⟩ := exists_mem_stageCoords_eq (n := m + 1) (j := j) ⟨p, by omega⟩
    refine ⟨⟨c, Finset.mem_erase.2 ⟨fun hcm => ?_, hc⟩⟩, Fin.ext he⟩
    subst hcm
    simp only [stageCoordinate] at he
    split_ifs at he <;> omega

/-- The identification lies over the matching of coordinates. -/
theorem lowerRep_lowerStageEquiv (j : ℕ)
    (g : T.toStableSymmetryType.pullback ((stageCoords (m + 1) j).erase m))
    (a b : ((stageCoords (m + 1) j).erase m : Finset ℕ)) :
    (T.toStableSymmetryType.pullbackRho _ g : Matrix _ _ ℝ) a b =
      (T.lowerRep j (T.lowerStageEquiv j g) : Matrix (Fin (m + j)) (Fin (m + j)) ℝ)
        (lowerIndexEquiv m j a) (lowerIndexEquiv m j b) := by
  let P := T.toStableSymmetryType
  have hx := T.extendedStageEquiv_stageLowerHom j g
  have key := T.extendedRho_extendedStageEquiv j (T.stageLowerHom j g)
    ⟨a, Finset.mem_of_mem_erase a.2⟩ ⟨b, Finset.mem_of_mem_erase b.2⟩
  rw [hx] at key
  refine Eq.trans ?_ key
  have hl : bound ((stageCoords (m + 1) j).erase m) ≤
      bound (stageCoords (m + 1) j ∪ auxiliary (m + 1)) :=
    bound_mono ((Finset.erase_subset _ _).trans Finset.subset_union_left)
  show P.matrix _ g.1 _ _ = P.matrix _ (P.incl _ (P.incl _ g.1)) _ _
  rw [P.incl_trans, P.matrix_incl]
  simp [extendMatrix, lt_bound a.2, lt_bound b.2]

/-- The identification of the lower groups is continuous. -/
theorem continuous_lowerStageEquiv (j : ℕ) : Continuous (T.lowerStageEquiv j) := by
  let e : T.extendedGroup j ≃ₜ T.toStableSymmetryType.extended (stageCoords (m + 1) j) (m + 1) :=
    (T.isHomeomorph_extendedStageEquiv j).homeomorph
  have h : Continuous fun g => e.symm
      (T.toStableSymmetryType.toExtended _ _ (StableSymmetryType.disjoint_stageCoords (m + 1) j)
        (T.toStableSymmetryType.pullbackMap (Finset.erase_subset m (stageCoords (m + 1) j)) g)) :=
    e.symm.continuous.comp ((T.toStableSymmetryType.continuous_toExtended _ _ _).comp
      (T.toStableSymmetryType.continuous_pullbackMap _))
  refine (h.congr fun g => e.injective ?_).subtype_mk (T.stageLowerHom_mem j)
  rw [e.apply_symm_apply]
  exact (T.extendedStageEquiv_stageLowerHom j g).symm

end SymmetryType.Stabilization
