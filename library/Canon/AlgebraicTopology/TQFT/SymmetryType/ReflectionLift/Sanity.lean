import Canon.AlgebraicTopology.TQFT.SymmetryType.Defs.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.Extended.Sanity
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift
import Canon.AlgebraicTopology.TQFT.SymmetryType.ReflectionLift.Witnesses.OrthogonalRep
import Canon.Lemmas.StableHomotopy.PlaneLift
import Canon.Lemmas.SymmetryType.ExtendedKernel
import Canon.Lemmas.SymmetryType.LowerConjugation
import Canon.Lemmas.SymmetryType.ReflectionLiftSpin
import Canon.Lemmas.SymmetryType.SpinTower

/-!
# Tests for the splitting off of a reflection

The lift of the reflection is the same for all choices of the three central lifts, has the image
`[e a₁ a₂ a₃]` of (3.25) under every lift of the spin group, is an involution
of sign `-1` and lies outside the subgroup `H_{n-1}`, which it centralises. The splitting
homomorphism is injective, lies over `(ε, A) ↦ (ε, diag(A, ε))` and restricts to the inclusion on
`H_{n-1}`. For the tower of the groups `O(m)` the lift exists, is the only element over
`(-1, r)`, and the group `H_{n-1}` is `O(n - 1)`; for that of the groups `SO(m)` it is
`SO(n - 1)`, split off as `(A, s) ↦ diag(A, s)`. Every stabilization has exactly one lift.
-/

namespace SymmetryType.ReflectionLiftSanity

open Matrix Stabilization

/-! ### Values of the rotations -/

/-- For `n = 1` the quarter turn takes `e` to `a₁` and `a₁` to `-e`. -/
theorem quarterTurn_zero : quarterTurn 0 = !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quarterTurn, signedPerm_apply, splittingCoord, Equiv.swap_apply_def, Fin.ext_iff]

/-- For `n = 1` the half turn negates `a₁` and `a₂`. -/
theorem halfTurn_zero : halfTurn 0 = diagonal ![1, -1, -1, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [halfTurn, signedPerm_apply]

/-- In dimension `2` the auxiliary direction is the second coordinate. -/
theorem lastReflection_two :
    (lastReflection 2 : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lastReflection]

/-- The reflection in the auxiliary direction negates one coordinate: its determinant is `-1`. -/
theorem det_lastReflection (N : ℕ) :
    (lastReflection (N + 1) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ).det = -1 := by
  show (diagonal fun i : Fin (N + 1) => if (i : ℕ) + 1 = N + 1 then (-1 : ℝ) else 1).det = -1
  rw [det_diagonal, Fin.prod_univ_castSucc]
  simp [fun i : Fin N => (ne_of_lt i.2)]

section

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-! ### The lift of the reflection -/

/-- The lift of the reflection does not depend on the choice of the central lifts. -/
theorem element_eq (L L' : T.ReflectionLift) (k : ℕ) : L.element k = L'.element k :=
  by rw [Subsingleton.elim L L']

/-- Any three central lifts of the rotations give the lift of the reflection. -/
theorem extendedFst_lift_eq (L : T.ReflectionLift) {x y p : T.group 3}
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = halfTurn m)
    (hp : (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m)
    (cx : (T.ρ 3).CentralisesKer x) (cy : (T.ρ 3).CentralisesKer y)
    (cp : (T.ρ 3).CentralisesKer p) :
    T.extendedFst 0 L.lift = x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹) := by
  rw [Subsingleton.elim L (ReflectionLift.ofLifts x y p hx hy hp cx cy cp)]
  rfl

/-- The element of `H_{n+3}` under the lift acts by `diag(r, -I₃)`: it negates the three further
coordinates and not only one of them. -/
theorem coe_ρ_element (L : T.ReflectionLift) (k : ℕ) :
    (T.ρ (k + 3) (T.extendedFst k (L.element k)) :
        Matrix (Fin (m + 1 + k + 3)) (Fin (m + 1 + k + 3)) ℝ) =
      blockDiagThree (lastReflection (m + 1 + k) : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
        (-1) := by
  rw [T.ρ_extendedFst, coe_signBlock, L.extendedHom_element]
  simp

/-- The lift has sign `-1`, so it is not the identity and is not in the copy of `H_{n+k}`. -/
theorem sign_element (L : T.ReflectionLift) (k : ℕ) :
    (T.extendedHom k (L.element k)).1 = -1 ∧ L.element k ≠ 1 := by
  have h : (T.extendedHom k (L.element k)).1 = -1 := by rw [L.extendedHom_element]
  exact ⟨h, fun e => by rw [e, map_one] at h; exact absurd (show (1 : ℤˣ) = -1 from h) (by decide)⟩

/-- The lift is not in `H_{n+k-1}`. -/
theorem element_notMem_lowerGroup (L : T.ReflectionLift) (k : ℕ) :
    L.element k ∉ T.lowerGroup k := fun h => by
  have h' : (T.extendedHom k (L.element k)).1 = 1 := h.1
  rw [(sign_element L k).1] at h'
  exact absurd h' (by decide)

/-- The lifts form a compatible family for the homomorphisms `î`. -/
theorem extendedIncl_element (L : T.ReflectionLift) (k : ℕ) :
    T.extendedIncl k (L.element k) = L.element (k + 1) :=
  rfl

/-! ### The group `H_{n+k-1}` -/

/-- The homomorphism `î` takes `H_{n+k-1}` into `H_{n+k}`, over the block embedding. -/
theorem extendedIncl_mem_lowerGroup (k : ℕ) (g : T.lowerGroup k) :
    T.extendedIncl k g.1 ∈ T.lowerGroup (k + 1) := by
  refine ⟨g.2.1, fun i j hij => ?_⟩
  show succDiag ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) i j = _
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [(Fin.succ_ne_zero j).symm]
  | succ i =>
    induction j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j =>
      have hij' : m + k ≤ (i : ℕ) ∨ m + k ≤ (j : ℕ) := by
        rcases hij with h | h <;> simp only [Fin.val_succ] at h
        · exact Or.inl (by omega)
        · exact Or.inr (by omega)
      rw [succDiag_succ_succ, g.2.2 i j hij']
      simp

/-- An element of `H_{n+k-1}` fixes the auxiliary direction. -/
theorem lowerGroup_fixes_last (k : ℕ) (g : T.lowerGroup k) :
    ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
        ⟨m + k, by omega⟩ ⟨m + k, by omega⟩ = 1 :=
  (g.2.2 _ _ (Or.inl le_rfl)).trans (if_pos rfl)

/-- `ρ_{n+k-1}` is the block of `ρ_{n+k}` on the coordinates other than the auxiliary one, in the
same order. -/
theorem lowerRep_apply (k : ℕ) (g : T.lowerGroup k) (i j : Fin (m + k)) :
    (T.lowerRep k g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) i j =
      ((T.extendedHom k g.1).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
        ⟨i, by omega⟩ ⟨j, by omega⟩ :=
  rfl

/-- The kernel of `ρ_{n+k-1}` is the kernel of `ρ̂_{n+k}`: the internal symmetries. -/
theorem lowerRep_eq_one_iff (k : ℕ) (g : T.lowerGroup k) :
    T.lowerRep k g = 1 ↔ T.extendedHom k g.1 = 1 := by
  refine ⟨fun h => Prod.ext g.2.1 (Subtype.ext ?_), fun h => Subtype.ext ?_⟩
  · ext i j
    rw [Prod.snd_one, OneMemClass.coe_one, one_apply]
    by_cases hij : m + k ≤ (i : ℕ) ∨ m + k ≤ (j : ℕ)
    · exact g.2.2 i j hij
    · have hi : (i : ℕ) < m + k := by omega
      have hj : (j : ℕ) < m + k := by omega
      have e := (lowerRep_apply k g ⟨i, hi⟩ ⟨j, hj⟩).symm
      rw [h, OneMemClass.coe_one, one_apply] at e
      simpa [Fin.ext_iff] using e
  · ext i j
    rw [lowerRep_apply, h, Prod.snd_one, OneMemClass.coe_one, OneMemClass.coe_one, one_apply,
      one_apply]
    simp [Fin.ext_iff]

/-! ### The splitting homomorphism -/

/-- The splitting homomorphism is the inclusion on `H_{n+k-1}`. -/
theorem splitting_one (L : T.ReflectionLift) (k : ℕ) (g : T.lowerGroup k) :
    L.splitting k (g, 1) = g.1 := by
  show g.1 * L.signHom k 1 = g.1
  rw [map_one, mul_one]

/-- The splitting homomorphism takes `-1` to the lift of the reflection. -/
theorem splitting_neg_one (L : T.ReflectionLift) (k : ℕ) :
    L.splitting k (1, -1) = L.element k := by
  show (1 : T.extendedGroup k) * L.signHom k (-1) = L.element k
  rw [one_mul, L.signHom_neg_one]

/-- The sign of `φ(g, s)` is `s`. -/
theorem sign_splitting (L : T.ReflectionLift) (k : ℕ) (g : T.lowerGroup k) (s : ℤˣ) :
    (T.extendedHom k (L.splitting k (g, s))).1 = s := by
  show (T.extendedHom k (g.1 * L.signHom k s)).1 = s
  rw [map_mul, Prod.fst_mul, g.2.1, one_mul]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [L.signHom_neg_one, L.extendedHom_element]

/-- The matrix of `φ(g, -1)` is `diag(A, -1)` for the matrix `A` of `g`: the auxiliary direction is
reflected. -/
theorem extendedHom_splitting_neg_one (L : T.ReflectionLift) (k : ℕ) (g : T.lowerGroup k) :
    T.extendedHom k (L.splitting k (g, -1)) =
      (-1, (T.extendedHom k g.1).2 * lastReflection (m + 1 + k)) := by
  show T.extendedHom k (g.1 * L.signHom k (-1)) = _
  rw [map_mul, L.signHom_neg_one, L.extendedHom_element]
  exact Prod.ext (by simp [g.2.1]) rfl

/-- The matrix of `φ(g, s)` is `diag(A, s)` for the matrix `A` of `g`. -/
theorem extendedHom_splitting_apply (L : T.ReflectionLift) (k : ℕ) (g : T.lowerGroup k) (s : ℤˣ)
    (i j : Fin (m + 1 + k)) :
    ((T.extendedHom k (L.splitting k (g, s))).2 :
        Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) i j =
      if h : (i : ℕ) < m + k ∧ (j : ℕ) < m + k then
        (T.lowerRep k g : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) ⟨i, h.1⟩ ⟨j, h.2⟩
      else if i = j then ((s : ℤ) : ℝ) else 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rw [splitting_one]
    split_ifs with h h'
    · exact (lowerRep_apply k g ⟨i, h.1⟩ ⟨j, h.2⟩).symm
    · rw [g.2.2 i j (by omega), if_pos h']
      simp
    · rw [g.2.2 i j (by omega), if_neg h']
  · rw [extendedHom_splitting_neg_one, Submonoid.coe_mul]
    show ((T.extendedHom k g.1).2.1 *
      diagonal fun l : Fin (m + 1 + k) => if (l : ℕ) + 1 = m + 1 + k then (-1 : ℝ) else 1) i j = _
    rw [mul_diagonal]
    by_cases h : (i : ℕ) < m + k ∧ (j : ℕ) < m + k
    · rw [dif_pos h, if_neg (by omega), mul_one]
      exact (lowerRep_apply k g ⟨i, h.1⟩ ⟨j, h.2⟩).symm
    · rw [dif_neg h, g.2.2 i j (by omega)]
      by_cases h' : i = j
      · subst h'
        rw [if_pos rfl, if_pos rfl, if_pos (by omega)]
        simp
      · rw [if_neg h', if_neg h', zero_mul]

/-- The splitting homomorphism is injective. -/
theorem splitting_injective (L : T.ReflectionLift) (k : ℕ) :
    Function.Injective (L.splitting k) := by
  rintro ⟨g, s⟩ ⟨g', s'⟩ h
  have hs : s = s' := by rw [← sign_splitting L k g s, h, sign_splitting]
  subst hs
  have h' : g.1 * L.signHom k s = g'.1 * L.signHom k s := h
  exact Prod.ext (Subtype.ext (mul_right_cancel h')) rfl

/-- The splitting homomorphisms commute with the homomorphisms `î`, as Proposition 3.30 says. -/
theorem extendedIncl_splitting (L : T.ReflectionLift) (k : ℕ) (g : T.lowerGroup k) (s : ℤˣ) :
    T.extendedIncl k (L.splitting k (g, s)) =
      L.splitting (k + 1) (⟨T.extendedIncl k g.1, extendedIncl_mem_lowerGroup k g⟩, s) := by
  show T.extendedIncl k (g.1 * L.signHom k s) = T.extendedIncl k g.1 * L.signHom (k + 1) s
  rw [map_mul]
  congr 1
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp
  · rw [L.signHom_neg_one, L.signHom_neg_one]; rfl

/-- The splitting map sends the class of a point of the join to the class of its image. -/
theorem splittingMap_proj (L : T.ReflectionLift) (k : ℕ)
    (x : MilnorJoin.Point (T.lowerGroup k × ℤˣ)) :
    L.splittingMap k (MilnorJoin.proj _ x) =
      MilnorJoin.proj _ (MilnorJoin.mapFun (L.splitting k).toMonoidHom x) :=
  rfl

/-- The spaces of the splitting map are classifying spaces: both groups act freely on contractible
joins, of which the source and the target are the orbit spaces, and the map is covered by a
continuous map of the joins that is equivariant along `φ`. -/
theorem splittingMap_classifying (L : T.ReflectionLift) (k : ℕ) :
    ContractibleSpace (MilnorJoin.Point (T.lowerGroup k × ℤˣ)) ∧
      ContractibleSpace (MilnorJoin.Point (T.extendedGroup k)) ∧
      (∀ (g : T.lowerGroup k × ℤˣ) (x : MilnorJoin.Point (T.lowerGroup k × ℤˣ)),
        g • x = x → g = 1) ∧
      (∀ (g : T.extendedGroup k) (y : MilnorJoin.Point (T.extendedGroup k)), g • y = y → g = 1) ∧
      ∃ F : C(MilnorJoin.Point (T.lowerGroup k × ℤˣ), MilnorJoin.Point (T.extendedGroup k)),
        (∀ g x, F (g • x) = L.splitting k g • F x) ∧
          ∀ x, L.splittingMap k (MilnorJoin.proj _ x) = MilnorJoin.proj _ (F x) :=
  ⟨inferInstance, inferInstance, fun _ _ h => MilnorJoin.eq_one_of_smul_eq h,
    fun _ _ h => MilnorJoin.eq_one_of_smul_eq h,
    ⟨MilnorJoin.mapFun (L.splitting k).toMonoidHom,
      MilnorJoin.continuous_mapFun (L.splitting k).continuous_toFun⟩,
    fun g x => MilnorJoin.mapFun_smul (L.splitting k).toMonoidHom g x, fun _ => rfl⟩

/-- On `BH_{n+k-1}` the splitting map is induced by the inclusion of the stabilizer of the
auxiliary direction in `Ĥ_{n+k}`. -/
theorem inl_splittingMap (L : T.ReflectionLift) (k : ℕ) (x : MilnorJoin.Point (T.lowerGroup k)) :
    L.splittingMap k (MilnorJoin.proj _ (MilnorJoin.mapFun (MonoidHom.inl _ ℤˣ) x)) =
      MilnorJoin.proj _ (MilnorJoin.mapFun (T.lowerGroup k).subtype x) := by
  rw [splittingMap_proj, ← MilnorJoin.mapFun_comp]
  congr 2
  exact MonoidHom.ext fun g => splitting_one L k g

/-- Followed by the map of the sign `Ĥ_{n+k} → {±1}`, the splitting map is the projection to
`B{±1}`. -/
theorem sign_splittingMap (L : T.ReflectionLift) (k : ℕ)
    (x : MilnorJoin.Point (T.lowerGroup k × ℤˣ)) (y : MilnorJoin.Point (T.extendedGroup k))
    (h : L.splittingMap k (MilnorJoin.proj _ x) = MilnorJoin.proj _ y) :
    MilnorJoin.proj ℤˣ (MilnorJoin.mapFun ((MonoidHom.fst _ _).comp (T.extendedHom k)) y) =
      MilnorJoin.proj ℤˣ (MilnorJoin.mapFun (MonoidHom.snd (T.lowerGroup k) ℤˣ) x) := by
  obtain ⟨g, hg⟩ := Quotient.exact h.symm
  refine Quotient.sound ⟨((MonoidHom.fst _ _).comp (T.extendedHom k)) g, ?_⟩
  show ((MonoidHom.fst _ _).comp (T.extendedHom k)) g •
    MilnorJoin.mapFun (MonoidHom.snd (T.lowerGroup k) ℤˣ) x = _
  rw [← show g • MilnorJoin.mapFun (L.splitting k).toMonoidHom x = y from hg,
    MilnorJoin.mapFun_smul, ← MilnorJoin.mapFun_comp]
  congr 2
  exact MonoidHom.ext fun q => (sign_splitting L k q.1 q.2).symm

end

/-! ### The image in terms of the spin group -/

section Spin

open CliffordAlgebra

variable {m : ℕ}

/-- The lift of the reflection has the image `[e a₁ a₂ a₃]`, with the sign `+e`, under every
homomorphism of the spin group over the covering that commutes with the internal symmetries. -/
theorem exists_extendedFst_lift_eq_spin {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} {T : S.Stabilization} (L : T.ReflectionLift)
    (s : SymmetryType.SpinLift (T.ρ 3)) :
    ∃ z : spinOfPinPlus (m + 1 + 3),
      (((z : pinPlus (m + 1 + 3)) : (CliffordAlgebra (sumSquaresForm (m + 1 + 3)))ˣ) :
          CliffordAlgebra (sumSquaresForm (m + 1 + 3))) =
        ι _ (coordVec m 0) * ι _ (coordVec m 1) * ι _ (coordVec m 2) * ι _ (coordVec m 3) ∧
      T.extendedFst 0 L.lift = s.toHom z := by
  have h1 : ∀ i, coordVec m i ⬝ᵥ coordVec m i = 1 := fun i => by simp [coordVec_dotProduct]
  obtain ⟨q, ⟨hq, hK⟩, -⟩ := T.existsUnique_spinProduct 3 (by omega)
  have hs : s.toHom = q.comp (MonoidHom.inl _ _) :=
    spinHom_unique (by omega) s.ρ_toHom (fun z => hq z 1) (fun z κ hκ => s.commute_ker z κ hκ)
      fun z => centralisesKer_spinProduct hK z
  let z := vectorPair _ _ (h1 0) (h1 1) * vectorPair _ _ (h1 2) (h1 3)
  have hz : pinValue (z : pinPlus (m + 1 + 3)) =
      ι _ (coordVec m 0) * ι _ (coordVec m 1) * ι _ (coordVec m 2) * ι _ (coordVec m 3) :=
    (mul_assoc _ _ _).symm
  exact ⟨z, hz, by rw [hs]; exact ((L.eq_lift_iff hq hK hz L.lift).1 rfl).2⟩

/-- The reflection in `e` of a vector of `ℝ^{n+3}`. -/
def reflectVec (m : ℕ) (v : Fin (m + 1 + 3) → ℝ) : Fin (m + 1 + 3) → ℝ :=
  v - (2 * (coordVec m 0 ⬝ᵥ v)) • coordVec m 0

theorem reflectVec_dotProduct_self {v : Fin (m + 1 + 3) → ℝ} (hv : v ⬝ᵥ v = 1) :
    reflectVec m v ⬝ᵥ reflectVec m v = 1 := by
  simp only [reflectVec, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    coordVec_dotProduct, if_true, smul_eq_mul, hv, dotProduct_comm v (coordVec m 0)]
  ring

/-- The product `e a₁ a₂ a₃` moves a vector orthogonal to `a₁, a₂, a₃` to its reflection in `e`. -/
theorem ι_quadruple_mul {v : Fin (m + 1 + 3) → ℝ} (hv : ∀ i : Fin 4, i ≠ 0 → coordVec m i ⬝ᵥ v = 0) :
    letI E : Fin 4 → CliffordAlgebra (sumSquaresForm (m + 1 + 3)) := fun i => ι _ (coordVec m i)
    E 0 * E 1 * E 2 * E 3 * ι _ v = ι _ (reflectVec m v) * (E 0 * E 1 * E 2 * E 3) := by
  simp only
  set E : Fin 4 → CliffordAlgebra (sumSquaresForm (m + 1 + 3)) := fun i => ι _ (coordVec m i)
    with hE
  set V := ι (sumSquaresForm (m + 1 + 3)) v with hV
  have sq : E 0 * E 0 = 1 := by
    rw [hE]; simp only
    rw [ι_sq_scalar, sumSquaresForm_apply, coordVec_dotProduct, if_pos rfl, map_one]
  have anti : ∀ i : Fin 4, i ≠ 0 → E i * V = -(V * E i) := fun i hi => by
    rw [eq_neg_iff_add_eq_zero, hE, hV]; simp only
    rw [ι_mul_ι_add_swap, polar_sumSquaresForm, hv i hi, mul_zero, map_zero]
  have he : E 0 * V = -(ι _ (reflectVec m v) * E 0) := by
    have h : E 0 * V * E 0 = -ι _ (reflectVec m v) := by
      rw [hE, hV]; simp only
      rw [ι_sandwich _ _ (by simp [coordVec_dotProduct]), ← map_neg, reflectVec, neg_sub]
    calc E 0 * V = E 0 * V * E 0 * E 0 := by rw [mul_assoc (E 0 * V), sq, mul_one]
      _ = -(ι _ (reflectVec m v) * E 0) := by rw [h, neg_mul]
  calc E 0 * E 1 * E 2 * E 3 * V = E 0 * E 1 * E 2 * -(V * E 3) := by
        rw [mul_assoc _ (E 3), anti 3 (by decide)]
    _ = -(E 0 * E 1 * (E 2 * V) * E 3) := by simp only [mul_assoc, mul_neg]
    _ = E 0 * (E 1 * V) * E 2 * E 3 := by
        rw [anti 2 (by decide)]; simp only [mul_assoc, mul_neg, neg_mul, neg_neg]
    _ = -(E 0 * V * E 1 * E 2 * E 3) := by
        rw [anti 1 (by decide)]; simp only [mul_assoc, mul_neg, neg_mul]
    _ = ι _ (reflectVec m v) * (E 0 * E 1 * E 2 * E 3) := by
        rw [he]; simp only [mul_assoc, neg_mul, neg_neg]

/-- Conjugation by the lift is the automorphism of Proposition 3.13 on the image of the spin group:
it carries the product of two unit vectors of `ℝⁿ` to the product of their reflections in `e`, as
conjugation by `e` in `Pin⁺` does. -/
theorem extendedFst_conj_lift_spin {H : Type} [Group H] [TopologicalSpace H]
    {S : SymmetryType (m + 1) H} {T : S.Stabilization} (L : T.ReflectionLift)
    (s : SymmetryType.SpinLift (T.ρ 3)) (v w : Fin (m + 1 + 3) → ℝ) (hv : v ⬝ᵥ v = 1)
    (hw : w ⬝ᵥ w = 1) (hv' : ∀ i : Fin 4, i ≠ 0 → coordVec m i ⬝ᵥ v = 0)
    (hw' : ∀ i : Fin 4, i ≠ 0 → coordVec m i ⬝ᵥ w = 0) :
    T.extendedFst 0 L.lift * s.toHom (vectorPair v w hv hw) * (T.extendedFst 0 L.lift)⁻¹ =
      s.toHom (vectorPair (reflectVec m v) (reflectVec m w) (reflectVec_dotProduct_self hv)
        (reflectVec_dotProduct_self hw)) := by
  obtain ⟨z, hz, he⟩ := exists_extendedFst_lift_eq_spin L s
  rw [he, ← map_mul, ← map_inv, ← map_mul]
  congr 1
  rw [mul_inv_eq_iff_eq_mul]
  refine Subtype.ext (Subtype.ext (Units.ext ?_))
  simp only [Subgroup.coe_mul, Units.val_mul, vectorPair_val, hz]
  rw [← mul_assoc, ι_quadruple_mul hv', mul_assoc (ι _ (reflectVec m v)), ι_quadruple_mul hw']
  simp only [mul_assoc]

end Spin

section

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization}

/-! ### The automorphism given by the lift -/

/-- Conjugation by the lift fixes the internal symmetries. -/
theorem commute_element_of_extendedHom_eq_one (L : T.ReflectionLift) (k : ℕ) {g : T.extendedGroup k}
    (hg : T.extendedHom k g = 1) : Commute g (L.element k) :=
  L.commute_element k ⟨g, by rw [hg]; rfl, by
    rw [hg, Prod.snd_one, OneMemClass.coe_one]; exact supportedBelow_one _⟩

set_option synthInstance.maxHeartbeats 80000 in
/-- Conjugation by the lift keeps the sign and conjugates the rotation by the reflection. -/
theorem extendedHom_conj_element (L : T.ReflectionLift) (k : ℕ) (g : T.extendedGroup k) :
    T.extendedHom k (L.element k * g * (L.element k)⁻¹) =
      ((T.extendedHom k g).1,
        lastReflection (m + 1 + k) * (T.extendedHom k g).2 *
          (lastReflection (m + 1 + k))⁻¹) := by
  rw [map_mul, map_mul, map_inv, L.extendedHom_element]
  exact Prod.ext (mul_inv_cancel_comm _ _) rfl

/-- The half turn in the plane of `a₁` and `a₃` may be used in place of that in the plane of `a₁`
and `a₂`: it gives the same lift. -/
theorem extendedFst_lift_eq_otherHalfTurn (L : T.ReflectionLift) {x y p : T.group 3}
    (hx : (T.ρ 3 x : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = quarterTurn m)
    (hy : (T.ρ 3 y : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      signedPerm 1 fun j => if (j : ℕ) = m + 1 ∨ (j : ℕ) = m + 3 then -1 else 1)
    (hp : (T.ρ 3 p : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) = planeSwap m)
    (cx : (T.ρ 3).CentralisesKer x) (cy : (T.ρ 3).CentralisesKer y)
    (cp : (T.ρ 3).CentralisesKer p) :
    T.extendedFst 0 L.lift = x * y * x⁻¹ * y⁻¹ * (p * (x * y * x⁻¹ * y⁻¹) * p⁻¹) := by
  obtain ⟨-, y₀, -, ⟨-, hy₀, -⟩, ⟨-, cy₀, -⟩, -⟩ := L.exists_extendedFst_lift
  rw [extendedFst_lift_eq L hx hy₀ hp cx cy₀ cp]
  set z := p * x * p⁻¹ with hz
  have hρz : (T.ρ 3 z : Matrix (Fin (m + 1 + 3)) (Fin (m + 1 + 3)) ℝ) =
      signedPerm (Equiv.swap (splittingCoord m 2) (splittingCoord m 3))
        fun j => if (j : ℕ) = m + 3 then -1 else 1 := by
    rw [hz, map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, ReflectionLift.coe_ρ_inv,
      hx, hp, planeSwap, quarterTurn, transpose_signedPerm, signedPerm_mul, signedPerm_mul]
    congr 1
    · rw [← Equiv.swap_apply_apply]
      simp [Equiv.Perm.mul_apply, splittingCoord_inj, Equiv.swap_apply_def]
    · funext j
      rcases index_cases j with hj | ⟨l, rfl⟩
      · simp [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, swap_of_lt hj,
          show (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 3 by omega]
      · simp only [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, swap_splittingCoord,
          val_splittingCoord, Pi.one_apply, add_right_inj]
        fin_cases l <;> simp [Equiv.swap_apply_def]
  have hzx : T.ρ 3 (z * x * z⁻¹) = T.ρ 3 x := Subtype.ext (by
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, ReflectionLift.coe_ρ_inv, hρz, hx,
      quarterTurn, transpose_signedPerm, signedPerm_mul, signedPerm_mul]
    congr 1
    · rw [← Equiv.swap_apply_apply]
      simp [splittingCoord_inj, Equiv.swap_apply_def]
    · funext j
      rcases index_cases j with hj | ⟨l, rfl⟩
      · simp [Equiv.swap_inv, swap_of_lt hj,
          show (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 3 by omega]
      · simp only [Equiv.swap_inv, swap_splittingCoord, val_splittingCoord, add_right_inj]
        fin_cases l <;> simp [Equiv.swap_apply_def])
  have hzy : T.ρ 3 (z * y₀ * z⁻¹) = T.ρ 3 y := Subtype.ext (by
    rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul, ReflectionLift.coe_ρ_inv, hρz,
      hy₀, hy, halfTurn, transpose_signedPerm, signedPerm_mul, signedPerm_mul]
    congr 1
    · simp
    · funext j
      rcases index_cases j with hj | ⟨l, rfl⟩
      · simp [Equiv.swap_inv, swap_of_lt hj,
          show (j : ℕ) ≠ m + 1 ∧ (j : ℕ) ≠ m + 2 ∧ (j : ℕ) ≠ m + 3 by omega]
      · simp only [Equiv.swap_inv, Equiv.Perm.coe_one, id_eq, swap_splittingCoord,
          val_splittingCoord, add_right_inj]
        fin_cases l <;> simp [Equiv.swap_apply_def])
  obtain ⟨k, hk, he⟩ := MonoidHom.exists_eq_mul_ker hzx
  have hpp : T.ρ 3 (p * p) = 1 := Subtype.ext (by
    rw [map_mul, Submonoid.coe_mul, hp, planeSwap, signedPerm_mul, OneMemClass.coe_one,
      ← diagonal_one, ← signedPerm_one]
    congr 1
    · refine Equiv.ext fun j => ?_
      rcases index_cases j with hj | ⟨l, rfl⟩
      · simp [Equiv.Perm.mul_apply, swap_of_lt hj]
      · simp only [Equiv.Perm.mul_apply, swap_splittingCoord, Equiv.Perm.coe_one, id_eq]
        fin_cases l <;> rfl
    · funext j
      simp)
  have hpz : p * z * p⁻¹ = x := by
    calc p * z * p⁻¹ = p * p * x * (p * p)⁻¹ := by rw [hz]; group
      _ = x * (p * p) * (p * p)⁻¹ := by rw [(cx _ hpp).eq]
      _ = x := by group
  have hkk : k * k = 1 := by
    have h1 : p * k * p⁻¹ = k := by rw [(cp k hk).eq]; group
    have hk' : k = x⁻¹ * (z * x * z⁻¹) := by rw [he]; group
    have h2 : p * k * p⁻¹ = z⁻¹ * (x * z * x⁻¹) := by
      calc p * k * p⁻¹ = p * (x⁻¹ * (z * x * z⁻¹)) * p⁻¹ := by rw [← hk']
        _ = (p * x * p⁻¹)⁻¹ * ((p * z * p⁻¹) * (p * x * p⁻¹) * (p * z * p⁻¹)⁻¹) := by group
        _ = z⁻¹ * (x * z * x⁻¹) := by rw [hpz, ← hz]
    rw [h1] at h2
    calc k * k = k * (z⁻¹ * (x * z * x⁻¹)) := by rw [← h2]
      _ = k * z⁻¹ * (x * k) * (k⁻¹ * z * x⁻¹) := by group
      _ = k * z⁻¹ * (z * x * z⁻¹) * (k⁻¹ * z * x⁻¹) := by rw [he]
      _ = k * x * (z⁻¹ * k⁻¹) * (z * x⁻¹) := by group
      _ = 1 := by
        have hzk : Commute z⁻¹ k⁻¹ := ((cp.mul cx).mul cp.inv).inv k⁻¹ (by rw [map_inv, hk, inv_one])
        rw [hzk.eq, ← (cx k hk).eq]
        group
  have hzc : z * (x * y₀ * x⁻¹ * y₀⁻¹) * z⁻¹ = x * y₀ * x⁻¹ * y₀⁻¹ := by
    have hρ : T.ρ 3 (y₀ * x * y₀⁻¹) = T.ρ 3 x⁻¹ := Subtype.ext (by
      simp only [map_mul, Submonoid.coe_mul, ReflectionLift.coe_ρ_inv, hx, hy₀]
      exact halfTurn_mul_quarterTurn_mul)
    obtain ⟨w, hw, hwe⟩ := MonoidHom.exists_eq_mul_ker hρ
    have hc : x * y₀ * x⁻¹ * y₀⁻¹ = x * w⁻¹ * x := by
      calc x * y₀ * x⁻¹ * y₀⁻¹ = x * (y₀ * x * y₀⁻¹)⁻¹ := by group
        _ = x * w⁻¹ * x := by rw [hwe]; group
    have cz : (T.ρ 3).CentralisesKer z := (cp.mul cx).mul cp.inv
    have hzw : z * w⁻¹ * z⁻¹ = w⁻¹ := by
      rw [(cz w⁻¹ (by rw [map_inv, hw, inv_one])).eq]; group
    have hxk : Commute x k := cx k hk
    have hwk : Commute w k := by
      have cw : (T.ρ 3).CentralisesKer (x * (y₀ * x * y₀⁻¹)) := cx.mul (cx.conj y₀)
      rw [hwe, mul_inv_cancel_left] at cw
      exact cw k hk
    rw [hc]
    calc z * (x * w⁻¹ * x) * z⁻¹ = (z * x * z⁻¹) * (z * w⁻¹ * z⁻¹) * (z * x * z⁻¹) := by group
      _ = x * (k * w⁻¹) * (x * k) := by rw [he, hzw]; group
      _ = x * w⁻¹ * (k * x) * k := by rw [← hwk.inv_left.eq]; group
      _ = x * w⁻¹ * (x * k) * k := by rw [hxk.eq]
      _ = x * w⁻¹ * x * (k * k) := by group
      _ = x * w⁻¹ * x := by rw [hkk, mul_one]
  have key : x * y * x⁻¹ * y⁻¹ = x * y₀ * x⁻¹ * y₀⁻¹ := by
    have h1 : x * y * x⁻¹ * y⁻¹ = x * (z * y₀ * z⁻¹) * x⁻¹ * (z * y₀ * z⁻¹)⁻¹ :=
      (MonoidHom.commutator_eq_of_apply_eq cx cx cy rfl hzy.symm)
    have h2 : (z⁻¹ * x * z) * y₀ * (z⁻¹ * x * z)⁻¹ * y₀⁻¹ = x * y₀ * x⁻¹ * y₀⁻¹ :=
      MonoidHom.commutator_eq_of_apply_eq cx (by simpa using cx.conj z⁻¹) cy₀ (by
        have h := congrArg (fun a => (T.ρ 3 z)⁻¹ * a * T.ρ 3 z) hzx
        simpa [mul_assoc] using h.symm) rfl
    rw [h1, ← hzc, ← h2]
    group
  rw [key]

end

/-! ### The tower of the groups `O(m)` -/

/-- The rotations used for the splitting are orthogonal and special. -/
theorem mem_orthogonalGroup_rotations (m : ℕ) :
    quarterTurn m ∈ orthogonalGroup (Fin (m + 1 + 3)) ℝ ∧
      halfTurn m ∈ orthogonalGroup (Fin (m + 1 + 3)) ℝ ∧
      planeSwap m ∈ orthogonalGroup (Fin (m + 1 + 3)) ℝ := by
  have h : ∀ (σ : Equiv.Perm (Fin (m + 1 + 3))) (s : Fin (m + 1 + 3) → ℝ), (∀ j, s j * s j = 1) →
      signedPerm σ s ∈ orthogonalGroup (Fin (m + 1 + 3)) ℝ := fun σ s hs => by
    rw [mem_orthogonalGroup_iff, transpose_signedPerm, signedPerm_mul, mul_inv_cancel,
      signedPerm_one, ← diagonal_one]
    exact congrArg _ (funext fun j => hs _)
  exact ⟨h _ _ fun j => by split_ifs <;> norm_num, h _ _ fun j => by split_ifs <;> norm_num,
    h _ _ fun j => by simp⟩

/-- For the tower of the groups `O(m)` a lift exists. -/
theorem nonempty_reflectionLift_full (m : ℕ) :
    Nonempty (Stabilization.full (m + 1)).ReflectionLift := by
  obtain ⟨ht, hf, hs⟩ := mem_orthogonalGroup_rotations m
  have hc : ∀ x, ((Stabilization.full (m + 1)).ρ 3).CentralisesKer x := fun x z hz => by
    rw [show z = 1 from hz]; exact Commute.one_right _
  exact ⟨ReflectionLift.ofLifts ⟨quarterTurn m, ht⟩ ⟨halfTurn m, hf⟩ ⟨planeSwap m, hs⟩
    rfl rfl rfl (hc _) (hc _) (hc _)⟩

/-- For the tower of the groups `O(m)` the lift is the element over `(-1, r)`. -/
theorem element_full (m k : ℕ) (L : (Stabilization.full (m + 1)).ReflectionLift)
    (x : (Stabilization.full (m + 1)).extendedGroup k)
    (hx : (Stabilization.full (m + 1)).extendedHom k x = (-1, lastReflection (m + 1 + k))) :
    L.element k = x :=
  (ExtendedSanity.bijective_extendedHom_full (m + 1) k).1 ((L.extendedHom_element k).trans hx.symm)

/-- For the tower of the groups `O(m)` the group `H_{n-1}` is `O(n - 1)`. -/
theorem bijective_lowerRep_full (m k : ℕ) :
    Function.Bijective ((Stabilization.full (m + 1)).lowerRep k) := by
  constructor
  · refine (injective_iff_map_eq_one _).2 fun g hg => Subtype.ext ?_
    exact (ExtendedSanity.bijective_extendedHom_full (m + 1) k).1
      (((lowerRep_eq_one_iff k g).1 hg).trans (map_one _).symm)
  · intro A
    have hN : m + 1 + k = m + k + 1 := by omega
    let e : Fin (m + 1 + k) ≃ Fin (m + k) ⊕ Fin 1 := (finCongr hN).trans finSumFinEquiv.symm
    let B : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ :=
      (fromBlocks (A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) 0 0 1).submatrix e e
    have hB : B ∈ orthogonalGroup (Fin (m + 1 + k)) ℝ := by
      rw [mem_orthogonalGroup_iff, transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose,
        fromBlocks_multiply]
      simp [(mem_orthogonalGroup_iff (Fin (m + k)) ℝ).1 A.2]
    obtain ⟨x, hx⟩ := (ExtendedSanity.bijective_extendedHom_full (m + 1) k).2 (1, ⟨B, hB⟩)
    have hmem : x ∈ (Stabilization.full (m + 1)).lowerGroup k := by
      refine ⟨by rw [hx], fun i j hij => ?_⟩
      rw [hx]
      show B i j = _
      obtain ⟨p, rfl⟩ := e.symm.surjective i
      obtain ⟨q, rfl⟩ := e.symm.surjective j
      simp only [B, submatrix_apply, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
      rcases p with p | p <;> rcases q with q | q
      · rcases hij with h | h
        · exact absurd h (by simp [e])
        · exact absurd h (by simp [e])
      · simp
      · simp
      · simp [one_apply]
    refine ⟨⟨x, hmem⟩, ?_⟩
    ext i j
    rw [lowerRep_apply, hx]
    show B _ _ = _
    have h1 : ∀ l : Fin (m + k), e ⟨l, by omega⟩ = Sum.inl l := fun l => by
      refine e.symm_apply_eq.1 ?_ |>.symm
      ext; simp [e]
    simp [B, h1]

/-- For the tower of the groups `SO(m)`, where `Ĥ_{n+k}` is `O(n + k)`, the element
`diag(-1, 1, …)` has sign `-1`, so it is outside `H_{n+k-1}`, as are all elements of sign `-1`. -/
theorem notMem_lowerGroup_special (m k : ℕ)
    (x : (Stabilization.special (m + 1)).extendedGroup k)
    (hx : (((Stabilization.special (m + 1)).extendedHom k x).2 :
      Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ).det = -1) :
    x ∉ (Stabilization.special (m + 1)).lowerGroup k := fun h => by
  have h' := ExtendedSanity.extendedHom_fst_special (m + 1) k x
  rw [hx, h.1] at h'
  norm_num at h'

/-- For the tower of the groups `SO(m)` the group `H_{n-1}` is `SO(n - 1)`: its matrices have
determinant one and every such matrix is one. With `extendedHom_splitting_apply` the splitting is
then `(A, s) ↦ diag(A, s)` from `SO(n - 1) × {±1}` to `O(n)`; for `n = 3`, from
`SO(2) × {±1}` to `O(3)`. -/
theorem bijOn_lowerRep_special (m k : ℕ) :
    Function.Injective ((Stabilization.special (m + 1)).lowerRep k) ∧
      ∀ A : orthogonalGroup (Fin (m + k)) ℝ,
        (A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det = 1 ↔
          ∃ g, (Stabilization.special (m + 1)).lowerRep k g = A := by
  refine ⟨(injective_iff_map_eq_one _).2 fun g hg => Subtype.ext
    ((ExtendedSanity.bijective_extendedHom_snd_special (m + 1) k).1
      (a₂ := 1) (by
        show ((Stabilization.special (m + 1)).extendedHom k g.1).2 =
          ((Stabilization.special (m + 1)).extendedHom k 1).2
        rw [(lowerRep_eq_one_iff k g).1 hg, map_one])), fun A => ?_⟩
  have hN : m + 1 + k = m + k + 1 := by omega
  let e : Fin (m + 1 + k) ≃ Fin (m + k) ⊕ Fin 1 := (finCongr hN).trans finSumFinEquiv.symm
  let B : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ :=
    (fromBlocks (A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ) 0 0 1).submatrix e e
  have hBdet : B.det = (A : Matrix (Fin (m + k)) (Fin (m + k)) ℝ).det := by
    rw [det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one]
  have hB : B ∈ orthogonalGroup (Fin (m + 1 + k)) ℝ := by
    rw [mem_orthogonalGroup_iff, transpose_submatrix, submatrix_mul_equiv, fromBlocks_transpose,
      fromBlocks_multiply]
    simp [(mem_orthogonalGroup_iff (Fin (m + k)) ℝ).1 A.2]
  have h1 : ∀ l : Fin (m + k), e ⟨l, by omega⟩ = Sum.inl l := fun l => by
    refine e.symm_apply_eq.1 ?_ |>.symm
    ext; simp [e]
  have hblock : ∀ i j : Fin (m + 1 + k), m + k ≤ (i : ℕ) ∨ m + k ≤ (j : ℕ) →
      B i j = if i = j then 1 else 0 := by
    intro i j hij
    obtain ⟨p, rfl⟩ := e.symm.surjective i
    obtain ⟨q, rfl⟩ := e.symm.surjective j
    simp only [B, submatrix_apply, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq]
    rcases p with p | p <;> rcases q with q | q
    · rcases hij with h | h
      · exact absurd h (by simp [e])
      · exact absurd h (by simp [e])
    · simp
    · simp
    · simp [one_apply]
  constructor
  · intro hA
    obtain ⟨x, hx⟩ := (ExtendedSanity.bijective_extendedHom_snd_special (m + 1) k).2 ⟨B, hB⟩
    have hx' : ((Stabilization.special (m + 1)).extendedHom k x).2 = ⟨B, hB⟩ := hx
    have hε : ((Stabilization.special (m + 1)).extendedHom k x).1 = 1 := by
      rcases Int.units_eq_one_or ((Stabilization.special (m + 1)).extendedHom k x).1 with h | h
      · exact h
      · have h' := ExtendedSanity.extendedHom_fst_special (m + 1) k x
        rw [h, hx'] at h'
        simp [hBdet, hA] at h'
        norm_num at h'
    refine ⟨⟨x, hε, fun i j hij => ?_⟩, ?_⟩
    · rw [hx']
      exact hblock i j hij
    · ext i j
      rw [lowerRep_apply, hx']
      simp [B, h1]
  · rintro ⟨g, rfl⟩
    have hg : (((Stabilization.special (m + 1)).extendedHom k g.1).2 :
        Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) = B := by
      ext i j
      by_cases h : (i : ℕ) < m + k ∧ (j : ℕ) < m + k
      · show _ = fromBlocks _ 0 0 1 (e i) (e j)
        rw [show e i = Sum.inl ⟨i, h.1⟩ from h1 ⟨i, h.1⟩, show e j = Sum.inl ⟨j, h.2⟩ from
          h1 ⟨j, h.2⟩, fromBlocks_apply₁₁, lowerRep_apply]
      · rw [hblock i j (by omega), g.2.2 i j (by omega)]
    rw [← hBdet, ← hg, ← ExtendedSanity.extendedHom_fst_special (m + 1) k g.1, g.2.1]
    simp

/-- The splitting `SO(2) × {±1} → O(3)` is `(A, s) ↦ diag(A, s)`. -/
theorem splitting_special_three (L : (Stabilization.special (2 + 1)).ReflectionLift)
    (g : (Stabilization.special (2 + 1)).lowerGroup 0) (s : ℤˣ) :
    let A := ((Stabilization.special (2 + 1)).lowerRep 0 g : Matrix (Fin (2 + 0)) (Fin (2 + 0)) ℝ)
    (((Stabilization.special (2 + 1)).extendedHom 0 (L.splitting 0 (g, s))).2 :
        Matrix (Fin (2 + 1 + 0)) (Fin (2 + 1 + 0)) ℝ) =
      !![A 0 0, A 0 1, 0; A 1 0, A 1 1, 0; 0, 0, ((s : ℤ) : ℝ)] := by
  ext i j
  rw [extendedHom_splitting_apply]
  fin_cases i <;> fin_cases j <;> simp

/-! ### The tower of the spin groups -/

/-- For `n = 1` the double transposition exchanges `e, a₂` and `a₁, a₃`. -/
theorem planeSwap_zero :
    planeSwap 0 = !![0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [planeSwap, signedPerm_apply, splittingCoord, Equiv.swap_apply_def, Fin.ext_iff]

/-- The three lifts in the spin tower lie over the rotations of the splitting. -/
theorem stageRep_spinLifts :
    (SpinTower.stageRep 3 SpinTower.spinTurn : Matrix (Fin (0 + 1 + 3)) (Fin (0 + 1 + 3)) ℝ) =
        quarterTurn 0 ∧
      (SpinTower.stageRep 3 SpinTower.spinFlip : Matrix (Fin (0 + 1 + 3)) (Fin (0 + 1 + 3)) ℝ) =
        halfTurn 0 ∧
      (SpinTower.stageRep 3 SpinTower.spinSwap : Matrix (Fin (0 + 1 + 3)) (Fin (0 + 1 + 3)) ℝ) =
        planeSwap 0 :=
  ⟨SpinTower.stageRep_spinTurn.trans quarterTurn_zero.symm,
    SpinTower.stageRep_spinFlip.trans halfTurn_zero.symm,
    SpinTower.stageRep_spinSwap.trans planeSwap_zero.symm⟩

/-- For the tower of the spin groups, fermions in dimension one with the internal symmetry `-1`, a
lift exists. -/
theorem nonempty_reflectionLift_spinTower :
    ∃ (S : SymmetryType (0 + 1) ℤˣ) (hS : S.ρ = 1),
      Nonempty (SpinTower.stabilization S hS).ReflectionLift ∧
        SpinTower.negOne 3 ≠ 1 := by
  obtain ⟨S, hS⟩ := DefsSanity.exists_symmetryType_ρ_eq_one
  exact ⟨S, hS, ⟨ReflectionLift.ofLifts SpinTower.spinTurn SpinTower.spinFlip SpinTower.spinSwap
    stageRep_spinLifts.1 stageRep_spinLifts.2.1 stageRep_spinLifts.2.2
    (SpinTower.centralisesKer 3 _) (SpinTower.centralisesKer 3 _) (SpinTower.centralisesKer 3 _)⟩,
    SpinTower.negOne_ne_one 3⟩

/-- For the tower of the spin groups the image of the lift is the product of the gamma matrices of
`e, a₁, a₂, a₃`, not its negative. -/
theorem gammaPart_lift_spinTower (S : SymmetryType (0 + 1) ℤˣ) (hS : S.ρ = 1)
    (L : (SpinTower.stabilization S hS).ReflectionLift) :
    SymmetryType.gammaPart ((SpinTower.stabilization S hS).extendedFst 0 L.lift).1 =
      SpinTower.axisMatrix 0 * SpinTower.axisMatrix 1 * SpinTower.axisMatrix 2 *
        SpinTower.axisMatrix 3 := by
  rw [extendedFst_lift_eq L (x := SpinTower.spinTurn) (y := SpinTower.spinFlip)
    (p := SpinTower.spinSwap) stageRep_spinLifts.1 stageRep_spinLifts.2.1 stageRep_spinLifts.2.2
    (SpinTower.centralisesKer 3 _) (SpinTower.centralisesKer 3 _) (SpinTower.centralisesKer 3 _)]
  exact (congrArg₂ (· * ·) SpinTower.gammaPart_spinCommutator
    SpinTower.gammaPart_spinConjugate).trans ((neg_mul_neg _ _).trans (mul_assoc _ _ _).symm)

/-- On `B{±1}` the splitting map of the tower of the spin groups is induced by a homomorphism
that takes `-1` to an element over the product `e a₁ a₂ a₃`, the lift by `+e`; the lift by `-e`
has the opposite product and gives another map. -/
theorem inr_splittingMap_spinTower (S : SymmetryType (0 + 1) ℤˣ) (hS : S.ρ = 1)
    (L : (SpinTower.stabilization S hS).ReflectionLift) :
    ∃ f : ℤˣ →* (SpinTower.stabilization S hS).extendedGroup 0,
      SymmetryType.gammaPart ((SpinTower.stabilization S hS).extendedFst 0 (f (-1))).1 =
          SpinTower.axisMatrix 0 * SpinTower.axisMatrix 1 * SpinTower.axisMatrix 2 *
            SpinTower.axisMatrix 3 ∧
        ∀ x : MilnorJoin.Point ℤˣ,
          L.splittingMap 0 (MilnorJoin.proj _ (MilnorJoin.mapFun (MonoidHom.inr _ ℤˣ) x)) =
            MilnorJoin.proj _ (MilnorJoin.mapFun f x) := by
  refine ⟨(L.splitting 0).toMonoidHom.comp (MonoidHom.inr _ ℤˣ), ?_, fun x => ?_⟩
  · rw [show (L.splitting 0).toMonoidHom.comp (MonoidHom.inr _ ℤˣ) (-1) = L.lift from
      splitting_neg_one L 0]
    exact gammaPart_lift_spinTower S hS L
  · rw [splittingMap_proj, ← MilnorJoin.mapFun_comp]

section Existence

open SymmetryType.PlaneLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}

private theorem planeTurn_half_pi {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    planeTurn i j (Real.pi / 2) =
      signedPerm (Equiv.swap i j) fun x => if x = j then -1 else 1 := by
  refine Matrix.ext_of_mulVec_single fun k => funext fun r => ?_
  by_cases hi : k = i
  · subst hi
    simp [planeTurn_mulVec_left h, signedPerm_apply, h, Pi.single_apply]
  · by_cases hj : k = j
    · subst hj
      by_cases hr : r = i <;>
        simp [planeTurn_mulVec_right h, signedPerm_apply, hr]
    · simp [planeTurn_mulVec_of_ne hi hj, signedPerm_apply, hj, Pi.single_apply,
        Equiv.swap_apply_of_ne_of_ne hi hj]

private theorem planeTurn_pi {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    planeTurn i j Real.pi = signedPerm 1 fun x => if x = i ∨ x = j then -1 else 1 := by
  refine Matrix.ext_of_mulVec_single fun k => funext fun r => ?_
  by_cases hi : k = i
  · subst hi
    by_cases hr : r = k <;>
      simp [planeTurn_mulVec_left h, signedPerm_apply, hr]
  · by_cases hj : k = j
    · subst hj
      by_cases hr : r = k <;>
        simp [planeTurn_mulVec_right h, signedPerm_apply, hr]
    · simp [planeTurn_mulVec_of_ne hi hj, signedPerm_apply, hi, hj, Pi.single_apply]

private theorem splittingCoord_inj_ne {a b : Fin 4} (h : a ≠ b) :
    splittingCoord m a ≠ splittingCoord m b := fun e =>
  h (Fin.ext (by simpa [splittingCoord] using congrArg Fin.val e))

/-- Every stabilization of a symmetry type has exactly one lift of the reflection: the three
rotations have lifts that commute with the internal symmetries, as a compact linear group over
`SO(n + 3)` contains the one-parameter groups perpendicular to its kernel. -/
theorem nonempty_unique_reflectionLift (T : S.Stabilization) :
    Nonempty (Unique T.ReflectionLift) := by
  have := T.compactSpace 3
  have := T.isTopologicalGroup 3
  obtain ⟨N, f, hf, hfi⟩ := T.exists_faithful 3
  obtain ⟨M, φ, hφ, hφi⟩ := MonoidHom.exists_faithful_orthogonalGroup f hf hfi
  have : T2Space (T.group 3) := T2Space.of_injective_continuous hφi hφ
  obtain ⟨F, -, hρ, -, hconj⟩ := exists_planeLifts hφ (T.continuous_ρ 3) hφi fun A hA => by
    obtain ⟨g, hg⟩ := T.specialOrthogonal_le 3 A.1
      (Matrix.mem_specialOrthogonalGroup_iff.2 ⟨A.2, hA⟩)
    exact ⟨g, Subtype.ext hg⟩
  have hcent : ∀ (i j : Fin (m + 1 + 3)) (θ : ℝ), (T.ρ 3).CentralisesKer (F i j θ) :=
    fun i j θ z hz => (mul_inv_eq_iff_eq_mul.1 (hconj z i j i j θ (by simp [hz]))).symm
  let c := splittingCoord m
  refine ⟨@uniqueOfSubsingleton _ _ (Stabilization.ReflectionLift.ofLifts
    (F (c 0) (c 1) (Real.pi / 2)) (F (c 1) (c 2) Real.pi)
    (F (c 0) (c 2) (Real.pi / 2) * F (c 1) (c 3) (Real.pi / 2) * F (c 2) (c 3) Real.pi)
    ?_ ?_ ?_ (hcent _ _ _) (hcent _ _ _) (((hcent _ _ _).mul (hcent _ _ _)).mul (hcent _ _ _)))⟩
  · rw [hρ _ _ _ (splittingCoord_inj_ne (by decide)), planeTurn_half_pi (splittingCoord_inj_ne (by decide)),
      quarterTurn]
    congr 1
    funext x
    simp [splittingCoord, Fin.ext_iff]
  · rw [hρ _ _ _ (splittingCoord_inj_ne (by decide)), planeTurn_pi (splittingCoord_inj_ne (by decide)),
      halfTurn]
    congr 1
    funext x
    simp [splittingCoord, Fin.ext_iff]
  · rw [map_mul, map_mul, Submonoid.coe_mul, Submonoid.coe_mul,
      hρ _ _ _ (splittingCoord_inj_ne (by decide)), hρ _ _ _ (splittingCoord_inj_ne (by decide)),
      hρ _ _ _ (splittingCoord_inj_ne (by decide)), planeTurn_half_pi (splittingCoord_inj_ne (by decide)),
      planeTurn_half_pi (splittingCoord_inj_ne (by decide)),
      planeTurn_pi (splittingCoord_inj_ne (by decide)), signedPerm_mul, signedPerm_mul, mul_one,
      planeSwap]
    congr 1
    funext x
    simp only [splittingCoord, Equiv.Perm.coe_one, id_eq, Equiv.swap_apply_def, Fin.ext_iff,
      Pi.one_apply]
    split_ifs <;> simp_all

end Existence

section Pullback

/-! ### The pullback square of `H_{n+k-1}` -/

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The auxiliary direction of `ℝ^{n+k}`: its last coordinate vector. -/
def auxiliaryVector (k : ℕ) : Fin (m + 1 + k) → ℝ :=
  Pi.single ⟨m + k, by omega⟩ 1

/-- An element of `Ĥ_{n+k}` is in `H_{n+k-1}` exactly when its sign is `1` and its matrix fixes the
auxiliary vector. -/
theorem mem_lowerGroup_iff_fixes (k : ℕ) (x : T.extendedGroup k) :
    x ∈ T.lowerGroup k ↔ (T.extendedHom k x).1 = 1 ∧
      ((T.extendedHom k x).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) *ᵥ auxiliaryVector k =
        auxiliaryVector k := by
  set A := ((T.extendedHom k x).2 : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) with hA
  let e : Fin (m + 1 + k) := ⟨m + k, by omega⟩
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, funext fun i => ?_⟩
    rw [auxiliaryVector, mulVec_single_one, col_apply, Pi.single_apply]
    exact h2 i e (Or.inr le_rfl)
  · rintro ⟨h1, h2⟩
    have h3 : Aᵀ *ᵥ auxiliaryVector k = auxiliaryVector k :=
      calc Aᵀ *ᵥ auxiliaryVector k = Aᵀ *ᵥ (A *ᵥ auxiliaryVector k) := by rw [h2]
        _ = auxiliaryVector k := by
          rw [mulVec_mulVec, (mem_orthogonalGroup_iff' _ ℝ).1 (T.extendedHom k x).2.2, one_mulVec]
    refine ⟨h1, fun i j hij => ?_⟩
    rcases hij with h | h
    · obtain rfl : i = e := Fin.ext (show (i : ℕ) = m + k by omega)
      have := congrFun h3 j
      rw [auxiliaryVector, mulVec_single_one, col_apply, transpose_apply, Pi.single_apply] at this
      exact this.trans (by simp [e, eq_comm])
    · obtain rfl : j = e := Fin.ext (show (j : ℕ) = m + k by omega)
      have := congrFun h2 i
      rw [auxiliaryVector, mulVec_single_one, col_apply, Pi.single_apply] at this
      exact this

/-- The square (2.22) for `m = n + k - 1`: in some copy of `H_{n+k}` in `Ĥ_{n+k}` over
`A ↦ (1, A)`, the group `H_{n+k-1}` is the preimage under `ρ_{n+k}` of the stabilizer of the
auxiliary vector. So nothing depends on `H_{n+k}` being taken as a kernel. -/
theorem lowerGroup_eq_preimage_stabilizer (k : ℕ) :
    ∃ j : T.group k →* T.extendedGroup k, Function.Injective j ∧ Continuous j ∧
      (∀ h, T.extendedHom k (j h) = (1, T.ρ k h)) ∧
      (∀ h, j h ∈ T.lowerGroup k ↔
        (T.ρ k h : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ) *ᵥ auxiliaryVector k =
          auxiliaryVector k) ∧
      ∀ x ∈ T.lowerGroup k, ∃ h, j h = x := by
  obtain ⟨j, hinj, hc, hj, hsurj⟩ := T.exists_extendedGroup_hom k
  refine ⟨j, hinj, hc, hj, fun h => ?_, fun x hx => hsurj x hx.1⟩
  rw [mem_lowerGroup_iff_fixes, hj]
  exact and_iff_right rfl

/-- The stabilizer in `H_{n+k+1}` of its auxiliary vector is `H_{n+k}` again, with `ρ_{n+k}` as its
homomorphism to `O(n + k)`: the pullback of a stabilization gives back the group below. -/
theorem exists_group_equiv_lowerGroup_succ (k : ℕ) :
    ∃ φ : T.group k ≃* T.lowerGroup (k + 1), Continuous φ ∧ Continuous φ.symm ∧
      ∀ g (i j : Fin (m + (k + 1))),
        (T.lowerRep (k + 1) (φ g) : Matrix (Fin (m + (k + 1))) (Fin (m + (k + 1))) ℝ) i j =
          (T.ρ k g : Matrix (Fin (m + 1 + k)) (Fin (m + 1 + k)) ℝ)
            (Fin.cast (by omega) i) (Fin.cast (by omega) j) := by
  obtain ⟨hu⟩ := nonempty_unique_reflectionLift T
  obtain ⟨h, hh, -⟩ := hu.default.exists_movesToFront k
  obtain ⟨ψ, h₁, h₂⟩ := hh.exists_inverse
  exact ⟨{ toFun := hh.lowerConjugate, invFun := ψ, left_inv := h₁, right_inv := h₂,
           map_mul' := map_mul _ },
    hh.lowerConjugate.continuous_toFun, ψ.continuous_toFun,
    fun g i j => congrFun (congrFun (hh.lowerRep_lowerConjugate g) i) j⟩

end Pullback

end SymmetryType.ReflectionLiftSanity
