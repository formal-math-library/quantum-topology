/-
Tests for the notions of `Canon.CategoryTheory.Monoidal.Fusion.ModularData`.

* Rules: the trace of the identity is the dimension, traces are linear and cyclic, the twist
  scalar is the only scalar of the twist, and the twist of the unit is `1`.
* Links: with the twist read as an automorphism of the identity functor, these are the trace,
  the twist, the S-matrix with a dual on its first index, the sums and the non-degeneracy of
  `Canon.TensorCat.Modular`, `Canon.TensorCat.ModularRep` and `Canon.TensorCat.GaussSum`.
* Values: graded lines with the braiding `2 ^ (a c)`, super lines with either twist, the three
  fermion category, and the category of `ℤ/2` with the trivial braiding, which is not modular.
-/
import Canon.CategoryTheory.Monoidal.Fusion.ModularData
import Canon.CategoryTheory.Monoidal.Fusion.ModularData.Widening.ExampleThreeFermion
import Canon.Lemmas.CategoryTheory.RibbonGradedLines
import Canon.Lemmas.Pivotal.Ribbon
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.FPdimComparison
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.TensorCat.GaussSum
import Canon.TensorCat.ModularRep

namespace ModularDataSanity

open CartanMatrix

section Dynkin

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The edge multiplicity is at least `1`. -/
theorem one_le_dynkinEdgeMultiplicity (A : Matrix ι ι ℤ) : 1 ≤ A.dynkinEdgeMultiplicity :=
  le_max_left _ _

/-- Each product `A i j * A j i` over distinct nodes is at most the edge multiplicity. -/
theorem toNat_mul_le_dynkinEdgeMultiplicity (A : Matrix ι ι ℤ) {i j : ι} (hij : i ≠ j) :
    (A i j * A j i).toNat ≤ A.dynkinEdgeMultiplicity := by
  unfold Matrix.dynkinEdgeMultiplicity
  refine le_trans ?_ (le_max_right 1 _)
  have h := Finset.le_sup (f := fun p : ι × ι =>
    if p.1 = p.2 then 0 else (A p.1 p.2 * A p.2 p.1).toNat) (Finset.mem_univ (i, j))
  simpa [hij] using h

/-- The edge multiplicity is the least number `k ≥ 1` that bounds every product `A i j * A j i`
over distinct nodes. -/
theorem dynkinEdgeMultiplicity_le_iff (A : Matrix ι ι ℤ) (k : ℕ) :
    A.dynkinEdgeMultiplicity ≤ k ↔ 1 ≤ k ∧ ∀ i j, i ≠ j → A i j * A j i ≤ k := by
  constructor
  · intro h
    refine ⟨(one_le_dynkinEdgeMultiplicity A).trans h, fun i j hij => ?_⟩
    have h1 := (toNat_mul_le_dynkinEdgeMultiplicity A hij).trans h
    exact Int.toNat_le.1 h1
  · rintro ⟨hk, h⟩
    refine max_le hk (Finset.sup_le fun p _ => ?_)
    split_ifs with hp
    · exact Nat.zero_le _
    · exact Int.toNat_le.2 (h p.1 p.2 hp)

/-- The maximum is attained: either the edge multiplicity is `1`, or two distinct nodes are
joined by exactly that many edges. -/
theorem dynkinEdgeMultiplicity_eq_one_or_exists (A : Matrix ι ι ℤ) :
    A.dynkinEdgeMultiplicity = 1 ∨
      ∃ i j, i ≠ j ∧ A i j * A j i = A.dynkinEdgeMultiplicity := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2'⟩ := hcon
  have h2 : ∀ i j, i ≠ j → A i j * A j i ≠ A.dynkinEdgeMultiplicity := fun i j hij he =>
    h2' ⟨i, j, hij, he⟩
  have hlt : 1 < A.dynkinEdgeMultiplicity :=
    lt_of_le_of_ne (one_le_dynkinEdgeMultiplicity A) (Ne.symm h1)
  have hle : A.dynkinEdgeMultiplicity ≤ A.dynkinEdgeMultiplicity - 1 := by
    rw [dynkinEdgeMultiplicity_le_iff]
    refine ⟨by omega, fun i j hij => ?_⟩
    have h3 := toNat_mul_le_dynkinEdgeMultiplicity A hij
    have h4 := h2 i j hij
    have h5 : A i j * A j i ≤ A.dynkinEdgeMultiplicity := Int.toNat_le.1 h3
    have h6 : A i j * A j i < A.dynkinEdgeMultiplicity := lt_of_le_of_ne h5 h4
    have h7 : ((A.dynkinEdgeMultiplicity - 1 : ℕ) : ℤ) = (A.dynkinEdgeMultiplicity : ℤ) - 1 := by
      omega
    omega
  omega

/-- The edge multiplicity does not change when the Cartan matrix is transposed, that is, when the
arrows of the Dynkin diagram are reversed. -/
theorem dynkinEdgeMultiplicity_transpose (A : Matrix ι ι ℤ) :
    A.transpose.dynkinEdgeMultiplicity = A.dynkinEdgeMultiplicity := by
  refine le_antisymm ?_ ?_
  · rw [dynkinEdgeMultiplicity_le_iff]
    refine ⟨one_le_dynkinEdgeMultiplicity A, fun i j hij => ?_⟩
    have h := ((dynkinEdgeMultiplicity_le_iff A _).1 le_rfl).2 j i (Ne.symm hij)
    simpa [Matrix.transpose_apply] using h
  · rw [dynkinEdgeMultiplicity_le_iff]
    refine ⟨one_le_dynkinEdgeMultiplicity _, fun i j hij => ?_⟩
    have h := ((dynkinEdgeMultiplicity_le_iff A.transpose _).1 le_rfl).2 j i (Ne.symm hij)
    simpa [Matrix.transpose_apply] using h

/-- The edge multiplicity does not depend on the numbering of the nodes. -/
theorem dynkinEdgeMultiplicity_reindex {κ : Type*} [Fintype κ] [DecidableEq κ] (e : ι ≃ κ)
    (A : Matrix ι ι ℤ) :
    (Matrix.reindex e e A).dynkinEdgeMultiplicity = A.dynkinEdgeMultiplicity := by
  refine le_antisymm ?_ ?_
  · rw [dynkinEdgeMultiplicity_le_iff]
    refine ⟨one_le_dynkinEdgeMultiplicity A, fun i j hij => ?_⟩
    exact ((dynkinEdgeMultiplicity_le_iff A _).1 le_rfl).2 _ _ (fun h => hij (e.symm.injective h))
  · rw [dynkinEdgeMultiplicity_le_iff]
    refine ⟨one_le_dynkinEdgeMultiplicity _, fun i j hij => ?_⟩
    have h := ((dynkinEdgeMultiplicity_le_iff (Matrix.reindex e e A) _).1 le_rfl).2 (e i) (e j)
      (fun h => hij (e.injective h))
    simpa using h

/-- A diagram with a single node has no pair of distinct nodes; its edge multiplicity is `1`. -/
theorem dynkinEdgeMultiplicity_of_subsingleton [Subsingleton ι] (A : Matrix ι ι ℤ) :
    A.dynkinEdgeMultiplicity = 1 :=
  le_antisymm ((dynkinEdgeMultiplicity_le_iff A 1).2
    ⟨le_rfl, fun i j hij => absurd (Subsingleton.elim i j) hij⟩) (one_le_dynkinEdgeMultiplicity A)

/-- A simply laced diagram has edge multiplicity `1`. -/
theorem dynkinEdgeMultiplicity_of_isSimplyLaced {A : Matrix ι ι ℤ} (h : A.IsSimplyLaced) :
    A.dynkinEdgeMultiplicity = 1 := by
  refine le_antisymm ((dynkinEdgeMultiplicity_le_iff A 1).2 ⟨le_rfl, fun i j hij => ?_⟩)
    (one_le_dynkinEdgeMultiplicity A)
  rcases h hij with h1 | h1 <;> rcases h (Ne.symm hij) with h2 | h2 <;>
    rw [h1, h2] <;> norm_num

/-- If the edge multiplicity is at most `3`, two distinct nodes are joined by `0`, `1`, `2` or
`3` edges (a negative product counts as no edge). -/
theorem mul_mem_of_dynkinEdgeMultiplicity_le_three {A : Matrix ι ι ℤ}
    (h : A.dynkinEdgeMultiplicity ≤ 3) {i j : ι} (hij : i ≠ j) :
    (A i j * A j i).toNat ∈ ({0, 1, 2, 3} : Finset ℕ) := by
  have h1 := (toNat_mul_le_dynkinEdgeMultiplicity A hij).trans h
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-! ### Values on the Cartan matrices of the simple Lie algebras -/

/-- Type `A₁`, a single node: `m = 1`. -/
theorem dynkin_A1 : (A 1).dynkinEdgeMultiplicity = 1 := by decide

/-- Type `Aₙ`: `m = 1`. -/
theorem dynkin_A (n : ℕ) : (A n).dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_of_isSimplyLaced (isSimplyLaced_A n)

/-- Type `Dₙ`: `m = 1`. -/
theorem dynkin_D (n : ℕ) : (D n).dynkinEdgeMultiplicity = 1 :=
  dynkinEdgeMultiplicity_of_isSimplyLaced (isSimplyLaced_D n)

/-- Types `E₆`, `E₇`, `E₈`: `m = 1`. -/
theorem dynkin_E :
    E₆.dynkinEdgeMultiplicity = 1 ∧ E₇.dynkinEdgeMultiplicity = 1 ∧
      E₈.dynkinEdgeMultiplicity = 1 :=
  ⟨dynkinEdgeMultiplicity_of_isSimplyLaced isSimplyLaced_E₆,
    dynkinEdgeMultiplicity_of_isSimplyLaced isSimplyLaced_E₇,
    dynkinEdgeMultiplicity_of_isSimplyLaced isSimplyLaced_E₈⟩

/-- Type `Bₙ` with `n ≥ 2`: the last two nodes are joined by a double edge, `m = 2`. -/
theorem dynkin_B (n : ℕ) (hn : 2 ≤ n) : (B n).dynkinEdgeMultiplicity = 2 := by
  refine le_antisymm ((dynkinEdgeMultiplicity_le_iff _ 2).2 ⟨by norm_num, fun i j hij => ?_⟩) ?_
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [B, Matrix.of_apply]
    split_ifs <;> omega
  · have h := toNat_mul_le_dynkinEdgeMultiplicity (B n)
      (i := ⟨n - 2, by omega⟩) (j := ⟨n - 1, by omega⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega)
    have h2 : B n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * B n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
        2 := by
      simp only [B, Matrix.of_apply, Fin.mk.injEq]
      split_ifs <;> omega
    rw [h2] at h
    exact h

/-- Type `Cₙ` with `n ≥ 2`: the last two nodes are joined by a double edge, `m = 2`. -/
theorem dynkin_C (n : ℕ) (hn : 2 ≤ n) : (C n).dynkinEdgeMultiplicity = 2 := by
  refine le_antisymm ((dynkinEdgeMultiplicity_le_iff _ 2).2 ⟨by norm_num, fun i j hij => ?_⟩) ?_
  · have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
    simp only [C, Matrix.of_apply]
    split_ifs <;> omega
  · have h := toNat_mul_le_dynkinEdgeMultiplicity (C n)
      (i := ⟨n - 2, by omega⟩) (j := ⟨n - 1, by omega⟩) (by simp only [ne_eq, Fin.mk.injEq]; omega)
    have h2 : C n ⟨n - 2, by omega⟩ ⟨n - 1, by omega⟩ * C n ⟨n - 1, by omega⟩ ⟨n - 2, by omega⟩ =
        2 := by
      simp only [C, Matrix.of_apply, Fin.mk.injEq]
      split_ifs <;> omega
    rw [h2] at h
    exact h

/-- Type `F₄`: one double edge, `m = 2`. -/
theorem dynkin_F4 : F₄.dynkinEdgeMultiplicity = 2 := by decide

/-- Type `G₂`: a triple edge, `m = 3`. -/
theorem dynkin_G2 : G₂.dynkinEdgeMultiplicity = 3 := by decide

/-- The types with `m = 1` are the simply laced ones: the diagram `F₄` and `G₂` are not. -/
theorem dynkinEdgeMultiplicity_ne_one :
    F₄.dynkinEdgeMultiplicity ≠ 1 ∧ G₂.dynkinEdgeMultiplicity ≠ 1 := by decide

end Dynkin

end ModularDataSanity

namespace ModularDataSanity

universe v u

open CategoryTheory MonoidalCategory RibbonCategory

/-! ### Rules and links -/

section General

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C] [Preadditive C]

variable (C) in
/-- The twist of a ribbon category as an automorphism of the identity functor. -/
def twistNatIso : 𝟭 C ≅ 𝟭 C :=
  NatIso.ofComponents BalancedCategory.twist BalancedCategory.twist_naturality

omit [Preadditive C] in
/-- The twist of a ribbon category is a ribbon structure in the sense of `TensorCat.IsRibbon`. -/
theorem isRibbon_twistNatIso : TensorCat.IsRibbon (twistNatIso C) :=
  ⟨fun X Y => BalancedCategory.twist_tensor X Y,
    fun X => (RibbonCategory.twist_rightDual X).symm⟩

omit [Preadditive C] in
/-- The loop whose scalar is the quantum trace is the trace for the twist. -/
theorem loop_eq_ribbonTrace {X : C} (f : X ⟶ X) :
    η_ X Xᘁ ≫ (f ≫ canonicalPivotal X) ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ =
      TensorCat.ribbonTrace (twistNatIso C) f := by
  simp [canonicalPivotal, TensorCat.ribbonTrace, quantumTraceB,
    TensorCat.drinfeldMorphism, twistNatIso]

variable [Linear ℂ C] [IsAbsolutelySimple ℂ (𝟙_ C)]

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [IsAbsolutelySimple ℂ (𝟙_ C)] in
/-- The identity of an absolutely simple object is not zero. -/
theorem id_ne_zero (X : C) [IsAbsolutelySimple ℂ X] : 𝟙 X ≠ 0 :=
  @id_nonzero C _ _ X (IsAbsolutelySimple.toSimple ℂ)

/-- An endomorphism of an absolutely simple object is its scalar times the identity, and its
scalar is that of `TensorCat.endScalar`. -/
theorem scalar_eq_endScalar {X : C} [IsAbsolutelySimple ℂ X] (f : X ⟶ X) :
    IsAbsolutelySimple.scalar ℂ f = TensorCat.endScalar ℂ f := by
  have h := Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X) f)
  rw [TensorCat.algebraMap_end_apply] at h
  change IsAbsolutelySimple.scalar ℂ f • 𝟙 X = f at h
  conv_rhs => rw [← h]
  exact (TensorCat.endScalar_smul_id ℂ (id_ne_zero X) _).symm

/-- Link: the quantum trace is the scalar of the trace for the twist. -/
theorem qtrace_eq_ribbonTrace {X : C} (f : X ⟶ X) :
    qtrace f = TensorCat.endScalar ℂ (TensorCat.ribbonTrace (twistNatIso C) f) := by
  rw [qtrace, scalar_eq_endScalar, loop_eq_ribbonTrace]

/-- The quantum trace times the identity of the unit object is the trace. -/
theorem qtrace_smul_id {X : C} (f : X ⟶ X) :
    qtrace f • 𝟙 (𝟙_ C) = TensorCat.ribbonTrace (twistNatIso C) f := by
  rw [qtrace_eq_ribbonTrace]
  refine TensorCat.endScalar_smul_self ℂ ?_
  obtain ⟨a, ha⟩ := IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ C)
    (TensorCat.ribbonTrace (twistNatIso C) f)
  exact ⟨a, by rw [← ha, TensorCat.algebraMap_end_apply]⟩

/-- The trace of the identity is the quantum dimension. -/
theorem qtrace_id (X : C) : qtrace (𝟙 X) = qdim ℂ X := by
  simp only [qtrace, qdim, dim, Category.id_comp]

/-- The trace does not change under `f ≫ g ↦ g ≫ f`. -/
theorem qtrace_comm {X Y : C} (f : X ⟶ Y) (g : Y ⟶ X) :
    qtrace (f ≫ g) = qtrace (g ≫ f) := by
  rw [qtrace_eq_ribbonTrace, qtrace_eq_ribbonTrace, TensorCat.ribbonTrace_comm]

/-- The trace is linear in scalar multiples. -/
theorem qtrace_smul [MonoidalPreadditive C] [MonoidalLinear ℂ C] {X : C} (a : ℂ) (f : X ⟶ X) :
    qtrace (a • f) = a * qtrace f := by
  apply TensorCat.smul_id_injective ℂ (id_ne_zero (𝟙_ C))
  change qtrace (a • f) • 𝟙 (𝟙_ C) = (a * qtrace f) • 𝟙 (𝟙_ C)
  rw [mul_smul, qtrace_smul_id, qtrace_smul_id, TensorCat.ribbonTrace_smul]

/-- Link: the quantum dimension is the scalar of the dimension for the twist. -/
theorem qdim_eq_ribbonScalarDim (X : C) :
    qdim ℂ X = TensorCat.ribbonScalarDim ℂ (twistNatIso C) X := by
  rw [← qtrace_id, qtrace_eq_ribbonTrace]
  rfl

omit [IsAbsolutelySimple ℂ (𝟙_ C)] in
/-- The twist scalar is the only `c` with `θ_X = c • 𝟙 X`, when `𝟙 X ≠ 0`. -/
theorem twistScalar_unique {X : C} (hX : 𝟙 X ≠ 0) {c : ℂ}
    (h : (BalancedCategory.twist X).hom = c • 𝟙 X) : twistScalar X = c := by
  have hs : (BalancedCategory.twist X).hom = twistScalar X • 𝟙 X :=
    Classical.epsilon_spec (p := fun c : ℂ => (BalancedCategory.twist X).hom = c • 𝟙 X) ⟨c, h⟩
  exact TensorCat.smul_id_injective ℂ hX (hs.symm.trans h)

/-- Link: on an absolutely simple object the twist scalar is `TensorCat.twistScalar`. -/
theorem twistScalar_eq_tensorCat (X : C) [IsAbsolutelySimple ℂ X] :
    twistScalar X = TensorCat.twistScalar ℂ (twistNatIso C) X := by
  obtain ⟨a, ha⟩ := IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := X)
    (BalancedCategory.twist X).hom
  rw [TensorCat.algebraMap_end_apply] at ha
  rw [twistScalar_unique (id_ne_zero X) ha.symm, TensorCat.twistScalar]
  change a = TensorCat.endScalar ℂ (BalancedCategory.twist X).hom
  conv_rhs => rw [← ha]
  exact (TensorCat.endScalar_smul_id ℂ (id_ne_zero X) a).symm

/-- The twist of the unit object is `1`. -/
theorem twistScalar_unit : twistScalar (𝟙_ C) = 1 :=
  twistScalar_unique (id_ne_zero _) (by rw [one_smul]; exact BalancedCategory.twist_unit)

/-- Isomorphic objects have isomorphic duals. -/
def dualIso {X Y : C} (e : X ≅ Y) : Yᘁ ≅ Xᘁ where
  hom := e.homᘁ
  inv := e.invᘁ
  hom_inv_id := by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]
  inv_hom_id := by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id]

/-- Link: under the bijection of the two types of classes of simple objects the S-matrix is
`TensorCat.dualSMatrix` of the twist. -/
theorem sMatrix_eq_dualSMatrix :
    ∃ e : CategoryTheory.SimpleClass C ≃ TensorCat.SimpleClass C,
      (∀ i, Nonempty ((e i).out ≅ i.1.out)) ∧
        ∀ i j, sMatrix C i j = TensorCat.dualSMatrix ℂ (twistNatIso C) (e i) (e j) := by
  obtain ⟨e, he⟩ := TensorCat.SimpleClass.exists_equiv_simpleClass (C := C)
  refine ⟨e, he, fun i j => ?_⟩
  obtain ⟨a⟩ := he i
  obtain ⟨b⟩ := he j
  change qtrace ((β_ (i.1.out)ᘁ j.1.out).hom ≫ (β_ j.1.out (i.1.out)ᘁ).hom) =
    TensorCat.endScalar ℂ (TensorCat.sPairing (twistNatIso C) ((e i).out)ᘁ (e j).out)
  rw [qtrace_eq_ribbonTrace, ← TensorCat.sPairing_congr _ (dualIso a) b.symm]
  rfl

/-- Link: the dimension of the category is the sum of the squares of the dimensions for the
twist. -/
theorem globalDim_eq_premodularDimAux :
    globalDim C = TensorCat.premodularDimAux ℂ (twistNatIso C) := by
  obtain ⟨e, he⟩ := TensorCat.SimpleClass.exists_equiv_simpleClass (C := C)
  rw [globalDim, TensorCat.premodularDimAux, ← finsum_comp_equiv e]
  refine finsum_congr fun i => ?_
  obtain ⟨a⟩ := he i
  rw [qdim_eq_ribbonScalarDim, TensorCat.ribbonScalarDim_eq_of_iso ℂ _ a]

/-- Link: when the simple objects have scalar endomorphisms the Gauss sum is the `τ⁺` of the
twist. -/
theorem gaussSum_eq_gaussSumAux
    (h : ∀ i : CategoryTheory.SimpleClass C, IsAbsolutelySimple ℂ i.1.out) :
    gaussSum C = TensorCat.gaussSumAux ℂ (twistNatIso C) 1 := by
  obtain ⟨e, he⟩ := TensorCat.SimpleClass.exists_equiv_simpleClass (C := C)
  rw [gaussSum, TensorCat.gaussSumAux, ← finsum_comp_equiv e]
  refine finsum_congr fun i => ?_
  obtain ⟨a⟩ := he i
  have := h i
  rw [qdim_eq_ribbonScalarDim, twistScalar_eq_tensorCat, Units.val_one, zpow_one,
    TensorCat.ribbonScalarDim_eq_of_iso ℂ _ a]
  change _ = TensorCat.endScalar ℂ ((twistNatIso C).hom.app _) * _
  rw [TensorCat.endScalar_app_eq_of_iso ℂ _ a, mul_comm]
  rfl

end General

section Modular

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsAbsolutelySimple ℂ (𝟙_ C)]

/-- With finitely many classes, modular means fusion with an S-matrix of non-zero determinant. -/
theorem isModular_iff_det [Fintype (CategoryTheory.SimpleClass C)]
    [DecidableEq (CategoryTheory.SimpleClass C)] :
    IsModular C ↔ IsFusionCategory ℂ C ∧ (sMatrix C).det ≠ 0 := by
  refine and_congr Iff.rfl ⟨fun h hd => ?_, fun hd x hx => ?_⟩
  · obtain ⟨x, hx, hx'⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hd
    exact hx (h x fun j => by rw [finsum_eq_sum_of_fintype]; exact congrFun hx' j)
  · refine Matrix.eq_zero_of_vecMul_eq_zero hd (funext fun j => ?_)
    have := hx j
    rwa [finsum_eq_sum_of_fintype] at this

/-- Link: modular means fusion with a non-degenerate `TensorCat.dualSMatrix` of the twist. -/
theorem isModular_iff_nondegenerate [Finite (TensorCat.SimpleClass C)] :
    IsModular C ↔
      IsFusionCategory ℂ C ∧ (TensorCat.dualSMatrix ℂ (twistNatIso C)).Nondegenerate := by
  classical
  obtain ⟨e, -, hS⟩ := sMatrix_eq_dualSMatrix (C := C)
  have : Fintype (TensorCat.SimpleClass C) := Fintype.ofFinite _
  have : Fintype (CategoryTheory.SimpleClass C) := Fintype.ofEquiv _ e.symm
  have hd : sMatrix C = (TensorCat.dualSMatrix ℂ (twistNatIso C)).submatrix e e :=
    Matrix.ext hS
  rw [isModular_iff_det, hd, Matrix.det_submatrix_equiv_self,
    Matrix.nondegenerate_iff_det_ne_zero]

end Modular

/-! ### Values -/

section Lines

open RibbonBalancedSanity RibbonLines

attribute [local instance] quadratic

/-- On `ℤ`-graded lines with the quadratic twist the trace is the scalar of the morphism. -/
theorem qtrace_quadratic {X : Ln ℤ} (f : X ⟶ X) : qtrace f = v f := by
  rw [qtrace, scalar_eq_v]
  simp only [v_comp, v_whiskerRight, v_coev_right, v_ev_right, v_canonicalPivotal_quadratic,
    one_mul, mul_one]

/-- On `ℤ`-graded lines the twist of the line of degree `1` is `2`, not `1/2`. -/
theorem twistScalar_quadratic_one : twistScalar (⟨1⟩ : Ln ℤ) = 2 :=
  twistScalar_unique (id_nonzero _) (hom_ext (by
    rw [v_twist_quadratic, v_smul, v_id]
    norm_num))

/-- On `ℤ`-graded lines the entry of the S-matrix at the classes of degrees `1`, `1` is `1/4`,
the double braiding of the lines of degrees `-1` and `1`, and not `4`. -/
theorem sMatrix_quadratic_one :
    sMatrix (Ln ℤ) (simpleClassEquiv 1) (simpleClassEquiv 1) = 1 / 4 := by
  rw [sMatrix, Matrix.of_apply, qtrace_quadratic]
  have h : ((simpleClassEquiv (1 : ℤ)).1.out : Ln ℤ).as = 1 := out_as 1
  simp only [v_comp, v_braidingZ, rightDual_as, h]
  norm_num

end Lines

section SuperTrivialTwist

open RibbonBalancedSanity RibbonLines

attribute [local instance] superTrivial

/-- With the trivial twist the odd super line has trace `-1` of its identity. -/
theorem qtrace_super_odd : qtrace (𝟙 (⟨1⟩ : Ln (ZMod 2))) = -1 := by
  rw [qtrace_id, qdim_superTrivial, show sz 1 (-1) = -1 from by decide]
  norm_num

/-- Super lines with the trivial twist: the dimensions `1`, `-1` give the dimension `2`. -/
theorem globalDim_super : globalDim (Ln (ZMod 2)) = 2 := by
  rw [globalDim, ← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2))]
  have he : ∀ g : ZMod 2, ((simpleClassEquiv g).1.out : Ln (ZMod 2)).as = g := out_as
  simp only [qdim_superTrivial, he]
  rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide), show sz 0 (-0) = 1 from by decide,
    show sz 1 (-1) = -1 from by decide]
  norm_num

/-- Super lines with the trivial twist: the Gauss sum is `1 + (-1)² = 2`. -/
theorem gaussSum_super : gaussSum (Ln (ZMod 2)) = 2 := by
  rw [gaussSum, ← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2))]
  have he : ∀ g : ZMod 2, ((simpleClassEquiv g).1.out : Ln (ZMod 2)).as = g := out_as
  have ht : ∀ X : Ln (ZMod 2), twistScalar X = 1 := fun X =>
    twistScalar_unique (id_nonzero _) (one_smul ℂ (𝟙 X)).symm
  simp only [qdim_superTrivial, he, ht, mul_one]
  rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide), show sz 0 (-0) = 1 from by decide,
    show sz 1 (-1) = -1 from by decide]
  norm_num

end SuperTrivialTwist

section SuperParityTwist

open RibbonBalancedSanity RibbonLines

attribute [local instance] superParity

/-- With the parity twist both super lines have dimension `1` and the Gauss sum is `1 - 1 = 0`,
while the dimension of the category is `2`. -/
theorem gaussSum_superParity :
    gaussSum (Ln (ZMod 2)) = 0 ∧ globalDim (Ln (ZMod 2)) = 2 := by
  have he : ∀ g : ZMod 2, ((simpleClassEquiv g).1.out : Ln (ZMod 2)).as = g := out_as
  have ht : ∀ X : Ln (ZMod 2), twistScalar X = (sz X.as X.as : ℂ) := fun X =>
    twistScalar_unique (id_nonzero _) (hom_ext (by rw [v_twist_superParity]; simp))
  constructor
  · rw [gaussSum, ← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2))]
    simp only [qdim_superParity, he, ht, one_pow, one_mul]
    rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
      Finset.sum_pair (by decide), show sz 0 0 = 1 from by decide,
      show sz 1 1 = -1 from by decide]
    norm_num
  · rw [globalDim, ← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2))]
    simp only [qdim_superParity, one_pow]
    rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ZMod.card]
    norm_num

end SuperParityTwist

section Fusion

open ModularThreeFermion

open scoped PointedFusion.HMat PointedFusion.GMat

/-- A real example: the three fermion category is modular, of dimension `4`, with the Gauss sum
`-2`; so this Gauss sum is not the positive root of the dimension. -/
theorem isModular_threeFermion_values :
    IsModular ThreeFermion ∧ globalDim ThreeFermion = 4 ∧ gaussSum ThreeFermion = -2 :=
  ⟨isModular_threeFermion, globalDim_threeFermion, gaussSum_threeFermion⟩

/-- A non-example: the category of `ℤ/2`-graded spaces with the trivial braiding is a ribbon
fusion category that is not modular. -/
theorem not_isModular_trivial :
    IsFusionCategory ℂ (PointedFusion.GMat trivialSign) ∧
      ¬ IsModular (PointedFusion.GMat trivialSign) :=
  ⟨inferInstance, not_isModular_trivialZ2⟩

end Fusion

end ModularDataSanity
