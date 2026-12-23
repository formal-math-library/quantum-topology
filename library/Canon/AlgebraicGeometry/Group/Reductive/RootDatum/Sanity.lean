import Canon.AlgebraicGeometry.Group.Reductive.RootDatum
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.QuotientGroup

open TensorProduct Pointwise RootPairing

noncomputable section

namespace RootDatumSanity

/-- The multiplication pairing `ℤ × ℤ → ℤ` is perfect. -/
instance mulPerfPairInt : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩
  bijective_right := ⟨fun x y h => by simpa using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩

/-- Roots `±2` of `SL₂` in `X^*(T) = ℤ`. -/
def sl2Root : Fin 2 ↪ ℤ :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

/-- Coroots `±1` of `SL₂` in `X_*(T) = ℤ`. -/
def sl2Coroot : Fin 2 ↪ ℤ :=
  ⟨![1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> simp_all⟩

@[simp] lemma sl2Root_apply (i : Fin 2) : sl2Root i = ![2, -2] i := rfl
@[simp] lemma sl2Coroot_apply (i : Fin 2) : sl2Coroot i = ![1, -1] i := rfl

/-- The root datum of `SL₂`. -/
def sl2 : RootPairing (Fin 2) ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := sl2Root
  coroot := sl2Coroot
  root_coroot_two i := by fin_cases i <;> norm_num
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [Equiv.swap_apply_def]

lemma sl2_root_zero : sl2.root 0 = 2 := rfl

/-- The base `Δ = {2}` of `SL₂`. -/
def sl2Base : sl2.Base where
  support := {0}
  linearIndepOn_root := by simp [sl2_root_zero]
  linearIndepOn_coroot := by simp [sl2]
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure (Set.mem_image_of_mem _ (by simp)))
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [sl2]⟩)

/-- The root datum of the split torus `𝔾_m`: `X = Y = ℤ`, no roots. -/
def torus : RootPairing Empty ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m`. -/
def torusBase : torus.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

/-- `2` is prime, so `ZMod 2` is a field. -/
instance fact_prime_two : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Multiplication by `c ≠ 0` on `X ⊗ ℚ`. -/
abbrev sc {X : Type*} [AddCommGroup X] (c : ℚ) (hc : c ≠ 0) : ℚ ⊗[ℤ] X ≃ₗ[ℚ] ℚ ⊗[ℤ] X :=
  LinearEquiv.smulOfNeZero ℚ (ℚ ⊗[ℤ] X) c hc

lemma map_sc_eq_id {X : Type*} [AddCommGroup X] (c : ℚ) (hc : c ≠ 0) :
    Submodule.map (sc (X := X) c hc : ℚ ⊗[ℤ] X →ₗ[ℚ] ℚ ⊗[ℤ] X) = id := by
  have h : (sc (X := X) c hc : ℚ ⊗[ℤ] X →ₗ[ℚ] ℚ ⊗[ℤ] X) = c • LinearMap.id :=
    LinearMap.ext fun x => by simp
  funext N
  rw [h, Submodule.map_smul _ _ _ hc, Submodule.map_id, id]

/-- The isogeny `ψ^* = ψ_* = c` of a based root datum with itself. -/
def scaleIsogeny {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (P : RootPairing ι ℤ X Y)
    (b : P.Base) (c : ℚ) (hc : c ≠ 0) : P.Isogeny b P b where
  weightEquiv := sc c hc
  coweightEquiv := sc c hc
  pairing_weightEquiv x y := by simp [map_smul, LinearMap.smul_apply]
  map_rootLines := by rw [map_sc_eq_id, Set.image_id]
  map_simpleRootLines := by rw [map_sc_eq_id, Set.image_id]
  map_corootLines := by rw [map_sc_eq_id, Set.image_id]
  map_simpleCorootLines := by rw [map_sc_eq_id, Set.image_id]

lemma rationalPairing_tmul {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing ι ℤ X Y) (a c : ℚ) (x : X) (y : Y) :
    P.rationalPairing (a ⊗ₜ x) (c ⊗ₜ y) = a * c * P.toLinearMap x y := by
  simp [RootPairing.rationalPairing]
  ring

/-- `ℚ ⊗[ℤ] ℤ ≅ ℚ`, `a ⊗ n ↦ n a`. -/
abbrev e : ℚ ⊗[ℤ] ℤ ≃ₗ[ℚ] ℚ := AlgebraTensorModule.rid ℤ ℚ ℚ

lemma e_tmul (a : ℚ) (n : ℤ) : e (a ⊗ₜ n) = n * a := by simp [e]

/-- The lattice `ℤ ⊆ ℤ ⊗ ℚ`. -/
abbrev L : AddSubgroup (ℚ ⊗[ℤ] ℤ) := RootPairing.rationalLattice ℤ

/-- `n ↦ 1 ⊗ n`. -/
abbrev j : ℤ →+ ℚ ⊗[ℤ] ℤ := (TensorProduct.mk ℤ ℚ ℤ 1).toAddMonoidHom

lemma mem_L {x : ℚ ⊗[ℤ] ℤ} : x ∈ L ↔ ∃ n : ℤ, (n : ℚ) = e x := by
  simp only [L, RootPairing.rationalLattice, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    TensorProduct.mk_apply]
  constructor
  · rintro ⟨n, rfl⟩
    exact ⟨n, by rw [e_tmul, mul_one]⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, e.injective (by rw [e_tmul, mul_one, hn])⟩

lemma mem_map_sc {c : ℚ} (hc : c ≠ 0) {y : ℚ ⊗[ℤ] ℤ} :
    y ∈ L.map (sc c hc).toLinearMap.toAddMonoidHom ↔ ∃ n : ℤ, c * n = e y := by
  rw [AddSubgroup.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_L.1 hx
    exact ⟨n, by simp [hn]⟩
  · rintro ⟨n, hn⟩
    refine ⟨1 ⊗ₜ n, mem_L.2 ⟨n, by rw [e_tmul, mul_one]⟩, e.injective ?_⟩
    simp [← hn]

lemma L_eq_map : L = (⊤ : AddSubgroup ℤ).map j := by
  ext x
  simp [L, RootPairing.rationalLattice, AddSubgroup.mem_map]

lemma relIndex_eq_index_comap (H : AddSubgroup (ℚ ⊗[ℤ] ℤ)) (f : ℚ ⊗[ℤ] ℤ →+ ℚ ⊗[ℤ] ℤ) :
    H.relIndex (L.map f) = (H.comap (f.comp j)).index := by
  rw [L_eq_map, AddSubgroup.map_map, ← AddSubgroup.relIndex_comap,
    AddSubgroup.relIndex_top_right]

lemma neg_smul_set {V : Type*} [AddCommGroup V] [Module ℚ V] (S : Set V)
    (hS : ∀ x ∈ S, -x ∈ S) : (LinearEquiv.neg ℚ : V ≃ₗ[ℚ] V) • S = S := by
  ext x
  simp only [Set.mem_smul_set, LinearEquiv.smul_def, LinearEquiv.neg_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hS y hy
  · intro hx
    exact ⟨-x, hS x hx, neg_neg x⟩

lemma empty_data_symm {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing Empty ℤ X Y) (b : P.Base) : ∀ S ∈ P.rationalData b, ∀ x ∈ S, -x ∈ S := by
  simp only [RootPairing.rationalData, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro S (rfl | rfl | rfl) x hx
  · exact AddSubgroup.neg_mem _ hx
  · obtain ⟨i, -⟩ := hx
    exact isEmptyElim i
  · obtain ⟨i, -, -⟩ := hx
    exact isEmptyElim i

lemma image_symm {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module ℚ V] [Module ℚ W]
    (f : V ≃ₗ[ℚ] W) (S : Set V) (hS : ∀ x ∈ S, -x ∈ S) : ∀ x ∈ f '' S, -x ∈ f '' S := by
  rintro _ ⟨y, hy, rfl⟩
  exact ⟨-y, hS y hy, map_neg f y⟩

/-- The standard pairing `⟨x, y⟩ = x₁ y₁ + x₂ y₂` on `ℤ²`. -/
def dot : ℤ × ℤ →ₗ[ℤ] ℤ × ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun x y => x.1 * y.1 + x.2 * y.2) (fun _ _ _ => by simp; ring)
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring)

@[simp] lemma dot_apply (x y : ℤ × ℤ) : dot x y = x.1 * y.1 + x.2 * y.2 := rfl

lemma dot_flip : dot.flip = dot := by
  ext <;> simp [mul_comm]

lemma dot_bijective : Function.Bijective dot := by
  refine ⟨fun x y h => ?_, fun f => ⟨(f (1, 0), f (0, 1)), ?_⟩⟩
  · have h1 := LinearMap.congr_fun h (1, 0)
    have h2 := LinearMap.congr_fun h (0, 1)
    simp at h1 h2
    exact Prod.ext h1 h2
  · ext <;> simp

/-- The standard pairing on `ℤ²` is perfect. -/
instance dotPerfPair : dot.IsPerfPair where
  bijective_left := dot_bijective
  bijective_right := by rw [dot_flip]; exact dot_bijective

/-- `ℚ ⊗[ℤ] ℤ² ≅ ℚ²`, `a ⊗ (m, n) ↦ (m a, n a)`. -/
abbrev E2 : ℚ ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ℚ] ℚ × ℚ :=
  TensorProduct.prodRight ℤ ℚ ℚ ℤ ℤ ≪≫ₗ e.prodCongr e

lemma E2_tmul (a : ℚ) (x : ℤ × ℤ) : E2 (a ⊗ₜ x) = (x.1 * a, x.2 * a) := by
  simp [E2]

lemma rationalPairing_dot {ι : Type*} (P : RootPairing ι ℤ (ℤ × ℤ) (ℤ × ℤ))
    (hP : P.toLinearMap = dot) (x y : ℚ ⊗[ℤ] (ℤ × ℤ)) :
    P.rationalPairing x y = (E2 x).1 * (E2 y).1 + (E2 x).2 * (E2 y).2 := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x x' hx hx' =>
    simp only [map_add, LinearMap.add_apply, hx, hx', Prod.fst_add, Prod.snd_add]
    ring
  | tmul a m =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy', Prod.fst_add, Prod.snd_add]; ring
    | tmul c n =>
      rw [rationalPairing_tmul, hP, E2_tmul, E2_tmul, dot_apply]
      push_cast; ring

lemma mem_L2 {x : ℚ ⊗[ℤ] (ℤ × ℤ)} :
    x ∈ rationalLattice (ℤ × ℤ) ↔ ∃ m n : ℤ, E2 x = ((m : ℚ), (n : ℚ)) := by
  simp only [RootPairing.rationalLattice, Submodule.mem_toAddSubgroup, LinearMap.mem_range,
    TensorProduct.mk_apply]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨v.1, v.2, by rw [E2_tmul]; simp⟩
  · rintro ⟨m, n, h⟩
    exact ⟨(m, n), E2.injective (by rw [E2_tmul, h]; simp)⟩

/-- The root datum of the split torus `𝔾_m²`: `X = Y = ℤ²` with the standard pairing, no roots. -/
def torus2 : RootPairing Empty ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  root := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  coroot := ⟨isEmptyElim, fun a => isEmptyElim a⟩
  root_coroot_two := isEmptyElim
  reflectionPerm := isEmptyElim
  reflectionPerm_root := isEmptyElim
  reflectionPerm_coroot := isEmptyElim

/-- The empty base of `𝔾_m²`. -/
def torus2Base : torus2.Base where
  support := ∅
  linearIndepOn_root := by simp
  linearIndepOn_coroot := by simp
  root_mem_or_neg_mem := isEmptyElim
  coroot_mem_or_neg_mem := isEmptyElim

lemma range_rootLine_empty {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing Empty ℤ X Y) : Set.range P.rootLine = ∅ :=
  Set.range_eq_empty _

lemma image_rootLine_empty {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing Empty ℤ X Y) (s : Finset Empty) : P.rootLine '' s = ∅ := by
  simp [Subsingleton.elim s ∅]

/-- `diag(1, 2)` on `ℚ ⊗ ℤ²`. -/
abbrev D12 : ℚ ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ℚ] ℚ ⊗[ℤ] (ℤ × ℤ) :=
  E2 ≪≫ₗ (LinearEquiv.refl ℚ ℚ).prodCongr (LinearEquiv.smulOfNeZero ℚ ℚ 2 two_ne_zero) ≪≫ₗ
    E2.symm

/-- The swap of the two coordinates on `ℚ ⊗ ℤ²`. -/
abbrev swap2 : ℚ ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ℚ] ℚ ⊗[ℤ] (ℤ × ℤ) :=
  E2 ≪≫ₗ LinearEquiv.prodComm ℚ ℚ ℚ ≪≫ₗ E2.symm

lemma E2_D12 (x : ℚ ⊗[ℤ] (ℤ × ℤ)) : E2 (D12 x) = ((E2 x).1, 2 * (E2 x).2) := by
  simp only [D12, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, LinearEquiv.smulOfNeZero_apply,
    smul_eq_mul]

lemma E2_swap2 (x : ℚ ⊗[ℤ] (ℤ × ℤ)) : E2 (swap2 x) = ((E2 x).2, (E2 x).1) := by
  simp only [swap2, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.prodComm_apply, Prod.swap]

lemma empty_data {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootPairing Empty ℤ X Y) (b : P.Base) :
    ∀ S ∈ P.rationalData b, S = (rationalLattice X : Set (ℚ ⊗[ℤ] X)) ∨ S = ∅ := by
  simp only [RootPairing.rationalData, Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro S (rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Set.range_eq_empty _)
  · exact Or.inr (by simp [Subsingleton.elim b.support ∅])

lemma swap2_smul_L :
    swap2 • (rationalLattice (ℤ × ℤ) : Set (ℚ ⊗[ℤ] (ℤ × ℤ))) = rationalLattice (ℤ × ℤ) := by
  ext x
  simp only [Set.mem_smul_set, LinearEquiv.smul_def, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨m, n, h⟩ := mem_L2.1 hy
    exact mem_L2.2 ⟨n, m, by rw [E2_swap2, h]⟩
  · intro hx
    obtain ⟨m, n, h⟩ := mem_L2.1 hx
    refine ⟨swap2 x, mem_L2.2 ⟨n, m, by rw [E2_swap2, h]⟩, E2.injective ?_⟩
    rw [E2_swap2, E2_swap2]

lemma swap2_stab₀ (S : Set (ℚ ⊗[ℤ] (ℤ × ℤ)))
    (hS : S = (rationalLattice (ℤ × ℤ) : Set _) ∨ S = ∅) : swap2 • S = S := by
  rcases hS with rfl | rfl
  · exact swap2_smul_L
  · exact Set.smul_set_empty

lemma swap2_stab (f : ℚ ⊗[ℤ] (ℤ × ℤ) ≃ₗ[ℚ] ℚ ⊗[ℤ] (ℤ × ℤ)) (hf : ∀ x, f x = x)
    (S : Set (ℚ ⊗[ℤ] (ℤ × ℤ))) (hS : S = (rationalLattice (ℤ × ℤ) : Set _) ∨ S = ∅) :
    swap2 • (f '' S) = f '' S := by
  have hid : (f : ℚ ⊗[ℤ] (ℤ × ℤ) → ℚ ⊗[ℤ] (ℤ × ℤ)) = id := funext hf
  rw [hid, Set.image_id]
  exact swap2_stab₀ S hS

/-- The isogeny `ψ^* = ψ_* = diag(1, 2)` of the root datum of `𝔾_m²` with itself: it is its own
transpose, and the line conditions are vacuous. -/
def diag12Isogeny : torus2.Isogeny torus2Base torus2 torus2Base where
  weightEquiv := D12
  coweightEquiv := D12
  pairing_weightEquiv x y := by
    rw [rationalPairing_dot _ rfl, rationalPairing_dot _ rfl, E2_D12, E2_D12]
    ring
  map_rootLines := by simp only [range_rootLine_empty, Set.image_empty]
  map_simpleRootLines := by simp only [image_rootLine_empty, Set.image_empty]
  map_corootLines := by simp only [range_rootLine_empty, Set.image_empty]
  map_simpleCorootLines := by simp only [image_rootLine_empty, Set.image_empty]

/-- Roots of `A₂` (the datum of `PGL₃`) in the root lattice `ℤ²`:
`α, β, α + β, -α, -β, -(α + β)`. -/
def a2Root : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(1, 0), (0, 1), (1, 1), (-1, 0), (0, -1), (-1, -1)], by decide⟩

/-- Coroots of `A₂` in the coweight lattice `ℤ²`: `α^∨ = (2, -1)`, `β^∨ = (-1, 2)`,
`(α + β)^∨ = (1, 1)` and their negatives. -/
def a2Coroot : Fin 6 ↪ ℤ × ℤ :=
  ⟨![(2, -1), (-1, 2), (1, 1), (-2, 1), (1, -2), (-1, -1)], by decide⟩

/-- The reflections of `A₂` as permutations of the six roots. -/
def a2Perm : Fin 6 → Equiv.Perm (Fin 6) :=
  ![Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2 * Equiv.swap 4 5,
    Equiv.swap 1 4 * Equiv.swap 0 2 * Equiv.swap 3 5,
    Equiv.swap 2 5 * Equiv.swap 0 4 * Equiv.swap 1 3]

/-- The root datum of type `A₂` (of `PGL₃`), `X = Y = ℤ²` with the standard pairing. -/
def a2 : RootPairing (Fin 6) ℤ (ℤ × ℤ) (ℤ × ℤ) where
  toLinearMap := dot
  root := a2Root
  coroot := a2Coroot
  root_coroot_two i := by fin_cases i <;> decide
  reflectionPerm := a2Perm
  reflectionPerm_root i j := by fin_cases i <;> fin_cases j <;> decide
  reflectionPerm_coroot i j := by fin_cases i <;> fin_cases j <;> decide

lemma a2_root_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.root 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.root 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.root i ∈ AddSubmonoid.closure s ∨ -a2.root i ∈ AddSubmonoid.closure s := by
  have h2 : a2.root 2 = a2.root 0 + a2.root 1 := by decide
  have h3 : -a2.root 3 = a2.root 0 := by decide
  have h4 : -a2.root 4 = a2.root 1 := by decide
  have h5 : -a2.root 5 = a2.root 0 + a2.root 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

lemma a2_coroot_mem_closure {s : Set (ℤ × ℤ)} (h0 : a2.coroot 0 ∈ AddSubmonoid.closure s)
    (h1 : a2.coroot 1 ∈ AddSubmonoid.closure s) (i : Fin 6) :
    a2.coroot i ∈ AddSubmonoid.closure s ∨ -a2.coroot i ∈ AddSubmonoid.closure s := by
  have h2 : a2.coroot 2 = a2.coroot 0 + a2.coroot 1 := by decide
  have h3 : -a2.coroot 3 = a2.coroot 0 := by decide
  have h4 : -a2.coroot 4 = a2.coroot 1 := by decide
  have h5 : -a2.coroot 5 = a2.coroot 0 + a2.coroot 1 := by decide
  fin_cases i
  · exact Or.inl h0
  · exact Or.inl h1
  · exact Or.inl (h2 ▸ add_mem h0 h1)
  · exact Or.inr (h3 ▸ h0)
  · exact Or.inr (h4 ▸ h1)
  · exact Or.inr (h5 ▸ add_mem h0 h1)

/-- The base `Δ = {α, β}` of `A₂`. -/
def a2Base : a2.Base where
  support := {0, 1}
  linearIndepOn_root := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Root] at h
    exact h
  linearIndepOn_coroot := by
    rw [Finset.coe_insert, Finset.coe_singleton, LinearIndepOn.pair_iff _ (by decide)]
    intro c d h
    simp [a2, a2Coroot] at h
    omega
  root_mem_or_neg_mem := a2_root_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
  coroot_mem_or_neg_mem := a2_coroot_mem_closure
    (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)

/-- The line `ℚ (α + β)` of `A₂` is neither of the simple lines `ℚ α`, `ℚ β`. -/
lemma a2_rootLine_two_ne {i : Fin 6} (hi : i ∈ a2Base.support) : a2.rootLine i ≠ a2.rootLine 2 := by
  intro h
  have hm : (1 : ℚ) ⊗ₜ[ℤ] a2.root 2 ∈ a2.rootLine i :=
    h ▸ Submodule.mem_span_singleton_self _
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 hm
  have := congrArg E2 hc
  rw [map_smul, E2_tmul, E2_tmul] at this
  simp only [a2Base, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl <;> simp [a2, a2Root, Prod.ext_iff] at this

/-- `ψ^* = ψ_* = 2` is an isogeny of the root datum of `SL₂` with itself, although `ψ^*` sends
no root to a root: only root lines are matched.
Catalogue: nt-def-isogeny-of-root-data. -/
theorem isogeny_sl2_two : ∃ ψ : sl2.Isogeny sl2Base sl2 sl2Base,
    ψ.weightEquiv = sc 2 two_ne_zero ∧ ψ.coweightEquiv = sc 2 two_ne_zero :=
  ⟨scaleIsogeny sl2 sl2Base 2 two_ne_zero, rfl, rfl⟩

/-- `ψ^* = 2`, `ψ_* = 1/2` is not an isogeny of `SL₂`: `ψ^*` and `ψ_*` must be transpose.
Catalogue: nt-def-isogeny-of-root-data. -/
theorem not_isogeny_sl2_two_half (ψ : sl2.Isogeny sl2Base sl2 sl2Base)
    (h : ψ.weightEquiv = sc 2 two_ne_zero) :
    ψ.coweightEquiv ≠ sc 2⁻¹ (inv_ne_zero two_ne_zero) := by
  intro h'
  have := ψ.pairing_weightEquiv (1 ⊗ₜ 1) (1 ⊗ₜ 1)
  rw [h, h'] at this
  simp [rationalPairing_tmul, sl2] at this
  norm_num at this

/-- The root datum of `PGL₂`, dual to that of `SL₂`: roots `±1`, coroots `±2`. -/
abbrev pgl2 : RootPairing (Fin 2) ℤ ℤ ℤ := sl2.flip

/-- The simple root `1` of `PGL₂`. -/
abbrev pgl2Base : pgl2.Base := sl2Base.flip

/-- The coroot lines of `SL₂` are its root lines: `ℚ · (1 ⊗ ±1) = ℚ · (1 ⊗ ±2)`. -/
lemma sl2_flip_rootLine : sl2.flip.rootLine = sl2.rootLine := by
  funext i
  have h : (1 : ℚ) ⊗ₜ[ℤ] sl2.root i = (2 : ℚ) • ((1 : ℚ) ⊗ₜ[ℤ] sl2.coroot i) := by
    have hr : sl2.root i = (2 : ℤ) • sl2.coroot i := by fin_cases i <;> simp [sl2]
    rw [hr, TensorProduct.tmul_smul, TensorProduct.smul_tmul', TensorProduct.smul_tmul']
    norm_num
  simp only [RootPairing.rootLine, RootPairing.flip_root, h]
  exact (Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.2 two_ne_zero) _).symm

/-- The isogeny `ψ^* = ψ_* = 2` between the root data of `SL₂` and `PGL₂`, groups with the same
adjoint group and Langlands dual to one another: `ψ^*` sends the root `1` of `PGL₂` to the root `2`
of `SL₂`, and `ψ_*` sends the coroot `1` of `SL₂` to the coroot `2` of `PGL₂`.
Catalogue: nt-def-isogeny-of-root-data. -/
def sl2PGL2Isogeny : sl2.Isogeny sl2Base pgl2 pgl2Base where
  weightEquiv := sc 2 two_ne_zero
  coweightEquiv := sc 2 two_ne_zero
  pairing_weightEquiv x y := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x x' hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
    | tmul a m =>
      induction y using TensorProduct.induction_on with
      | zero => simp
      | add y y' hy hy' => simp only [map_add, hy, hy']
      | tmul c n =>
        simp only [LinearEquiv.smulOfNeZero_apply, TensorProduct.smul_tmul', smul_eq_mul,
          rationalPairing_tmul]
        simp [pgl2, sl2, RootPairing.flip, mul_comm, mul_left_comm]
  map_rootLines := by rw [map_sc_eq_id, Set.image_id, sl2_flip_rootLine]
  map_simpleRootLines := by rw [map_sc_eq_id, Set.image_id, sl2_flip_rootLine]; rfl
  map_corootLines := by
    rw [map_sc_eq_id, Set.image_id, sl2_flip_rootLine, RootPairing.flip_flip]
  map_simpleCorootLines := by
    rw [map_sc_eq_id, Set.image_id, sl2_flip_rootLine]
    rfl

/-- No isogeny relates the root data of `SL₂` and `𝔾_m`: the root line of `SL₂` is not the image
of any root line of `𝔾_m`.
Catalogue: nt-def-isogeny-of-root-data. -/
theorem isEmpty_isogeny_sl2_torus : IsEmpty (sl2.Isogeny sl2Base torus torusBase) := by
  refine ⟨fun ψ => ?_⟩
  have h := ψ.map_rootLines
  rw [range_rootLine_empty, Set.image_empty] at h
  exact (Set.mem_empty_iff_false _).1 (h ▸ Set.mem_range_self (f := sl2.rootLine) 0)

/-- The simple reflection `s_β` of `A₂` permutes the three root lines but sends the simple line
`ℚ α` to `ℚ (α + β)`, so its base change is not `ψ^*` for any isogeny of the based root datum `A₂`
with itself: simple lines must go to simple lines.
Catalogue: nt-def-isogeny-of-root-data. -/
theorem not_isogeny_a2_reflection (ψ : a2.Isogeny a2Base a2 a2Base) :
    ψ.weightEquiv ≠ (a2.reflection 1).baseChange ℤ ℚ _ _ := by
  intro h
  have hs := ψ.map_simpleRootLines
  have hmap : Submodule.map (ψ.weightEquiv : ℚ ⊗[ℤ] (ℤ × ℤ) →ₗ[ℚ] ℚ ⊗[ℤ] (ℤ × ℤ))
      (a2.rootLine 0) = a2.rootLine 2 := by
    rw [h, RootPairing.rootLine, RootPairing.rootLine, Submodule.map_span, Set.image_singleton]
    congr 2
  have hmem : a2.rootLine 2 ∈ a2.rootLine '' (a2Base.support : Set (Fin 6)) :=
    hs ▸ ⟨a2.rootLine 0, ⟨0, by simp [a2Base], rfl⟩, hmap⟩
  obtain ⟨i, hi, heq⟩ := hmem
  exact a2_rootLine_two_ne hi heq

/-- For `𝔾_m` (no roots) every transpose pair `(ψ^*, ψ_*)` is an isogeny of the root datum with
itself: the line conditions are vacuous.
Catalogue: nt-def-isogeny-of-root-data. -/
theorem isogeny_torus_of_transpose (f g : ℚ ⊗[ℤ] ℤ ≃ₗ[ℚ] ℚ ⊗[ℤ] ℤ)
    (h : ∀ x y, torus.rationalPairing (f x) y = torus.rationalPairing x (g y)) :
    ∃ ψ : torus.Isogeny torusBase torus torusBase, ψ.weightEquiv = f ∧ ψ.coweightEquiv = g :=
  ⟨{ weightEquiv := f
     coweightEquiv := g
     pairing_weightEquiv := h
     map_rootLines := by simp only [range_rootLine_empty, Set.image_empty]
     map_simpleRootLines := by simp only [image_rootLine_empty, Set.image_empty]
     map_corootLines := by simp only [range_rootLine_empty, Set.image_empty]
     map_simpleCorootLines := by simp only [image_rootLine_empty, Set.image_empty] },
    rfl, rfl⟩

/-- For `ψ^* = ψ_* = 2` on `SL₂` the two indices are `|X₁ / (X₁ ∩ 2X₁)| = 2` and
`|2X₁ / (2X₁ ∩ X₁)| = 1`:
`p` is good iff `p` is a prime dividing neither; in particular `2` is not good.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
theorem isGoodPrime_two (p : ℕ) : (scaleIsogeny sl2 sl2Base 2 two_ne_zero).IsGoodPrime p ↔
    p.Prime ∧ ¬ p ∣ 2 ∧ ¬ p ∣ 1 := by
  have hA : (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom).relIndex L = 2 := by
    have h := relIndex_eq_index_comap (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom)
      (AddMonoidHom.id _)
    rw [AddSubgroup.map_id, AddMonoidHom.id_comp] at h
    rw [h]
    have : AddSubgroup.comap j (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom) =
        AddSubgroup.zmultiples 2 := by
      ext n
      simp only [AddSubgroup.mem_comap, mem_map_sc, Int.mem_zmultiples_iff]
      simp only [j, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply, e_tmul, mul_one]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, by exact_mod_cast hm.symm⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m, by push_cast; ring⟩
    rw [this, Int.index_zmultiples]
    rfl
  have hB : L.relIndex (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom) = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun y hy => ?_
    obtain ⟨n, hn⟩ := (mem_map_sc two_ne_zero).1 hy
    exact mem_L.2 ⟨2 * n, by push_cast; exact hn⟩
  change p.Prime ∧ ¬ p ∣ (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom).relIndex L ∧
    ¬ p ∣ L.relIndex (L.map (sc (X := ℤ) 2 two_ne_zero).toLinearMap.toAddMonoidHom) ↔ _
  rw [hA, hB]

/-- For `ψ^* = ψ_* = 1/2` on `SL₂` the indices are `1` and `|½X₁ / (½X₁ ∩ X₁)| = 2` (the second
index): again `2` is not good.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
theorem isGoodPrime_half (p : ℕ) :
    (scaleIsogeny sl2 sl2Base 2⁻¹ (inv_ne_zero two_ne_zero)).IsGoodPrime p ↔
      p.Prime ∧ ¬ p ∣ 1 ∧ ¬ p ∣ 2 := by
  have hA : (L.map (sc (X := ℤ) 2⁻¹ (inv_ne_zero two_ne_zero)).toLinearMap.toAddMonoidHom).relIndex
      L = 1 := by
    refine AddSubgroup.relIndex_eq_one.2 fun y hy => ?_
    obtain ⟨n, hn⟩ := mem_L.1 hy
    exact (mem_map_sc _).2 ⟨2 * n, by push_cast; rw [← hn]; ring⟩
  have hB : L.relIndex
      (L.map (sc (X := ℤ) 2⁻¹ (inv_ne_zero two_ne_zero)).toLinearMap.toAddMonoidHom) = 2 := by
    rw [relIndex_eq_index_comap]
    have : AddSubgroup.comap
        ((sc (X := ℤ) 2⁻¹ (inv_ne_zero two_ne_zero)).toLinearMap.toAddMonoidHom.comp j) L =
        AddSubgroup.zmultiples 2 := by
      ext n
      simp only [AddSubgroup.mem_comap, mem_L, Int.mem_zmultiples_iff]
      simp [j]
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m, by exact_mod_cast (by linarith : (n : ℚ) = 2 * m)⟩
      · rintro ⟨m, rfl⟩
        exact ⟨m, by push_cast; ring⟩
    rw [this, Int.index_zmultiples]
    rfl
  change p.Prime ∧
    ¬ p ∣ (L.map (sc (X := ℤ) 2⁻¹ (inv_ne_zero two_ne_zero)).toLinearMap.toAddMonoidHom).relIndex
      L ∧
    ¬ p ∣ L.relIndex
      (L.map (sc (X := ℤ) 2⁻¹ (inv_ne_zero two_ne_zero)).toLinearMap.toAddMonoidHom) ↔ _
  rw [hA, hB]

/-- For `ψ^* = 2` on `SL₂`, `3` is a good prime, while `4` (dividing neither index) is not prime.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
theorem isGoodPrime_three_not_four :
    (scaleIsogeny sl2 sl2Base 2 two_ne_zero).IsGoodPrime 3 ∧
      ¬ (scaleIsogeny sl2 sl2Base 2 two_ne_zero).IsGoodPrime 4 := by
  rw [isGoodPrime_two, isGoodPrime_two]
  refine ⟨⟨Nat.prime_three, by norm_num, by norm_num⟩, fun h => ?_⟩
  rcases h.1.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩ with h2 | h2 <;> omega

/-- For `ψ^* = 2` on `SL₂`, `ℚ` (characteristic `0`) has good characteristic and `𝔽₂` does not.
Catalogue: nt-def-good-prime-good-characteristic-relative-to-an-isogeny-of-roo. -/
theorem isGoodChar_rat_not_zmod_two :
    (scaleIsogeny sl2 sl2Base 2 two_ne_zero).IsGoodChar ℚ ∧
      ¬ (scaleIsogeny sl2 sl2Base 2 two_ne_zero).IsGoodChar (ZMod 2) := by
  refine ⟨Or.inl ringChar.eq_zero, ?_⟩
  rw [RootPairing.Isogeny.IsGoodChar, ZMod.ringChar_zmod_n]
  rintro (h | h)
  · exact two_ne_zero h
  · exact ((isGoodPrime_two 2).1 h).2.1 dvd_rfl

/-- For the identity isogeny of `𝔾_m`, `(θ, θ^∨) = (-1, -1)` lies in `Out_{1,2}` (`Aut ℤ = {±1}`).
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem neg_mem_outGroup_torus : (LinearEquiv.neg ℚ, LinearEquiv.neg ℚ) ∈
    (scaleIsogeny torus torusBase 1 one_ne_zero).outGroup := by
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.coe_fst, MonoidHom.coe_snd, MulAction.mem_stabilizer_iff,
    Subgroup.mem_mk]
  refine ⟨⟨fun x y => by simp, ?_⟩, ?_⟩
  · intro S hS
    rcases hS with hS | ⟨S', hS', rfl⟩
    · exact neg_smul_set S (empty_data_symm _ _ S hS)
    · exact neg_smul_set _ (image_symm _ S' (empty_data_symm _ _ S' hS'))
  · intro S hS
    rcases hS with hS | ⟨S', hS', rfl⟩
    · exact neg_smul_set S (empty_data_symm _ _ S hS)
    · exact neg_smul_set _ (image_symm _ S' (empty_data_symm _ _ S' hS'))

/-- `(θ, θ^∨) = (-1, 1)` stabilises every set attached to `𝔾_m` but is not in `Out_{1,2}`: it does
not preserve the pairing.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem neg_one_not_mem_outGroup_torus : (LinearEquiv.neg ℚ, 1) ∉
    (scaleIsogeny torus torusBase 1 one_ne_zero).outGroup := by
  intro h
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_mk] at h
  have := h.1.1 (1 ⊗ₜ 1) (1 ⊗ₜ 1)
  simp [rationalPairing_tmul, torus] at this
  norm_num at this

/-- `(θ, θ^∨) = (2, 1/2)` preserves the pairing of `𝔾_m` but is not in `Out_{1,2}`: it does not
stabilise the lattice `X₁ = ℤ`.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem scale_not_mem_outGroup_torus :
    (sc 2 two_ne_zero, sc 2⁻¹ (inv_ne_zero two_ne_zero)) ∉
      (scaleIsogeny torus torusBase 1 one_ne_zero).outGroup := by
  intro h
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.coe_fst, MulAction.mem_stabilizer_iff] at h
  have hL := h.1.2 (L : Set (ℚ ⊗[ℤ] ℤ)) (Or.inl (Set.mem_insert _ _))
  have hx : (1 ⊗ₜ 1 : ℚ ⊗[ℤ] ℤ) ∈ (sc (X := ℤ) 2 two_ne_zero) • (L : Set (ℚ ⊗[ℤ] ℤ)) :=
    by rw [hL]; exact mem_L.2 ⟨1, by rw [e_tmul]; norm_num⟩
  obtain ⟨y, hy, hxy⟩ := Set.mem_smul_set.1 hx
  obtain ⟨n, hn⟩ := mem_L.1 hy
  have := congrArg e hxy
  simp only [LinearEquiv.smul_def, LinearEquiv.smulOfNeZero_apply, map_smul, e_tmul,
    smul_eq_mul, ← hn, Int.cast_one, mul_one] at this
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast (by linarith : (2 : ℚ) * n = 1)
  omega

/-- `(θ, θ^∨) = (-1, -1)` is not in `Out_{1,2}` for `SL₂`: it sends the simple root `2` to `-2`.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem neg_not_mem_outGroup_sl2 : (LinearEquiv.neg ℚ, LinearEquiv.neg ℚ) ∉
    (scaleIsogeny sl2 sl2Base 1 one_ne_zero).outGroup := by
  intro h
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.coe_fst, MulAction.mem_stabilizer_iff] at h
  have hΔ := h.1.2 _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _
    (Set.mem_singleton _))))
  have hx : (1 ⊗ₜ 2 : ℚ ⊗[ℤ] ℤ) ∈
      (fun i => (1 : ℚ) ⊗ₜ[ℤ] sl2.root i) '' (sl2Base.support : Set _) :=
    ⟨0, by simp [sl2Base], by simp only [sl2_root_zero]⟩
  rw [← hΔ] at hx
  obtain ⟨y, ⟨i, hi, rfl⟩, hy⟩ := Set.mem_smul_set.1 hx
  have hi0 : i = 0 := by simpa [sl2Base] using hi
  subst hi0
  have := congrArg e hy
  simp only [LinearEquiv.smul_def, LinearEquiv.neg_apply, map_neg, e_tmul, sl2_root_zero] at this
  norm_num at this

/-- For the identity isogeny of `𝔾_m²`, the coordinate swap `(θ, θ^∨) = (swap, swap)` lies in
`Out_{1,2}`.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem swap_mem_outGroup_torus2 :
    (swap2, swap2) ∈ (scaleIsogeny torus2 torus2Base 1 one_ne_zero).outGroup := by
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.coe_fst, MonoidHom.coe_snd, MulAction.mem_stabilizer_iff,
    Subgroup.mem_mk]
  have h1 : ∀ x : ℚ ⊗[ℤ] (ℤ × ℤ), (sc (1 : ℚ) one_ne_zero) x = x := fun x => one_smul ℚ x
  have h1' : ∀ x : ℚ ⊗[ℤ] (ℤ × ℤ), (sc (1 : ℚ) one_ne_zero).symm x = x := fun x => by
    rw [LinearEquiv.symm_apply_eq, h1]
  refine ⟨⟨fun x y => ?_, ?_⟩, ?_⟩
  · change torus2.rationalPairing (swap2 x) (swap2 y) = torus2.rationalPairing x y
    rw [rationalPairing_dot _ rfl, rationalPairing_dot _ rfl, E2_swap2, E2_swap2]
    ring
  · rintro S (hS | ⟨S', hS', rfl⟩)
    · exact swap2_stab₀ S (empty_data _ _ S hS)
    · exact swap2_stab _ h1 S' (empty_data _ _ S' hS')
  · rintro S (hS | ⟨S', hS', rfl⟩)
    · exact swap2_stab₀ S (empty_data _ _ S hS)
    · exact swap2_stab _ h1' S' (empty_data _ _ S' hS')

/-- For the isogeny `ψ^* = ψ_* = diag(1, 2)` of `𝔾_m²`, the swap is not in `Out_{1,2}`: it does not
stabilise `ψ^* X₂ = ℤ ⊕ 2ℤ`.
Catalogue: nt-def-the-automorphism-group-out-1-2-of-a-pair-of-isogenous-root-d. -/
theorem swap_not_mem_outGroup_diag12 : (swap2, swap2) ∉ diag12Isogeny.outGroup := by
  intro h
  simp only [RootPairing.Isogeny.outGroup, Subgroup.mem_inf, Subgroup.mem_iInf,
    Subgroup.mem_comap, MonoidHom.coe_fst, MulAction.mem_stabilizer_iff] at h
  have hS := h.1.2 (D12 '' (rationalLattice (ℤ × ℤ) : Set _))
    (Or.inr ⟨_, Set.mem_insert _ _, rfl⟩)
  have hx : E2.symm (1, 0) ∈ D12 '' (rationalLattice (ℤ × ℤ) : Set _) :=
    ⟨E2.symm (1, 0), mem_L2.2 ⟨1, 0, by simp⟩, E2.injective (by simp)⟩
  rw [← hS] at hx
  obtain ⟨z, ⟨w, hw, rfl⟩, hz⟩ := Set.mem_smul_set.1 hx
  obtain ⟨m, n, hmn⟩ := mem_L2.1 hw
  have := congrArg E2 hz
  rw [LinearEquiv.smul_def, E2_swap2, E2_D12, hmn, LinearEquiv.apply_symm_apply] at this
  simp only [Prod.mk.injEq] at this
  have h2 : (2 * n : ℤ) = 1 := by exact_mod_cast this.1
  omega

/-- For a torus (empty root system) the discriminant is `1`: the empty product, no divisor.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
theorem discriminant_torus (k : Type*) [CommRing k] : torus.discriminant k = 1 := by
  simp [RootPairing.discriminant]

/-- For `SL₂` over `ℚ`, `D_G(α^∨) = ∏_{α ∈ Φ} ⟨α, α^∨⟩ = 2 · (-2) = -4`.
Catalogue: nt-def-discriminant-of-a-reductive-group-root-system. -/
theorem discriminant_sl2_eval :
    SymmetricAlgebra.lift (Module.Dual.baseChange ℚ (sl2.toLinearMap.flip 1))
      (sl2.discriminant ℚ) = -4 := by
  norm_num [RootPairing.discriminant, map_prod, SymmetricAlgebra.lift_ι_apply, Fin.prod_univ_two,
    sl2]

end RootDatumSanity
