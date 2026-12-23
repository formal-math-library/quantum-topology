import Canon.CategoryTheory.Monoidal.AlgebraObject.Bimodule
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Mul
import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]

/-- A commutative algebra object, as a module over itself, is the regular bimodule: the right
action through the symmetry, `A ⊗ A ≅ A ⊗ A → A`, is the multiplication (this uses `AB = BA`).
Catalogue: qt-def-module-over-a-commutative-algebra. -/
theorem toBimod_regular (A : Mon C) [IsCommMonObj A.X] :
    Nonempty ((Mod.regular A.X).toBimod ≅ Bimod.regular A) :=
  ⟨Bimod.isoOfIso (Iso.refl _)
    (by
      show (μ : A.X ⊗ A.X ⟶ A.X) ≫ 𝟙 A.X = A.X ◁ 𝟙 A.X ≫ μ
      simp only [Category.comp_id, whiskerLeft_id, Category.id_comp])
    (by
      show ((β_ A.X A.X).hom ≫ μ) ≫ 𝟙 A.X = 𝟙 A.X ▷ A.X ≫ μ
      simp only [IsCommMonObj.mul_comm, Category.comp_id, id_whiskerRight, Category.id_comp])⟩

/-- Over the trivial algebra object `𝟙`, every object is a module (through `λ`), and its right
action `X ⊗ 𝟙 → X` is the right unitor `ρ`.
Catalogue: qt-def-module-over-a-commutative-algebra. -/
theorem toBimod_unit_actRight (X : C) :
    (Mod.toBimod (A := Mon.mk (𝟙_ C)) (⟨X⟩ : Mod C (𝟙_ C))).actRight = (ρ_ X).hom := by
  exact braiding_leftUnitor X

variable [Limits.HasCoequalizers C]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Left unit law: `A ⊗_A N ≅ N` for every module `N` over a commutative algebra object `A`.
Catalogue: qt-con-relative-tensor-product. -/
theorem relTensor_regular_left (A : Mon C) [IsCommMonObj A.X] (N : Mod C A.X) :
    Nonempty ((Mod.relTensor (Mod.regular A.X) N).X ≅ N.X) := by
  obtain ⟨e⟩ := toBimod_regular A
  let w : (Mod.regular A.X).toBimod.tensorBimod N.toBimod ≅
      (Bimod.regular A).tensorBimod N.toBimod :=
    { hom := Bimod.whiskerRight e.hom N.toBimod
      inv := Bimod.whiskerRight e.inv N.toBimod
      hom_inv_id := by
        rw [← Bimod.comp_whiskerRight_bimod, e.hom_inv_id, Bimod.id_whiskerRight_bimod]
      inv_hom_id := by
        rw [← Bimod.comp_whiskerRight_bimod, e.inv_hom_id, Bimod.id_whiskerRight_bimod] }
  exact ⟨(Bimod.forget A).mapIso (w ≪≫ Bimod.leftUnitorBimod N.toBimod)⟩

/-- Right unit law: `M ⊗_A A ≅ M` for every module `M` over a commutative algebra object `A`.
Catalogue: qt-con-relative-tensor-product. -/
theorem relTensor_regular_right (A : Mon C) [IsCommMonObj A.X] (M : Mod C A.X) :
    Nonempty ((Mod.relTensor M (Mod.regular A.X)).X ≅ M.X) := by
  obtain ⟨e⟩ := toBimod_regular A
  let w : M.toBimod.tensorBimod (Mod.regular A.X).toBimod ≅
      M.toBimod.tensorBimod (Bimod.regular A) :=
    { hom := Bimod.whiskerLeft M.toBimod e.hom
      inv := Bimod.whiskerLeft M.toBimod e.inv
      hom_inv_id := by
        rw [← Bimod.whiskerLeft_comp_bimod, e.hom_inv_id, Bimod.whiskerLeft_id_bimod]
      inv_hom_id := by
        rw [← Bimod.whiskerLeft_comp_bimod, e.inv_hom_id, Bimod.whiskerLeft_id_bimod] }
  exact ⟨(Bimod.forget A).mapIso (w ≪≫ Bimod.rightUnitorBimod M.toBimod)⟩

end CategoryTheory.Mod

section BilinearPairing

/-- The matrix unit `e₁₂` of `M₂(ℤ)`. -/
local notation "E₁₂" => (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ)

/-- The matrix unit `e₂₁` of `M₂(ℤ)`. -/
local notation "E₂₁" => (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ)

/-- `e₂₁ e₁₂ = e₂₂` differs from `e₁₂ e₂₁ = e₁₁`. -/
private theorem e21_mul_e12_ne : E₂₁ * E₁₂ ≠ E₁₂ * E₂₁ := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [mul_zero, add_zero, _root_.mul_one, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_add, zero_ne_one] at h00

/-- Multiplication `R × R → R` of a (semi)ring is a bilinear pairing of `R`-`R`-bimodules.
Catalogue: qt-def-bilinear-pairing-2. -/
theorem isBilinearPairing_mul (R : Type*) [Semiring R] :
    IsBilinearPairing R R R (fun m n : R => m * n) where
  add_left m m' n := by simp only [add_mul]
  add_right m n n' := by simp only [mul_add]
  smul_left a m n := by simp only [smul_eq_mul, _root_.mul_assoc]
  balanced b m n := by simp only [smul_eq_mul, op_smul_eq_mul, _root_.mul_assoc]
  smul_right c m n := by simp only [op_smul_eq_mul, _root_.mul_assoc]

/-- On `M₂(ℤ)`, `(m, n) ↦ m e₁₂ n` is additive and linear on the outside but not balanced, so it
is not a bilinear pairing.
Catalogue: qt-def-bilinear-pairing-2. -/
theorem not_isBilinearPairing_mul_single_mul :
    ¬ IsBilinearPairing (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix (Fin 2) (Fin 2) ℤ) (fun m n : Matrix (Fin 2) (Fin 2) ℤ => m * E₁₂ * n) := by
  intro h
  have h1 := h.balanced E₂₁ 1 1
  simp only [op_smul_eq_mul, smul_eq_mul, _root_.one_mul, _root_.mul_one] at h1
  exact e21_mul_e12_ne h1

/-- On `M₂(ℤ)`, `(m, n) ↦ m n e₁₂` is additive, left linear and balanced but not right linear,
so it is not a bilinear pairing.
Catalogue: qt-def-bilinear-pairing-2. -/
theorem not_isBilinearPairing_mul_mul_single :
    ¬ IsBilinearPairing (Matrix (Fin 2) (Fin 2) ℤ) (Matrix (Fin 2) (Fin 2) ℤ)
      (Matrix (Fin 2) (Fin 2) ℤ) (fun m n : Matrix (Fin 2) (Fin 2) ℤ => m * n * E₁₂) := by
  intro h
  have h1 := h.smul_right E₂₁ 1 1
  simp only [op_smul_eq_mul, _root_.one_mul, _root_.mul_one] at h1
  exact e21_mul_e12_ne h1

/-- Matrix multiplication `M₂(ℚ) × M₂(ℚ) → M₂(ℚ)` is a bilinear pairing of the
`ℚ`-`M₂(ℚ)`-bimodule `M₂(ℚ)` with the `M₂(ℚ)`-`ℚ`-bimodule `M₂(ℚ)` into the `ℚ`-`ℚ`-bimodule
`M₂(ℚ)`: additivity is `Matrix.add_mul`/`Matrix.mul_add`, the outer `ℚ`-linearities are
`Matrix.smul_mul` and (entrywise) `Matrix.mul_smul`, and the balancing over the middle ring
`M₂(ℚ)` is associativity of matrix multiplication. The rank-2 inhabitant (each module has
`ℚ`-dimension 4; the middle ring is non-commutative, see `matMul_rat_ne_swap`).
See more: lurie-ha, §4.4, unnumbered (the source gives no example; this is the smallest genuine
non-commutative instance).
Catalogue: qt-def-bilinear-pairing-2. -/
theorem isBilinearPairing_matMul :
    IsBilinearPairing ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
      (fun m n : Matrix (Fin 2) (Fin 2) ℚ => m * n) where
  add_left m m' n := Matrix.add_mul m m' n
  add_right m n n' := Matrix.mul_add m n n'
  smul_left a m n := Matrix.smul_mul a m n
  balanced b m n := by simp only [smul_eq_mul, op_smul_eq_mul, _root_.mul_assoc]
  smul_right c m n := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, op_smul_eq_mul, Finset.sum_mul,
      _root_.mul_assoc]

/-- The pairing `isBilinearPairing_matMul` is not identically zero, `f 1 1 = 1`. -/
theorem matMul_rat_one_one :
    (fun m n : Matrix (Fin 2) (Fin 2) ℚ => m * n) 1 1 = 1 :=
  Matrix.one_mul 1

/-- The pairing `isBilinearPairing_matMul` is not symmetric — on the matrix units of
`M₂(ℚ)`, `e₂₁ e₁₂ = e₂₂ ≠ e₁₁ = e₁₂ e₂₁` — so its balancing over the middle ring `M₂(ℚ)` is a
genuinely two-sided condition (over a commutative middle ring the two sides would agree). -/
theorem matMul_rat_ne_swap :
    (!![0, 0; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 1; 0, 0] ≠
      (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ) * !![0, 0; 1, 0] := by
  rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  simp only [mul_zero, add_zero, _root_.mul_one, Fin.isValue, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one, zero_add, zero_ne_one] at h00

/-- The dot product `ℚ² × ℚ² → ℚ` is a bilinear pairing of `ℚ`-`ℚ`-bimodules (`R = S = T = ℚ`;
over the commutative ring `ℚ` the opposite actions are the ordinary ones). A second rank-2 model,
with the target module `ℚ` different from the two source modules `ℚ²`.
Catalogue: qt-def-bilinear-pairing-2. -/
theorem isBilinearPairing_dotProduct :
    IsBilinearPairing ℚ ℚ ℚ (fun v w : Fin 2 → ℚ => v ⬝ᵥ w) where
  add_left v v' w := add_dotProduct v v' w
  add_right v w w' := dotProduct_add v w w'
  smul_left a v w := smul_dotProduct a v w
  balanced b v w := by
    rw [smul_dotProduct, dotProduct_smul, op_smul_eq_mul, smul_eq_mul, mul_comm]
  smul_right c v w := by rw [dotProduct_smul]

/-- The dot product pairs the first basis vector of `ℚ²` with itself to `1`. -/
theorem dotProduct_rat_single :
    (fun v w : Fin 2 → ℚ => v ⬝ᵥ w) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
  simp only [dotProduct_single, Pi.single_eq_same, _root_.mul_one]

/-- Multiplication of `ℚ` as a pairing of `ℚ`-`ℚ`-bimodules: `isBilinearPairing_mul` at `R = ℚ`.
Every module involved has `ℚ`-dimension 1, so this instance is degenerate (rank 1); the
rank-2 models are `isBilinearPairing_matMul` and `isBilinearPairing_dotProduct`.
Catalogue: qt-def-bilinear-pairing-2. -/
theorem isBilinearPairing_mul_rat : IsBilinearPairing ℚ ℚ ℚ (fun m n : ℚ => m * n) :=
  isBilinearPairing_mul ℚ

end BilinearPairing

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Agreement of Mathlib's `Bimod A A` with the source's `A`-bimodule (HA §3.3, p. 374): an
object `X` with maps `l : A ⊗ X → X` and `r : X ⊗ A → X` underlies an `A`-bimodule exactly when
`l` is a left `A`-module structure (unit and associativity laws), `r` is a right `A`-module
structure (unit and associativity laws), and the two actions commute,
`(a x) b = a (x b)`.
Catalogue: qt-def-bimodule-2. -/
theorem bimod_agreement (A : Mon C) (X : C) (l : A.X ⊗ X ⟶ X) (r : X ⊗ A.X ⟶ X) :
    (∃ M : Bimod A A, (⟨M.X, M.actLeft, M.actRight⟩ :
        Σ Y : C, (A.X ⊗ Y ⟶ Y) × (Y ⊗ A.X ⟶ Y)) = ⟨X, l, r⟩) ↔
      ((η : 𝟙_ C ⟶ A.X) ▷ X ≫ l = (λ_ X).hom ∧
        (μ : A.X ⊗ A.X ⟶ A.X) ▷ X ≫ l = (α_ A.X A.X X).hom ≫ A.X ◁ l ≫ l) ∧
      (X ◁ (η : 𝟙_ C ⟶ A.X) ≫ r = (ρ_ X).hom ∧
        X ◁ (μ : A.X ⊗ A.X ⟶ A.X) ≫ r = (α_ X A.X A.X).inv ≫ r ▷ A.X ≫ r) ∧
      l ▷ A.X ≫ r = (α_ A.X X A.X).hom ≫ A.X ◁ r ≫ l := by
  constructor
  · rintro ⟨M, h⟩
    cases h
    exact ⟨⟨M.one_actLeft, M.left_assoc⟩, ⟨M.actRight_one, M.right_assoc⟩, M.middle_assoc⟩
  · rintro ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩
    exact ⟨⟨X, l, h₁, h₂, r, h₃, h₄, h₅⟩, rfl⟩

variable [Limits.HasCoequalizers C]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
variable [∀ X : C, Limits.PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- Agreement of Mathlib's `Bimod.tensorBimod` with the source's relative tensor product of
`A`-bimodules (HA §3.3, p. 374): `M ⊗_A N` is the coequalizer of `M ⊗ A ⊗ N ⇉ M ⊗ N` (the right
action of `A` on `M` against the left action of `A` on `N`); its left action is induced by the left
action on `M` and its right action by the right action on `N`; and it is the tensor product of the
monoidal category `EndMonoidal A` of `A`-bimodules of the bicategory `Bimod.monBicategory`.
Catalogue: qt-con-relative-tensor-product-of-bimodules. -/
theorem tensorBimod_agreement (A : Mon C) (M N : Bimod A A) :
    (M.tensorBimod N).X =
        Limits.coequalizer (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft) ∧
      A.X ◁ Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft) ≫
          (M.tensorBimod N).actLeft =
        (α_ A.X M.X N.X).inv ≫ M.actLeft ▷ N.X ≫
          Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft) ∧
      Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft) ▷ A.X ≫
          (M.tensorBimod N).actRight =
        (α_ M.X N.X A.X).hom ≫ M.X ◁ N.actRight ≫
          Limits.coequalizer.π (M.actRight ▷ N.X) ((α_ M.X A.X N.X).hom ≫ M.X ◁ N.actLeft) ∧
      (letI := Bimod.monBicategory (C := C);
        ((M : EndMonoidal A) ⊗ (N : EndMonoidal A) : EndMonoidal A)) = M.tensorBimod N :=
  ⟨rfl, Bimod.TensorBimod.whiskerLeft_π_actLeft M N,
    Bimod.TensorBimod.π_tensor_id_actRight M N, rfl⟩

end CategoryTheory.Mod

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite

namespace SSet.BimoduleSanity

/-- A simplex of `Subcomplex.largestWith X n R` in degree `n` satisfies `R`. -/
theorem of_mem_largestWith {X : SSet.{u}} {n : ℕ} {R : X _⦋n⦌ → Prop} {x : X _⦋n⦌}
    (hx : x ∈ (Subcomplex.largestWith X n R).obj (op ⦋n⦌)) : R x := by
  simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion,
    Set.mem_sUnion] at hx
  obtain ⟨_, ⟨B, hB, rfl⟩, hxB⟩ := hx
  exact hB x hxB

/-- A vertex satisfying `R` lies in `Subcomplex.largestWith X 0 R`. -/
theorem mem_largestWith_zero_algObj {X : SSet.{u}} {R : X _⦋0⦌ → Prop} {x : X _⦋0⦌} (hx : R x) :
    x ∈ (Subcomplex.largestWith X 0 R).obj (op ⦋0⦌) := by
  have hle : Subcomplex.ofSimplex x ≤ Subcomplex.largestWith X 0 R := by
    refine le_sSup fun s hs => ?_
    rw [Subcomplex.mem_ofSimplex_obj_iff] at hs
    obtain ⟨g, rfl⟩ := hs
    obtain rfl : g = 𝟙 _ := Subsingleton.elim _ _
    simp only [op_id, Functor.map_id_apply]
    exact hx
  exact hle _ (Subcomplex.mem_ofSimplex_obj x)

/-- Agreement of `semiInertArrowCategory` (`K_O ⊆ Fun(Δ¹, O^⊗)`, the first step of the
coherent-operad construction of `Mod^O_A(C)`, HA Construction 3.3.3.1, which at `O = Assoc` gives
`Mod^Assoc_A(C)` of HA §4.1.1) with the source's semi-inert arrows (HA Definition 3.3.1.1): an arrow
`f` of `O^⊗` lies in `K_O` exactly when (1) its image in `Fin∗` is semi-inert (`FinPointed.idle`:
every `j ≠ ∗` has at most one preimage) and (2) for every 2-simplex `σ` with `δ₂σ = f`, `δ₀σ`
inert and `δ₁σ` over an inert map of `Fin∗`, the composite `δ₁σ` is inert.
Catalogue: qt-con-module-category-over-an-associative-algebra-object. -/
theorem operadSemiInertArrows_agreement {O : SSet.{u}} (pO : O ⟶ finPointedNerve.{u})
    (v : ((ihom Δ[1]).obj O) _⦋0⦌) :
    v ∈ (semiInertArrowCategory pO).obj (op ⦋0⦌) ↔
      FinPointed.idle (pO.app _ (edgeOfArrowVertex v)).down.hom ∧
        ∀ σ : O _⦋2⦌, O.δ 2 σ = edgeOfArrowVertex v → IsInertOver pO (O.δ 0 σ) →
          FinPointed.inert (pO.app _ (O.δ 1 σ)).down.hom → IsInertOver pO (O.δ 1 σ) :=
  ⟨fun h => by
    have e : IsSemiInertArrow pO (edgeOfArrowVertex v) := by simpa using h (𝟙 _)
    exact e, fun h g => by
    rw [Subsingleton.elim g (𝟙 _), op_id, Functor.map_id_apply]
    exact h⟩

end SSet.BimoduleSanity
