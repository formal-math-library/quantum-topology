/-
Differential modules over the torus algebra and their mapping cones.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Glue
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Modules and cones

A differential module over the torus algebra with a finite basis is the same as a nice type D
structure: the actions of `ρ₁`, `ρ₂`, `ρ₃` are its coefficients at `ρ₃`, `ρ₂`, `ρ₁`.  A map of
modules has a cone.  If the cone carries a weight that every action raises and a homotopy which
contracts it up to terms that raise the weight, then the glued complexes of the two modules with
any type D structure have the same homology.

## Main definitions

* `BorderedFloer.CurvePairing.TorusModule`: modules with a basis adapted to the idempotents.
* `BorderedFloer.CurvePairing.TorusModule.typeD`: the nice structure of a module.
* `BorderedFloer.CurvePairing.TorusModule.Hom`: maps of modules.
* `BorderedFloer.CurvePairing.TorusModule.Hom.cone`: their cones.

## Main statements

* `BorderedFloer.CurvePairing.TorusModule.Hom.finrank_glueHomology_eq`: the criterion.
-/

namespace BorderedFloer.CurvePairing

open Matrix TorusAlgebra CurveClassification CurveTwist

/-- A differential module over the torus algebra with a basis adapted to the idempotents. -/
structure TorusModule (G : Type*) [Fintype G] [DecidableEq G] where
  /-- The idempotent of a basis vector. -/
  idem : G → ZMod 2
  /-- The differential. -/
  d : Matrix G G (ZMod 2)
  /-- The action of `ρ₁`. -/
  act₁ : Matrix G G (ZMod 2)
  /-- The action of `ρ₂`. -/
  act₂ : Matrix G G (ZMod 2)
  /-- The action of `ρ₃`. -/
  act₃ : Matrix G G (ZMod 2)
  idem_d : ∀ x y, d x y ≠ 0 → idem x = idem y
  isSupported₁ : IsSupported idem idem 0 1 act₁
  isSupported₂ : IsSupported idem idem 1 0 act₂
  isSupported₃ : IsSupported idem idem 0 1 act₃
  d_mul_d : d * d = 0
  d_mul_act₁ : d * act₁ = act₁ * d
  d_mul_act₂ : d * act₂ = act₂ * d
  d_mul_act₃ : d * act₃ = act₃ * d
  act₂_mul_act₁ : act₂ * act₁ = 0
  act₃_mul_act₂ : act₃ * act₂ = 0

namespace TorusModule

variable {G H G' : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype G']
  [DecidableEq G'] (C : TorusModule G) (C' : TorusModule H)

/-- The differential on the basis vectors of one idempotent. -/
def dAt (i : ZMod 2) : Matrix G G (ZMod 2) :=
  Matrix.of fun x y => if C.idem x = i then C.d x y else 0

/-- The differential on one idempotent is supported there. -/
theorem isSupported_dAt (i : ZMod 2) : IsSupported C.idem C.idem i i (C.dAt i) := fun x y h => by
  rw [dAt, Matrix.of_apply] at h
  split_ifs at h with hx
  · exact ⟨hx, (C.idem_d x y h).symm.trans hx⟩
  · exact absurd rfl h

/-- Before a matrix from one idempotent only the differential there acts. -/
theorem dAt_mul {n : Type*} {i e : ZMod 2} {j : n → ZMod 2} {M : Matrix G n (ZMod 2)}
    (hM : IsSupported C.idem j i e M) : C.dAt i * M = C.d * M := by
  ext x y
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : M z y = 0
  · simp [hz]
  by_cases hd : C.d x z = 0
  · simp [dAt, hd]
  · simp [dAt, (C.idem_d x z hd).trans (hM z y hz).1]

/-- After a matrix to one idempotent only the differential there acts. -/
theorem mul_dAt {m : Type*} [Fintype m] {i e : ZMod 2} {j : m → ZMod 2} {M : Matrix m G (ZMod 2)}
    (hM : IsSupported j C.idem e i M) : M * C.dAt i = M * C.d := by
  ext x y
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : M x z = 0
  · simp [hz]
  · simp [dAt, (hM x z hz).2]

/-- The matrix of the nice structure of a module. -/
def typeDδ : Matrix G G TorusAlgebra :=
  ofParts (C.dAt 0) (C.dAt 1) C.act₃ C.act₂ C.act₁ 0 0 (C.act₁ * (C.act₂ * C.act₃))

/-- The matrix of the nice structure squares to zero. -/
theorem typeDδ_mul_self : C.typeDδ * C.typeDδ = 0 := by
  have h3 : IsSupported C.idem C.idem 0 1 (C.act₁ * (C.act₂ * C.act₃)) :=
    C.isSupported₁.mul (C.isSupported₂.mul C.isSupported₃)
  have hsq : ∀ i, C.dAt i * C.dAt i = 0 := fun i => by
    ext x y
    rw [C.mul_dAt (C.isSupported_dAt i), Matrix.zero_apply]
    by_cases hx : C.idem x = i
    · rw [← congrFun (congrFun C.d_mul_d x) y |>.trans (Matrix.zero_apply x y)]
      simp [dAt, Matrix.mul_apply, hx]
    · simp [dAt, Matrix.mul_apply, hx]
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [block_zero, typeDδ, block_mul_00, block_mul_11, block_mul_01, block_mul_12,
      block_mul_23, block_mul_02, block_mul_13, block_mul_03, block_ofParts_00, block_ofParts_11,
      block_ofParts_01, block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13,
      block_ofParts_03, hsq, Matrix.mul_zero, Matrix.zero_mul, add_zero,
      C.act₂_mul_act₁, C.act₃_mul_act₂, C.dAt_mul C.isSupported₁, C.dAt_mul C.isSupported₂,
      C.dAt_mul C.isSupported₃, C.dAt_mul h3, C.mul_dAt C.isSupported₁, C.mul_dAt C.isSupported₂,
      C.mul_dAt C.isSupported₃, C.mul_dAt h3, C.d_mul_act₁, C.d_mul_act₂, C.d_mul_act₃,
      add_self_zmod]
  simp only [← Matrix.mul_assoc, C.d_mul_act₁]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C.d C.act₂, C.d_mul_act₂, Matrix.mul_assoc C.act₂, C.d_mul_act₃,
    add_self_zmod]

/-- The nice type D structure of a module. -/
def typeD : TypeD G where
  idem := C.idem
  δ := C.typeDδ
  idem_mul_δ_mul_idem := ι_mul_mul_ι_of_isSupported
    (isSupported_of_ofParts (C.isSupported_dAt 0) (C.isSupported_dAt 1) C.isSupported₃
      C.isSupported₂ C.isSupported₁ .zero .zero
      (C.isSupported₁.mul (C.isSupported₂.mul C.isSupported₃)))
  δ_mul_δ := C.typeDδ_mul_self

/-- The structure of a module is nice. -/
theorem isNice_typeD : IsNice C.typeD :=
  ⟨by simp [typeD, typeDδ], by simp [typeD, typeDδ], by simp [typeD, typeDδ]⟩

/-- The internal differential of the structure of a module is the differential. -/
theorem innerDiff_typeD : innerDiff C.typeD = C.d := by
  simp only [innerDiff, typeD, typeDδ, block_ofParts_00, block_ofParts_11]
  ext x y
  have key : ∀ i : ZMod 2, ((if i = 0 then 1 else 0) + if i = 1 then (1 : ZMod 2) else 0) = 1 := by
    decide
  simp only [dAt, Matrix.add_apply, Matrix.of_apply]
  calc _ = ((if C.idem x = 0 then 1 else 0) + if C.idem x = 1 then (1 : ZMod 2) else 0) *
        C.d x y := by rw [add_mul, ite_mul, ite_mul, one_mul, zero_mul]
    _ = C.d x y := by rw [key, one_mul]

/-- The glued differential of a module on coefficient matrices. -/
theorem glueTotal_typeD (X : TypeD G') (f : Matrix G G' (ZMod 2)) :
    glueTotal C.typeD X f = C.dᵀ * f + (f * (block X.δ 0 0 + block X.δ 1 1) +
      C.act₁ᵀ * (f * block X.δ 0 1) + C.act₂ᵀ * (f * block X.δ 1 2) +
      C.act₃ᵀ * (f * block X.δ 2 3) + C.act₂ᵀ * (C.act₁ᵀ * (f * block X.δ 0 2)) +
      C.act₃ᵀ * (C.act₂ᵀ * (f * block X.δ 1 3)) +
      C.act₃ᵀ * (C.act₂ᵀ * (C.act₁ᵀ * (f * block X.δ 0 3)))) := by
  simp only [glueTotal, LinearMap.coe_mk, AddHom.coe_mk, innerDiff_typeD]
  simp [glueMap, typeD, typeDδ]

/-- A map of modules. -/
structure Hom where
  /-- The matrix of the map. -/
  mat : Matrix G H (ZMod 2)
  idem_mat : ∀ x y, mat x y ≠ 0 → C.idem x = C'.idem y
  d_mul : C.d * mat = mat * C'.d
  act₁_mul : C.act₁ * mat = mat * C'.act₁
  act₂_mul : C.act₂ * mat = mat * C'.act₂
  act₃_mul : C.act₃ * mat = mat * C'.act₃

namespace Hom

variable {C C'} (Φ : Hom C C')

/-- The idempotents of the cone. -/
abbrev coneIdem (_Φ : Hom C C') : G ⊕ H → ZMod 2 :=
  Sum.elim C.idem C'.idem

/-- A block diagonal matrix is supported where its blocks are. -/
theorem isSupported_diag {a b : ZMod 2} {A : Matrix G G (ZMod 2)} {D : Matrix H H (ZMod 2)}
    (hA : IsSupported C.idem C.idem a b A) (hD : IsSupported C'.idem C'.idem a b D) :
    IsSupported Φ.coneIdem Φ.coneIdem a b (fromBlocks A 0 0 D) := by
  rintro (x | x) (y | y) h
  exacts [hA x y h, absurd rfl h, absurd rfl h, hD x y h]

/-- The cone of a map of modules. -/
def cone : TorusModule (G ⊕ H) where
  idem := Φ.coneIdem
  d := fromBlocks C.d Φ.mat 0 C'.d
  act₁ := fromBlocks C.act₁ 0 0 C'.act₁
  act₂ := fromBlocks C.act₂ 0 0 C'.act₂
  act₃ := fromBlocks C.act₃ 0 0 C'.act₃
  idem_d := by
    rintro (x | x) (y | y) h
    exacts [C.idem_d x y h, Φ.idem_mat x y h, absurd rfl h, C'.idem_d x y h]
  isSupported₁ := Φ.isSupported_diag C.isSupported₁ C'.isSupported₁
  isSupported₂ := Φ.isSupported_diag C.isSupported₂ C'.isSupported₂
  isSupported₃ := Φ.isSupported_diag C.isSupported₃ C'.isSupported₃
  d_mul_d := by
    simp [fromBlocks_multiply, C.d_mul_d, C'.d_mul_d, Φ.d_mul, add_self_zmod]
  d_mul_act₁ := by simp [fromBlocks_multiply, C.d_mul_act₁, C'.d_mul_act₁, Φ.act₁_mul]
  d_mul_act₂ := by simp [fromBlocks_multiply, C.d_mul_act₂, C'.d_mul_act₂, Φ.act₂_mul]
  d_mul_act₃ := by simp [fromBlocks_multiply, C.d_mul_act₃, C'.d_mul_act₃, Φ.act₃_mul]
  act₂_mul_act₁ := by simp [fromBlocks_multiply, C.act₂_mul_act₁, C'.act₂_mul_act₁]
  act₃_mul_act₂ := by simp [fromBlocks_multiply, C.act₃_mul_act₂, C'.act₃_mul_act₂]

/-- The glued differential of the cone. -/
theorem glueTotal_cone (X : TypeD G') (u : Matrix G G' (ZMod 2)) (v : Matrix H G' (ZMod 2)) :
    glueTotal Φ.cone.typeD X (fromRows u v) =
      fromRows (glueTotal C.typeD X u) (Φ.matᵀ * u + glueTotal C'.typeD X v) := by
  simp only [glueTotal_typeD, cone, fromBlocks_transpose, fromRows_mul, fromBlocks_mul_fromRows,
    Matrix.transpose_zero, Matrix.zero_mul, add_zero, zero_add]
  ext (x | x) y <;> (simp [Matrix.add_apply]; try abel)

end Hom

end TorusModule

section weights

variable {G H : Type*}

/-- The matrix only joins a weight to one at least `k` higher. -/
def Lifts (w : G → ℕ) (k : ℕ) (M : Matrix G G (ZMod 2)) : Prop :=
  ∀ x y, M x y ≠ 0 → w x + k ≤ w y

variable {w : G → ℕ} {k l : ℕ} {M M' : Matrix G G (ZMod 2)}

/-- A product lifts by the sum. -/
theorem Lifts.mul [Fintype G] (h : Lifts w k M) (h' : Lifts w l M') : Lifts w (k + l) (M * M') :=
  fun x y hne => by
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h₁ := h x z (left_ne_zero_of_mul hz)
    have h₂ := h' z y (right_ne_zero_of_mul hz)
    omega

/-- A sum lifts as its terms. -/
theorem Lifts.add (h : Lifts w k M) (h' : Lifts w k M') : Lifts w k (M + M') := fun x y hne => by
  by_cases hM : M x y = 0
  · exact h' x y (by simpa [hM] using hne)
  · exact h x y hM

/-- A smaller lift follows. -/
theorem Lifts.mono (h : Lifts w k M) (hl : l ≤ k) : Lifts w l M := fun x y hne =>
  le_trans (by omega) (h x y hne)

/-- A row of a product with a transposed raising matrix only sees rows of lower weight. -/
theorem Lifts.transpose_mul_apply [Fintype G] (h : Lifts w 1 M) {f : Matrix G H (ZMod 2)} {y : G}
    (hf : ∀ x, w x < w y → f x = 0) : (Mᵀ * f) y = 0 := by
  funext η
  rw [Matrix.mul_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun x _ => ?_
  by_contra hne
  exact right_ne_zero_of_mul hne (congrFun (hf x (h x y (left_ne_zero_of_mul hne))) η)

/-- Multiplying on the right keeps vanishing rows. -/
theorem mul_apply_eq_zero {K : Type*} [Fintype H] {f : Matrix G H (ZMod 2)} {x : G}
    (h : f x = 0) (R : Matrix H K (ZMod 2)) : (f * R) x = 0 := by
  funext η
  simp [Matrix.mul_apply, h]

end weights

namespace TorusModule

variable {G H G' : Type*} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H] [Fintype G']
  [DecidableEq G']

/-- A module contracted up to terms that raise a weight raised by every action has glued
complexes in which every cycle is a boundary. -/
theorem exists_glueTotal_eq (C : TorusModule G) (w : G → ℕ) (h : Matrix G G (ZMod 2))
    (h₁ : Lifts w 1 C.act₁) (h₂ : Lifts w 1 C.act₂) (h₃ : Lifts w 1 C.act₃)
    (hidem : ∀ x y, h x y ≠ 0 → C.idem x = C.idem y) (hh : Lifts w 0 h)
    (hd : Lifts w 1 (C.d * h + h * C.d + 1)) (X : TypeD G') {f : Matrix G G' (ZMod 2)}
    (hf : f ∈ idemPairs C.idem X.idem) (hcycle : glueTotal C.typeD X f = 0) :
    ∃ g ∈ idemPairs C.idem X.idem, glueTotal C.typeD X g = f := by
  set D := glueTotal C.typeD X
  let V := idemPairs C.idem X.idem
  have hH : ∀ f ∈ V, hᵀ * f ∈ V := fun f hf x y hxy => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_contra hne
    exact right_ne_zero_of_mul hne
      (hf z y fun e => hxy ((hidem z x (left_ne_zero_of_mul hne)).symm.trans e))
  have hD : ∀ f ∈ V, D f ∈ V := glueTotal_mem C.typeD X
  let T : V →ₗ[ZMod 2] V :=
    { toFun := fun f => ⟨D (hᵀ * f.1) + hᵀ * D f.1, add_mem (hD _ (hH _ f.2)) (hH _ (hD _ f.2))⟩
      map_add' := fun f g => Subtype.ext (by
        simp only [Submodule.coe_add, map_add, Matrix.mul_add]
        abel)
      map_smul' := fun c f => Subtype.ext (by
        simp only [Submodule.coe_smul, map_smul, Matrix.mul_smul, RingHom.id_apply, smul_add]) }
  have hinj : Function.Injective T := by
    refine (injective_iff_map_eq_zero T).2 fun f hf0 => Subtype.ext ?_
    have e : D (hᵀ * f.1) + hᵀ * D f.1 = 0 := congrArg Subtype.val hf0
    suffices ∀ n, ∀ y, w y < n → f.1 y = 0 from
      funext fun y => this (w y + 1) y (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => exact fun y hy => absurd hy (Nat.not_lt_zero _)
    | succ n ih =>
      intro y hy
      have low : ∀ x, w x < w y → f.1 x = 0 := fun x hx => ih x (by omega)
      have term : ∀ {M : Matrix G G (ZMod 2)}, Lifts w 1 M → ∀ R : Matrix G' G' (ZMod 2),
          (Mᵀ * (f.1 * R)) y = 0 := fun hM R =>
        hM.transpose_mul_apply fun x hx => mul_apply_eq_zero (low x hx) R
      have both : ∀ {M : Matrix G G (ZMod 2)}, Lifts w 1 M → ∀ R : Matrix G' G' (ZMod 2),
          (Mᵀ * (hᵀ * (f.1 * R))) y = 0 ∧ (hᵀ * (Mᵀ * (f.1 * R))) y = 0 := fun hM R => by
        refine ⟨?_, ?_⟩ <;> rw [← Matrix.mul_assoc, ← Matrix.transpose_mul]
        · exact term ((hh.mul hM).mono (by simp)) R
        · exact term ((hM.mul hh).mono (by simp)) R
      have inner := hd.transpose_mul_apply low
      have h12 := (h₁.mul h₂).mono (l := 1) (by simp)
      have h23 := (h₂.mul h₃).mono (l := 1) (by simp)
      have h123 := (h₁.mul (h₂.mul h₃)).mono (l := 1) (by simp)
      have key := congrFun e y
      simp only [D, glueTotal_typeD, Matrix.mul_add, Matrix.mul_assoc] at key
      funext η
      have k0 := congrFun key η
      simp only [Matrix.add_apply, Matrix.zero_apply] at k0
      have a₁ := both h₁ (block X.δ 0 1)
      have a₂ := both h₂ (block X.δ 1 2)
      have a₃ := both h₃ (block X.δ 2 3)
      have a₁₂ := both h12 (block X.δ 0 2)
      have a₂₃ := both h23 (block X.δ 1 3)
      have a₁₂₃ := both h123 (block X.δ 0 3)
      simp only [Matrix.transpose_mul, Matrix.mul_assoc] at a₁₂ a₂₃ a₁₂₃
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_one, Matrix.add_mul,
        Matrix.one_mul, Matrix.mul_assoc] at inner
      have i0 := congrFun inner η
      simp only [Matrix.add_apply, Pi.zero_apply] at i0
      simp only [a₁.1, a₁.2, a₂.1, a₂.2, a₃.1, a₃.2, a₁₂.1, a₁₂.2, a₂₃.1, a₂₃.2, a₁₂₃.1, a₁₂₃.2,
        Pi.zero_apply, add_zero] at k0
      rw [Pi.zero_apply]
      have two := CharTwo.add_self_eq_zero ((hᵀ * (f.1 * (block X.δ 0 0 + block X.δ 1 1))) y η)
      rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_apply] at two
      linear_combination i0 - k0 + two
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨f, hf⟩
  have hcyc : D u.1 = 0 := by
    have hsq : ∀ f ∈ V, D (D f) = 0 := fun f hf => congrArg Subtype.val
      (LinearMap.congr_fun (glueDiff_comp_self C.isNice_typeD X) ⟨f, hf⟩)
    have hu' : D (hᵀ * u.1) + hᵀ * D u.1 = f := congrArg Subtype.val hu
    have : T ⟨D u.1, hD _ u.2⟩ = 0 := Subtype.ext (by
      show D (hᵀ * D u.1) + hᵀ * D (D u.1) = 0
      rw [hsq _ u.2, Matrix.mul_zero, add_zero, ← hcycle, ← hu', map_add, hsq _ (hH _ u.2),
        zero_add])
    exact congrArg Subtype.val (hinj (this.trans (map_zero T).symm))
  refine ⟨hᵀ * u.1, hH _ u.2, ?_⟩
  have hu' : D (hᵀ * u.1) + hᵀ * D u.1 = f := congrArg Subtype.val hu
  rwa [hcyc, Matrix.mul_zero, add_zero] at hu'

namespace Hom

variable {C : TorusModule G} {C' : TorusModule H} (Φ : Hom C C')

/-- The map of glued complexes of a map of modules. -/
def glue (X : TypeD G') : idemPairs C.idem X.idem →ₗ[ZMod 2] idemPairs C'.idem X.idem where
  toFun u := ⟨Φ.matᵀ * u.1, fun y η h => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => ?_
    by_contra hne
    exact right_ne_zero_of_mul hne
      (u.2 x η fun e => h ((Φ.idem_mat x y (left_ne_zero_of_mul hne)).symm.trans e))⟩
  map_add' u v := Subtype.ext (Matrix.mul_add _ _ _)
  map_smul' c u := Subtype.ext (Matrix.mul_smul _ _ _)

/-- **The criterion.**  The glued complexes of two modules have homology of one dimension if the
cone of a map between them is contracted up to terms raising a weight that every action raises. -/
theorem finrank_glueHomology_eq (w : G ⊕ H → ℕ) (h : Matrix (G ⊕ H) (G ⊕ H) (ZMod 2))
    (h₁ : Lifts w 1 Φ.cone.act₁) (h₂ : Lifts w 1 Φ.cone.act₂) (h₃ : Lifts w 1 Φ.cone.act₃)
    (hidem : ∀ x y, h x y ≠ 0 → Φ.coneIdem x = Φ.coneIdem y) (hh : Lifts w 0 h)
    (hd : Lifts w 1 (Φ.cone.d * h + h * Φ.cone.d + 1)) (X : TypeD G') :
    Module.finrank (ZMod 2) (homology (glueDiff C.typeD X)) =
      Module.finrank (ZMod 2) (homology (glueDiff C'.typeD X)) := by
  have hcomm : ∀ u, Φ.glue X (glueDiff C.typeD X u) = glueDiff C'.typeD X (Φ.glue X u) := fun u =>
    Subtype.ext (by
      show Φ.matᵀ * glueTotal C.typeD X u.1 = glueTotal C'.typeD X (Φ.matᵀ * u.1)
      have t : ∀ {A : Matrix G G (ZMod 2)} {A' : Matrix H H (ZMod 2)}, A * Φ.mat = Φ.mat * A' →
          ∀ Z : Matrix G G' (ZMod 2), Φ.matᵀ * (Aᵀ * Z) = A'ᵀ * (Φ.matᵀ * Z) := fun e Z => by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, e, Matrix.transpose_mul, Matrix.mul_assoc]
      simp only [glueTotal_typeD, Matrix.mul_add, Matrix.mul_assoc, t Φ.d_mul, t Φ.act₁_mul,
        t Φ.act₂_mul, t Φ.act₃_mul])
  have hexact : ∀ (a : Matrix G G' (ZMod 2)) (b : Matrix H G' (ZMod 2)),
      a ∈ idemPairs C.idem X.idem → b ∈ idemPairs C'.idem X.idem →
      glueTotal C.typeD X a = 0 → Φ.matᵀ * a + glueTotal C'.typeD X b = 0 →
      ∃ a' ∈ idemPairs C.idem X.idem, ∃ b' ∈ idemPairs C'.idem X.idem,
        glueTotal C.typeD X a' = a ∧ Φ.matᵀ * a' + glueTotal C'.typeD X b' = b := by
    intro a b ha hb hda hdb
    have hab : fromRows a b ∈ idemPairs Φ.cone.idem X.idem := by
      rintro (x | x) η hne
      exacts [ha x η hne, hb x η hne]
    obtain ⟨g, hg, e⟩ := Φ.cone.exists_glueTotal_eq w h h₁ h₂ h₃ hidem hh hd X hab
      (by rw [glueTotal_cone, hda, hdb, fromRows_zero])
    rw [← fromRows_toRows g, glueTotal_cone, fromRows_ext_iff] at e
    exact ⟨g.toRows₁, fun x η hne => hg (Sum.inl x) η hne, g.toRows₂,
      fun x η hne => hg (Sum.inr x) η hne, e⟩
  refine (LinearEquiv.ofBijective (homologyMap (Φ.glue X) hcomm) ⟨?_, ?_⟩).finrank_eq
  · refine (injective_iff_map_eq_zero _).2 fun q => ?_
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    intro hq
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    obtain ⟨b, hb⟩ := (Submodule.Quotient.mk_eq_zero _).1 hq
    have hb' : glueTotal C'.typeD X b.1 = Φ.matᵀ * u.1.1 := congrArg Subtype.val hb
    obtain ⟨a', ha', -, -, e, -⟩ := hexact u.1.1 b.1 u.1.2 b.2
      (congrArg Subtype.val (LinearMap.mem_ker.1 u.2)) (by rw [hb', add_self_zmod])
    exact ⟨⟨a', ha'⟩, Subtype.ext e⟩
  · intro q
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨a', ha', b', hb', e₁, e₂⟩ := hexact 0 v.1.1 (zero_mem _) v.1.2 (map_zero _)
      (by rw [Matrix.mul_zero, zero_add]; exact congrArg Subtype.val (LinearMap.mem_ker.1 v.2))
    refine ⟨Submodule.Quotient.mk ⟨⟨a', ha'⟩, LinearMap.mem_ker.2 (Subtype.ext e₁)⟩, ?_⟩
    refine (Submodule.Quotient.eq _).2 ⟨⟨b', hb'⟩, Subtype.ext ?_⟩
    show glueTotal C'.typeD X b' = Φ.matᵀ * a' - v.1.1
    rw [← e₂, sub_add_cancel_left]
    exact (neg_eq_of_add_eq_zero_left (add_self_zmod _)).symm

end Hom

end TorusModule

end BorderedFloer.CurvePairing
