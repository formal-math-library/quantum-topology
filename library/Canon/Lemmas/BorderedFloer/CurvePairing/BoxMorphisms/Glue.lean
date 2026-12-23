/-
The complex of the glued diagram of two nice bordered diagrams.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.Invariance
import Canon.Lemmas.BorderedFloer.CurveTwist.Cancel

/-!
# Gluing with a nice structure

The structure of a nice diagram has no coefficient at `ρ₁₂` or `ρ₂₃`, and its coefficient at
`ρ₁₂₃` is the composite of those at `ρ₃`, `ρ₂`, `ρ₁`.  Its coefficients, with `ρ₁` and `ρ₃`
exchanged, are then the actions of a differential module over the torus algebra, and the complex
of the glued diagram is the tensor product of this module with a type D structure.  It is a
functor of the latter, so its homology only depends on the homotopy type.

## Main definitions

* `BorderedFloer.CurvePairing.IsNice`: the shape of the structures of nice diagrams.
* `BorderedFloer.CurvePairing.glueDiff`: the differential on pairs of generators of one idempotent.

## Main statements

* `BorderedFloer.CurvePairing.glueDiff_comp_self`: it squares to zero.
* `BorderedFloer.CurvePairing.finrank_glueHomology_congr_right`: invariance in the second structure.
-/

namespace BorderedFloer.CurvePairing

open Matrix TorusAlgebra CurveClassification CurveTwist

variable {G G' G'' : Type*} [Fintype G] [DecidableEq G] [Fintype G'] [DecidableEq G'] [Fintype G'']
  [DecidableEq G'']

/-- The type D structure has the shape of that of a nice diagram. -/
structure IsNice (N : TypeD G) : Prop where
  /-- There is no coefficient at `ρ₁₂`. -/
  block_02 : block N.δ 0 2 = 0
  /-- There is no coefficient at `ρ₂₃`. -/
  block_13 : block N.δ 1 3 = 0
  /-- The coefficient at `ρ₁₂₃` is the composite of the three short ones. -/
  block_03 : block N.δ 0 3 = block N.δ 2 3 * (block N.δ 1 2 * block N.δ 0 1)

/-- The pairs of generators of one idempotent, as coefficient matrices. -/
def idemPairs {m n : Type*} (i : m → ZMod 2) (j : n → ZMod 2) :
    Submodule (ZMod 2) (Matrix m n (ZMod 2)) where
  carrier := {f | ∀ x y, i x ≠ j y → f x y = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hf hg x y h := by rw [Matrix.add_apply, hf x y h, hg x y h, add_zero]
  smul_mem' c f hf x y h := by rw [Matrix.smul_apply, hf x y h, smul_zero]

/-- The internal differential of the module of a structure. -/
def innerDiff (N : TypeD G) : Matrix G G (ZMod 2) :=
  block N.δ 0 0 + block N.δ 1 1

/-- The action of a matrix over the torus algebra on the glued complex. -/
def glueMap (N : TypeD G) (F : Matrix G' G'' TorusAlgebra) :
    Matrix G G' (ZMod 2) →ₗ[ZMod 2] Matrix G G'' (ZMod 2) where
  toFun f :=
    let D := block N.δ
    f * (block F 0 0 + block F 1 1) + (D 2 3)ᵀ * (f * block F 0 1) + (D 1 2)ᵀ * (f * block F 1 2) +
      (D 0 1)ᵀ * (f * block F 2 3) + (D 1 2)ᵀ * ((D 2 3)ᵀ * (f * block F 0 2)) +
      (D 0 1)ᵀ * ((D 1 2)ᵀ * (f * block F 1 3)) +
      (D 0 1)ᵀ * ((D 1 2)ᵀ * ((D 2 3)ᵀ * (f * block F 0 3)))
  map_add' f g := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  map_smul' c f := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, RingHom.id_apply, smul_add]

/-- The glued differential on all coefficient matrices. -/
def glueTotal (N : TypeD G) (X : TypeD G') :
    Matrix G G' (ZMod 2) →ₗ[ZMod 2] Matrix G G' (ZMod 2) where
  toFun f := (innerDiff N)ᵀ * f + glueMap N X.δ f
  map_add' f g := by
    rw [Matrix.mul_add, map_add]
    abel
  map_smul' c f := by
    simp only [Matrix.mul_smul, map_smul, RingHom.id_apply, smul_add]

section products

variable {N : TypeD G} {X : TypeD G'} {Y : TypeD G''}

/-- Coefficient matrices of compatible matrices compose to zero at sides of different parity. -/
theorem block_mul_block_eq_zero {K : Type*} [Fintype K] [DecidableEq K] {Z : TypeD K}
    {f : Matrix G G' TorusAlgebra} {g : Matrix G' K TorusAlgebra} (hf : N.IsCompatible X f)
    (hg : X.IsCompatible Z g) {a b c d : Fin 4} (h : sideIdem b ≠ sideIdem c) :
    block f a b * block g c d = 0 := by
  ext x z
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_contra hne
  exact h ((idem_of_block_ne_zero hf (left_ne_zero_of_mul hne)).2.symm.trans
    (idem_of_block_ne_zero hg (right_ne_zero_of_mul hne)).1)

/-- The differential of a nice structure commutes with its short coefficients, and consecutive
ones vanish. -/
theorem IsNice.relations (hN : IsNice N) :
    let D := block N.δ
    innerDiff N * innerDiff N = 0 ∧ innerDiff N * D 0 1 = D 0 1 * innerDiff N ∧
      innerDiff N * D 1 2 = D 1 2 * innerDiff N ∧ innerDiff N * D 2 3 = D 2 3 * innerDiff N ∧
      D 0 1 * D 1 2 = 0 ∧ D 1 2 * D 2 3 = 0 := by
  obtain ⟨h00, h11, h01, h12, h23, h02, h13, -⟩ := block_δ_relations N
  simp only [hN.block_02, hN.block_13, Matrix.mul_zero, Matrix.zero_mul, zero_add] at h02 h13
  refine ⟨?_, ?_, ?_, ?_, h02, h13⟩ <;>
    simp (disch := decide) only [innerDiff, Matrix.add_mul, Matrix.mul_add,
      block_mul_block_eq_zero isCompatible_δ isCompatible_δ, h00, h11, h01, h12, h23, add_zero,
      zero_add]

/-- The action respects products. -/
theorem glueMap_mul {K : Type*} [Fintype K] [DecidableEq K] {Z : TypeD K} (hN : IsNice N)
    {F : Matrix G' G'' TorusAlgebra} {F' : Matrix G'' K TorusAlgebra} (hF : X.IsCompatible Y F)
    (hF' : Y.IsCompatible Z F') (f : Matrix G G' (ZMod 2)) :
    glueMap N (F * F') f = glueMap N F' (glueMap N F f) := by
  obtain ⟨-, -, -, -, h₁, h₂⟩ := hN.relations
  have z₁ := fun W : Matrix G K (ZMod 2) => congrArg (fun M => Mᵀ * W) h₁
  have z₂ := fun W : Matrix G K (ZMod 2) => congrArg (fun M => Mᵀ * W) h₂
  simp only [Matrix.transpose_mul, Matrix.transpose_zero, Matrix.zero_mul, Matrix.mul_assoc]
    at z₁ z₂
  simp (disch := decide) only [glueMap, LinearMap.coe_mk, AddHom.coe_mk, block_mul_00,
    block_mul_11, block_mul_01, block_mul_12, block_mul_23, block_mul_02, block_mul_13,
    block_mul_03, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc,
    block_mul_block_eq_zero hF hF', z₁, z₂, Matrix.mul_zero, add_zero, zero_add]
  abel

/-- The identity acts as the identity. -/
theorem glueMap_idMatrix (f : Matrix G G' (ZMod 2)) : glueMap N X.idMatrix f = f := by
  have hb : ∀ a b, block X.idMatrix a b =
      Matrix.diagonal fun x => if a = b ∧ sideIdem a = X.idem x then (1 : ZMod 2) else 0 :=
    fun a b => block_diagonal_ι _ a b
  have h1 : block X.idMatrix 0 0 + block X.idMatrix 1 1 = 1 := by
    rw [hb, hb, Matrix.diagonal_add, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun x => ?_)
    generalize X.idem x = i
    revert i
    decide
  simp only [glueMap, LinearMap.coe_mk, AddHom.coe_mk, h1]
  simp [hb]

omit [DecidableEq G'] [Fintype G''] [DecidableEq G''] in
/-- The action is additive in the matrix. -/
theorem glueMap_add (F F' : Matrix G' G'' TorusAlgebra) (f : Matrix G G' (ZMod 2)) :
    glueMap N (F + F') f = glueMap N F f + glueMap N F' f := by
  simp only [glueMap, LinearMap.coe_mk, AddHom.coe_mk, block_add, Matrix.mul_add]
  abel

omit [DecidableEq G'] [Fintype G''] [DecidableEq G''] in
/-- The zero matrix acts by zero. -/
theorem glueMap_zero (f : Matrix G G' (ZMod 2)) :
    glueMap N (0 : Matrix G' G'' TorusAlgebra) f = 0 := by
  simp [glueMap]

omit [DecidableEq G'] [Fintype G''] [DecidableEq G''] in
/-- The action commutes with the internal differential. -/
theorem glueMap_innerDiff (hN : IsNice N) (F : Matrix G' G'' TorusAlgebra)
    (f : Matrix G G' (ZMod 2)) :
    glueMap N F ((innerDiff N)ᵀ * f) = (innerDiff N)ᵀ * glueMap N F f := by
  obtain ⟨-, h₁, h₂, h₃, -, -⟩ := hN.relations
  have c₁ := fun W : Matrix G G'' (ZMod 2) => congrArg (fun M => Mᵀ * W) h₁
  have c₂ := fun W : Matrix G G'' (ZMod 2) => congrArg (fun M => Mᵀ * W) h₂
  have c₃ := fun W : Matrix G G'' (ZMod 2) => congrArg (fun M => Mᵀ * W) h₃
  simp only [Matrix.transpose_mul, Matrix.mul_assoc] at c₁ c₂ c₃
  simp only [glueMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add, Matrix.mul_assoc,
    c₁, c₂, c₃]

omit [Fintype G] [DecidableEq G] in
/-- A product that passes through one idempotent at both ends lies among the pairs. -/
theorem mul_mul_mem_idemPairs {m n p : Type*} [Fintype m] [Fintype n] [Fintype p]
    {i : G → ZMod 2} {j : p → ZMod 2} (e : ZMod 2) {L : Matrix G m (ZMod 2)}
    {R : Matrix n p (ZMod 2)} (hL : ∀ x a, L x a ≠ 0 → i x = e)
    (hR : ∀ b y, R b y ≠ 0 → j y = e) (f : Matrix m n (ZMod 2)) :
    L * (f * R) ∈ idemPairs i j := fun x y h => by
  by_contra hne
  rw [Matrix.mul_apply] at hne
  obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hb := right_ne_zero_of_mul ha
  rw [Matrix.mul_apply] at hb
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hb
  exact h ((hL x a (left_ne_zero_of_mul ha)).trans (hR b y (right_ne_zero_of_mul hb)).symm)

/-- The action preserves the pairs of one idempotent. -/
theorem glueMap_mem {F : Matrix G' G'' TorusAlgebra} (hF : X.IsCompatible Y F)
    {f : Matrix G G' (ZMod 2)} (hf : f ∈ idemPairs N.idem X.idem) :
    glueMap N F f ∈ idemPairs N.idem Y.idem := by
  have hD : ∀ k l, ∀ x a, (block N.δ k l)ᵀ x a ≠ 0 → N.idem x = sideIdem l := fun _ _ _ _ h =>
    (idem_of_block_ne_zero isCompatible_δ h).2
  have hR : ∀ k l, ∀ b y, block F k l b y ≠ 0 → Y.idem y = sideIdem l := fun _ _ _ _ h =>
    (idem_of_block_ne_zero hF h).2
  have h0 : ∀ k, f * block F k k ∈ idemPairs N.idem Y.idem := fun k x y hxy => by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun b _ => ?_
    by_contra hne
    obtain ⟨hb, hy⟩ := idem_of_block_ne_zero hF (right_ne_zero_of_mul hne)
    exact left_ne_zero_of_mul hne (hf x b fun e => hxy (e.trans (hb.trans hy.symm)))
  simp only [glueMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_add]
  refine add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (add_mem (h0 0) (h0 1)) ?_) ?_) ?_)
    ?_) ?_) ?_
  exacts [mul_mul_mem_idemPairs _ (hD 2 3) (hR 0 1) f,
    mul_mul_mem_idemPairs _ (hD 1 2) (hR 1 2) f,
    mul_mul_mem_idemPairs _ (hD 0 1) (hR 2 3) f,
    by
      rw [← Matrix.mul_assoc]
      exact mul_mul_mem_idemPairs _ (fun x a h => by
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact hD 1 2 x b (left_ne_zero_of_mul hb)) (hR 0 2) f,
    by
      rw [← Matrix.mul_assoc]
      exact mul_mul_mem_idemPairs _ (fun x a h => by
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact hD 0 1 x b (left_ne_zero_of_mul hb)) (hR 1 3) f,
    by
      rw [← Matrix.mul_assoc ((block N.δ 1 2)ᵀ), ← Matrix.mul_assoc]
      exact mul_mul_mem_idemPairs _ (fun x a h => by
        obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
        exact hD 0 1 x b (left_ne_zero_of_mul hb)) (hR 0 3) f]

end products

/-- The glued differential preserves the pairs of one idempotent. -/
theorem glueTotal_mem (N : TypeD G) (X : TypeD G') :
    ∀ f ∈ idemPairs N.idem X.idem, glueTotal N X f ∈ idemPairs N.idem X.idem := fun f hf => by
  refine add_mem (fun x y hxy => ?_) (glueMap_mem isCompatible_δ hf)
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_contra hne
  have hs : N.idem a = N.idem x := by
    have h := left_ne_zero_of_mul hne
    simp only [innerDiff, Matrix.transpose_apply, Matrix.add_apply] at h
    by_cases h0 : block N.δ 0 0 a x = 0
    · rw [h0, zero_add] at h
      obtain ⟨ha, hx⟩ := idem_of_block_ne_zero isCompatible_δ h
      exact ha.trans hx.symm
    · obtain ⟨ha, hx⟩ := idem_of_block_ne_zero isCompatible_δ h0
      exact ha.trans hx.symm
  exact right_ne_zero_of_mul hne (hf a y fun e => hxy (hs.symm.trans e))

/-- **The differential of the glued complex.** -/
def glueDiff (N : TypeD G) (X : TypeD G') :
    idemPairs N.idem X.idem →ₗ[ZMod 2] idemPairs N.idem X.idem :=
  (glueTotal N X).restrict (glueTotal_mem N X)

/-- The glued differential squares to zero. -/
theorem glueDiff_comp_self {N : TypeD G} (hN : IsNice N) (X : TypeD G') :
    (glueDiff N X).comp (glueDiff N X) = 0 := by
  refine LinearMap.ext fun f => Subtype.ext ?_
  show glueTotal N X (glueTotal N X f.1) = 0
  obtain ⟨hd, -⟩ := hN.relations
  simp only [glueTotal, LinearMap.coe_mk, AddHom.coe_mk, map_add,
    glueMap_innerDiff hN, ← glueMap_mul hN isCompatible_δ isCompatible_δ, X.δ_mul_δ, glueMap_zero,
    add_zero]
  rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, hd, Matrix.transpose_zero, Matrix.zero_mul,
    zero_add, add_self_zmod]

/-- A compatible matrix as a map of glued complexes. -/
def glueAlong (N : TypeD G) {X : TypeD G'} {Y : TypeD G''} {F : Matrix G' G'' TorusAlgebra}
    (hF : X.IsCompatible Y F) :
    idemPairs N.idem X.idem →ₗ[ZMod 2] idemPairs N.idem Y.idem :=
  (glueMap N F).restrict fun _ h => glueMap_mem hF h

/-- A chain map gives a map of glued complexes. -/
theorem glueAlong_glueDiff {N : TypeD G} (hN : IsNice N) {X : TypeD G'} {Y : TypeD G''}
    {F : Matrix G' G'' TorusAlgebra} (hF : X.IsCompatible Y F) (hd : X.δ * F + F * Y.δ = 0)
    (f : idemPairs N.idem X.idem) :
    glueAlong N hF (glueDiff N X f) = glueDiff N Y (glueAlong N hF f) := by
  refine Subtype.ext ?_
  show glueMap N F (glueTotal N X f.1) = glueTotal N Y (glueMap N F f.1)
  simp only [glueTotal, LinearMap.coe_mk, AddHom.coe_mk, map_add, glueMap_innerDiff hN,
    ← glueMap_mul hN isCompatible_δ hF, ← glueMap_mul hN hF isCompatible_δ,
    CurveExistence.eq_of_add_eq_zero hd]

/-- Composites of homotopy inverse chain maps act by maps homotopic to the identity. -/
theorem glueAlong_glueAlong {N : TypeD G} (hN : IsNice N) {X : TypeD G'} {Y : TypeD G''}
    {F : Matrix G' G'' TorusAlgebra} {F' : Matrix G'' G' TorusAlgebra}
    {S : Matrix G' G' TorusAlgebra} (hF : X.IsCompatible Y F) (hF' : Y.IsCompatible X F')
    (hS : X.IsCompatible X S) (h : F * F' = X.idMatrix + X.δ * S + S * X.δ)
    (f : idemPairs N.idem X.idem) :
    glueAlong N hF' (glueAlong N hF f) =
      f + (glueDiff N X (glueAlong N hS f) + glueAlong N hS (glueDiff N X f)) := by
  refine Subtype.ext ?_
  show glueMap N F' (glueMap N F f.1) =
    f.1 + (glueTotal N X (glueMap N S f.1) + glueMap N S (glueTotal N X f.1))
  simp only [glueTotal, LinearMap.coe_mk, AddHom.coe_mk, map_add, glueMap_innerDiff hN,
    ← glueMap_mul hN hF hF', ← glueMap_mul hN isCompatible_δ hS,
    ← glueMap_mul hN hS isCompatible_δ, h, glueMap_add, glueMap_idMatrix]
  have h2 := add_self_zmod ((innerDiff N)ᵀ * glueMap N S f.1)
  linear_combination (norm := abel) -h2

/-- **The glued homology only depends on the homotopy type of the second structure.** -/
theorem finrank_glueHomology_congr_right {N : TypeD G} (hN : IsNice N) {X : TypeD G'}
    {Y : TypeD G''} (h : X.IsHomotopyEquivalent Y) :
    Module.finrank (ZMod 2) (homology (glueDiff N X)) =
      Module.finrank (ZMod 2) (homology (glueDiff N Y)) := by
  obtain ⟨F, F', S, T, hF, hF', hS, hT, h₁, h₂, h₃, h₄⟩ := h
  exact finrank_homology_eq_of_homotopy (glueAlong N hF) (glueAlong N hF')
    (glueAlong_glueDiff hN hF h₁) (glueAlong_glueDiff hN hF' h₂) (glueAlong N hS)
    (glueAlong_glueAlong hN hF hF' hS h₃) (glueAlong N hT)
    (glueAlong_glueAlong hN hF' hF hT h₄)

end BorderedFloer.CurvePairing
