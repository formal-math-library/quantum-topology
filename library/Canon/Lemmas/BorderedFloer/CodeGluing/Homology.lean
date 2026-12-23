/-
The hat homology of a glued code.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.Count
import Canon.Lemmas.BorderedFloer.CodeGluing.Generators
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Glue

/-!
# The homology of the glued code

The combinatorial hat complex of a code glued from two nice bordered codes is the glued complex
of their type D structures: the coefficients at `ρ₁, ρ₂, ρ₃, ρ₁₂₃` of one meet those at
`ρ₃, ρ₂, ρ₁, ρ₁₂₃` of the other, and the pairs of two-label polygons cancel by the idempotents.

## Main definitions

* `BorderedFloer.CodeGluing.IsGluedCode.pairsEquiv`: functions on generators as pairs.

## Main statements

* `BorderedFloer.CodeGluing.IsGluedCode.finrank_hatHomology_eq`: the homologies agree.
-/

namespace BorderedFloer.CodeGluing

open Finset Function Matrix HeegaardFloer CurveClassification CurveTwist CurvePairing

variable {m₁ m₂ n g₁ g₂ G : ℕ} {p₁ : Fin m₁} {edge₁ : Fin m₁ × ZMod 4 → Fin m₁ × ZMod 4}
  {low₁ : Fin m₁ → Fin g₁ ⊕ Fin 2} {up₁ : Fin m₁ → Fin (g₁ + 1)}
  {P₁ : Finset (Fin m₁ × ZMod 4)} {p₂ : Fin m₂} {edge₂ : Fin m₂ × ZMod 4 → Fin m₂ × ZMod 4}
  {low₂ : Fin m₂ → Fin g₂ ⊕ Fin 2} {up₂ : Fin m₂ → Fin (g₂ + 1)}
  {P₂ : Finset (Fin m₂ × ZMod 4)} {e : {p // p ≠ p₁} ⊕ {q // q ≠ p₂} ≃ Fin n}
  {a : (Fin g₁ ⊕ Fin g₂) ⊕ Fin 2 ≃ Fin G} {b : Fin (g₁ + 1) ⊕ Fin (g₂ + 1) ≃ Fin G}
  {edge : Fin n × ZMod 4 → Fin n × ZMod 4} {circ : Fin n × Bool → Fin G}
  {P : Finset (Fin n × ZMod 4)}

/-- The generators of a bordered code. -/
abbrev BorderedGenerators (p₀ : Fin m₁) (low : Fin m₁ → Fin g₁ ⊕ Fin 2)
    (up : Fin m₁ → Fin (g₁ + 1)) : Type :=
  {x : Finset (Fin m₁) // IsBorderedGenerator p₀ low up x}

/-- The entries of the Reeb elements at eight pairs of sides. -/
theorem coe_ρ_apply : ∀ J : Finset (ZMod 4),
    (TorusAlgebra.ρ J).1 0 0 = (if J = ∅ then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 1 1 = (if J = ∅ then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 0 1 = (if J = {1} then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 1 2 = (if J = {2} then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 2 3 = (if J = {3} then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 0 2 = (if J = {1, 2} then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 1 3 = (if J = {2, 3} then 1 else 0) ∧
      (TorusAlgebra.ρ J).1 0 3 = (if J = {1, 2, 3} then 1 else 0) := by
  decide +kernel

/-- A coefficient of the structure matrix that sees one set of labels. -/
theorem block_eq_of_label (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) {k l : Fin 4}
    {K : Finset (ZMod 4)} (hρ : ∀ J, (TorusAlgebra.ρ J).1 k l = if J = K then 1 else 0)
    (x y : BorderedGenerators p₁ low₁ up₁) :
    block (typeDMatrix p₁ edge₁ low₁ up₁ P₁) k l x y =
      if sideIdem k = generatorIdem low₁ x.1 ∧ sideIdem l = generatorIdem low₁ y.1 then
        labelCount p₁ edge₁ P₁ K x.1 y.1
      else 0 := by
  rw [block_typeDMatrix h₁.edge_edge h₁.faceNext_mem]
  simp [hρ]

/-- The coefficients of the structure matrix are the counts with one set of labels. -/
theorem block_eq_labelCount (h₁ : IsLoopCode p₁ edge₁ low₁ P₁)
    (x y : BorderedGenerators p₁ low₁ up₁) :
    let D := block (typeDMatrix p₁ edge₁ low₁ up₁ P₁)
    let c := fun J => labelCount p₁ edge₁ P₁ J x.1 y.1
    (D 0 0 + D 1 1) x y = c ∅ ∧ D 0 1 x y = c {1} ∧ D 1 2 x y = c {2} ∧ D 2 3 x y = c {3} ∧
      D 0 3 x y = c {1, 2, 3} ∧
      (generatorIdem low₁ x.1 = 0 → D 0 2 x y = c {1, 2}) ∧
      (generatorIdem low₁ x.1 = 1 → D 1 3 x y = c {2, 3}) := by
  intro D c
  have s0 : sideIdem (0 : Fin 4) = 0 := by decide
  have s1 : sideIdem (1 : Fin 4) = 1 := by decide
  have s2 : sideIdem (2 : Fin 4) = 0 := by decide
  have s3 : sideIdem (3 : Fin 4) = 1 := by decide
  have hidem : ∀ J, c J ≠ 0 → _ := fun J h => idem_of_labelCount_ne_zero h₁ x.2 y.2 h
  have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [D, Matrix.add_apply, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).1),
      block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.1), s0, s1]
    by_cases hc : c ∅ = 0
    · simp [c] at hc
      simp [c, hc]
    · rcases hidem ∅ hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · rcases bit (generatorIdem low₁ x.1) with hi | hi <;> simp [c, ← h, hi]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.1), s0, s1]
    by_cases hc : c {1} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {1} hc with ⟨h, -⟩ | ⟨-, hi, hk⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · simp [c, hi, hk]
      · exact absurd h (by decide)
  · simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.2.1), s1, s2]
    by_cases hc : c {2} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {2} hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, hi, hk⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · simp [c, hi, hk]
  · simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.2.2.1), s2, s3]
    by_cases hc : c {3} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {3} hc with ⟨h, -⟩ | ⟨-, hi, hk⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · simp [c, hi, hk]
      · exact absurd h (by decide)
  · simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.2.2.2.2.2), s0, s3]
    by_cases hc : c {1, 2, 3} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {1, 2, 3} hc with ⟨h, -⟩ | ⟨-, hi, hk⟩ | ⟨h, -⟩
      · exact absurd h (by decide)
      · simp [c, hi, hk]
      · exact absurd h (by decide)
  · intro hi
    simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.2.2.2.1), s0, s2]
    by_cases hc : c {1, 2} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {1, 2} hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · simp [c, ← h, hi]
      · exact absurd h (by decide)
      · exact absurd h (by decide)
  · intro hi
    simp only [D, block_eq_of_label h₁ (fun J => (coe_ρ_apply J).2.2.2.2.2.2.1), s1, s3]
    by_cases hc : c {2, 3} = 0
    · simp [c] at hc ⊢
      simp [hc]
    · rcases hidem {2, 3} hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · simp [c, ← h, hi]
      · exact absurd h (by decide)
      · exact absurd h (by decide)

namespace IsGluedCode

variable (H : IsGluedCode p₁ edge₁ low₁ up₁ P₁ p₂ edge₂ low₂ up₂ P₂ e a b edge circ P)

/-- A function on the generators as a matrix on pairs of one idempotent. -/
def pairsEquiv : ({x : Finset (Fin n) // IsGenerator circ x} → ZMod 2) ≃ₗ[ZMod 2]
    idemPairs (fun x : BorderedGenerators p₁ low₁ up₁ => generatorIdem low₁ x.1)
      (fun y : BorderedGenerators p₂ low₂ up₂ => generatorIdem low₂ y.1) where
  toFun v := ⟨Matrix.of fun x y => if h : generatorIdem low₁ x.1 = generatorIdem low₂ y.1 then
      v ⟨joinGenerator e x.1 y.1, H.isGenerator_joinGenerator x.2 y.2 h⟩ else 0,
    fun x y h => dif_neg h⟩
  invFun f z := f.1 ⟨firstPart e z.1, (H.isBorderedGenerator_firstPart z.2).1⟩
    ⟨firstPart ((Equiv.sumComm _ _).trans e) z.1, (H.isBorderedGenerator_firstPart z.2).2.1⟩
  map_add' v w := Subtype.ext <| Matrix.ext fun x y => by
    simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
    split_ifs <;> simp
  map_smul' c v := Subtype.ext <| Matrix.ext fun x y => by
    simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
      RingHom.id_apply]
    split_ifs <;> simp
  left_inv v := by
    funext z
    simp only [Matrix.of_apply, (H.isBorderedGenerator_firstPart z.2).2.2, dite_true]
    exact congrArg v (Subtype.ext (joinGenerator_parts z.1))
  right_inv f := Subtype.ext <| Matrix.ext fun x y => by
    simp only [Matrix.of_apply]
    split_ifs with h
    · exact congrArg₂ f.1 (Subtype.ext (firstPart_joinGenerator x.2.1))
        (Subtype.ext (secondPart_joinGenerator y.2.1))
    · exact (f.2 x y h).symm

/-- The entries of a product with a transpose on the left. -/
theorem transpose_mul_mul_apply {A B C D : Type*} [Fintype A] [Fintype C]
    (L : Matrix A B (ZMod 2)) (f : Matrix A C (ZMod 2)) (R : Matrix C D (ZMod 2)) (b : B) (d : D) :
    (Lᵀ * (f * R)) b d = ∑ a, ∑ c, L a b * R c d * f a c := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ => by ring

variable (h₁ : IsLoopCode p₁ edge₁ low₁ P₁) (h₂ : IsLoopCode p₂ edge₂ low₂ P₂)
  {N : TypeD (BorderedGenerators p₁ low₁ up₁)} {X : TypeD (BorderedGenerators p₂ low₂ up₂)}
  (hN : N.δ = typeDMatrix p₁ edge₁ low₁ up₁ P₁) (hX : X.δ = typeDMatrix p₂ edge₂ low₂ up₂ P₂)
  (hnice : IsNice N) (hX02 : block X.δ 0 2 = 0) (hX13 : block X.δ 1 3 = 0)

omit H in
include h₁ h₂ hN hX hnice hX02 hX13 in
/-- **The labels that survive the idempotents.** -/
theorem sum_labels_eq (x y : BorderedGenerators p₁ low₁ up₁)
    (u v : BorderedGenerators p₂ low₂ up₂)
    (hxu : generatorIdem low₁ x.1 = generatorIdem low₂ u.1) :
    ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
        labelCount p₁ edge₁ P₁ J x.1 y.1 * labelCount p₂ edge₂ P₂ (J.image Neg.neg) u.1 v.1 =
      block N.δ 2 3 x y * block X.δ 0 1 u v + block N.δ 1 2 x y * block X.δ 1 2 u v +
        block N.δ 0 1 x y * block X.δ 2 3 u v + block N.δ 0 3 x y * block X.δ 0 3 u v := by
  obtain ⟨-, a1, a2, a3, a123, a12, a23⟩ := block_eq_labelCount h₁ x y
  obtain ⟨-, b1, b2, b3, b123, b12, b23⟩ := block_eq_labelCount h₂ u v
  dsimp only at a1 a2 a3 a123 a12 a23 b1 b2 b3 b123 b12 b23
  rw [hN, hX, a1, a2, a3, a123, b1, b2, b3, b123]
  have hsubset : ({{3}, {2}, {1}, {1, 2, 3}, {1, 2}, {2, 3}} : Finset (Finset (ZMod 4))) ⊆
      univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅) := by decide
  rw [← Finset.sum_subset hsubset fun J hJ hJ' => ?_]
  · have e3 : ({3} : Finset (ZMod 4)).image Neg.neg = {1} := by decide
    have e2 : ({2} : Finset (ZMod 4)).image Neg.neg = {2} := by decide
    have e1 : ({1} : Finset (ZMod 4)).image Neg.neg = {3} := by decide
    have e123 : ({1, 2, 3} : Finset (ZMod 4)).image Neg.neg = {1, 2, 3} := by decide
    have e12 : ({1, 2} : Finset (ZMod 4)).image Neg.neg = {2, 3} := by decide
    have e23 : ({2, 3} : Finset (ZMod 4)).image Neg.neg = {1, 2} := by decide
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, e3, e2, e1, e123, e12, e23]
    have z02 : block (typeDMatrix p₁ edge₁ low₁ up₁ P₁) 0 2 x y = 0 := by
      rw [← hN, hnice.block_02, Matrix.zero_apply]
    have z13 : block (typeDMatrix p₁ edge₁ low₁ up₁ P₁) 1 3 x y = 0 := by
      rw [← hN, hnice.block_13, Matrix.zero_apply]
    have w02 : block (typeDMatrix p₂ edge₂ low₂ up₂ P₂) 0 2 u v = 0 := by
      rw [← hX, hX02, Matrix.zero_apply]
    have w13 : block (typeDMatrix p₂ edge₂ low₂ up₂ P₂) 1 3 u v = 0 := by
      rw [← hX, hX13, Matrix.zero_apply]
    have bit : ∀ i : ZMod 2, i = 0 ∨ i = 1 := by decide
    rcases bit (generatorIdem low₁ x.1) with hi | hi
    · rw [← a12 hi, z02, ← b12 (hxu.symm.trans hi), w02]
      ring
    · rw [← a23 hi, z13, ← b23 (hxu.symm.trans hi), w13]
      ring
  · by_contra hne
    have := idem_of_labelCount_ne_zero h₁ x.2 y.2 (left_ne_zero_of_mul hne)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hJ'
    rcases this with ⟨h | h | h, -⟩ | ⟨h | h | h, -⟩ | ⟨h, -⟩
    exacts [hJ h, hJ'.2.2.2.2.1 h, hJ'.2.2.2.2.2 h, hJ'.2.2.1 h, hJ'.1 h, hJ'.2.2.2.1 h,
      hJ'.2.1 h]

omit H in
include h₁ h₂ hN hX hnice hX02 hX13 in
/-- The glued differential of a matrix on pairs by counts. -/
theorem glueTotal_apply
    (f : Matrix (BorderedGenerators p₁ low₁ up₁) (BorderedGenerators p₂ low₂ up₂) (ZMod 2))
    (hf : ∀ x u, generatorIdem low₁ x.1 ≠ generatorIdem low₂ u.1 → f x u = 0)
    (y : BorderedGenerators p₁ low₁ up₁) (v : BorderedGenerators p₂ low₂ up₂) :
    glueTotal N X f y v = ∑ x, ∑ u,
      ((if u.1 = v.1 then labelCount p₁ edge₁ P₁ ∅ x.1 y.1 else 0) +
        (if x.1 = y.1 then labelCount p₂ edge₂ P₂ ∅ u.1 v.1 else 0) +
        ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
          labelCount p₁ edge₁ P₁ J x.1 y.1 * labelCount p₂ edge₂ P₂ (J.image Neg.neg) u.1 v.1) *
        f x u := by
  have hrhs : ∀ x u, ((if u.1 = v.1 then labelCount p₁ edge₁ P₁ ∅ x.1 y.1 else 0) +
        (if x.1 = y.1 then labelCount p₂ edge₂ P₂ ∅ u.1 v.1 else 0) +
        ∑ J ∈ univ.filter (fun J : Finset (ZMod 4) => J ≠ ∅),
          labelCount p₁ edge₁ P₁ J x.1 y.1 * labelCount p₂ edge₂ P₂ (J.image Neg.neg) u.1 v.1) *
        f x u =
      (if u = v then innerDiff N x y * f x u else 0) +
        (if x = y then f x u * (block X.δ 0 0 + block X.δ 1 1) u v else 0) +
        block N.δ 2 3 x y * block X.δ 0 1 u v * f x u +
        block N.δ 1 2 x y * block X.δ 1 2 u v * f x u +
        block N.δ 0 1 x y * block X.δ 2 3 u v * f x u +
        block N.δ 0 3 x y * block X.δ 0 3 u v * f x u := fun x u => by
    by_cases hxu : generatorIdem low₁ x.1 = generatorIdem low₂ u.1
    · rw [sum_labels_eq h₁ h₂ hN hX hnice hX02 hX13 x y u v hxu, innerDiff, hN, hX,
        (block_eq_labelCount h₁ x y).1, (block_eq_labelCount h₂ u v).1]
      simp only [← Subtype.ext_iff]
      split_ifs <;> ring
    · rw [hf x u hxu]
      simp
  simp only [hrhs, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hcomm : ∑ x : BorderedGenerators p₁ low₁ up₁, ∑ u,
      (if x = y then f x u * (block X.δ 0 0 + block X.δ 1 1) u v else 0) =
      ∑ u, f y u * (block X.δ 0 0 + block X.δ 1 1) u v := by
    rw [Finset.sum_comm]
    simp
  rw [hcomm]
  simp only [glueTotal, glueMap, LinearMap.coe_mk, AddHom.coe_mk, hX02, hX13, Matrix.mul_zero,
    add_zero]
  have h03 : ∀ W : Matrix (BorderedGenerators p₁ low₁ up₁) (BorderedGenerators p₂ low₂ up₂)
      (ZMod 2), (block N.δ 0 1)ᵀ * ((block N.δ 1 2)ᵀ * ((block N.δ 2 3)ᵀ * W)) =
        (block N.δ 0 3)ᵀ * W := fun W => by
    rw [hnice.block_03, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.mul_assoc,
      Matrix.mul_assoc]
  rw [h03]
  simp only [Matrix.add_apply, transpose_mul_mul_apply]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply]
  abel

include H h₁ h₂ hN hX hnice hX02 hX13 in
/-- **The hat homology of a glued code is the homology of the glued complex of the type D
structures of its pieces.** -/
theorem finrank_hatHomology_eq (hNi : ∀ x, N.idem x = generatorIdem low₁ x.1)
    (hXi : ∀ x, X.idem x = generatorIdem low₂ x.1) :
    Module.finrank (ZMod 2) (hatHomology edge circ P) =
      Module.finrank (ZMod 2) (CurvePairing.homology (glueDiff N X)) := by
  have hsub : idemPairs (fun x : BorderedGenerators p₁ low₁ up₁ => generatorIdem low₁ x.1)
      (fun y : BorderedGenerators p₂ low₂ up₂ => generatorIdem low₂ y.1) =
      idemPairs N.idem X.idem := by
    rw [funext hNi, funext hXi]
  refine (rfl : Module.finrank (ZMod 2) (hatHomology edge circ P) =
    Module.finrank (ZMod 2) (CurvePairing.homology (hatDifferential edge circ P))).trans
    (finrank_homology_congr (H.pairsEquiv.trans (LinearEquiv.ofEq _ _ hsub)) _ _ fun w =>
      Subtype.ext (Matrix.ext fun y v => ?_))
  show _ = glueTotal N X (H.pairsEquiv w).1 y v
  have hf := (H.pairsEquiv w).2
  rw [glueTotal_apply h₁ h₂ hN hX hnice hX02 hX13 _ (fun x u h => hf x u h) y v]
  have hpair : ∀ x u, (H.pairsEquiv w).1 x u =
      if h : generatorIdem low₁ x.1 = generatorIdem low₂ u.1 then
        w ⟨joinGenerator e x.1 u.1, H.isGenerator_joinGenerator x.2 u.2 h⟩ else 0 := fun _ _ => rfl
  show (if h : generatorIdem low₁ y.1 = generatorIdem low₂ v.1 then
      hatDifferential edge circ P w
        ⟨joinGenerator e y.1 v.1, H.isGenerator_joinGenerator y.2 v.2 h⟩ else 0) = _
  by_cases hyv : generatorIdem low₁ y.1 = generatorIdem low₂ v.1
  · rw [dif_pos hyv]
    simp only [hpair]
    -- sum over generators as pairs of one idempotent
    rw [hatDifferential, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      ← Fintype.sum_prod_type', ← Finset.sum_filter_of_ne
        (p := fun z : BorderedGenerators p₁ low₁ up₁ × BorderedGenerators p₂ low₂ up₂ =>
          generatorIdem low₁ z.1.1 = generatorIdem low₂ z.2.1)]
    · refine Finset.sum_bij'
        (fun z _ => (⟨firstPart e z.1, (H.isBorderedGenerator_firstPart z.2).1⟩,
          ⟨firstPart ((Equiv.sumComm _ _).trans e) z.1,
            (H.isBorderedGenerator_firstPart z.2).2.1⟩))
        (fun z hz => ⟨joinGenerator e z.1.1 z.2.1,
          H.isGenerator_joinGenerator z.1.2 z.2.2 (Finset.mem_filter.1 hz).2⟩)
        (fun z _ => Finset.mem_filter.2
          ⟨Finset.mem_univ _, (H.isBorderedGenerator_firstPart z.2).2.2⟩)
        (fun z _ => Finset.mem_univ _) (fun z _ => Subtype.ext (joinGenerator_parts z.1))
        (fun z _ => Prod.ext (Subtype.ext (firstPart_joinGenerator z.1.2.1))
          (Subtype.ext (secondPart_joinGenerator z.2.2.1))) fun z _ => ?_
      obtain ⟨hg₁, hg₂, hid⟩ := H.isBorderedGenerator_firstPart z.2
      rw [dif_pos hid, Matrix.of_apply]
      refine congrArg₂ (· * ·) ?_ (congrArg w (Subtype.ext (joinGenerator_parts z.1).symm))
      rw [← H.natCast_polygonCount h₁ h₂ hg₁ y.2 hg₂ v.2, joinGenerator_parts]
    · intro z _ hz
      by_contra h
      rw [dif_neg h, mul_zero] at hz
      exact hz rfl
  · rw [dif_neg hyv]
    refine (Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun u _ => ?_).symm
    by_contra hne
    -- a nonzero coefficient joins pairs of one idempotent
    have hxu : generatorIdem low₁ x.1 = generatorIdem low₂ u.1 :=
      not_not.1 fun h => right_ne_zero_of_mul hne (hf x u h)
    have hK := left_ne_zero_of_mul hne
    rw [sum_labels_eq h₁ h₂ hN hX hnice hX02 hX13 x y u v hxu] at hK
    apply hyv
    rw [← hNi, ← hXi]
    by_contra hyv'
    apply hK
    have z : ∀ {k l k' l' : Fin 4}, sideIdem l = sideIdem l' →
        block N.δ k l x y * block X.δ k' l' u v = 0 := fun {k l k' l'} hl => by
      by_contra h
      exact hyv' (((idem_of_block_ne_zero isCompatible_δ (left_ne_zero_of_mul h)).2.trans hl).trans
        (idem_of_block_ne_zero isCompatible_δ (right_ne_zero_of_mul h)).2.symm)
    rw [z (by decide), z (by decide), z (by decide), z (by decide)]
    split_ifs with hu hx hx
    · rw [show u = v from Subtype.ext hu, show x = y from Subtype.ext hx] at hxu
      exact (hyv' (by rw [hNi, hXi, hxu])).elim
    · simp only [add_zero]
      by_contra hc
      rcases idem_of_labelCount_ne_zero h₁ x.2 y.2 hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hyv' (by rw [hNi, hXi, ← h, hxu, hu])
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp only [zero_add, add_zero]
      by_contra hc
      rcases idem_of_labelCount_ne_zero h₂ u.2 v.2 hc with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact hyv' (by rw [hNi, hXi, ← h, ← hxu, hx])
      · exact absurd h (by decide)
      · exact absurd h (by decide)
    · simp

end IsGluedCode

end BorderedFloer.CodeGluing
