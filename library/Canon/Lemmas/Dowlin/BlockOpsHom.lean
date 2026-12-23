/-
Morphisms of the block algebras of weighted grids.
-/
import Canon.Lemmas.Dowlin.BlockHom
import Canon.Lemmas.Dowlin.BlockOps

/-!
# Morphisms of the block algebras of weighted grids

A change of rings `φ` followed by a rescaling `g` of the grid states is a morphism between the
block algebras of two weightings at a lattice point as soon as every empty rectangle is balanced,
`φ (w r) * g (tgt r) = g (src r) * w' r` outside the block, and the four lines of the block agree
(`Grid.blockAlgebraHom`).

## Main declarations

* `Grid.gaugeMap`, `Grid.blockAlgebraHom`.
-/

open Finset

namespace Grid

variable {n : ℕ} {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

/-- A change of rings followed by a rescaling of the states. -/
noncomputable def gaugeMap (g : Equiv.Perm (Fin n) → B) (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] : (Subtype P →₀ A) →ₛₗ[φ] Subtype P →₀ B where
  toFun v := Finsupp.equivFunOnFinite.symm fun x => φ (v x) * g x.1
  map_add' u v := by
    ext x
    simp [add_mul]
  map_smul' a v := by
    ext x
    simp [mul_assoc]

/-- The value of `gaugeMap`. -/
@[simp]
theorem gaugeMap_apply (g : Equiv.Perm (Fin n) → B) (P : Equiv.Perm (Fin n) → Prop)
    [DecidablePred P] (v : Subtype P →₀ A) (x : Subtype P) :
    gaugeMap φ g P v x = φ (v x) * g x.1 := by
  simp [gaugeMap]

variable (S : SignAssignment n) (c : Fin n × Fin n) {w : Fin n × Fin n → A}
  {w' : Fin n × Fin n → B} {g : Equiv.Perm (Fin n) → B}

/-- The operator of a vector commutes with a balanced rescaling. -/
theorem gaugeMap_restrictStates_blockOp
    (h : ∀ r : EmptyRectB n, φ (cellWeight (offBlock w c) r.rect.chain) * g r.tgt =
      g r.src * cellWeight (offBlock w' c) r.rect.chain)
    (P Q : Equiv.Perm (Fin n) → Prop) [DecidablePred P] [DecidablePred Q]
    (m : ℤ × ℤ × ℤ × ℤ) (v : Subtype P →₀ A) :
    gaugeMap φ g Q (restrictStates P Q (blockOp S w c m) v) =
      restrictStates P Q (blockOp S w' c m) (gaugeMap φ g P v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | single x a =>
    rw [← Finsupp.smul_single_one x a, map_smul, map_smulₛₗ, map_smulₛₗ, map_smul]
    congr 1
    have hx1 : gaugeMap φ g P (Finsupp.single x (1 : A)) = g x.1 • Finsupp.single x (1 : B) := by
      ext y
      rcases eq_or_ne x y with rfl | hxy
      · simp
      · simp [hxy]
    rw [hx1, map_smul]
    ext y
    simp only [Finsupp.smul_apply, gaugeMap_apply, smul_eq_mul, restrictStates_single_apply,
      blockOp, rectCount_single, Finsupp.finsetSum_apply, map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun r hr => ?_
    by_cases hy : r.tgt = y.1
    · have hs : r.src = x.1 := (mem_filter.1 hr).2
      simp only [hy, Finsupp.single_eq_same, zsmul_eq_mul, map_mul, map_intCast]
      have hb := h r
      rw [hs, hy] at hb
      split_ifs
      · linear_combination ((S.sign r : ℤ) : B) * hb
      · simp
    · simp [hy]

variable (hn : 2 ≤ n)

/-- **A balanced rescaling is a morphism of block algebras.** -/
noncomputable def blockAlgebraHom
    (h : ∀ r : EmptyRectB n, φ (cellWeight (offBlock w c) r.rect.chain) * g r.tgt =
      g r.src * cellWeight (offBlock w' c) r.rect.chain)
    (hrow : ∀ i, i = c.2 ∨ i = predCircle c.2 → φ (rowProd c w i) = rowProd c w' i)
    (hcol : ∀ i, i = c.1 ∨ i = predCircle c.1 → φ (colProd c w i) = colProd c w' i) :
    BlockAlgebra.Hom φ (blockAlgebra c S w hn) (blockAlgebra c S w' hn) where
  onX := gaugeMap φ g fun x => x c.1 = c.2
  onY := gaugeMap φ g fun x => ¬ x c.1 = c.2
  rN := hrow _ (.inl rfl)
  rS := hrow _ (.inr rfl)
  cW := hcol _ (.inr rfl)
  cE := hcol _ (.inl rfl)
  dX := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  dY := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  psiP := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  psiQ := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  phiR := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  phiS := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  north := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  south := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  west := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  east := gaugeMap_restrictStates_blockOp φ S c h _ _ _
  inner := gaugeMap_restrictStates_blockOp φ S c h _ _ _

end Grid
