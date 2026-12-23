/-
The block of the box inside the block of the row, beside all arrangements of the other strands.
-/
import Canon.FoamCategories.Webster.Proofs.CupFirst.Action
import Canon.FoamCategories.Webster.Proofs.CupSlide.BlockValues
import Canon.FoamCategories.Webster.Proofs.RedStrip.Block

/-!
# The block of a box at the first place inside the block of the row

For a box at the first place a diagram of the box in any order of its two red strands, juxtaposed
with the other strands in their own order, is a diagram of the row. This respects red dots and
black strands in front, so it is a map between the blocks.

## Main definitions

* `FloerLinks.Webster.CupFirst.pairBlock`: the map between the blocks.

## Main statements

* `FloerLinks.Webster.CupFirst.pairBlock_colourValue`: its value.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster.CupFirst

open Canon.Stendhal (Triple RedAlgebra redIdeal redQuotientMap redUnit extParams blackFirst)
open FloerLinks.Webster.Stendhal (boxLabels)
open FloerLinks.Webster.RedKLR
open FloerLinks.Webster.RedStrip (CutBlock blockMap colourValue)
open FoamCat.Webster (gapSkip)
open scoped TensorProduct Classical

attribute [local instance high] instBEqOfDecidableEq

variable {I : Type u} {k : Type v} [Field k] {D : Canon.CartanDatum I}
  (P : Canon.KLRParameters D k) {l : ℕ} (Lam : Fin (l + 2) → I → ℕ) (μ g : I →₀ ℕ)

/-- A diagram of the box beside all arrangements of the other strands. -/
def boxRowHom :
    RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g →ₙₐ[k] RedAlgebra P Lam (μ + g) where
  toFun z := boxJoin 0 Lam P μ g (z ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)
  map_smul' c z := by simp only [← TensorProduct.smul_tmul', map_smul, MonoidHom.id_apply]
  map_zero' := by rw [TensorProduct.zero_tmul, map_zero]
  map_add' z z' := by rw [TensorProduct.add_tmul, map_add]
  map_mul' z z' := by
    rw [← boxJoin_mul_tmul, (Canon.Stendhal.isIdempotentElem_redUnit P _ μ).eq]

variable {P Lam μ g}

/-- The value of the map. -/
theorem boxRowHom_apply (z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    boxRowHom P Lam μ g z =
      boxJoin 0 Lam P μ g (z ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ) :=
  rfl

/-- Red dots go to zero in the block of the row. -/
theorem colourValue_boxRowHom_eq_zero_of_redIdeal
    {z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g}
    (hz : z ∈ redIdeal P (boxLabels Lam (0 : Fin (l + 1))) g) :
    colourValue P Lam (μ + g) (boxRowHom P Lam μ g z) = 0 := by
  rw [boxRowHom_apply]
  have h0 : redQuotientMap P Lam (μ + g) (boxJoin 0 Lam P μ g
      (z ⊗ₜ redUnit P (Lam ∘ gapSkip (0 : Fin (l + 1))) μ)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (boxJoin_mem_redIdeal (Or.inl hz))
  show blockMap P Lam (μ + g) (redQuotientMap P Lam (μ + g) _) = 0
  rw [h0, map_zero]

/-- Black strands in front go to zero in the block of the row. -/
theorem colourValue_boxRowHom_eq_zero_of_blackFirst
    {z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g}
    (hz : z ∈ blackFirst P (boxLabels Lam (0 : Fin (l + 1))) g) :
    colourValue P Lam (μ + g) (boxRowHom P Lam μ g z) = 0 := by
  induction hz using Submodule.span_induction with
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, map_smul, ha, smul_zero]
  | mem z hz =>
    obtain ⟨a, b, f, c, L, hf, rfl⟩ := hz
    rw [map_mul, map_mul, map_mul, map_mul]
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ ?_) _
    rw [boxRowHom_apply, redUnit, TensorProduct.tmul_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun t _ => RedStrip.blockMap_eq_zero.2 ⟨_, ?_, rfl⟩
    rw [boxJoin_tmul, embedIso_e, embedIso_e, Canon.KLR.juxtapose_e, Canon.KLR.weightCast_e]
    refine Submodule.subset_span ⟨1, 1, _, c,
      L.map (strandColour I (boxColour (0 : Fin (l + 1)))) ++
        t.toSeq.1.map (strandColour I (restColour (0 : Fin (l + 1)))), ?_,
      ((mul_one _).trans (one_mul _)).symm⟩
    show f.1.map _ ++ _ = _
    rw [hf]
    rfl

variable (P Lam μ g) in
/-- A diagram of the box, in the block of the row. -/
def boxValue :
    RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g →ₗ[k] CutBlock P Lam (μ + g) where
  toFun z := colourValue P Lam (μ + g) (boxRowHom P Lam μ g z)
  map_add' a b := by rw [map_add, map_add]
  map_smul' c a := by rw [map_smul, map_smul, RingHom.id_apply]

variable (P Lam μ g) in
/-- A diagram of the box modulo red dots, in the block of the row. -/
def quotientBoxValue : (RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g ⧸
    redIdeal P (boxLabels Lam (0 : Fin (l + 1))) g) →ₗ[k] CutBlock P Lam (μ + g) :=
  ((redIdeal P (boxLabels Lam (0 : Fin (l + 1))) g).restrictScalars k).liftQ (boxValue P Lam μ g)
    fun _ hz => LinearMap.mem_ker.2 (colourValue_boxRowHom_eq_zero_of_redIdeal hz)

/-- The value on a class modulo red dots. -/
theorem quotientBoxValue_mk (z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    quotientBoxValue P Lam μ g (Submodule.Quotient.mk z) = boxValue P Lam μ g z :=
  Submodule.liftQ_apply _ _ z

/-- What begins with a black colour has value zero. -/
theorem quotientBoxValue_eq_zero {y : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g ⧸
    redIdeal P (boxLabels Lam (0 : Fin (l + 1))) g}
    (hy : y ∈ blackFirstImage P (boxLabels Lam (0 : Fin (l + 1))) g) :
    quotientBoxValue P Lam μ g y = 0 := by
  obtain ⟨z, hz, rfl⟩ := hy
  exact (quotientBoxValue_mk z).trans (colourValue_boxRowHom_eq_zero_of_blackFirst hz)

variable (P Lam μ g) in
/-- The block of the box to the block of the row, linearly. -/
def pairBlockLinear :
    CutBlock P (boxLabels Lam (0 : Fin (l + 1))) g →ₗ[k] CutBlock P Lam (μ + g) :=
  ((RedStrip.blackFirstIdeal P (boxLabels Lam (0 : Fin (l + 1))) g).restrictScalars k).liftQ
    (quotientBoxValue P Lam μ g) fun _ hy =>
      LinearMap.mem_ker.2 (quotientBoxValue_eq_zero (RedStrip.mem_blackFirstIdeal.1 hy))

/-- The maps to the blocks are onto. -/
theorem colourValue_surjective {n : ℕ} {lam : Fin n → I → ℕ} {ν : I →₀ ℕ} :
    Function.Surjective (colourValue P lam ν) :=
  RedStrip.blockMap_surjective.comp (Ideal.Quotient.mkₐ_surjective k _)

/-- The linear map on a class. -/
theorem pairBlockLinear_colourValue (z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    pairBlockLinear P Lam μ g (colourValue P (boxLabels Lam (0 : Fin (l + 1))) g z) =
      colourValue P Lam (μ + g) (boxRowHom P Lam μ g z) :=
  rfl

variable (P Lam μ g) in
/-- The block of the box to the block of the row. -/
def pairBlock :
    CutBlock P (boxLabels Lam (0 : Fin (l + 1))) g →ₙₐ[k] CutBlock P Lam (μ + g) where
  toFun := pairBlockLinear P Lam μ g
  map_smul' := map_smul _
  map_zero' := map_zero _
  map_add' := map_add _
  map_mul' a b := by
    obtain ⟨a, rfl⟩ := colourValue_surjective a
    obtain ⟨b, rfl⟩ := colourValue_surjective b
    rw [← map_mul, pairBlockLinear_colourValue, pairBlockLinear_colourValue,
      pairBlockLinear_colourValue, map_mul, map_mul]

/-- **The value of the map between the blocks.** -/
theorem pairBlock_colourValue (z : RedAlgebra P (boxLabels Lam (0 : Fin (l + 1))) g) :
    pairBlock P Lam μ g (colourValue P (boxLabels Lam (0 : Fin (l + 1))) g z) =
      colourValue P Lam (μ + g) (boxRowHom P Lam μ g z) :=
  pairBlockLinear_colourValue z

end FloerLinks.Webster.CupFirst

end
