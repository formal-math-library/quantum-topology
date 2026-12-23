/-
Tests for the cups and caps between two thick strands.
-/
import Canon.FoamCategories.BlockCups
import Canon.Lemmas.FoamCategories.Rickard.BentCup
import Canon.Lemmas.FoamCategories.Rickard.BlocksValues
import Canon.Lemmas.FoamCategories.Rickard.CapNonzero
import Canon.Lemmas.FoamCategories.Rickard.CupMate
import Canon.Lemmas.FoamCategories.Rickard.Differentials
import Canon.Lemmas.FoamCategories.Rickard.EmptyBlocks
import Canon.Lemmas.FoamCategories.Rickard.SlTwoModel

/-!
# Tests for the cups and caps between two thick strands

* With empty blocks they are the four cups and caps of `KacMoody.U`, two of them scaled by the
  bubble parameter, so bubbles of degree zero made of them are identities.
* The idempotents of the blocks fix them, their degrees are `d_i (1 + a + b)` and
  `d_i (1 - a - b)`, and two cups, or two caps, in a row compose to zero.
* In the 2-category of `sl₂` they are not zero, whatever the exponents.
* For all exponents the cup divided by its scalar is the cup on two new strands followed by the
  idempotents of the longer blocks.
* The cup from `F^(a) 1_λ` to `F^(a + 1) E 1_λ` is the mate of the projection of `F^(a) F` onto
  `F^(a + 1)`, with the same sign for every `a`.
* The idempotents around the middle of the cap change nothing, and between them its crossings
  amount to those of one strand of each block carried across the others: the splitting of a
  strand off a thick strand.
-/

namespace FoamCat.BlockCupsSanity

universe u v w

open KacMoody CategoryTheory Bicategory PresentedBicategory

noncomputable section

variable {I : Type u} {X : Type v} [AddCommGroup X]
  (k : Type w) [CommRing k] (α : I → X) (h : I → X →+ ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) (c : X → I → kˣ) [Fact (IsBubbleCompatible α h Q c)]
  (i : I) (lam : X)

/-- With empty blocks and `ε = -1` the cup is `η`. -/
theorem blocksCup_zero_left (hl : h i lam = 0) :
    ∃ (e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i))
      (p : U.word k α h Q c (twoBlock (-1) i 0 0) lam _
          (add_wtDiv_twoBlock α h (by simp [hl])) = 𝟙 (U.obj k α h Q c lam) ≫ eqToHom e)
      (q : (U.E k α h Q c i lam (lam + α i) rfl ≫ U.F k α h Q c i (lam + α i) lam
          (add_sub_cancel_right lam (α i))) ≫ eqToHom e =
        U.word k α h Q c (twoBlock (-1) i 1 1) lam _
          (add_wtDiv_twoBlock α h (by simp [hl]))),
      blocksCup k α h Q c (-1) i lam 0 0 (by simp [hl]) =
        eqToHom p ≫ ((U.unit k α h Q c i lam) ▷ eqToHom e) ≫ eqToHom q := by
  have e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i) := by
    rw [hl, zero_smul, sub_zero]
  refine ⟨e, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · show plainWord (twoBlock (-1) i 0 0) = (eqToHom e).1 ++ []
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · show (eqToHom e).1 ++ ([(-1, i)] ++ [(1, i)]) = plainWord (twoBlock (-1) i 1 1)
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · rw [U.unit_eq_cell]
    obtain ⟨hm, hc⟩ := conj_cell (eqToHom e) _ _ _ (U_eqToHom_val k α h Q c e)
    refine Eq.trans ?_ hc.symm
    exact cell_congr (m := seqIdem k α lam (twoBlock (-1) i 0 0) [] *
      ((cupScale c (-1) i (wordAct (act α) (List.replicate 0 (-(-1), i)) lam) : k) •
        cupDiagram k α lam (-1) i 0 0 * seqIdem k α lam (twoBlock (-1) i 1 1) [])) (by
      simp [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, cupDiagram, cupGen,
        cupScale])

/-- With empty blocks and `ε = 1` the cup is `η'` divided by the bubble parameter. -/
theorem blocksCup_zero_right (hl : h i lam = 0) :
    ∃ (e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i))
      (p : U.word k α h Q c (twoBlock (1) i 0 0) lam _
          (add_wtDiv_twoBlock α h (by simp [hl])) = 𝟙 (U.obj k α h Q c lam) ≫ eqToHom e)
      (q : (U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) lam
          (sub_add_cancel lam (α i))) ≫ eqToHom e = U.word k α h Q c (twoBlock (1) i 1 1) lam _
          (add_wtDiv_twoBlock α h (by simp [hl]))),
      blocksCup k α h Q c (1) i lam 0 0 (by simp [hl]) =
        eqToHom p ≫ ((((((c lam i)⁻¹ : kˣ) : k) • U.lunit k α h Q c i lam)) ▷ eqToHom e) ≫
          eqToHom q := by
  have e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i) := by
    rw [hl, zero_smul, sub_zero]
  refine ⟨e, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · show plainWord (twoBlock (1) i 0 0) = (eqToHom e).1 ++ []
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · show (eqToHom e).1 ++ ([(1, i)] ++ [(-1, i)]) = plainWord (twoBlock (1) i 1 1)
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · rw [U.lunit_eq_cell]
    obtain ⟨hm, hc⟩ := conj_cell (eqToHom e) _ _ (f := 𝟙 (U.obj k α h Q c lam))
      (g := U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) lam
        (sub_add_cancel lam (α i)))
      (m := (((c lam i)⁻¹ : kˣ) : k) • gen k α lam [] (Gen.lunit i) [])
      (Submodule.smul_mem _ _ (gen_lunit_mem_cells lam [] i [])) (U_eqToHom_val k α h Q c e)
    refine Eq.trans ?_ hc.symm
    exact cell_congr (m := seqIdem k α lam (twoBlock (1) i 0 0) [] *
      ((cupScale c (1) i (wordAct (act α) (List.replicate 0 (-(1), i)) lam) : k) •
        cupDiagram k α lam (1) i 0 0 * seqIdem k α lam (twoBlock (1) i 1 1) [])) (by
      simp [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, cupDiagram, cupGen,
        cupScale])

/-- With empty blocks and `ε = 1` the cap is `ε`. -/
theorem blocksCap_zero_right (hl : h i lam = 0) :
    ∃ (e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i))
      (p : U.word k α h Q c (twoBlock (1) i 1 1) lam _
          (add_wtDiv_twoBlock α h (by simp [hl])) =
        (U.F k α h Q c i lam (lam - α i) rfl ≫ U.E k α h Q c i (lam - α i) lam
          (sub_add_cancel lam (α i))) ≫ eqToHom e)
      (q : 𝟙 (U.obj k α h Q c lam) ≫ eqToHom e = U.word k α h Q c (twoBlock (1) i 0 0) lam _
          (add_wtDiv_twoBlock α h (by simp [hl]))),
      blocksCap k α h Q c (1) i lam 0 0 (by simp [hl]) =
        eqToHom p ≫ ((U.counit k α h Q c i lam) ▷ eqToHom e) ≫ eqToHom q := by
  have e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i) := by
    rw [hl, zero_smul, sub_zero]
  refine ⟨e, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · show plainWord (twoBlock (1) i 1 1) = (eqToHom e).1 ++ ([(1, i)] ++ [(-1, i)])
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · show (eqToHom e).1 ++ [] = plainWord (twoBlock (1) i 0 0)
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · rw [U.counit_eq_cell]
    obtain ⟨hm, hc⟩ := conj_cell (eqToHom e) _ _ _ (U_eqToHom_val k α h Q c e)
    refine Eq.trans ?_ hc.symm
    exact cell_congr (m := seqIdem k α lam (twoBlock (1) i 1 1) [] *
      ((capScale c (1) i (wordAct (act α) (List.replicate 0 (-(1), i)) lam) : k) •
        capDiagram k α lam (1) i 0 0 * seqIdem k α lam (twoBlock (1) i 0 0) [])) (by
      simp [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, capDiagram, capGen,
        capScale, signedLong, longCross, stairDots])

/-- With empty blocks and `ε = -1` the cap is `ε'` multiplied by the bubble parameter. -/
theorem blocksCap_zero_left (hl : h i lam = 0) :
    ∃ (e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i))
      (p : U.word k α h Q c (twoBlock (-1) i 1 1) lam _
          (add_wtDiv_twoBlock α h (by simp [hl])) =
        (U.E k α h Q c i lam (lam + α i) rfl ≫ U.F k α h Q c i (lam + α i) lam
          (add_sub_cancel_right lam (α i))) ≫ eqToHom e)
      (q : 𝟙 (U.obj k α h Q c lam) ≫ eqToHom e = U.word k α h Q c (twoBlock (-1) i 0 0) lam _
          (add_wtDiv_twoBlock α h (by simp [hl]))),
      blocksCap k α h Q c (-1) i lam 0 0 (by simp [hl]) =
        eqToHom p ≫ ((((c lam i : k) • U.lcounit k α h Q c i lam)) ▷ eqToHom e) ≫ eqToHom q := by
  have e : U.obj k α h Q c lam = U.obj k α h Q c (lam - h i lam • α i) := by
    rw [hl, zero_smul, sub_zero]
  refine ⟨e, Subtype.ext ?_, Subtype.ext ?_, ?_⟩
  · show plainWord (twoBlock (-1) i 1 1) = (eqToHom e).1 ++ ([(-1, i)] ++ [(1, i)])
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · show (eqToHom e).1 ++ [] = plainWord (twoBlock (-1) i 0 0)
    rw [U_eqToHom_val, plainWord_twoBlock]
    simp
  · rw [U.lcounit_eq_cell]
    obtain ⟨hm, hc⟩ := conj_cell (eqToHom e) _ _
      (f := U.E k α h Q c i lam (lam + α i) rfl ≫ U.F k α h Q c i (lam + α i) lam
        (add_sub_cancel_right lam (α i))) (g := 𝟙 (U.obj k α h Q c lam))
      (m := (c lam i : k) • gen k α lam [] (Gen.lcounit i) [])
      (Submodule.smul_mem _ _ (gen_lcounit_mem_cells lam [] i [])) (U_eqToHom_val k α h Q c e)
    refine Eq.trans ?_ hc.symm
    exact cell_congr (m := seqIdem k α lam (twoBlock (-1) i 1 1) [] *
      ((capScale c (-1) i (wordAct (act α) (List.replicate 0 (-(-1), i)) lam) : k) •
        capDiagram k α lam (-1) i 0 0 * seqIdem k α lam (twoBlock (-1) i 0 0) [])) (by
      simp [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, capDiagram, capGen,
        capScale, signedLong, longCross, stairDots])

section General

variable (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j)
  (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (ε : ℤˣ) (a b : ℕ) (hab : (ε : ℤ) * h i lam = (b : ℤ) - a)

include hα hQ0 hQ in
/-- The degrees of the cup and of the cap between blocks. -/
theorem blocks_mem_deg :
    blocksCup k α h Q c ε i lam a b hab ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 + a + b)) ∧
      blocksCap k α h Q c ε i lam a b hab ∈ (U.grading k α h Q c C hα hQ0 hQ).deg _ _
        ((C.d i : ℤ) * (1 - a - b)) :=
  ⟨blocksCup_mem_deg k α h Q c C hα hQ0 hQ hab, blocksCap_mem_deg k α h Q c C hα hQ0 hQ hab⟩

include hQ0 in
/-- The idempotents of the divided powers fix the cup and the cap. -/
theorem divIdem_fix :
    U.divIdem k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) ≫
        blocksCup k α h Q c ε i lam a b hab ≫
        U.divIdem k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
          (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) = blocksCup k α h Q c ε i lam a b hab ∧
      U.divIdem k α h Q c (twoBlock ε i (a + 1) (b + 1)) lam _
          (add_wtDiv_twoBlock α h (succ_sub_succ h hab)) ≫
        blocksCap k α h Q c ε i lam a b hab ≫
        U.divIdem k α h Q c (twoBlock ε i a b) lam _ (add_wtDiv_twoBlock α h hab) =
          blocksCap k α h Q c ε i lam a b hab :=
  ⟨divIdem_blocksCup_divIdem k α h Q c hQ0 hab, divIdem_blocksCap_divIdem k α h Q c hQ0 hab⟩

include hQ0 in
/-- Two cups, and two caps, in a row compose to zero. -/
theorem blocks_comp_self :
    blocksCup k α h Q c ε i lam a b hab ≫
        blocksCup k α h Q c ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) = 0 ∧
      blocksCap k α h Q c ε i lam (a + 1) (b + 1) (succ_sub_succ h hab) ≫
        blocksCap k α h Q c ε i lam a b hab = 0 :=
  ⟨blocksCup_comp_blocksCup k α h Q c hQ0 hab, blocksCap_comp_blocksCap k α h Q c hQ0 hab⟩

include hQ0 in
/-- The cap is the thick cap: a strand is split off each block by carrying it across the other
strands of its block between the idempotents, `a` and `b` crossings, and the two are closed by
the thin cap. -/
theorem blocksCap_eq_split
    (hm : innerPassLeft k α lam ε i a (List.replicate (b + 1) (-ε, i)) *
        innerPassRight k α lam (-ε) i b (List.replicate (a + 1) (ε, i)) *
        gen k α lam (List.replicate a (ε, i)) (capGen ε i) (List.replicate b (-ε, i)) ∈
      cells k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) lam
        (List.replicate (a + 1) (ε, i) ++ List.replicate (b + 1) (-ε, i))
        (List.replicate a (ε, i) ++ List.replicate b (-ε, i))) :
    blocksCap k α h Q c ε i lam a b hab =
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        (U.divIdem k α h Q c _ _ _ _ ≫ blocksCell k α h Q c hab _ hm ≫
          U.divIdem k α h Q c _ _ _ _) :=
  blocksCap_eq_innerPass k α h Q c (hQ0 i) hab hm

include hQ0 in
/-- For all exponents the cup divided by its scalar is the cup on two new strands between the
blocks, followed by the idempotents of the longer blocks. -/
theorem inv_cupScale_smul_blocksCup :
    (((cupScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam))⁻¹ : kˣ) : k) •
        blocksCup k α h Q c ε i lam a b hab =
      cupCell _ _ ≫ U.divIdem k α h Q c _ _ _ _ := by
  refine (congrArg _ (blocksCup_eq_cupCell k α h Q c (hQ0 i) hab)).trans ?_
  rw [smul_smul, Units.inv_mul, one_smul]
  rfl

include hQ0 in
/-- For `ε = -1` and `b = 0` the cup from `F^(a)` to `F^(a + 1) E` is the mate of the projection of
`F^(a) F` onto `F^(a + 1)`: if the counit closes its new strand `E` against a strand `F` on the
right, the idempotent of the thick strand `F^(a + 1)` is left, with no sign and no scalar. -/
theorem blocksCup_mate (ha : h i (lam - α i) = a)
    (hw : lam + QuantumGroup.Udot.wtDiv α (twoBlock (-1) i (a + 1) 0) =
      lam - α i - h i (lam - α i) • α i) :
    ∃ (p : U.F k α h Q c i lam (lam - α i) rfl ≫ U.word k α h Q c (twoBlock (-1) i a 0)
          (lam - α i) _ (add_wtDiv_twoBlock α h (by simp [ha])) =
        U.word k α h Q c (twoBlock (-1) i (a + 1) 0) lam _ hw)
      (q : U.word k α h Q c (twoBlock (-1) i (a + 1) 1) (lam - α i) _
          (add_wtDiv_twoBlock α h (by simp [ha])) =
        U.E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)) ≫
          U.word k α h Q c (twoBlock (-1) i (a + 1) 0) lam _ hw),
      U.F k α h Q c i lam (lam - α i) rfl ◁
            (blocksCup k α h Q c (-1) i (lam - α i) a 0 (by simp [ha]) ≫ eqToHom q) ≫
          (α_ _ _ _).inv ≫ U.counit k α h Q c i lam ▷ _ ≫ (λ_ _).hom =
        eqToHom p ≫ U.divIdem k α h Q c (twoBlock (-1) i (a + 1) 0) lam _ hw := by
  have e1 : wordAct (act α) [((-1 : ℤˣ), i)] lam = lam - α i := by simp [act, sub_eq_add_neg]
  have e2 : plainWord (twoBlock (-1) i (a + 1) 0) = List.replicate (a + 1) (-1, i) := by
    simp [plainWord_twoBlock]
  have e3 : plainWord (twoBlock (-1) i a 0) ++ [(-1, i)] = List.replicate (a + 1) (-1, i) := by
    simp [plainWord_twoBlock, List.replicate_succ']
  have e4 : U.word k α h Q c (twoBlock (-1) i (a + 1) 1) (lam - α i) _
        (add_wtDiv_twoBlock α h (by simp [ha])) =
      U.E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)) ≫
        U.word k α h Q c (twoBlock (-1) i (a + 1) 0) lam _ hw := by
    refine Subtype.ext ?_
    show plainWord (twoBlock (-1) i (a + 1) 1) = plainWord (twoBlock (-1) i (a + 1) 0) ++ [(1, i)]
    simp [plainWord_twoBlock]
  refine ⟨Subtype.ext (e3.trans e2.symm), e4, ?_⟩
  have hs : cupScale c (-1) i (wordAct (act α) (List.replicate 0 (-(-1), i)) (lam - α i)) = 1 := by
    simp [cupScale]
  have hb := blocksCup_eq_cupCell k α h Q c (ε := -1) (a := a) (b := 0) (hQ0 i)
    (lam := lam - α i) (by simp [ha])
  rw [hs, Units.val_one, one_smul] at hb
  rw [hb, U.counit_eq_cell]
  obtain ⟨_, h1⟩ := whiskerLeft_comp_whiskerRight_eq_cell
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y)
    (U.F k α h Q c i lam (lam - α i) rfl)
    (U.E k α h Q c i (lam - α i) lam (sub_add_cancel lam (α i)))
    (P := U.word k α h Q c (twoBlock (-1) i a 0) (lam - α i) _
      (add_wtDiv_twoBlock α h (by simp [ha]))) e4
    (m := cupDiagram k α (lam - α i) (-1) i a 0 *
      seqIdem k α (lam - α i) (twoBlock (-1) i (a + 1) 1) [])
    (n := gen k α lam [] (Gen.counit i) [])
    (mul_mem_cells (y := plainWord (twoBlock (-1) i (a + 1) 1)) (id (by
      simpa only [U.obj, U.word, divHom, homMk_val, as_mk, plainWord_twoBlock] using
        cupDiagram_mem_cells (k := k) (α := α) (lam - α i) (-1) i a 0))
      (id (seqIdem_mem_cells (lam - α i) (twoBlock (-1) i (a + 1) 1) [])))
    (id (gen_counit_mem_cells lam [] i []))
  refine h1.trans (Eq.trans ?_ (congrArg (· ≫ U.divIdem k α h Q c (twoBlock (-1) i (a + 1) 0)
    lam _ hw) (eqToHom_eq_cell _)).symm)
  refine (cell_eq_cell_iff (R := fun lam x y => coreRel k α Q lam x y ∪
    extendedRel k α h c lam x y)
    (n := 1 * seqIdem k α lam (twoBlock (-1) i (a + 1) 0) [])).2 ?_
  show whisk k [] [(-1, i)] (cupDiagram k α (lam - α i) (-1) i a 0 *
      seqIdem k α (lam - α i) (twoBlock (-1) i (a + 1) 1) []) *
      whisk k (plainWord (twoBlock (-1) i (a + 1) 0)) [] (gen k α lam [] (Gen.counit i) []) -
      1 * seqIdem k α lam (twoBlock (-1) i (a + 1) 0) [] ∈
    ideal k (act α) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
      (fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) lam
      (plainWord (twoBlock (-1) i a 0) ++ [(-1, i)]) (plainWord (twoBlock (-1) i (a + 1) 0))
  rw [e2, e3, seqIdem_twoBlock, seqIdem_twoBlock, blockIdem_of_le_one k α i le_rfl,
    blockIdem_of_le_one k α i zero_le_one, mul_one, mul_one, one_mul, map_mul, cupDiagram,
    whisk_gen_of_eq _ _ _ _ _ e1, whisk_blockIdem (-1) i (a + 1) _ _ _ _ e1,
    whisk_gen_of_eq _ _ _ _ _ (show wordAct (act α) [] lam = lam from rfl)]
  simpa [cupGen] using unit_mul_blockIdem_mul_counit_sub_mem_ideal (regEx := leftReg)
    (domEx := leftDom) (codEx := leftCod)
    (R := fun lam x y => coreRel k α Q lam x y ∪ extendedRel k α h c lam x y) Q
    (fun _ _ _ => Set.subset_union_left) i lam a

include hQ0 in
/-- The idempotents around the middle of the cap do not kill it: they fix it. -/
theorem blocksCap_middle :
    blocksCap k α h Q c ε i lam a b hab =
      (capScale c ε i (wordAct (act α) (List.replicate b (-ε, i)) lam) : k) •
        blocksCell k α h Q c hab (capDiagram k α lam ε i a b)
          (capDiagram_mem_cells lam ε i a b) :=
  blocksCap_eq_capCell k α h Q c (hQ0 i) hab

end General

section Model

open SlTwoModel (root coroot zeroQ)

variable (r : ℚˣ)

/-- In `sl₂` the cups and the caps with empty blocks are not zero. -/
theorem blocks_ne_zero (ε : ℤˣ) :
    blocksCup ℚ root coroot zeroQ (fun _ _ => r) ε 0 0 0 0 (by simp) ≠ 0 ∧
      blocksCap ℚ root coroot zeroQ (fun _ _ => r) ε 0 0 0 0 (by simp) ≠ 0 := by
  let _ := U.grading ℚ root coroot zeroQ (fun _ _ => r) SlTwoModel.datum (fun _ _ => rfl)
    (fun _ => rfl) (fun i j hij => absurd (Subsingleton.elim i j) hij)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · obtain ⟨e, p, q, hu⟩ := blocksCup_zero_right ℚ root coroot zeroQ (fun _ _ => r) 0 0 (by simp)
    obtain ⟨e', p', q', hv⟩ := blocksCap_zero_right ℚ root coroot zeroQ (fun _ _ => r) 0 0 (by simp)
    refine ⟨fun h0 => SlTwoModel.lunit_ne_zero r (-2) 0 rfl ?_,
      fun h0 => SlTwoModel.counit_ne_zero r (-2) 0 rfl ?_⟩
    · exact (smul_eq_zero.1 (eq_zero_of_conj e p q _ (hu.symm.trans h0))).resolve_left
        (Units.ne_zero _)
    · exact eq_zero_of_conj e' p' q' _ (hv.symm.trans h0)
  · obtain ⟨e, p, q, hu⟩ := blocksCup_zero_left ℚ root coroot zeroQ (fun _ _ => r) 0 0 (by simp)
    obtain ⟨e', p', q', hv⟩ := blocksCap_zero_left ℚ root coroot zeroQ (fun _ _ => r) 0 0 (by simp)
    refine ⟨fun h0 => SlTwoModel.unit_ne_zero r 0 ?_,
      fun h0 => SlTwoModel.lcounit_ne_zero r 0 ?_⟩
    · exact eq_zero_of_conj e p q _ (hu.symm.trans h0)
    · exact (smul_eq_zero.1 (eq_zero_of_conj e' p' q' _ (hv.symm.trans h0))).resolve_left
        (Units.ne_zero _)

/-- In `sl₂` at the weight `1` the cup from `F 1_λ` to `F^(2) E 1_λ` is not zero. -/
theorem blocksCup_one_ne_zero :
    blocksCup ℚ root coroot zeroQ (fun _ _ => r) (-1) 0 1 1 0 (by simp) ≠ 0 := by
  intro h0
  have h1 : gen ℚ root 1 [((-1 : ℤˣ), (0 : Fin 1))] (Gen.unit 0) [] *
      blockIdem ℚ root 1 (-1) 0 2 [] [(1, 0)] ∈
      ideal ℚ (act root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y =>
          coreRel ℚ root zeroQ lam x y ∪ extendedRel ℚ root coroot (fun _ _ => r) lam x y)
        1 [(-1, 0)] [(-1, 0), (-1, 0), (1, 0)] := by
    have h2 := cell_eq_zero_iff.1 h0
    simpa [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, cupDiagram, cupGen,
      cupScale, divHom, U.obj, U.word] using h2
  have h3 := blockIdem_two_mem_ideal zeroQ (fun _ _ _ => Set.subset_union_left) 0
    (wtUp root 0 (-1) 2) (by simp [act, wtUp_eq, root]) h1
  exact SlTwoModel.id_ne_zero r _
    (id_Fb_two_eq_zero zeroQ (fun _ _ _ => Set.subset_union_left) 0 (-1) rfl h3)

/-- In `sl₂` at the weight `1` the cap from `F^(2) E 1_λ` to `F 1_λ` is not zero. -/
theorem blocksCap_one_ne_zero :
    blocksCap ℚ root coroot zeroQ (fun _ _ => r) (-1) 0 1 1 0 (by simp) ≠ 0 := by
  intro h0
  refine SlTwoModel.cap_one_zero_notMem r ?_
  have h2 := cell_eq_zero_iff.1 h0
  simpa [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, capDiagram, capGen,
    capScale, signedLong, stairDots, longCross, List.range_succ, divHom, U.obj, U.word] using h2

/-- In `sl₂` at the weight `0` the cap from `F^(2) E^(2) 1_λ` to `F E 1_λ` is not zero. -/
theorem blocksCap_one_one_ne_zero :
    blocksCap ℚ root coroot zeroQ (fun _ _ => r) (-1) 0 0 1 1 (by simp) ≠ 0 := by
  intro h0
  refine SlTwoModel.cap_one_one_notMem r ?_
  have h2 := cell_eq_zero_iff.1 h0
  simpa [seqIdem, twoBlock, plainWord, blockIdem_of_le_one, capDiagram, capGen,
    capScale, signedLong, stairDots, longCross, List.range_succ, divHom, U.obj, U.word] using h2

/-- In `sl₂`, at every weight, neither the cup nor the cap between blocks of any exponents is
zero. -/
theorem blocks_all_ne_zero (ε : ℤˣ) (lam : ℤ) (a b : ℕ)
    (hab : (ε : ℤ) * coroot 0 lam = (b : ℤ) - a) :
    blocksCup ℚ root coroot zeroQ (fun _ _ => r) ε 0 lam a b hab ≠ 0 ∧
      blocksCap ℚ root coroot zeroQ (fun _ _ => r) ε 0 lam a b hab ≠ 0 :=
  ⟨SlTwoModel.blocksCup_ne_zero r ε lam a b hab, SlTwoModel.blocksCap_ne_zero r ε lam a b hab⟩

end Model

end

end FoamCat.BlockCupsSanity
