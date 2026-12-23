/-
Tests for the idempotents `e_{w₀}`, `e'_{w₀}` and the completion `U̇` of Lauda's 2-category.
-/
import Canon.KacMoody.LaudaKaroubi
import Canon.KacMoody.DividedPower.Letter.Sanity
import Canon.KacMoody.DividedPower.RankOne
import Canon.Bicategory.ShiftedIdempotentCompletion.Sanity
import Canon.KacMoody.Grading.Sanity
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.KacMoody.RankOneDividedPower
import Canon.Lemmas.KLR.NilHeckeBothEnds
import Canon.Lemmas.KacMoody.BlockDegrees
import Canon.Lemmas.KacMoody.RankOneDownward

/-!
# Tests for Lauda's idempotents and his 2-category `U̇`

* `e_{w₀}` and `e'_{w₀}` are idempotents of degree zero; `e_{w₀}` is the product `x^δ ∂_{w₀}` of
  dots and crossings that satisfy the nil Hecke relations, the idempotent of `E^(a) 1_n`; the
  dots and crossings of `F^a 1_n` counted from the right satisfy these relations too; for two
  strands `e'_{w₀}` is the diagram of `e_{w₀}` turned by 180 degrees and is complementary to the
  idempotent `e_{-,2}` of Khovanov and Lauda; both are identities for `a ≤ 1` and not zero for
  `a = 1`; the class of `E E 1_{-2}` is `q + q⁻¹` times that of the image of `e_{w₀}` shifted by
  `-1`, and `e'_{w₀}` of `F F 1_2` is not zero.
* `U̇` over a field: idempotents split, the comparison is fully faithful and universal, the shift
  translates summands, every 1-morphism is a retract of one of `U`, and the graded hom of
  shifted words is the space of all their 2-morphisms, with the dot in degree `2`, and it is trivial into the image of a zero idempotent; composition
  is induced from `U`, the weights stay apart and the graded hom into the empty sum is zero.
* Composition in `U̇` composes the words, adds the shifts and takes the horizontal composite of
  the idempotents entry by entry; composites with images of zero idempotents vanish; the
  composite of two images splits the horizontal composite of the two idempotents. `U̇` is the
  completion of the 2-category of Khovanov and Lauda at `sl₂`, and its 2-morphisms keep the
  degree.
-/

namespace KacMoody.LaudaKaroubiTests

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory
open CategoryTheory.Bicategory.SplitGrothendieck

universe w

section Idempotents

/-- The 1-morphism `F^a 1_n` of the diagrams of `U*`. -/
noncomputable abbrev downWord (n : ℤ) (a : ℕ) :
    (PresentedBicategory.mk n : PresentedBicategory ℤ (act RankOne.root) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
          extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)) ⟶
          PresentedBicategory.mk (n - 2 * a) :=
  U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(-1, (), a)] n
    (n - 2 * a) (sl2_add_wtDiv_F n a)

/-- The dots and the crossings on `F^a 1_n`, with the strands counted from the right, satisfy
the nil Hecke relations. -/
theorem isNilHecke_right (n : ℤ) (a : ℕ) :
    KLRAlgebra.IsNilHecke (A := End (downWord n a))
      (fun r => blockDot (downWord n a) (-1) () [] [] a (a - 1 - r))
      (fun r => blockCross (downWord n a) (-1) () [] [] a (a - 2 - r)) a := by
  have h : KLRAlgebra.IsNilHecke (A := End (downWord n a))
      (blockDot (downWord n a) (-1) () [] [] a)
      (fun r => -blockCross (downWord n a) (-1) () [] [] a r) a :=
    isNilHecke_divHom_down () a n (n - 2 * a) (sl2_add_wtDiv_F n a) (fun _ _ => 0)
      (fun _ _ _ => Set.subset_union_left) (fun _ => rfl)
  simpa only [neg_neg] using h.flip

/-- `e_{w₀}` and `e'_{w₀}` are idempotents. -/
theorem comp_self (n : ℤ) (a : ℕ) :
    Lauda.eW0 n a ≫ Lauda.eW0 n a = Lauda.eW0 n a ∧
      Lauda.eW0F n a ≫ Lauda.eW0F n a = Lauda.eW0F n a :=
  ⟨DividedPower.U_letterIdem_comp_self ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
    (fun _ _ => 1) (fun _ => rfl) 1 () a _ _ _,
    KLRAlgebra.IsNilHecke.long_mul_stair_mul_self (isNilHecke_right n a)⟩

/-- `e_{w₀}` and `e'_{w₀}` have degree zero: they are 2-morphisms of `U`. -/
theorem mem_deg (n : ℤ) (a : ℕ) :
    Lauda.eW0 n a ∈ Lauda.diagramsGrading.deg _ _ 0 ∧
      Lauda.eW0F n a ∈ Lauda.diagramsGrading.deg _ _ 0 := by
  refine ⟨DividedPower.U_letterIdem_mem_deg ℤ RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) 1 () a _ _ _, ?_⟩
  let _ : Grading Lauda.Diagrams := Lauda.diagramsGrading
  let _ : Grading (PresentedBicategory ℤ (act RankOne.root) (Gen.reg leftReg) (Gen.dom leftDom)
      (Gen.cod leftCod) (fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)) :=
    Lauda.diagramsGrading
  have hf : (downWord n a).1 = [] ++ List.replicate a (-1, ()) ++ [] :=
    divHom_single_down_val () a n _ (sl2_add_wtDiv_F n a)
  have hRh : ∀ (a : ℤ) x y ρ, ρ ∈ coreRel ℤ RankOne.root (fun _ _ => 0) a x y ∪
      extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) a x y →
      ρ ∈ cells ℤ (act RankOne.root) (Gen.reg leftReg) (Gen.dom leftDom) (Gen.cod leftCod) a x y →
      ∃ n, ρ ∈ PreCell.homogeneousPart ℤ
        (Gen.deg sl2CartanDatum RankOne.coroot (leftDeg sl2CartanDatum RankOne.coroot)) n :=
    fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg sl2CartanDatum RankOne.coroot)
      (fun _ _ => rfl) (isHomogeneous_of_isWeightedHomogeneous sl2CartanDatum
        (fun i j hij => absurd (Subsingleton.elim i j) hij)) (fun _ => rfl) lam x y)
      (extendedRel_homogeneous (fun _ _ => rfl) (fun _ _ => 1) lam x y)
  exact Grading.mem_of_eq (by ring) (end_mul_mem_deg
    (nilLong_mem_deg (d := -(2 * (sl2CartanDatum.d () : ℤ)))
      (fun r hr => blockCross_mem_grading_deg sl2CartanDatum (leftDeg sl2CartanDatum RankOne.coroot)
        (fun _ _ => rfl) hRh (downWord n a) (-1) () [] [] a hf (by omega)) a le_rfl)
    (nilStair_mem_deg (d := 2 * (sl2CartanDatum.d () : ℤ))
      (fun r hr => blockDot_mem_grading_deg sl2CartanDatum (leftDeg sl2CartanDatum RankOne.coroot)
        (fun _ _ => rfl) hRh (downWord n a) (-1) () [] [] a hf (by omega)) a le_rfl))

/-- The dots and crossings on `E^a 1_n` satisfy the nil Hecke relations and `e_{w₀}` is the
value of `x^δ ∂_{w₀}` at them. -/
theorem eW0_eq_nilStair_mul_nilLong (n : ℤ) (a : ℕ) :
    let f : (PresentedBicategory.mk n : PresentedBicategory ℤ (act RankOne.root) (Gen.reg leftReg)
        (Gen.dom leftDom) (Gen.cod leftCod)
        (fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
          extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)) ⟶
          PresentedBicategory.mk (n + 2 * a) :=
      U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(1, (), a)] n
        (n + 2 * a) (sl2_add_wtDiv_E n a)
    KLRAlgebra.IsNilHecke (blockDot f 1 () [] [] a) (blockCross f 1 () [] [] a) a ∧
      (Lauda.eW0 n a : End f) = KLRAlgebra.nilStair (blockDot f 1 () [] [] a) a *
        KLRAlgebra.nilLong (blockCross f 1 () [] [] a) a :=
  DividedPower.U_letterIdem_up_eq_nilStair_mul_nilLong ℤ RankOne.root RankOne.coroot
    (fun _ _ => 0) (fun _ _ => 1) (fun _ => rfl) () a _ _ _

/-- `e_{w₀}` is the idempotent that cuts out the divided power `E^(a) 1_n` of `U`. -/
theorem eq_sl2DividedPowers_p (n : ℤ) (a : ℕ) :
    letI := Lauda.diagramsGrading
    ((U.sl2DividedPowers ℤ (fun _ _ => 1) n a).1.p PUnit.unit PUnit.unit).1 = Lauda.eW0 n a :=
  ((DividedPower.U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)
      RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) 1 () a n _ (sl2_add_wtDiv_E n a)).1).symm

/-- For two strands `e'_{w₀}` and the idempotent `e_{-,2}` of Khovanov and Lauda, which counts
the strands from the left, are the two complementary summands of `F F 1_n`. -/
theorem eW0F_two_add_letterIdem (n : ℤ) :
    Lauda.eW0F n 2 + U.letterIdem ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      (-1) () 2 n (n - 2 * (2 : ℕ)) (sl2_add_wtDiv_F n 2) = 𝟙 _ := by
  let D : ℕ → End (downWord n 2) := blockDot (downWord n 2) (-1) () [] [] 2
  let C : ℕ → End (downWord n 2) := blockCross (downWord n 2) (-1) () [] [] 2
  have h : KLRAlgebra.IsNilHecke D (fun r => -C r) 2 :=
    isNilHecke_divHom_down () 2 n (n - 2 * (2 : ℕ)) (sl2_add_wtDiv_F n 2) (fun _ _ => 0)
      (fun _ _ _ => Set.subset_union_left) (fun _ => rfl)
  have e : D 0 * -C 0 = -C 0 * D 1 + 1 := h.dot_cross_lo 0 (by omega)
  have hB : (Lauda.eW0F n 2 : End (downWord n 2)) = C 0 * D 1 := by
    change ((1 : End (downWord n 2)) * 1) * (C 0 * 1) * ((1 * D 1) * (1 * 1)) = C 0 * D 1
    rw [mul_one (1 : End (downWord n 2)), one_mul, mul_one, mul_one, one_mul]
  have hA : (U.letterIdem ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
      (-1) () 2 n (n - 2 * (2 : ℕ)) (sl2_add_wtDiv_F n 2) : End (downWord n 2)) = D 0 * -C 0 := by
    refine (DividedPower.U_letterIdem_down_eq_nilStair_mul_nilLong ℤ RankOne.root RankOne.coroot
      (fun _ _ => 0) (fun _ _ => 1) (fun _ => rfl) () 2 n (n - 2 * (2 : ℕ))
      (sl2_add_wtDiv_F n 2)).2.trans ?_
    change ((1 : End (downWord n 2)) * D 0) * (1 * 1) * ((1 * 1) * (-C 0 * 1)) = D 0 * -C 0
    rw [mul_one (1 : End (downWord n 2)), one_mul, mul_one, one_mul, mul_one]
  rw [e, neg_mul] at hA
  change (Lauda.eW0F n 2 : End (downWord n 2)) + _ = (1 : End (downWord n 2))
  rw [hB, hA]
  abel

/-- For at most one strand `e_{w₀}` is the identity. -/
theorem eW0_of_le_one (n : ℤ) (a : ℕ) (ha : a ≤ 1) : Lauda.eW0 n a = 𝟙 _ :=
  DividedPower.U_letterIdem_of_le_one _ _ _ 1 () a ha _ _ _

/-- For at most one strand `e'_{w₀}` is the identity. -/
theorem eW0F_of_le_one (n : ℤ) (a : ℕ) (ha : a ≤ 1) : Lauda.eW0F n a = 𝟙 _ := by
  obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 ha
  · exact mul_one (1 : End (downWord n 0))
  · change (1 * 1) * ((1 : End (downWord n 1)) * 1) = 1
    simp

/-- The identities of `E 1_{-1}` and of `F 1_1`, to which `e_{w₀}` and `e'_{w₀}` are equal, are
not zero. -/
theorem ne_zero : Lauda.eW0 (-1) 1 ≠ 0 ∧ Lauda.eW0F 1 1 ≠ 0 := by
  rw [eW0_of_le_one _ _ le_rfl, eW0F_of_le_one _ _ le_rfl]
  constructor
  · intro h
    have h1 := congrArg (RankOne.characterU (fun _ _ => 0) (1 : ℤˣ) 0 _ _) h
    rw [map_zero] at h1
    exact one_ne_zero ((character_id (RankOne.charHom_U (fun _ _ => 0) (1 : ℤˣ) 0)
      (show Supported (act RankOne.root) RankOne.support (-1 : ℤ) [(1, ())] from
        RankOne.supported_E)).symm.trans h1)
  · intro h
    have h1 := congrArg (RankOne.characterU (fun _ _ => 0) (1 : ℤˣ) 0 _ _) h
    rw [map_zero] at h1
    exact one_ne_zero ((character_id (RankOne.charHom_U (fun _ _ => 0) (1 : ℤˣ) 0)
      (show Supported (act RankOne.root) RankOne.support (1 : ℤ) [(-1, ())] from
        ⟨Or.inl rfl, Or.inr rfl⟩)).symm.trans h1)

/-- `E E 1_{-2}` is the sum of two shifted copies of the image of `e_{w₀}`: its class is
`q + q⁻¹` times that of the image shifted by `-1`. -/
theorem exists_class_E_E :
    letI := Lauda.diagramsGrading
    ∃ (he : Lauda.eW0 (-2) 2 ≫ Lauda.eW0 (-2) 2 = Lauda.eW0 (-2) 2)
      (hd : Lauda.eW0 (-2) 2 ∈ Grading.deg _ _ 0),
      (LaurentPolynomial.T 1 + LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
          classOfShiftedIdem (U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
            [(1, (), 2)] (-2) (-2 + 2 * (2 : ℕ)) (sl2_add_wtDiv_E (-2) 2)) (-1)
            (Lauda.eW0 (-2) 2) he hd =
        classOfShiftedIdem (U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
            [(1, (), 2)] (-2) (-2 + 2 * (2 : ℕ)) (sl2_add_wtDiv_E (-2) 2)) 0 (𝟙 _)
          (Category.id_comp _) (Grading.id_mem _) := by
  let _ := Lauda.diagramsGrading
  refine ⟨(comp_self (-2) 2).1, (mem_deg (-2) 2).1, ?_⟩
  have key := classOfShiftedIdem_divHom_up_two (regEx := leftReg) (domEx := leftDom)
    (codEx := leftCod) () (-2 : ℤ) (-2 + 2 * (2 : ℕ)) (sl2_add_wtDiv_E (-2) 2)
    (fun _ _ => (0 : MvPolynomial (Fin 2) ℤ))
    (R := fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
      extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)
    (fun _ _ _ => Set.subset_union_left) (fun _ => rfl) sl2CartanDatum
    (leftDeg sl2CartanDatum RankOne.coroot) (fun _ _ => rfl)
    (fun lam x y _ hρ _ => hρ.elim (coreRel_homogeneous (leftDeg sl2CartanDatum RankOne.coroot)
      (fun _ _ => rfl) (isHomogeneous_of_isWeightedHomogeneous sl2CartanDatum
        (fun i j hij => absurd (Subsingleton.elim i j) hij)) (fun _ => rfl) lam x y)
      (extendedRel_homogeneous (fun _ _ => rfl) (fun _ _ => 1) lam x y)) 0
  refine Eq.trans ?_ key.symm
  congr 1
  exact classOfShiftedIdem_congr _ rfl
    (DividedPower.U_letterIdem_eq_divIdem (regEx := leftReg) (domEx := leftDom)
      (codEx := leftCod) (R := fun lam x y => coreRel ℤ RankOne.root (fun _ _ => 0) lam x y ∪
        extendedRel ℤ RankOne.root RankOne.coroot (fun _ _ => 1) lam x y)
      RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) 1 () 2 _ _ _).1 _ _ _ _

/-- For two downward strands `e'_{w₀}` is the diagram with a dot on the right strand followed by
the crossing, without a sign, as turning the diagram of `e_{w₀}` by 180 degrees gives. -/
theorem eW0F_two (n : ℤ) :
    Lauda.eW0F n 2 =
      (toEnd _ (strandDot ℤ RankOne.root n (-1) () [(-1, ())] [] *
        strandCross ℤ RankOne.root n (-1) () [] []) :
        End (U.word ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) [(-1, (), 2)] n
          (n - 2 * (2 : ℕ)) (sl2_add_wtDiv_F n 2))) := by
  have hf : (downWord n 2).1 = [] ++ List.replicate 2 (-1, ()) ++ [] :=
    divHom_single_down_val () 2 n _ (sl2_add_wtDiv_F n 2)
  refine Eq.trans ?_ (toEnd_mul (downWord n 2) (strandDot_mem_of_eq (downWord n 2) (-1) () [] [] 2
    hf (r := 1) (by omega)) (strandCross_mem_of_eq (downWord n 2) (-1) () [] [] 2 hf (r := 0)
      (by omega))).symm
  change ((1 : End (downWord n 2)) * 1) *
      (blockCross (downWord n 2) (-1) () [] [] 2 0 * 1) *
      ((1 * blockDot (downWord n 2) (-1) () [] [] 2 1) * (1 * 1)) = _
  rw [mul_one (1 : End (downWord n 2)), one_mul, mul_one, mul_one, one_mul]
  rfl

/-- For two downward strands the idempotent `e_{-,2}` is not zero: in the three-dimensional
representation of `sl₂` it fixes the state of `F F 1_2` with the label `x` in the middle region. -/
theorem letterIdem_two_ne_zero :
    U.letterIdem ℤ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1) () 2 2
      (2 - 2 * (2 : ℕ)) (sl2_add_wtDiv_F 2 2) ≠ 0 := by
  intro h
  have hs := RankOne.stateOp_subst_eq_of_cell_eq (sl2_add_wtDiv_F 2 2) _
    (zero_mem _) (h.trans Hom₂.mk_zero.symm)
  rw [map_zero, map_zero, LinearMap.zero_apply, map_smul, map_smul, LinearMap.smul_apply] at hs
  simp [longCross, stairDots, strandCross, strandDot, List.range_succ, gen, imgUA, Gen.dot,
    Gen.cross, Gen.unit, Gen.counit, whisk_ι, subst_ι, stateOp_mul, labelOp_single, RankOne.loc,
    RankOne.locDot, RankOne.locCross, RankOne.locUnit, RankOne.locCounit, act, wordAct,
    RankOne.root, embed_single, map_add] at hs

/-- For two downward strands `e'_{w₀}` is not zero: otherwise the complementary idempotent
`e_{-,2}`, a dot times a crossing whose square is zero, would be the identity, so the crossing
and the identity would be zero. -/
theorem eW0F_two_ne_zero : Lauda.eW0F 2 2 ≠ 0 := by
  intro h
  have hsum := eW0F_two_add_letterIdem 2
  rw [h, zero_add] at hsum
  let D : ℕ → End (downWord 2 2) := blockDot (downWord 2 2) (-1) () [] [] 2
  let C : ℕ → End (downWord 2 2) := blockCross (downWord 2 2) (-1) () [] [] 2
  have hN : KLRAlgebra.IsNilHecke D (fun r => -C r) 2 :=
    isNilHecke_divHom_down () 2 (2 : ℤ) (2 - 2 * (2 : ℕ)) (sl2_add_wtDiv_F 2 2) (fun _ _ => 0)
      (fun _ _ _ => Set.subset_union_left) (fun _ => rfl)
  have hA : (1 : End (downWord 2 2)) = D 0 * -C 0 := by
    refine hsum.symm.trans ((DividedPower.U_letterIdem_down_eq_nilStair_mul_nilLong ℤ RankOne.root
      RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (fun _ => rfl) () 2 2 (2 - 2 * (2 : ℕ))
      (sl2_add_wtDiv_F 2 2)).2.trans ?_)
    change ((1 : End (downWord 2 2)) * D 0) * (1 * 1) * ((1 * 1) * (-C 0 * 1)) = D 0 * -C 0
    rw [mul_one (1 : End (downWord 2 2)), one_mul, mul_one, one_mul, mul_one]
  have hC : -C 0 = 0 := by
    have h2 := congrArg (· * -C 0) hA
    simp only [one_mul, mul_assoc] at h2
    rw [hN.cross_sq 0 (by omega), mul_zero] at h2
    exact h2
  rw [hC, mul_zero] at hA
  exact letterIdem_two_ne_zero (hsum.trans hA)

end Idempotents

section ZeroIdempotent

open CategoryTheory.Idempotents ShiftedIdempotentCompletionSanity

/-- In the completion of the degree-preserving part of a graded bicategory every formal sum
carries an idempotent into whose image the enriched hom is trivial. -/
theorem exists_subsingleton_enrichedHom (k : Type*) [Ring k] {B : Type*} [Bicategory.{w} B]
    [∀ a b : B, Preadditive (a ⟶ b)] [∀ a b : B, Linear k (a ⟶ b)] [Grading B]
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    {a b : FormalSums (Shifted B)}
    (x : (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) (F : a ⟶ b) :
    ∃ y : (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b, y.X = F ∧
      Subsingleton (enrichedHom k @hdeg x y) := by
  let p : F ⟶ F := fun _ _ => 0
  have he : p ≫ p = p := Mat_.hom_ext _ _ fun i j =>
    (Mat_.comp_apply p p i j).trans (Finset.sum_eq_zero fun _ _ => Limits.comp_zero)
  let y : (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b := ⟨F, p, he⟩
  have h : ∀ (z : (comparison k B @hdeg).obj a ⟶ (comparison k B @hdeg).obj b) (η : z ⟶ y)
      (i j), η.f i j = 0 := fun z η i j => by
    rw [← Idempotents.Karoubi.comp_p η]
    exact (Mat_.comp_apply η.f p i j).trans (Finset.sum_eq_zero fun _ _ => Limits.comp_zero)
  refine ⟨y, rfl, ⟨fun f g => DFinsupp.ext fun t => ?_⟩⟩
  exact Idempotents.Karoubi.Hom.ext (funext fun i => funext fun j =>
    (h _ _ i j).trans (h _ _ i j).symm)

end ZeroIdempotent

section Completion

open CategoryTheory.Idempotents

variable (k : Type w) [Field k]

/-- The homogeneous parts of the diagrams over `k` are vector subspaces. -/
theorem smul_mem {a b : Lauda.DiagramsOver k} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g}
    (h : x ∈ (Lauda.diagramsOverGrading k).deg f g n) :
    r • x ∈ (Lauda.diagramsOverGrading k).deg f g n :=
  U.smul_mem_grading_deg sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) r h

attribute [local instance] Lauda.diagramsOverGrading

variable {k}

/-- The 1-morphism of `U̇` given by one shifted word. -/
noncomputable abbrev single {a b : FormalSums (Shifted (Lauda.DiagramsOver k))}
    (x : a.as ⟶ b.as) : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b :=
  (Lauda.UDot k).1.map (Shifted.oneSum x)

variable {a b : FormalSums (Shifted (Lauda.DiagramsOver k))}

/-- `U̇` has the objects of `U` and the comparison is fully faithful on 2-morphisms. -/
theorem comparison (F G : a ⟶ b) :
    ((Lauda.UDot k).1.obj a).as = a ∧
      Function.Bijective fun η : F ⟶ G => (Lauda.UDot k).1.map₂ η :=
  ⟨rfl, ShiftedIdempotentCompletionSanity.comparison_map₂_bijective k
    (fun r _ h => smul_mem k r h) F G⟩

/-- Idempotents split in the hom categories of `U̇` and they have finite direct sums. -/
theorem isIdempotentComplete_and_hasFiniteBiproducts :
    IsIdempotentComplete ((Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b) ∧
      Limits.HasFiniteBiproducts ((Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b) :=
  ⟨ShiftedIdempotentCompletionSanity.isIdempotentComplete_hom k (fun r _ h => smul_mem k r h) a b,
    ShiftedIdempotentCompletionSanity.hasFiniteBiproducts_hom k (fun r _ h => smul_mem k r h) a b⟩

/-- The comparison is universal among functors from the hom categories of `U` to categories in
which idempotents split. -/
theorem universal (D : Type*) [Category D] [IsIdempotentComplete D] :
    ((Functor.whiskeringLeft (a ⟶ b)
      ((Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b) D).obj
        ((Lauda.UDot k).1.mapFunctor a b)).IsEquivalence :=
  ShiftedIdempotentCompletionSanity.whiskeringLeft_mapFunctor_isEquivalence k
    (fun r _ h => smul_mem k r h) a b D

/-- Every 1-morphism `(F, e)` of `U̇` is the image of the idempotent `e` on the image of `F`. -/
theorem exists_retract (x : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b) :
    ∃ (i : x ⟶ (Lauda.UDot k).1.map x.X) (r : (Lauda.UDot k).1.map x.X ⟶ x),
      i ≫ r = 𝟙 x ∧ r ≫ i = (Lauda.UDot k).1.map₂ x.p :=
  ShiftedIdempotentCompletionSanity.exists_retract k (fun r _ h => smul_mem k r h) x

/-- The shift of the image of a shifted word is the image of its translate. -/
theorem shift_obj_single (x : a.as ⟶ b.as) (s : ℤ) :
    ((Lauda.UDot k).2.1 ((Lauda.UDot k).1.obj a) ((Lauda.UDot k).1.obj b) s).obj (single x) =
      single (Shifted.translate x s) :=
  ShiftedIdempotentCompletionSanity.shift_obj_single k (fun r _ h => smul_mem k r h) x s

/-- The graded hom between two shifted words is the space of all 2-morphisms between the
words. -/
theorem nonempty_gradedHom_linearEquiv (x y : a.as ⟶ b.as) :
    Nonempty ((Lauda.UDot k).2.2 (single x) (single y) ≃ₗ[k] (x.hom ⟶ y.hom)) :=
  ⟨(ShiftedIdempotentCompletionSanity.exists_enrichedHom_linearEquiv k
    (fun r _ h => smul_mem k r h) x y).choose⟩

/-- Over `ℚ` the dot is an element of degree `2`, and of no other degree, of the graded
endomorphisms of `E 1_{-1}`. -/
theorem dot_mem_iff :
    ∃ e : (Lauda.UDot ℚ).2.2
          (single (a := FormalSums.of ⟨_⟩) (b := FormalSums.of ⟨_⟩) (Shifted.shift
            (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
              (-1 + 2) rfl) 0))
          (single (a := FormalSums.of ⟨_⟩) (b := FormalSums.of ⟨_⟩) (Shifted.shift
            (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
              (-1 + 2) rfl) 0)) ≃ₗ[ℚ]
        (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl ⟶
          U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl),
      ∀ s : ℤ,
        (∃ φ ∈ ShiftedIdempotentCompletionSanity.enrichedHomDegree ℚ
            (B := Lauda.DiagramsOver ℚ) (fun r _ h => smul_mem ℚ r h) _ _ s,
          e φ = U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)) ↔
          s = 2 :=
  ShiftedIdempotentCompletionSanity.kacMoody_sl2_dot_mem_enrichedHomDegree_iff

/-- Composition in `U̇` is induced by that of `U`. -/
theorem nonempty_comp_iso {c : FormalSums (Shifted (Lauda.DiagramsOver k))} (F : a ⟶ b)
    (G : b ⟶ c) :
    Nonempty ((Lauda.UDot k).1.map F ≫ (Lauda.UDot k).1.map G ≅
      (Lauda.UDot k).1.map (F ≫ G)) :=
  ⟨((Lauda.UDot k).1.mapComp F G).symm⟩

/-- `U̇` is the idempotent completion of the 2-category of Khovanov and Lauda for the Cartan
datum of `sl₂`. -/
theorem eq_idempotentCompletion :
    Lauda.UDot k = U.idempotentCompletion k RankOne.root RankOne.coroot (fun _ _ => 0)
      (fun _ _ => 1) sl2CartanDatum (fun _ _ => rfl) (fun _ => rfl)
      fun i j hij => absurd (Subsingleton.elim i j) hij :=
  rfl

/-- Composition in `U̇`: a composite is indexed by the pairs of summands, with the composite word
and the sum of the shifts, and an entry of its idempotent is the horizontal composite in `U*` of
the two entries. -/
theorem comp_entries {c : FormalSums (Shifted (Lauda.DiagramsOver k))}
    (P : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b)
    (R : (Lauda.UDot k).1.obj b ⟶ (Lauda.UDot k).1.obj c) (i i' : P.X.ι) (j j' : R.X.ι) :
    ((P ≫ R).X.X (i, j)).hom = (P.X.X i).hom ≫ (R.X.X j).hom ∧
      ((P ≫ R).X.X (i, j)).shift = (P.X.X i).shift + (R.X.X j).shift ∧
      ((P ≫ R).p (i, j) (i', j')).1 =
        (P.p i i').1 ▷ (R.X.X j).hom ≫ (P.X.X i').hom ◁ (R.p j j').1 := by
  refine ⟨rfl, rfl, ?_⟩
  have e : matCompMap P.p (𝟙 R.X) ≫ matCompMap (𝟙 P.X) R.p = matCompMap P.p R.p := by
    rw [← matCompMap_comp, Category.comp_id, Category.id_comp]
  exact congrArg Subtype.val (congrFun (congrFun e (i, j)) (i', j'))

/-- The composite of `(F, e)` and `(G, e')` is the image of the horizontal composite of `e` and
`e'` on the image of `F G`. -/
theorem exists_retract_comp {c : FormalSums (Shifted (Lauda.DiagramsOver k))}
    (P : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b)
    (R : (Lauda.UDot k).1.obj b ⟶ (Lauda.UDot k).1.obj c) :
    ∃ (i : P ≫ R ⟶ (Lauda.UDot k).1.map (P.X ≫ R.X))
      (r : (Lauda.UDot k).1.map (P.X ≫ R.X) ⟶ P ≫ R),
      i ≫ r = 𝟙 (P ≫ R) ∧ r ≫ i = (Lauda.UDot k).1.map₂ (P.p ▷ R.X ≫ P.X ◁ R.p) :=
  exists_retract (P ≫ R)

/-- The image of a zero idempotent is a zero 1-morphism, and so is every composite with it. -/
theorem comp_isZero_of_idem_zero {c : FormalSums (Shifted (Lauda.DiagramsOver k))}
    (P : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b)
    (R : (Lauda.UDot k).1.obj b ⟶ (Lauda.UDot k).1.obj c) (hP : P.p = 0) :
    Limits.IsZero P ∧ Limits.IsZero (P ≫ R) := by
  refine ⟨(Limits.IsZero.iff_id_eq_zero P).2 (Idempotents.Karoubi.Hom.ext hP),
    (Limits.IsZero.iff_id_eq_zero (P ≫ R)).2 (Idempotents.Karoubi.Hom.ext ?_)⟩
  show P.p ▷ R.X ≫ P.X ◁ R.p = 0
  rw [hP, CategoryTheory.Bicategory.zero_whiskerRight, Limits.zero_comp]

set_option maxHeartbeats 1000000 in
/-- Over `ℚ` an entry from `E 1_{-1}{0}` to `E 1_{-1}{2}` has degree `-2`: no 2-morphism of `U̇`
between their images is the dot, which has degree `2`. -/
theorem not_exists_dot_E_zero_E_two :
    let Φ := (Lauda.UDot ℚ).1
    letI : Grading (Lauda.DiagramsOver ℚ) :=
      (fun {B : Type} [Bicategory.{0, 0} B] [∀ x y : B, Preadditive (x ⟶ y)] {G : Grading B}
          (_ : @Pseudofunctor (FormalSums (Shifted B)) (@Shifted.instBicategoryFormalSums B _ _ G)
            (LocalIdempotentCompletion (FormalSums (Shifted B)))
            (@LocalIdempotentCompletion.bicategory _
              (@Shifted.instBicategoryFormalSums B _ _ G))) => G) Φ
    let a : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1)⟩
    let b : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + 2)⟩
    let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl
    ¬ ∃ φ : Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩ ⟶
        Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 2⟩⟩,
      (φ.f PUnit.unit PUnit.unit).1 =
        U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) := by
  rintro Φ a b E ⟨φ, hφ⟩
  have h := (φ.f PUnit.unit PUnit.unit).2
  rw [hφ] at h
  exact absurd ((Sanity.U_dot_mem_deg_iff _).1 h) (by decide)

set_option maxHeartbeats 1000000 in
/-- Over `ℚ` the 2-morphisms of `U̇` keep the degree: no endomorphism of the image of
`E 1_{-1}{0}` is the dot, which has degree `2`. -/
theorem not_exists_dot_E_zero_E_zero :
    let Φ := (Lauda.UDot ℚ).1
    letI : Grading (Lauda.DiagramsOver ℚ) :=
      (fun {B : Type} [Bicategory.{0, 0} B] [∀ x y : B, Preadditive (x ⟶ y)] {G : Grading B}
          (_ : @Pseudofunctor (FormalSums (Shifted B)) (@Shifted.instBicategoryFormalSums B _ _ G)
            (LocalIdempotentCompletion (FormalSums (Shifted B)))
            (@LocalIdempotentCompletion.bicategory _
              (@Shifted.instBicategoryFormalSums B _ _ G))) => G) Φ
    let a : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1)⟩
    let b : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) (-1 + 2)⟩
    let E := U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) (-1 + 2) rfl
    ¬ ∃ φ : Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩ ⟶
        Φ.map (X := a) (Y := b) ⟨PUnit, fun _ => ⟨E, 0⟩⟩,
      (φ.f PUnit.unit PUnit.unit).1 =
        U.dot ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1) := by
  rintro Φ a b E ⟨φ, hφ⟩
  have h := (φ.f PUnit.unit PUnit.unit).2
  rw [hφ] at h
  exact absurd ((Sanity.U_dot_mem_deg_iff _).1 h) (by decide)

/-- Over `ℚ` the graded hom from the image of `E 1_{-1}` into that of the empty sum is trivial. -/
theorem subsingleton_gradedHom_empty :
    let x : (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as ⟶
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))).as :=
      Shifted.shift (U.E ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) () (-1)
        (-1 + 2) rfl) 0
    Subsingleton ((Lauda.UDot ℚ).2.2 (single x) ((Lauda.UDot ℚ).1.map
      (⟨PEmpty, PEmpty.elim⟩ :
        (FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1)⟩ : FormalSums (Shifted (Lauda.DiagramsOver ℚ))) ⟶
        FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1)
          (-1 + 2)⟩))) := by
  intro x
  refine ⟨fun f g => DFinsupp.ext fun t => ?_⟩
  exact Idempotents.Karoubi.Hom.ext (funext fun i => funext fun j => j.elim)

/-- The graded hom sees the idempotents: into the image of an idempotent with zero entries it is
trivial, whatever the 1-morphism of `U` under it, and every formal sum carries one. -/
theorem subsingleton_gradedHom_zero_idem
    (x : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b) (F : a ⟶ b) :
    ∃ y : (Lauda.UDot k).1.obj a ⟶ (Lauda.UDot k).1.obj b, y.X = F ∧
      Subsingleton ((Lauda.UDot k).2.2 x y) :=
  exists_subsingleton_enrichedHom k (fun r _ h => smul_mem k r h) x F

/-- Over `ℚ` the comparison sends the weight `1` to itself. -/
theorem comparison_obj_one :
    let a : FormalSums (Shifted (Lauda.DiagramsOver ℚ)) :=
      FormalSums.of ⟨U.obj ℚ RankOne.root RankOne.coroot (fun _ _ => 0) (fun _ _ => 1) 1⟩
    ((Lauda.UDot ℚ).1.obj a).as = a :=
  rfl

end Completion

end KacMoody.LaudaKaroubiTests
