import Canon.DerivedGeometry.DG.Differentials
import Canon.DerivedGeometry.DG.ModuleTensor
import Canon.Lemmas.DerivedGeometry.DGExamples.OddClosedGenerator

/-!
# The residue field of the dual numbers with an odd variable

On `ℚ[ε]` with `|ε| = 1` and zero differential the derivation `∂/∂ε` gives a cycle of degree `-1`
on the differentials. The residue field has the resolution `d e_{n+1} = ε e_n`, and no cycle that
takes a generator to an element with non-zero rational coefficient at `e_0` is a boundary.

* `DerivedGeometry.OddResidueField.derivationCycle`: the cycle.
* `DerivedGeometry.OddResidueField.residueField`: the resolution.
* `DerivedGeometry.OddResidueField.homClass_ne_zero`: the criterion.
-/

open CategoryTheory DirectSum DerivedGeometry.DGModule CommDGAlgCat DualNumber TrivSqZeroExt

namespace DerivedGeometry.OddResidueField

open DG DGExamples

/-- The sign involution of `ℚ[ε]`, which negates `ε`. -/
noncomputable def sign : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ where
  toFun a := inl a.fst - inr a.snd
  map_add' a b := by ext <;> simp; ring
  map_smul' c a := by ext <;> simp

/-- The pairing `a ⊗ b ↦ a · ∂b/∂ε` with the sign of `a`. -/
noncomputable def pairing : DualNumber ℚ →ₗ[ℚ] DualNumber ℚ →ₗ[ℚ] DualNumber ℚ :=
  LinearMap.mk₂ ℚ (fun a b => b.snd • sign a)
    (fun a a' b => by rw [map_add, smul_add])
    (fun c a b => by rw [map_smul, smul_comm])
    (fun a b b' => by rw [snd_add, add_smul])
    (fun c a b => by rw [snd_smul, smul_eq_mul, mul_smul])

/-- The pairing on the tensor square. -/
noncomputable def der : TensorCarrier closedOddDual closedOddDual →ₗ[ℚ] DualNumber ℚ :=
  TensorProduct.lift (show closedOddDual.obj.carrier →ₗ[ℚ] closedOddDual.obj.carrier →ₗ[ℚ]
      DualNumber ℚ from pairing) ∘ₗ
    (GradedTensorProduct.of ℚ closedOddDual.obj.deg closedOddDual.obj.deg).symm.toLinearMap

/-- The multiplication of the tensor square, into dual numbers. -/
noncomputable def mulDual : TensorCarrier closedOddDual closedOddDual →ₗ[ℚ] DualNumber ℚ :=
  (multiplicationAlgHom closedOddDual).toLinearMap

/-- An element of the algebra as a dual number. -/
def dual (a : closedOddDual.obj.carrier) : DualNumber ℚ :=
  a

theorem der_tm (a b : closedOddDual.obj.carrier) :
    der (tm a b) = (dual b).snd • sign (dual a) := by
  change TensorProduct.lift (show closedOddDual.obj.carrier →ₗ[ℚ] closedOddDual.obj.carrier →ₗ[ℚ]
      DualNumber ℚ from
    pairing) ((GradedTensorProduct.of ℚ closedOddDual.obj.deg closedOddDual.obj.deg).symm
      (GradedTensorProduct.of ℚ closedOddDual.obj.deg closedOddDual.obj.deg (TensorProduct.tmul ℚ
        a b))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

theorem mulDual_tm (a b : closedOddDual.obj.carrier) : mulDual (tm a b) = dual a * dual b :=
  rfl

theorem mem_deg {n : ℤ} {x : DualNumber ℚ} (hx : x ∈ oddGrading n) :
    (n = 0 ∧ ∃ r : ℚ, x = inl r) ∨ (n = 1 ∧ ∃ r : ℚ, x = inr r) ∨ x = inl 0 := by
  by_cases h0 : n = 0
  · subst h0
    exact .inl ⟨rfl, x.fst, by ext <;> simp [mem_oddGrading_zero.1 hx]⟩
  by_cases h1 : n = 1
  · subst h1
    exact .inr (.inl ⟨rfl, x.snd, by ext <;> simp [mem_oddGrading_one.1 hx]⟩)
  · rw [oddGrading_eq_bot h0 h1, Submodule.mem_bot] at hx
    exact .inr (.inr (by rw [hx, inl_zero]))

theorem der_mul_tm {i j i' j' : ℤ} {a b c d : DualNumber ℚ} (ha : a ∈ oddGrading i)
    (hb : b ∈ oddGrading j) (hc : c ∈ oddGrading i')
    (hd : d ∈ oddGrading j') :
    ((j * i').negOnePow : ℤ) • ((b * d).snd • sign (a * c)) =
      b.snd • sign a * (c * d) + sign (a * b) * (d.snd • sign c) := by
  rcases mem_deg ha with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | rfl <;>
  rcases mem_deg hb with ⟨rfl, q, rfl⟩ | ⟨rfl, q, rfl⟩ | rfl <;>
  rcases mem_deg hc with ⟨rfl, r, rfl⟩ | ⟨rfl, r, rfl⟩ | rfl <;>
  rcases mem_deg hd with ⟨rfl, s, rfl⟩ | ⟨rfl, s, rfl⟩ | rfl <;>
  (ext <;> simp [sign] <;> ring)

theorem der_mul (z w : TensorCarrier closedOddDual closedOddDual) :
    der (z * w) = der z * mulDual w + sign (mulDual z) * der w := by
  induction z using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => simp only [add_mul, map_add, hx, hy]; abel
  | h i j a b ha hb =>
    induction w using tensor_induction with
    | h0 => simp
    | hadd x y hx hy => simp only [mul_add, map_add, hx, hy]; abel
    | h i' j' c d hc hd =>
      rw [tm_mul a d hb hc, map_zsmul, der_tm, mulDual_tm, mulDual_tm, der_tm, der_tm]
      exact der_mul_tm ha hb hc hd

theorem der_eq_zero_of_mem {z : (tensor closedOddDual closedOddDual).obj.carrier} (hz : z ∈
    diagonalSquare closedOddDual) :
    der z = 0 := by
  rw [mem_diagonalSquare] at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hx, hy, rfl⟩ := hz
    refine (der_mul x y).trans ?_
    rw [show mulDual x = 0 from hx, show mulDual y = 0 from hy]
    simp
  | zero => exact map_zero _
  | add x y _ _ hx hy =>
    exact (map_add der x y).trans ((congrArg₂ (· + ·) hx hy).trans (add_zero _))
  | neg x _ hx => exact (map_neg der x).trans ((congrArg Neg.neg hx).trans neg_zero)

/-- The map induced on the first neighbourhood. -/
noncomputable def derNeighbourhood : (firstNeighbourhood closedOddDual).obj.carrier →+
    closedOddDual.obj.carrier :=
  AddMonoidHom.mk' (fun q => Quotient.liftOn' q der fun x y h => sub_eq_zero.1
      ((map_sub der x y).symm.trans
        (der_eq_zero_of_mem ((TwoSidedIdeal.rel_iff _ _ _).1 h)))) fun p q => by
    obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective (I := diagonalSquare closedOddDual) p
    obtain ⟨y, rfl⟩ := DGQuotient.mk_surjective (I := diagonalSquare closedOddDual) q
    exact map_add der x y

theorem pairing_mem {i j : ℤ} {a b : DualNumber ℚ} (ha : a ∈ oddGrading i)
    (hb : b ∈ oddGrading j) :
    b.snd • sign a ∈ oddGrading (i + j + -1) := by
  rcases mem_deg hb with ⟨rfl, q, rfl⟩ | ⟨rfl, q, rfl⟩ | rfl
  · rw [snd_inl, zero_smul]; exact zero_mem _
  · rw [snd_inr, show i + 1 + -1 = i by ring]
    refine Submodule.smul_mem _ q ?_
    rcases mem_deg ha with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | rfl
    · convert ha using 1
      ext <;> simp [sign]
    · convert neg_mem ha using 1
      ext <;> simp [sign]
    · simp [sign]
  · rw [snd_inl, zero_smul]; exact zero_mem _

theorem der_mem {m : ℤ} {x : TensorCarrier closedOddDual closedOddDual} (hx : x ∈ tensorDeg
    closedOddDual closedOddDual m) :
    der x ∈ oddGrading (m + -1) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    rw [der_tm]
    exact pairing_mem ha hb

theorem sign_eq {e : ℤ} {a : DualNumber ℚ} (ha : a ∈ oddGrading e) :
    sign a = ((-1 * e).negOnePow : ℤ) • a := by
  rcases mem_deg ha with ⟨rfl, p, rfl⟩ | ⟨rfl, p, rfl⟩ | rfl <;> (ext <;> simp [sign])

/-- The cycle `∂/∂ε` of degree `-1` on the differentials. -/
noncomputable def derivationCycle : homCycles (differentials closedOddDual) (DGModule.self
    closedOddDual.obj) (-1) :=
  ⟨derNeighbourhood.comp (DGModule.kernelSubmodule (augmentationCycle
      closedOddDual)).subtype.toAddMonoidHom, by
    refine ⟨⟨fun {m x} hx => ?_, fun {e a} ha x => ?_⟩, ?_⟩
    · obtain ⟨z, hz, he⟩ := hx
      let v : (firstNeighbourhood closedOddDual).obj.carrier := x.1
      have hv : DGQuotient.mk _ (diagonalSquare closedOddDual) z = v := he
      change derNeighbourhood v ∈ closedOddDual.obj.deg (m + -1)
      rw [← hv]
      exact der_mem hz
    · let v : (firstNeighbourhood closedOddDual).obj.carrier := x.1
      obtain ⟨z, hz⟩ := DGQuotient.mk_surjective (I := diagonalSquare closedOddDual) v
      change derNeighbourhood ((zeroSection closedOddDual).hom.toAlgHom a * v) = _ • (a *
          derNeighbourhood v)
      have h0 : multiplicationAlgHom closedOddDual z = 0 := by
        have h : (augmentation closedOddDual).hom.toAlgHom v = 0 := x.2
        rw [← hz] at h
        exact h
      rw [← hz]
      refine (congrArg derNeighbourhood (map_mul (DGQuotient.mk _ (diagonalSquare closedOddDual))
        (tm (A := closedOddDual) (B := closedOddDual) a 1) z).symm).trans ((der_mul _ z).trans ?_)
      rw [der_tm, mulDual_tm, show mulDual z = 0 from h0]
      change (1 : DualNumber ℚ).snd • sign (dual a) * 0 + sign (dual a * 1) * der z = _
      rw [snd_one, zero_smul, zero_mul, zero_add, mul_one]
      exact (congrArg (· * _) (sign_eq ha)).trans (smul_mul_assoc _ _ _)
    · change homD (differentials closedOddDual) (DGModule.self closedOddDual.obj) (-1) _ = 0
      refine AddMonoidHom.ext fun x => ?_
      have hd : ∀ y : TensorCarrier closedOddDual closedOddDual, tensorD closedOddDual
          closedOddDual y = 0 := fun y => by
        induction y using tensor_induction with
        | h0 => exact map_zero _
        | hadd p q hp hq => rw [map_add, hp, hq, add_zero]
        | h i j a b ha hb =>
          rw [tensorD_tm b ha, show closedOddDual.obj.d a = 0 from rfl, show closedOddDual.obj.d
              b = 0 from rfl,
            zero_tm, tm_zero, smul_zero, add_zero]
      let v : (firstNeighbourhood closedOddDual).obj.carrier := x.1
      obtain ⟨z, hz⟩ := DGQuotient.mk_surjective (I := diagonalSquare closedOddDual) v
      change (0 : DualNumber ℚ) - ((-1 : ℤ).negOnePow : ℤ) •
        dual (derNeighbourhood ((firstNeighbourhood closedOddDual).obj.d v)) = 0
      rw [← hz]
      change (0 : DualNumber ℚ) - ((-1 : ℤ).negOnePow : ℤ) • der (tensorD closedOddDual
          closedOddDual z) = 0
      refine (congrArg (fun t => (0 : DualNumber ℚ) - ((-1 : ℤ).negOnePow : ℤ) • der t) (hd
          z)).trans ?_
      rw [map_zero, smul_zero, sub_zero]⟩

theorem derivationCycle_universalDerivation (e : closedOddDual.obj.carrier) (he : dual e = ε) :
    dual (derivationCycle.1 (universalDerivation closedOddDual e)) = 1 := by
  change der (tm 1 e - tm e 1) = 1
  rw [map_sub, der_tm, der_tm, he]
  change ((ε : DualNumber ℚ).snd • sign 1 - (1 : DualNumber ℚ).snd • sign ε : DualNumber ℚ) = 1
  rw [snd_eps, one_smul, snd_one, zero_smul, sub_zero]
  ext <;> simp [sign]

/-- `ε`, as an element of the algebra. -/
noncomputable def oddVariable : closedOddDual.obj.carrier :=
  (ε : DualNumber ℚ)

theorem oddVariable_mem : oddVariable ∈ closedOddDual.obj.deg 1 :=
  oddEps_mem

/-- The resolution of the residue field of `ℚ[ε]`, `|ε| = 1`: generators `e_n` of degree `2 n`
with `d e_{n+1} = ε e_n`. -/
noncomputable def residueField : SemifreeModule closedOddDual.obj where
  basis := ℕ
  degree n := 2 * n
  rank n := n
  differential i := match i with
    | 0 => 0
    | n + 1 => Finsupp.single n oddVariable
  differential_mem i j := by
    match i with
    | 0 => exact zero_mem _
    | n + 1 =>
      change (Finsupp.single n oddVariable) j ∈ _
      by_cases h : n = j
      · subst h
        rw [Finsupp.single_eq_same, show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) - 1 - 2 * (n : ℤ) = 1 by
          push_cast; ring]
        exact oddVariable_mem
      · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
        exact zero_mem _
  rank_lt i j h := by
    match i with
    | 0 => exact absurd rfl h
    | n + 1 =>
      change (Finsupp.single n oddVariable) j ≠ 0 at h
      by_cases e : n = j
      · subst e
        exact Nat.lt_succ_self n
      · exact absurd (Finsupp.single_eq_of_ne (Ne.symm e)) h
  differential_sq i := by
    match i with
    | 0 => exact map_zero _
    | 1 =>
      change SemifreeModule.extendD _ _ (Finsupp.single 0 _) = 0
      rw [SemifreeModule.extendD_single, show closedOddDual.obj.d _ = 0 from rfl,
        Finsupp.single_zero,
        zero_add, smul_zero]
    | n + 2 =>
      change SemifreeModule.extendD _ _ (Finsupp.single (n + 1) _) = 0
      rw [SemifreeModule.extendD_single, show closedOddDual.obj.d _ = 0 from rfl,
        Finsupp.single_zero,
        zero_add, Twist.twist_apply (n := 1) oddVariable_mem]
      refine (Finsupp.smul_single ..).trans ?_
      rw [smul_eq_mul, smul_mul_assoc,
        show oddVariable * oddVariable = 0 from eps_mul_eps, smul_zero, Finsupp.single_zero]

/-- The generator `e_p`. -/
noncomputable def gen (p : ℕ) : residueField.toDGModule.carrier :=
  (Finsupp.single p 1 : ℕ →₀ closedOddDual.obj.carrier)

/-- The coefficient of `e_j` without the multiples of `ε`. -/
noncomputable def value (x : residueField.toDGModule.carrier) (j : ℕ) : ℚ :=
  (dual ((show ℕ →₀ closedOddDual.obj.carrier from x) j)).fst

theorem value_smul (a : closedOddDual.obj.carrier) (x : residueField.toDGModule.carrier) (j : ℕ) :
    value (a • x) j = (dual a).fst * value x j :=
  fst_mul _ _

theorem value_differential (i : ℕ) (j : ℕ) :
    (dual (residueField.differential i j)).fst = 0 := by
  match i with
  | 0 => exact fst_zero
  | n + 1 =>
    change (dual ((Finsupp.single n oddVariable) j)).fst = 0
    by_cases h : n = j
    · subst h
      rw [Finsupp.single_eq_same]
      exact fst_eps
    · rw [Finsupp.single_eq_of_ne (Ne.symm h)]
      exact fst_zero

theorem value_d (x : residueField.toDGModule.carrier) (j : ℕ) :
    value (residueField.toDGModule.d x) j = 0 := by
  let D : (ℕ →₀ closedOddDual.obj.carrier) →+ (ℕ →₀ closedOddDual.obj.carrier) :=
    SemifreeModule.extendD closedOddDual.obj residueField.differential
  suffices H : ∀ y : ℕ →₀ closedOddDual.obj.carrier, (dual (D y j)).fst = 0 from H x
  intro y
  induction y using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact fst_zero
  | add a b ha hb =>
    rw [map_add]
    exact (fst_add _ _).trans ((congrArg₂ (· + ·) ha hb).trans (add_zero _))
  | single i c =>
    rw [show D (Finsupp.single i c) = _ from SemifreeModule.extendD_single _ i c,
      show closedOddDual.obj.d c = 0 from rfl, Finsupp.single_zero, zero_add]
    exact (fst_mul _ _).trans ((congrArg (_ * ·) (value_differential i j)).trans (mul_zero _))

/-- A class that takes some generator to an element with non-zero rational coefficient at `e_0`
is not a boundary. -/
theorem homClass_ne_zero {n : ℤ}
    (h : homCycles residueField.toDGModule residueField.toDGModule n) (p : ℕ)
    (hp : value (h.1 (gen p)) 0 ≠ 0) : homClass h ≠ 0 := by
  intro hz
  obtain ⟨g, hg, hgh⟩ := (homClass_eq_zero_iff h).1 hz
  let V : residueField.toDGModule.carrier →+ ℚ :=
    AddMonoidHom.mk' (fun x => value x 0) fun x y => fst_add _ _
  have hd : ∀ x, V (g (residueField.toDGModule.d x)) = 0 := by
    intro x
    let y : ℕ →₀ closedOddDual.obj.carrier := residueField.toDGModule.d x
    change V (g y) = 0
    have hy : ∀ i, (dual (y i)).fst = 0 := fun i => value_d x i
    let W : (ℕ →₀ closedOddDual.obj.carrier) →+ ℚ := V.comp g
    change W y = 0
    rw [← y.sum_single, Finsupp.sum, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    change V (g (Finsupp.single i (y i) : ℕ →₀ closedOddDual.obj.carrier)) = 0
    rcases eq_or_ne (y i) 0 with h0 | h0
    · change W (Finsupp.single i (y i)) = 0
      rw [h0, Finsupp.single_zero, map_zero]
    · have hm : y i ∈ closedOddDual.obj.deg 1 := by
        have e : dual (y i) = (dual (y i)).snd • (ε : DualNumber ℚ) := by
          ext <;> simp [hy i]
        change dual (y i) ∈ oddGrading 1
        rw [e]
        exact Submodule.smul_mem _ _ oddVariable_mem
      have es : (Finsupp.single i (y i) : ℕ →₀ closedOddDual.obj.carrier) = y i • Finsupp.single i
          1 := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      refine (congrArg (fun z => V (g z)) es).trans ((congrArg V (hg.2 hm _)).trans ?_)
      rw [map_zsmul]
      change _ • value (y i • g _) 0 = 0
      rw [value_smul, hy i, zero_mul, smul_zero]
  have h1 := congrArg V (DFunLike.congr_fun hgh (gen p))
  change V (residueField.toDGModule.d (g (gen p)) -
    ((n + 1).negOnePow : ℤ) • g (residueField.toDGModule.d (gen p))) = V (h.1 (gen p)) at h1
  rw [map_sub, map_zsmul] at h1
  rw [show V (residueField.toDGModule.d _) = 0 from value_d _ 0, hd, smul_zero, sub_zero] at h1
  exact hp h1.symm

end DerivedGeometry.OddResidueField
