/-
An element of the third term of Johnson's filtration in the word model.
-/
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.GenusThree
import Canon.Lemmas.FiniteTypeFoundations.MoritaCore.ThirdBracket
import Canon.GroupTheory.LowerCentralQuotient

/-!
# An element of the third term

In genus two the square of the sum of the classes of the two handles is an integral combination
of squares of planes of symplectic pairs, up to Plücker's relation and a factor.  So a power of
the twist of both handles times conjugates of twists of single handles acts trivially on the free
group modulo the fourth term of its lower central series; adding handles keeps this.

## Main results

* `FiniteTypeFoundations.MoritaCore.exists_thirdTerm`: such an element in every genus from two on.
-/

open Matrix
open scoped commutatorElement IsMulCommutative

noncomputable section

namespace FiniteTypeFoundations.MoritaCore

open Surface.Johnson (wordStabilizer genA genB)

variable {g : ℕ}

variable (g) in
/-- The twists of the single handles. -/
def singleTwists : Set (wordStabilizer g) :=
  Set.range fun i : Fin g => blockTwist (i : ℕ) 1 i.2

/-- A combination of planes that are images of handles is a displacement of the normal subgroup
of the twists of the single handles. -/
theorem exists_planeCombination : ∀ l : List (ℤ × Vec g × Vec g),
    (∀ p ∈ l, ∃ (q : wordStabilizer g) (i : Fin g),
      classMatrix (q : Aut g) *ᵥ Pi.single (.inl i) 1 = p.2.1 ∧
        classMatrix (q : Aut g) *ᵥ Pi.single (.inr i) 1 = p.2.2) →
    ∃ b ∈ Subgroup.normalClosure (singleTwists g),
      HasThirdDisplacement (b : Aut g) (l.map fun p => p.1 • planeHom p.2.1 p.2.2).sum
  | [], _ => ⟨1, one_mem _, HasThirdDisplacement.one⟩
  | p :: l, h => by
    obtain ⟨b, hb, hd⟩ := exists_planeCombination l fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨q, i, e₁, e₂⟩ := h p (List.mem_cons_self ..)
    refine ⟨(q * blockTwist (i : ℕ) 1 i.2 * q⁻¹) ^ p.1 * b, mul_mem (zpow_mem
      (Subgroup.normalClosure_normal.conj_mem _ (Subgroup.subset_normalClosure (s := singleTwists g)
        ⟨i, rfl⟩) q) _) hb, ?_⟩
    have h1 := (hasThirdDisplacement_conj_blockTwist q i).zpow p.1
    rw [e₁, e₂] at h1
    rw [List.map_cons, List.sum_cons]
    simpa using h1.mul hd

/-- The tables of the twists in genus two. -/
def pairTable : Fin 5 → Bool → WordTable (Fin 2 ⊕ Fin 2) :=
  ![tableA 0, tableA 1, tableB 0, tableB 1, tableQ 0 1]

/-- The automorphisms with these tables. -/
def pairAut (i : Fin 5) : Aut 2 :=
  Surface.Johnson.autOfImages (fun x => FreeGroup.mk (pairTable i true x))
    (fun x => FreeGroup.mk (pairTable i false x))
    (fun x => by revert x; revert i; decide +kernel)
    (fun x => by revert x; revert i; decide +kernel)

/-- They fix the surface word. -/
theorem pairAut_mem (i : Fin 5) : pairAut i ∈ wordStabilizer 2 := by
  rw [MulAction.mem_stabilizer_iff, MulAut.smul_def]
  revert i
  decide +kernel

/-- These twists in the stabiliser. -/
def pairTwist (i : Fin 5) : wordStabilizer 2 := ⟨pairAut i, pairAut_mem i⟩

/-- The mover `b 0 ↦ b 0 + a 1`. -/
def mover : wordStabilizer 2 := (pairTwist 4)⁻¹ * pairTwist 0 * pairTwist 1

/-- The quarter turn of the first handle. -/
def turnFirst : wordStabilizer 2 := (pairTwist 0)⁻¹ * (pairTwist 2)⁻¹ * (pairTwist 0)⁻¹

/-- The quarter turn of the second handle. -/
def turnSecond : wordStabilizer 2 := (pairTwist 1)⁻¹ * (pairTwist 3)⁻¹ * (pairTwist 1)⁻¹

/-- A vector in genus two by its coordinates. -/
def pairVec (p q r s : ℤ) : Vec 2 := Sum.elim ![p, q] ![r, s]

/-- A matrix in genus two by the images of the generators. -/
def pairMatrix (A₀ A₁ B₀ B₁ : Vec 2) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  fun p a => Sum.elim ![A₀, A₁] ![B₀, B₁] a p

/-- The actions of the mover, the quarter turns and their inverses. -/
theorem classMatrix_movers :
    classMatrix (mover : Aut 2) = pairMatrix (pairVec 1 0 0 0) (pairVec 0 1 0 0)
      (pairVec 0 1 1 0) (pairVec 1 0 0 1) ∧
    classMatrix ((mover⁻¹ : wordStabilizer 2) : Aut 2) = pairMatrix (pairVec 1 0 0 0)
      (pairVec 0 1 0 0) (pairVec 0 (-1) 1 0) (pairVec (-1) 0 0 1) ∧
    classMatrix (turnFirst : Aut 2) = pairMatrix (pairVec 0 0 1 0) (pairVec 0 1 0 0)
      (pairVec (-1) 0 0 0) (pairVec 0 0 0 1) ∧
    classMatrix ((turnFirst⁻¹ : wordStabilizer 2) : Aut 2) = pairMatrix (pairVec 0 0 (-1) 0)
      (pairVec 0 1 0 0) (pairVec 1 0 0 0) (pairVec 0 0 0 1) ∧
    classMatrix (turnSecond : Aut 2) = pairMatrix (pairVec 1 0 0 0) (pairVec 0 0 0 1)
      (pairVec 0 0 1 0) (pairVec 0 (-1) 0 0) ∧
    classMatrix ((turnSecond⁻¹ : wordStabilizer 2) : Aut 2) = pairMatrix (pairVec 1 0 0 0)
      (pairVec 0 0 0 (-1)) (pairVec 0 0 1 0) (pairVec 0 1 0 0) := by
  decide +kernel

/-- The planes of the combination with their coefficients. -/
def planeData : List (ℤ × Vec 2 × Vec 2) :=
  [(-8, pairVec 1 0 0 0, pairVec 0 0 1 0), (-16, pairVec 0 1 0 0, pairVec 0 0 0 1),
    (-4, pairVec 1 0 0 0, pairVec 0 1 1 0), (-4, pairVec 1 0 0 0, pairVec 0 (-1) 1 0),
    (-1, pairVec 1 0 0 (-1), pairVec 0 0 1 0), (-1, pairVec 1 0 0 1, pairVec 0 0 1 0),
    (-4, pairVec 1 0 0 0, pairVec 0 0 1 1), (-4, pairVec 1 0 0 0, pairVec 0 0 1 (-1)),
    (-1, pairVec 1 (-1) 0 0, pairVec 0 0 1 0), (-1, pairVec 1 1 0 0, pairVec 0 0 1 0),
    (1, pairVec 2 0 0 1, pairVec 0 1 1 0), (1, pairVec 2 0 0 (-1), pairVec 0 (-1) 1 0),
    (1, pairVec 2 (-1) 0 0, pairVec 0 0 1 1), (1, pairVec 2 1 0 0, pairVec 0 0 1 (-1))]

/-- The planes are images of handles. -/
theorem planeData_realised : ∀ p ∈ planeData, ∃ (q : wordStabilizer 2) (i : Fin 2),
    classMatrix (q : Aut 2) *ᵥ Pi.single (.inl i) 1 = p.2.1 ∧
      classMatrix (q : Aut 2) *ᵥ Pi.single (.inr i) 1 = p.2.2 := by
  obtain ⟨hM, hM', hS, hS', hT, hT'⟩ := classMatrix_movers
  simp only [planeData, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨⟨1, 0, ?_⟩, ⟨1, 1, ?_⟩, ⟨mover, 0, ?_⟩, ⟨mover⁻¹, 0, ?_⟩,
    ⟨turnSecond * (turnFirst * mover * turnFirst⁻¹) * turnSecond⁻¹, 0, ?_⟩,
    ⟨turnSecond * (turnFirst * mover⁻¹ * turnFirst⁻¹) * turnSecond⁻¹, 0, ?_⟩,
    ⟨turnSecond * mover * turnSecond⁻¹, 0, ?_⟩, ⟨turnSecond * mover⁻¹ * turnSecond⁻¹, 0, ?_⟩,
    ⟨turnFirst * mover * turnFirst⁻¹, 0, ?_⟩, ⟨turnFirst * mover⁻¹ * turnFirst⁻¹, 0, ?_⟩,
    ⟨mover * (turnSecond * (turnFirst * mover⁻¹ * turnFirst⁻¹) * turnSecond⁻¹), 0, ?_⟩,
    ⟨mover⁻¹ * (turnSecond * (turnFirst * mover * turnFirst⁻¹) * turnSecond⁻¹), 0, ?_⟩,
    ⟨turnSecond * mover * turnSecond⁻¹ * (turnFirst * mover * turnFirst⁻¹), 0, ?_⟩,
    ⟨turnSecond * mover⁻¹ * turnSecond⁻¹ * (turnFirst * mover⁻¹ * turnFirst⁻¹), 0, ?_⟩⟩
  all_goals
    simp only [Subgroup.coe_mul, Subgroup.coe_one, classMatrix_one, classMatrix_mul, hM, hM', hS,
      hS', hT, hT', Matrix.one_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    decide +kernel

/-- The tensors of the combination cancel. -/
theorem planeData_tensor : ∀ v a b c : Fin 2 ⊕ Fin 2,
    12 * (bracketTensor (pairVec 1 0 0 0) (pairVec 0 0 1 0) (Pi.single v 1) a b c +
        bracketTensor (pairVec 0 1 0 0) (pairVec 0 0 0 1) (Pi.single v 1) a b c) +
      (planeData.map fun p =>
        p.1 * bracketTensor p.2.1 p.2.2 (planeProj p.2.1 p.2.2 (Pi.single v 1)) a b c).sum = 0 := by
  decide +kernel

/-- The displacement of the twist of both handles. -/
theorem hasThirdDisplacement_pair : HasThirdDisplacement
    ((blockTwist 0 2 le_rfl : wordStabilizer 2) : Aut 2)
    (bracketHom (pairVec 1 0 0 0) (pairVec 0 0 1 0) +
      bracketHom (pairVec 0 1 0 0) (pairVec 0 0 0 1)) := by
  refine hasThirdDisplacement_of_forall 1 fun a => ?_
  rw [MulAut.one_apply, show (blockTwist 0 2 le_rfl : wordStabilizer 2).1 = blockTwistAut 2 0 2
    from rfl, blockTwistAut_of, blockImages, if_pos ⟨Nat.zero_le _, by
      rcases a with j | j <;> simp [handle] <;> omega⟩]
  have hW : blockWord 2 0 2 = ⁅genA (0 : Fin 2), genB (0 : Fin 2)⁆ *
      ⁅genA (1 : Fin 2), genB (1 : Fin 2)⁆ := by
    rw [show blockWord 2 0 2 = blockWord 2 0 1 * blockWord 2 (0 + 1) 1 from blockWord_add 0 1 1,
      blockWord_one, blockWord_one]
    rfl
  set z := ⁅genA (1 : Fin 2), genB (1 : Fin 2)⁆ * FreeGroup.of a *
    ⁅genA (1 : Fin 2), genB (1 : Fin 2)⁆⁻¹ with hz
  have e : blockWord 2 0 2 * FreeGroup.of a * (blockWord 2 0 2)⁻¹ =
      ⁅genA (0 : Fin 2), genB (0 : Fin 2)⁆ * z * ⁅genA (0 : Fin 2), genB (0 : Fin 2)⁆⁻¹ := by
    rw [hW, hz]; group
  obtain ⟨h1, h2⟩ := thirdMk_conj (genA (0 : Fin 2)) (genB 0) z
  obtain ⟨h3, h4⟩ := thirdMk_conj (genA (1 : Fin 2)) (genB 1) (FreeGroup.of a)
  rw [e]
  refine ⟨h1.trans h3, h2.trans ?_⟩
  have hv : cl (genA (0 : Fin 2)) = pairVec 1 0 0 0 ∧ cl (genB (0 : Fin 2)) = pairVec 0 0 1 0 ∧
      cl (genA (1 : Fin 2)) = pairVec 0 1 0 0 ∧ cl (genB (1 : Fin 2)) = pairVec 0 0 0 1 := by
    simp only [genA, genB, cl_of]
    decide +kernel
  rw [hz] at h1 h2 ⊢
  rw [h4, h3, hv.1, hv.2.1, hv.2.2.1, hv.2.2.2, ← mul_assoc]
  rfl

/-- Three times a combination of planes is the value of its tensor. -/
theorem three_zsmul_planeSum (v : Vec g) : ∀ l : List (ℤ × Vec g × Vec g),
    (3 : ℤ) • (l.map fun p => p.1 • planeHom p.2.1 p.2.2).sum v =
      bracketValue (l.map fun p =>
        p.1 • bracketTensor p.2.1 p.2.2 (planeProj p.2.1 p.2.2 v)).sum
  | [] => by
    simp only [List.map_nil, List.sum_nil, AddMonoidHom.zero_apply, zsmul_zero, map_zero]
  | p :: l => by
    simp only [List.map_cons, List.sum_cons, AddMonoidHom.add_apply, zsmul_add, map_add,
      map_zsmul, bracketValue_bracketTensor, three_zsmul_planeSum v l]
    exact congrArg (· + _) (zsmul_comm _ _ _)

/-- **An element of the third term in genus two.** -/
theorem exists_thirdTerm_two : ∃ b ∈ Subgroup.normalClosure (singleTwists 2),
    ∀ x, ((blockTwist 0 2 le_rfl ^ (12 : ℤ) * b) ^ 3 : wordStabilizer 2).1 x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin 2 ⊕ Fin 2))).lowerCentralSeries 3 := by
  obtain ⟨b, hb, hd⟩ := exists_planeCombination planeData planeData_realised
  refine ⟨b, hb, HasThirdDisplacement.mul_inv_mem ?_⟩
  have h := ((hasThirdDisplacement_pair.zpow 12).mul hd).zpow 3
  set P := bracketHom (pairVec 1 0 0 0) (pairVec 0 0 1 0) with hP
  set P' := bracketHom (pairVec 0 1 0 0) (pairVec 0 0 0 1) with hP'
  set D : Vec 2 →+ ThirdValues 2 :=
    (planeData.map fun p => p.1 • planeHom (g := 2) p.2.1 p.2.2).sum with hD
  have hgen : ∀ a, ((3 : ℤ) • ((12 : ℤ) • (P + P') + D)) (Pi.single a 1) = 0 := by
    intro a
    have e1 : ((3 : ℤ) • ((12 : ℤ) • (P + P') + D)) (Pi.single a 1) =
        (12 : ℤ) • ((3 : ℤ) • P (Pi.single a 1) + (3 : ℤ) • P' (Pi.single a 1)) +
          (3 : ℤ) • D (Pi.single a 1) := by
      rw [AddMonoidHom.zsmul_apply, AddMonoidHom.add_apply, zsmul_add, AddMonoidHom.zsmul_apply,
        AddMonoidHom.add_apply, zsmul_comm, zsmul_add]
    rw [e1, hP, hP', hD, bracketHom_apply, bracketHom_apply, three_zsmul_planeSum,
      ← bracketValue_bracketTensor, ← bracketValue_bracketTensor, ← map_add, ← map_zsmul,
      ← map_add]
    refine (congrArg bracketValue ?_).trans (map_zero _)
    funext p q r
    refine Eq.trans ?_ (planeData_tensor a p q r)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 1
  have key : (3 : ℤ) • ((12 : ℤ) • (P + P') + D) = 0 := by
    refine AddMonoidHom.ext fun v => ?_
    rw [pi_eq_sum_univ' v, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [map_zsmul, hgen, zsmul_zero]
  rw [key] at h
  simpa using h

/-- **An element of the third term in every genus from two on.** -/
theorem exists_thirdTerm (n : ℕ) : ∃ b ∈ Subgroup.normalClosure (singleTwists (2 + n)),
    ∀ x, ((blockTwist 0 2 (by omega) ^ (12 : ℤ) * b) ^ 3 : wordStabilizer (2 + n)).1 x * x⁻¹ ∈
      (⊤ : Subgroup (FreeGroup (Fin (2 + n) ⊕ Fin (2 + n)))).lowerCentralSeries 3 := by
  obtain ⟨b, hb, h⟩ := exists_thirdTerm_two
  refine ⟨addHandles 2 n b, ?_, ?_⟩
  · suffices Subgroup.normalClosure (singleTwists 2) ≤
        (Subgroup.normalClosure (singleTwists (2 + n))).comap (addHandles 2 n) from this hb
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨i, rfl⟩
    refine Subgroup.subset_normalClosure ⟨Fin.castAdd n i, ?_⟩
    exact (addHandles_blockTwist (g := 2) i.2).symm
  · rw [← addHandles_blockTwist (g := 2) (n := n) (h := 2) (le_refl (0 + 2)), ← map_zpow,
      ← map_mul, ← map_pow]
    generalize (blockTwist 0 2 _ ^ (12 : ℤ) * b) ^ 3 = a at h ⊢
    intro x
    let Φ := QuotientGroup.mk' ((⊤ : Subgroup (FreeGroup (Fin (2 + n) ⊕ Fin (2 + n)))
      ).lowerCentralSeries 3)
    suffices Φ.comp (addHandlesAut 2 n (a : Aut 2)).toMonoidHom = Φ by
      refine (QuotientGroup.eq_one_iff _).1 ?_
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      exact mul_inv_eq_one.2 (DFunLike.congr_fun this x)
    refine FreeGroup.ext_hom _ _ fun c => ?_
    show Φ (addHandlesAut 2 n (a : Aut 2) (FreeGroup.of c)) = Φ (FreeGroup.of c)
    rw [addHandlesAut_of]
    have old : ∀ c', Φ (FreeGroup.map (inclusion 2 n) ((a : Aut 2) (FreeGroup.of c'))) =
        Φ (FreeGroup.of (inclusion 2 n c')) := fun c' => by
      rw [← mul_inv_eq_one, ← FreeGroup.map.of, ← map_inv, ← map_inv, ← map_mul, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2
        (Group.lowerCentralSeries_le_comap (FreeGroup.map (inclusion 2 n)) 3 (h _))
    rcases c with j | j <;> induction j using Fin.addCases with
    | left j =>
      first
      | simpa [addImages, inclusion] using old (.inl j)
      | simpa [addImages, inclusion] using old (.inr j)
    | right j => simp [addImages]

end FiniteTypeFoundations.MoritaCore
