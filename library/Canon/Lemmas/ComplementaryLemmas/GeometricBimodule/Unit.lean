import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Part
import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.Tensor
import Canon.Lemmas.Khovanov.ArcAlgebra.VerticalUnit

/-!
# The arc ring as a bimodule over itself

The arc ring is the bimodule of the vertical code, and it is a unit for the tensor product: the
action of the ring is an isomorphism from the tensor product with the ring.
-/

open CategoryTheory TangleB KhovanovArc Khovanov
open Published.Links.ArcAlgebra (arcEquiv arcEquiv_mul arcEquiv_one arcEquiv_mem_grading_iff)

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ}

/-- The product of the arc ring is associative. -/
theorem mul_mul (x y z : ArcRing n) : _root_.ArcAlgebra.mul (comul ℤ)
    (_root_.ArcAlgebra.mul (comul ℤ) x y) z = _root_.ArcAlgebra.mul (comul ℤ) x
      (_root_.ArcAlgebra.mul (comul ℤ) y z) := by
  obtain ⟨x, rfl⟩ := (arcEquiv n).surjective x
  obtain ⟨y, rfl⟩ := (arcEquiv n).surjective y
  obtain ⟨z, rfl⟩ := (arcEquiv n).surjective z
  rw [← arcEquiv_mul, ← arcEquiv_mul, ← arcEquiv_mul, ← arcEquiv_mul, mul_assoc]

/-- The unit of the arc ring is a left unit. -/
theorem one_mul' (x : ArcRing n) : _root_.ArcAlgebra.mul (comul ℤ)
    (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n) x = x := by
  obtain ⟨x, rfl⟩ := (arcEquiv n).surjective x
  rw [← arcEquiv_one, ← arcEquiv_mul, one_mul]

/-- The unit of the arc ring is a right unit. -/
theorem mul_one' (x : ArcRing n) : _root_.ArcAlgebra.mul (comul ℤ) x
    (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n) = x := by
  obtain ⟨x, rfl⟩ := (arcEquiv n).surjective x
  rw [← arcEquiv_one, ← arcEquiv_mul, mul_one]

/-- The vertical code gives the arc ring. -/
def verticalEquiv (n : ℕ) :
    (codeBimodule (vertical n) (verticalState n)).carrier ≃ₗ[ℤ] ArcRing n :=
  (arcEquiv n).toIntLinearEquiv

/-- The elements of the arc ring of a given degree. -/
theorem verticalEquiv_mem_iff (j : ℤ) (v : (codeBimodule (vertical n) (verticalState n)).carrier) :
    verticalEquiv n v ∈ arcRingGrading n j ↔
      v ∈ (codeBimodule (vertical n) (verticalState n)).grading j :=
  arcEquiv_mem_grading_iff _ _

/-- The left action on the vertical code is the product. -/
theorem verticalEquiv_actLeft (x : ArcRing n)
    (v : (codeBimodule (vertical n) (verticalState n)).carrier) :
    verticalEquiv n ((codeBimodule (vertical n) (verticalState n)).actLeft x v) =
      _root_.ArcAlgebra.mul (comul ℤ) x (verticalEquiv n v) := by
  obtain ⟨x, rfl⟩ := (arcEquiv n).surjective x
  have h : ∀ w : KhovanovArc.ArcAlgebra n, arcEquiv n ((arcEquiv n).symm (arcEquiv n x) * w) =
      _root_.ArcAlgebra.mul (comul ℤ) (arcEquiv n x) (arcEquiv n w) := fun w => by
    rw [AddEquiv.symm_apply_apply, arcEquiv_mul]
  exact h v

/-- The right action on the vertical code is the product. -/
theorem verticalEquiv_actRight (v : (codeBimodule (vertical n) (verticalState n)).carrier)
    (y : ArcRing n) :
    verticalEquiv n ((codeBimodule (vertical n) (verticalState n)).actRight v y) =
      _root_.ArcAlgebra.mul (comul ℤ) (verticalEquiv n v) y := by
  obtain ⟨y, rfl⟩ := (arcEquiv n).surjective y
  have h : ∀ w : KhovanovArc.ArcAlgebra n, arcEquiv n (w * (arcEquiv n).symm (arcEquiv n y)) =
      _root_.ArcAlgebra.mul (comul ℤ) (arcEquiv n w) (arcEquiv n y) := fun w => by
    rw [AddEquiv.symm_apply_apply, arcEquiv_mul]
  exact (congrArg (arcEquiv n) (rightMul_vertical v _)).trans (h v)

/-- The degrees of a product add. -/
theorem mul_mem_arcRingGrading {i j : ℤ} {x y : ArcRing n} (hx : x ∈ arcRingGrading n i)
    (hy : y ∈ arcRingGrading n j) :
    _root_.ArcAlgebra.mul (comul ℤ) x y ∈ arcRingGrading n (i + j) := by
  obtain ⟨y, rfl⟩ := (verticalEquiv n).surjective y
  rw [← verticalEquiv_actLeft, verticalEquiv_mem_iff]
  exact (codeBimodule (vertical n) (verticalState n)).actLeft_mem i j x y hx
    ((verticalEquiv_mem_iff j y).1 hy)

/-- The arc ring with its two actions on itself. -/
def unitBimodule (n : ℕ) : ArcBimodule n n where
  carrier := ArcRing n
  grading := arcRingGrading n
  isInternal := by
    have h := isInternal_map_equiv (verticalEquiv n)
      (codeBimodule (vertical n) (verticalState n)).isInternal
    refine Eq.mp (congrArg _ (funext fun j => Submodule.ext fun x => ?_)) h
    obtain ⟨x, rfl⟩ := (verticalEquiv n).surjective x
    rw [verticalEquiv_mem_iff]
    exact ⟨fun ⟨w, hw, hwx⟩ => (verticalEquiv n).injective hwx ▸ hw, fun h => ⟨x, h, rfl⟩⟩
  actLeft := _root_.ArcAlgebra.mul (comul ℤ)
  actRight := _root_.ArcAlgebra.mul (comul ℤ)
  actLeft_mul := mul_mul
  actLeft_one := one_mul'
  actRight_mul x y z := (mul_mul x y z).symm
  actRight_one := mul_one'
  act_comm x v y := (mul_mul x v y).symm
  actLeft_mem _ _ _ _ := mul_mem_arcRingGrading
  actRight_mem _ _ _ _ := mul_mem_arcRingGrading

/-- **The bimodule of the vertical code is the arc ring.** -/
def verticalIso (n : ℕ) : codeBimodule (vertical n) (verticalState n) ≅ unitBimodule n :=
  isoOfEquiv (N := unitBimodule n) (verticalEquiv n) verticalEquiv_actLeft verticalEquiv_actRight
    verticalEquiv_mem_iff

/-- The left unit: the action on the left. -/
def leftUnitHom (M : ArcBimodule m n) : tensor (unitBimodule m) M ⟶ M :=
  tensorLift M.actLeft (fun v x w => M.actLeft_mul v x w) (fun x v w => M.actLeft_mul x v w)
    (fun v w y => M.act_comm v w y) fun a b v hv w hw => M.actLeft_mem a b v w hv hw

/-- The right unit: the action on the right. -/
def rightUnitHom (M : ArcBimodule m n) : tensor M (unitBimodule n) ⟶ M :=
  tensorLift M.actRight (fun v x w => (M.actRight_mul v x w).symm)
    (fun x v w => (M.act_comm x v w).symm) (fun v w y => M.actRight_mul v w y)
    fun a b v hv w hw => M.actRight_mem a b v w hv hw

/-- Tensors with the arc ring on the left. -/
def leftUnitIso (M : ArcBimodule m n) : tensor (unitBimodule m) M ≅ M :=
  isoOfBijective (leftUnitHom M) <| by
    have h : ∀ x, tmul (unitBimodule m) M (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) m)
        ((leftUnitHom M).1 x) = x :=
      tensor_congr (f := (tmul (unitBimodule m) M (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) m)).comp
        (leftUnitHom M).1) (g := LinearMap.id) fun v w =>
          (tmul_act (M := unitBimodule m) _ v w).symm.trans
            (congrArg (fun v => tmul (unitBimodule m) M v w) (one_mul' v))
    exact ⟨Function.LeftInverse.injective h, fun w => ⟨tmul _ _ _ w, M.actLeft_one w⟩⟩

/-- Tensors with the arc ring on the right. -/
def rightUnitIso (M : ArcBimodule m n) : tensor M (unitBimodule n) ≅ M :=
  isoOfBijective (rightUnitHom M) <| by
    have h : ∀ x, tmul M (unitBimodule n) ((rightUnitHom M).1 x)
        (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n) = x :=
      tensor_congr (f := ((tmul M (unitBimodule n)).flip
        (_root_.ArcAlgebra.one ℤ (DualNumber ℤ) n)).comp (rightUnitHom M).1)
        (g := LinearMap.id) fun v w => (tmul_act (N := unitBimodule n) v w _).trans
          (congrArg (tmul M (unitBimodule n) v) (mul_one' w))
    exact ⟨Function.LeftInverse.injective (g := fun v => tmul M (unitBimodule n) v _) h,
      fun v => ⟨tmul _ _ v _, M.actRight_one v⟩⟩

end ComplementaryLemmas.GeometricBimodule
