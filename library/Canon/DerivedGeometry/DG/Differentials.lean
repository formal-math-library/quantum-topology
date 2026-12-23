import Canon.DerivedGeometry.DG.Kernel
import Canon.DerivedGeometry.DG.Quotient
import Canon.DerivedGeometry.DG.RestrictScalars
import Canon.DerivedGeometry.DG.TensorMaps

/-!
# Differentials of a commutative dg algebra

For a commutative dg algebra `R` over `k`, the first neighbourhood of the diagonal is the quotient
of `R ⊗_k R` by the square of the kernel `J` of the multiplication. It receives two maps from `R`:
`a ↦ a ⊗ 1` is the zero section and `a ↦ 1 ⊗ a` the universal derivation, and it is the trivial
square-zero extension of `R` by the differentials `J / J²`.

## Main definitions

* `DerivedGeometry.DG.multiplication R`: the map `R ⊗_k R ⟶ R`;
* `DerivedGeometry.DG.firstNeighbourhood R`, with `zeroSection R`, `derivationSection R` and
  `augmentation R`;
* `DerivedGeometry.DG.differentials R`: the module of differentials;
* `DerivedGeometry.DG.universalDerivation R`.
-/

universe u v

open CategoryTheory DirectSum CommDGAlgCat

namespace DerivedGeometry.DG

variable {k : Type v} [CommRing k] (R : CommDGAlgCat.{u} k)

/-- The underlying algebra map of the multiplication `R ⊗_k R → R`. -/
noncomputable def multiplicationAlgHom : TensorCarrier R R →ₐ[k] R.obj.carrier :=
  GradedTensorProduct.lift R.obj.deg R.obj.deg (AlgHom.id k _) (AlgHom.id k _) fun i j a b => by
    simp only [AlgHom.coe_id, id_eq, Units.smul_def, mul_comm j i]
    exact R.property a.2 b.2

lemma multiplicationAlgHom_tm (a b : R.obj.carrier) :
    multiplicationAlgHom R (tm a b) = a * b :=
  rfl

lemma multiplicationAlgHom_mem {n : ℤ} {x : TensorCarrier R R} (hx : x ∈ tensorDeg R R n) :
    multiplicationAlgHom R x ∈ R.obj.deg n := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  | mem x hx =>
    obtain ⟨i, j, a, b, rfl, ha, hb, rfl⟩ := hx
    exact SetLike.mul_mem_graded ha hb

lemma multiplicationAlgHom_d (x : TensorCarrier R R) :
    multiplicationAlgHom R (tensorD R R x) = R.obj.d (multiplicationAlgHom R x) := by
  induction x using tensor_induction with
  | h0 => simp
  | hadd x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | h i j a b ha hb =>
    rw [tensorD_tm b ha, map_add, map_zsmul, multiplicationAlgHom_tm, multiplicationAlgHom_tm,
      multiplicationAlgHom_tm, R.obj.d_mul b ha]

/-- The multiplication of a commutative dg algebra, as a map `R ⊗_k R ⟶ R` of dg algebras. -/
noncomputable def multiplication : tensor R R ⟶ R :=
  ObjectProperty.homMk
    { toAlgHom := multiplicationAlgHom R
      map_mem := fun hx => multiplicationAlgHom_mem R hx
      map_d := multiplicationAlgHom_d R }

/-- The algebra map underlying the multiplication. -/
noncomputable abbrev mulHom : (tensor R R).obj.carrier →ₐ[k] R.obj.carrier :=
  (multiplication R).hom.toAlgHom

/-- The square of the kernel of the multiplication. -/
noncomputable def diagonalSquare : TwoSidedIdeal (tensor R R).obj.carrier :=
  TwoSidedIdeal.mk'
    (AddSubgroup.closure {z | ∃ x y, mulHom R x = 0 ∧
      mulHom R y = 0 ∧ x * y = z} : AddSubgroup (tensor R R).obj.carrier)
    (zero_mem _) (fun hx hy => add_mem hx hy) (fun hx => neg_mem hx)
    (fun {r z} hz => by
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨x, y, hx, hy, rfl⟩ := hz
        exact AddSubgroup.subset_closure ⟨r * x, y, by rw [map_mul, hx, mul_zero], hy,
          mul_assoc r x y⟩
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact add_mem hx hy
      | neg x _ hx => rw [mul_neg]; exact neg_mem hx)
    fun {z r} hz => by
      induction hz using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨x, y, hx, hy, rfl⟩ := hz
        exact AddSubgroup.subset_closure ⟨x, y * r, hx, by rw [map_mul, hy, zero_mul],
          (mul_assoc x y r).symm⟩
      | zero => simp
      | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
      | neg x _ hx => rw [neg_mul]; exact neg_mem hx

lemma mem_diagonalSquare {z : (tensor R R).obj.carrier} :
    z ∈ diagonalSquare R ↔ z ∈ AddSubgroup.closure {z | ∃ x y, mulHom R x = 0 ∧
      mulHom R y = 0 ∧ x * y = z} :=
  TwoSidedIdeal.mem_mk' _ _ _ _ _ _ _

lemma mul_mem_diagonalSquare {x y : (tensor R R).obj.carrier}
    (hx : mulHom R x = 0) (hy : mulHom R y = 0) :
    x * y ∈ diagonalSquare R :=
  (mem_diagonalSquare R).2 (AddSubgroup.subset_closure ⟨x, y, hx, hy, rfl⟩)

lemma multiplication_eq_zero_of_mem {z : (tensor R R).obj.carrier} (hz : z ∈ diagonalSquare R) :
    mulHom R z = 0 := by
  rw [mem_diagonalSquare] at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨x, y, hx, -, rfl⟩ := hz
    rw [map_mul, hx, zero_mul]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | neg x _ hx => rw [map_neg, hx, neg_zero]

lemma multiplication_component (x : (tensor R R).obj.carrier) (n : ℤ) :
    mulHom R (decompose (tensor R R).obj.deg x n : (tensor R R).obj.carrier) =
      (decompose R.obj.deg (mulHom R x) n : R.obj.carrier) := by
  induction x using DirectSum.Decomposition.inductionOn (tensor R R).obj.deg with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | @homogeneous m x =>
    have hm : mulHom R (x : (tensor R R).obj.carrier) ∈ R.obj.deg m :=
      (multiplication R).hom.map_mem x.2
    rcases eq_or_ne m n with rfl | hmn
    · rw [decompose_of_mem_same _ x.2, decompose_of_mem_same _ hm]
    · rw [decompose_of_mem_ne _ x.2 hmn, decompose_of_mem_ne _ hm hmn, map_zero]

/-- The square of the kernel of the multiplication is a dg ideal. -/
theorem isDGIdeal_diagonalSquare :
    DGQuotient.IsDGIdeal (tensor R R).obj (diagonalSquare R) where
  component_mem {z} hz n := by
    rw [mem_diagonalSquare] at hz
    induction hz using AddSubgroup.closure_induction generalizing n with
    | mem z hz =>
      obtain ⟨x, y, hx, hy, rfl⟩ := hz
      classical
      rw [decompose_mul, coe_mul_apply_eq_dfinsuppSum]
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      dsimp only
      split
      · refine mul_mem_diagonalSquare R ?_ ?_ <;> simp [multiplication_component, hx, hy]
      · exact zero_mem _
    | zero => simp
    | add x y _ _ hx hy =>
      rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
      exact add_mem (hx n) (hy n)
    | neg x _ hx => rw [decompose_neg, DFinsupp.neg_apply, Submodule.coe_neg]; exact neg_mem (hx n)
  d_mem {z} hz := by
    rw [mem_diagonalSquare] at hz
    induction hz using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨x, y, hx, hy, rfl⟩ := hz
      have hd : ∀ w, mulHom R w = 0 →
          mulHom R ((tensor R R).obj.d w) = 0 := fun w hw => by
        rw [show mulHom R ((tensor R R).obj.d w) =
          R.obj.d (mulHom R w) from (multiplication R).hom.map_d w, hw, map_zero]
      have ht : mulHom R (Twist.twist (tensor R R).obj x) = 0 := by
        rw [show mulHom R (Twist.twist (tensor R R).obj x) =
          Twist.twist R.obj (mulHom R x) from Twist.map_twist (multiplication R).hom x,
          hx, map_zero]
      rw [Twist.d_mul]
      exact add_mem (mul_mem_diagonalSquare R (hd x hx) hy)
        (mul_mem_diagonalSquare R ht (hd y hy))
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx

/-- The *first neighbourhood of the diagonal*: `R ⊗_k R` modulo the square of the kernel of the
multiplication. It is the trivial square-zero extension of `R` by its differentials.

See more: standard textbooks -/
noncomputable def firstNeighbourhood : CommDGAlgCat.{u} k where
  obj := DGQuotient.quotient (isDGIdeal_diagonalSquare R)
  property := DGQuotient.isGradedCommutative_quotient _ (tensor R R).property

/-- The map from `R ⊗_k R` to the first neighbourhood. -/
noncomputable def toNeighbourhood : tensor R R ⟶ firstNeighbourhood R :=
  ObjectProperty.homMk (DGQuotient.quotientMap _)

/-- The *zero section*: `a ↦ a ⊗ 1`. -/
noncomputable def zeroSection : R ⟶ firstNeighbourhood R :=
  tensorLeft R R ≫ toNeighbourhood R

/-- The section given by the universal derivation: `a ↦ 1 ⊗ a`, that is `(a, d a)`. -/
noncomputable def derivationSection : R ⟶ firstNeighbourhood R :=
  tensorRight R R ≫ toNeighbourhood R

/-- The multiplication, as a map out of the first neighbourhood. -/
noncomputable def augmentation : firstNeighbourhood R ⟶ R :=
  ObjectProperty.homMk
    { toAlgHom := (diagonalSquare R).ringCon.liftₐ (mulHom R) fun x y h =>
        (RingCon.ker_apply _).2 (sub_eq_zero.1 ((map_sub _ x y).symm.trans
          (multiplication_eq_zero_of_mem R ((TwoSidedIdeal.rel_iff _ _ _).1 h))))
      map_mem := by
        rintro n _ ⟨x, hx, rfl⟩
        exact (multiplication R).hom.map_mem hx
      map_d := fun q => by
        obtain ⟨x, rfl⟩ := DGQuotient.mk_surjective q
        exact (multiplication R).hom.map_d x }

lemma augmentation_zeroSection : zeroSection R ≫ augmentation R = 𝟙 R :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => mul_one a))

lemma augmentation_derivationSection : derivationSection R ≫ augmentation R = 𝟙 R :=
  ObjectProperty.hom_ext _ (DGAlgCat.Hom.ext (AlgHom.ext fun a => one_mul a))

/-- The first neighbourhood as an `R`-module through the zero section. -/
noncomputable def neighbourhoodModule : DGModule R.obj :=
  (DGModule.self (firstNeighbourhood R).obj).restrictScalars (zeroSection R).hom

/-- The augmentation, as a map of `R`-modules. -/
noncomputable def augmentationCycle :
    DGModule.homCycles (neighbourhoodModule R) (DGModule.self R.obj) 0 :=
  ⟨(augmentation R).hom.toAlgHom.toLinearMap.toAddMonoidHom,
    ⟨fun {m x} hx => by rw [add_zero]; exact (augmentation R).hom.map_mem hx, fun {e a} _ (x : (firstNeighbourhood R).obj.carrier) => by
      rw [zero_mul, Int.negOnePow_zero, Units.val_one, one_smul]
      change (augmentation R).hom.toAlgHom ((zeroSection R).hom.toAlgHom a * x) =
        a * (augmentation R).hom.toAlgHom x
      rw [map_mul]
      exact congrArg (· * _) (congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a)
        (augmentation_zeroSection R))⟩, by
    change DGModule.homD _ _ 0 _ = 0
    refine AddMonoidHom.ext fun (x : (firstNeighbourhood R).obj.carrier) => ?_
    change R.obj.d ((augmentation R).hom.toAlgHom x) - ((0 : ℤ).negOnePow : ℤ) •
      (augmentation R).hom.toAlgHom ((firstNeighbourhood R).obj.d x) = 0
    rw [Int.negOnePow_zero, Units.val_one, one_smul, (augmentation R).hom.map_d, sub_self]⟩

/-- The *module of differentials* of a commutative dg algebra: the kernel of the multiplication
modulo its square, as a module through the left factor. The maps from it to a dg module are the
derivations from the algebra to the module. The cotangent complex is the derived notion, which
takes the differentials of a semifree model of the algebra, over a ring that contains `ℚ`.

See more: standard textbooks
Convention: differentials are relative to k; the differential is the one induced from R ⊗_k R. -/
noncomputable def differentials : DGModule R.obj :=
  DGModule.kernel (augmentationCycle R)

/-- The *universal derivation*, `a ↦ 1 ⊗ a - a ⊗ 1`.

See more: standard textbooks
Convention: the sign is that of Mathlib's Kähler differentials; others take the negative, a ⊗ 1 - 1 ⊗ a. -/
noncomputable def universalDerivation : R.obj.carrier →+ (differentials R).carrier :=
  AddMonoidHom.mk'
    (fun a => ⟨(derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a, by
      change (augmentation R).hom.toAlgHom
        ((derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a) = 0
      rw [map_sub, sub_eq_zero]
      exact (congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) (augmentation_derivationSection R)).trans
        (congrArg (fun φ : R ⟶ R => φ.hom.toAlgHom a) (augmentation_zeroSection R)).symm⟩)
    fun a b => Subtype.ext (by
      change _ = ((derivationSection R).hom.toAlgHom a - (zeroSection R).hom.toAlgHom a) +
        ((derivationSection R).hom.toAlgHom b - (zeroSection R).hom.toAlgHom b)
      simp only [map_add]
      abel)

end DerivedGeometry.DG
