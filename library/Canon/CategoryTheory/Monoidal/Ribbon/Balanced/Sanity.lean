import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.CategoryTheory.BraidedGradedLines
import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecTrace
import Canon.RingTheory.HopfAlgebra.Representation
import Canon.TensorCat.Ribbon
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.Rigid.Braided
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Complex.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CategoryTheory.RibbonBalancedSanity

open MonoidalCategory RibbonCategory

universe v u

variable {G : Type} [AddCommGroup G]

theorem scalar_eq (f : 𝟙_ (Ln G) ⟶ 𝟙_ (Ln G)) : IsAbsolutelySimple.scalar ℂ f = v f := by
  have h := congrArg v (Classical.choose_spec
    (IsAbsolutelySimple.surjective_algebraMap (k := ℂ) (X := 𝟙_ (Ln G)) f))
  rw [Algebra.algebraMap_eq_smul_one] at h
  exact (mul_one _).symm.trans h

/-- A twist `t` with `t(a + c) = b(a, c) b(c, a) t(a) t(c)` is a balancing. -/
@[instance_reducible] noncomputable def mkBalZ (t : ℤ → ℂ) (h0 : ∀ x, t x ≠ 0)
    (ht : ∀ x y, t (x + y) = 2 ^ (x * y) * (2 ^ (y * x) * (t x * t y))) :
    BalancedCategory (Ln ℤ) where
  twist := twZ t h0
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show t (X.as + Y.as) = 2 ^ (X.as * Y.as) * (2 ^ (Y.as * X.as) * (t X.as * t Y.as))
    exact ht _ _)

/-- The ribbon structure `θ_a = 2 ^ (a a)` on `ℤ`-graded lines. -/
noncomputable instance ribbonZ : RibbonCategory (Ln ℤ) :=
  { mkBalZ (fun x => (2 : ℂ) ^ (x * x)) (fun _ => zpow_ne_zero _ h2) (fun x y => by
      simp only [← zpow_add₀ h2]; congr 1; ring) with
    twist_rightDual := fun X => hom_ext (by
      rw [v_rightAdjointMate]
      show (2 : ℂ) ^ (-X.as * -X.as) = 2 ^ (X.as * X.as)
      rw [neg_mul_neg]) }

@[simp] theorem v_twistZ (X : Ln ℤ) :
    v (BalancedCategory.twist X).hom = (2 : ℂ) ^ (X.as * X.as) := rfl

/-- Super lines with the trivial twist are a ribbon category. -/
noncomputable instance ribbonS : RibbonCategory (Ln (ZMod 2)) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := hom_ext (by
    show (1 : ℂ) = (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * (1 * 1))
    simp only [mul_one]
    rw [← Int.cast_mul, sz_symm, Int.cast_one])
  twist_rightDual X := by simp [rightAdjointMate_id]

@[simp] theorem v_twistS (X : Ln (ZMod 2)) : v (BalancedCategory.twist X).hom = 1 := rfl

/-- The balanced structures are the twists of `TensorCat.IsTwist`. -/
theorem exists_balancedCategory_iff_isTwist {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ B : BalancedCategory C, ∀ X, B.twist X = θ.app X) ↔ TensorCat.IsTwist θ := by
  refine ⟨fun ⟨B, hB⟩ X Y => ?_, fun h => ?_⟩
  · have h := B.twist_tensor X Y
    simp only [hB] at h
    exact h
  · exact ⟨{ twist := θ.app
             twist_naturality := fun f => θ.hom.naturality f
             twist_tensor := h }, fun _ => rfl⟩

/-- The ribbon categories are the ribbon structures of `TensorCat.IsRibbon`. -/
theorem exists_ribbonCategory_iff_isRibbon {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) :
    (∃ R : RibbonCategory C, ∀ X, R.twist X = θ.app X) ↔ TensorCat.IsRibbon θ := by
  refine ⟨fun ⟨R, hR⟩ => ⟨(exists_balancedCategory_iff_isTwist θ).1 ⟨R.toBalancedCategory, hR⟩,
    fun X => ?_⟩, fun h => ?_⟩
  · have h := R.twist_rightDual X
    simp only [hR] at h
    exact h.symm
  · exact ⟨{ twist := θ.app
             twist_naturality := fun f => θ.hom.naturality f
             twist_tensor := h.1
             twist_rightDual := fun X => (h.2 X).symm }, fun _ => rfl⟩

/-- Test (EGNO Remark 8.10.4): on `ℤ`-graded lines braided by `b(a, c) = 2 ^ (a c)` the quadratic
form `q(a) = b(a, a)` is a twist, `θ_a = 2 ^ (a a)`. -/
theorem balanced_quadratic_form :
    ∃ B : BalancedCategory (Ln ℤ), ∀ X : Ln ℤ, v (B.twist X).hom = (2 : ℂ) ^ (X.as * X.as) :=
  ⟨ribbonZ.toBalancedCategory, fun _ => rfl⟩

/-- Non-instance: on `ℤ`-graded lines braided by `b(a, c) = 2 ^ (a c)` the identity is not a
twist: at the line of degree `1` the balance equation reads `θ_2 = 4 θ_1 θ_1`. -/
theorem not_balanced_identity :
    ¬ ∃ B : BalancedCategory (Ln ℤ), ∀ X : Ln ℤ, (B.twist X).hom = 𝟙 X := by
  rintro ⟨B, hB⟩
  have h := congrArg v (B.twist_tensor (⟨1⟩ : Ln ℤ) ⟨1⟩)
  rw [hB, hB] at h
  simp only [v_comp, v_braidingZ, v_tensorHom, v_id] at h
  norm_num at h

/-- Non-instance: nor is the inverse quadratic form `θ_a = 2 ^ (-(a a))`, which is the twist
for the inverse double braiding: `2 ^ (-4) ≠ 4 · 2 ^ (-1) · 2 ^ (-1)`. -/
theorem not_balanced_inverse_quadratic_form :
    ¬ ∃ B : BalancedCategory (Ln ℤ), ∀ X : Ln ℤ,
      v (B.twist X).hom = (2 : ℂ) ^ (-(X.as * X.as)) := by
  rintro ⟨B, hB⟩
  have h := congrArg v (B.twist_tensor (⟨1⟩ : Ln ℤ) ⟨1⟩)
  simp only [v_comp, v_braidingZ, v_tensorHom, hB, tensorObj_as] at h
  norm_num at h

/-- Super lines, a symmetric but not trivially braided category (the odd line braids with
itself by `-1`), are balanced by the trivial twist. -/
theorem balanced_symmetric_trivial :
    (∃ B : BalancedCategory (Ln (ZMod 2)), ∀ X, (B.twist X).hom = 𝟙 X) ∧
      v (β_ (⟨1⟩ : Ln (ZMod 2)) ⟨1⟩).hom = -1 :=
  ⟨⟨ribbonS.toBalancedCategory, fun _ => rfl⟩, by
    rw [v_braidingS, show sz 1 1 = -1 from by decide]; norm_num⟩

/-- Characterisation: the twist of the unit is the identity, `θ_𝟙 = 𝟙`. -/
theorem twist_tensorUnit {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] : (BalancedCategory.twist (𝟙_ C)).hom = 𝟙 _ := by
  have key : (BalancedCategory.twist (𝟙_ C)).hom ≫ (BalancedCategory.twist (𝟙_ C)).hom =
      (BalancedCategory.twist (𝟙_ C)).hom := by
    have h1 := BalancedCategory.twist_naturality (λ_ (𝟙_ C)).hom
    rw [BalancedCategory.twist_tensor, braiding_tensorUnit_left] at h1
    simp only [MonoidalCategory.tensorHom_def, id_whiskerLeft, whiskerRight_id, unitors_equal,
      unitors_inv_equal, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id, Category.comp_id, Iso.cancel_iso_hom_left] at h1
    exact h1.symm
  rw [← cancel_epi (BalancedCategory.twist (𝟙_ C)).hom, Category.comp_id]
  exact key

/-- `θ̄` is the inverse twist; on the line of degree `1` it is `1/2`, not `2`. -/
theorem twistBar_int_one : v (BalancedCategory.twistBar (⟨1⟩ : Ln ℤ)) = 1 / 2 := by
  show ((2 : ℂ) ^ ((1 : ℤ) * 1))⁻¹ = 1 / 2
  norm_num

/-- Characterisation: `θ_X ≫ θ̄_X = 𝟙`. -/
theorem twist_comp_twistBar {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
    [BalancedCategory C] (X : C) :
    (BalancedCategory.twist X).hom ≫ BalancedCategory.twistBar X = 𝟙 X :=
  (BalancedCategory.twist X).hom_inv_id

/-- The quadratic-form twist `θ_a = 2 ^ (a a)` on `ℤ`-graded lines is a ribbon twist. -/
theorem ribbon_quadratic_form :
    ∃ R : RibbonCategory (Ln ℤ), ∀ X : Ln ℤ, v (R.twist X).hom = (2 : ℂ) ^ (X.as * X.as) :=
  ⟨ribbonZ, fun _ => rfl⟩

/-- Non-instance: `θ_a = 2 ^ (a a) 3 ^ a` is a balancing of `ℤ`-graded lines but not a ribbon
twist, since `θ_{-1} ≠ θ_1`. -/
theorem balanced_not_ribbon :
    (∃ B : BalancedCategory (Ln ℤ), ∀ X : Ln ℤ,
        v (B.twist X).hom = (2 : ℂ) ^ (X.as * X.as) * 3 ^ X.as) ∧
      ¬ ∃ R : RibbonCategory (Ln ℤ), ∀ X : Ln ℤ,
        v (R.twist X).hom = (2 : ℂ) ^ (X.as * X.as) * 3 ^ X.as := by
  have h3 : (3 : ℂ) ≠ 0 := by norm_num
  refine ⟨⟨mkBalZ (fun x => (2 : ℂ) ^ (x * x) * 3 ^ x)
    (fun _ => mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ h3)) (fun x y => by
      show (2 : ℂ) ^ ((x + y) * (x + y)) * 3 ^ (x + y) =
        2 ^ (x * y) * (2 ^ (y * x) * (2 ^ (x * x) * 3 ^ x * (2 ^ (y * y) * 3 ^ y)))
      rw [zpow_add₀ h3, show (x + y) * (x + y) = x * y + (y * x + (x * x + y * y)) by ring,
        zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2]
      ring), fun _ => rfl⟩, ?_⟩
  rintro ⟨R, hR⟩
  have h := congrArg v (R.twist_rightDual (⟨1⟩ : Ln ℤ))
  rw [hR, v_rightAdjointMate, hR] at h
  simp only [rightDual_as] at h
  norm_num at h

theorem v_pivotalZ (X : Ln ℤ) :
    v (canonicalPivotal X) = (2 : ℂ) ^ (X.as * X.as) * 2 ^ (X.as * -X.as) := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingZ, v_twistZ,
    rightDual_as, one_mul, mul_one]

/-- For the quadratic-form ribbon structure on `ℤ`-graded lines the canonical pivotal
structure is the identity scalar `1` on every line (the twist cancels the Drinfeld loop). -/
theorem canonicalPivotal_int (X : Ln ℤ) : v (canonicalPivotal X) = 1 := by
  rw [v_pivotalZ, ← zpow_add₀ h2, mul_neg, add_neg_cancel, zpow_zero]

theorem v_pivotalS (g : ZMod 2) :
    v (canonicalPivotal (⟨g⟩ : Ln (ZMod 2))) = (sz g (-g) : ℂ) := by
  simp only [canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, v_twistS,
    rightDual_as, one_mul, mul_one]

/-- For super lines with the trivial twist the canonical pivotal structure is `-1` on the
odd line (it is not the evident identification `X ≅ X**`). -/
theorem canonicalPivotal_super_odd : v (canonicalPivotal (⟨1⟩ : Ln (ZMod 2))) = -1 := by
  rw [v_pivotalS, show sz 1 (-1) = -1 from by decide]; norm_num

/-- Every line of the quadratic-form ribbon category has quantum dimension `1`. -/
theorem dim_int (X : Ln ℤ) : v (dim X) = 1 := by
  rw [← canonicalPivotal_int X]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

/-- Value: every line of the quadratic-form ribbon category has quantum dimension `1` as a scalar.
Its twist `θ_a = 2 ^ (a a)` is not the identity: the twist in the loop cancels the crossing of the
Drinfeld morphism, and the loop closed by the braiding alone would have the value `2 ^ (-(a a))`. -/
theorem qdim_int (X : Ln ℤ) : qdim ℂ X = 1 := by
  rw [qdim, scalar_eq, dim_int]

theorem qdim_super (g : ZMod 2) : qdim ℂ (⟨g⟩ : Ln (ZMod 2)) = (sz g (-g) : ℂ) := by
  rw [qdim, scalar_eq, ← v_pivotalS]
  simp only [dim, v_comp, v_whiskerRight, v_coev_right, v_ev_right, one_mul, mul_one]

/-- In super lines with the trivial twist the odd line has dimension `-1` (the
superdimension), as a morphism of the unit. -/
theorem dim_super_odd : v (dim (⟨1⟩ : Ln (ZMod 2))) = -1 := by
  rw [← scalar_eq, ← qdim, qdim_super, show sz 1 (-1) = -1 from by decide]; norm_num

/-- The same as a scalar, `d_odd = -1 ∈ ℂ`. -/
theorem qdim_super_odd : qdim ℂ (⟨1⟩ : Ln (ZMod 2)) = -1 := by
  rw [qdim_super, show sz 1 (-1) = -1 from by decide]; norm_num

/-- Characterisation: the scalar of `f` is the `c` with `c • 𝟙 = f`. -/
theorem algebraMap_scalar (k : Type) [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] {X : D} [IsAbsolutelySimple k X] (f : X ⟶ X) :
    algebraMap k (End X) (IsAbsolutelySimple.scalar k f) = f :=
  Classical.choose_spec (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := X) f)

/-- The scalar is unique on an object which is not zero: it is the only `c` with `c • 𝟙 = f`. -/
theorem scalar_eq_iff (k : Type) [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] {X : D} [IsAbsolutelySimple k X] (hX : (𝟙 X : X ⟶ X) ≠ 0) (f : X ⟶ X) (c : k) :
    IsAbsolutelySimple.scalar k f = c ↔ c • 𝟙 X = f := by
  have hs : IsAbsolutelySimple.scalar k f • 𝟙 X = f := algebraMap_scalar k f
  constructor
  · rintro rfl
    exact hs
  · intro hc
    have h0 : (IsAbsolutelySimple.scalar k f - c) • 𝟙 X = 0 := by rw [sub_smul, hs, hc, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hX)

/-- The scalar is multiplicative and sends the identity to `1` on an object which is not zero. -/
theorem scalar_comp_and_id (k : Type) [Field k] {D : Type u} [Category.{v} D] [Preadditive D]
    [Linear k D] {X : D} [IsAbsolutelySimple k X] (hX : (𝟙 X : X ⟶ X) ≠ 0) (f g : X ⟶ X) :
    IsAbsolutelySimple.scalar k (f ≫ g) =
        IsAbsolutelySimple.scalar k f * IsAbsolutelySimple.scalar k g ∧
      IsAbsolutelySimple.scalar k (𝟙 X) = 1 := by
  refine ⟨(scalar_eq_iff k hX _ _).2 ?_, (scalar_eq_iff k hX _ _).2 (one_smul k _)⟩
  conv_rhs => rw [← (scalar_eq_iff k hX f _).1 rfl, ← (scalar_eq_iff k hX g _).1 rfl]
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]

theorem loop_super {A B : Ln (ZMod 2)} (D : Ln (ZMod 2) → (A ⟶ B)) :
    unlabeledLoop ℂ D =
      qdim ℂ (⟨0⟩ : Ln (ZMod 2)) • D ⟨0⟩ + qdim ℂ (⟨1⟩ : Ln (ZMod 2)) • D ⟨1⟩ := by
  rw [unlabeledLoop, ← finsum_comp_equiv (simpleClassEquiv (G := ZMod 2))]
  have he : ∀ g : ZMod 2, ((simpleClassEquiv g).1.out : Ln (ZMod 2)) = ⟨g⟩ :=
    fun g => congrArg Ln.mk (out_as g)
  simp only [he]
  rw [finsum_eq_sum_of_fintype, show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide)]

/-- In super lines (trivial twist) an unlabelled loop alone is
`d_even + d_odd = 1 - 1 = 0`. -/
theorem loop_super_empty :
    unlabeledLoop ℂ (fun _ : Ln (ZMod 2) => 𝟙 (𝟙_ (Ln (ZMod 2)))) = 0 := by
  rw [loop_super, qdim_super, qdim_super]
  apply hom_ext
  show (sz 0 (-0) : ℂ) * 1 + (sz 1 (-1) : ℂ) * 1 = 0
  rw [show sz 0 (-0) = 1 from by decide, show sz 1 (-1) = -1 from by decide]; norm_num

/-- An unlabelled loop around a loop labelled by its own label gives the global dimension,
`d_even² + d_odd² = 2`. -/
theorem loop_super_dim : v (unlabeledLoop ℂ (fun X : Ln (ZMod 2) => dim X)) = 2 := by
  rw [loop_super, qdim_super, qdim_super]
  show (sz 0 (-0) : ℂ) * v (dim (⟨0⟩ : Ln (ZMod 2))) + (sz 1 (-1) : ℂ) * v (dim ⟨1⟩) = 2
  rw [← scalar_eq, ← scalar_eq, ← qdim, ← qdim, qdim_super, qdim_super,
    show sz 0 (-0) = 1 from by decide, show sz 1 (-1) = -1 from by decide]; norm_num

/-- Every line of `ℤ`-graded lines, an invertible object, has squared norm `1`, whatever
isomorphism `**x ≅ x` is chosen. -/
theorem squaredNorm_int (X : Ln ℤ) (h : Nonempty ((ᘁ(ᘁX)) ≅ X)) : squaredNorm ℂ X h = 1 := by
  rw [squaredNorm, scalar_eq, scalar_eq]
  simp only [v_comp, v_whiskerRight, v_coev_left, v_ev_left, v_leftAdjointMate, one_mul, mul_one]
  exact congrArg v h.some.hom_inv_id

/-- `‖𝟙‖ = 1`. -/
theorem squaredNorm_unit :
    squaredNorm ℂ (𝟙_ (Ln ℤ)) ⟨isoOfEq (neg_neg (0 : ℤ))⟩ = 1 :=
  squaredNorm_int _ _

/-- Inhabitant: the quadratic-form balancing `θ_a = 2 ^ (a a)` on `ℤ`-graded lines braided by
`b(a, c) = 2 ^ (a c)` (EGNO Remark 8.10.4, `θ_{δ_x} = b(x, x)`; BDSV §3.1), the balanced structure
underlying `ribbonZ`. -/
@[instance_reducible] noncomputable def balancedZ : BalancedCategory (Ln ℤ) :=
  ribbonZ.toBalancedCategory

/-- The twist of `balancedZ` on the line of degree `1` is `2`. -/
theorem balancedZ_twist_one : v (balancedZ.twist (⟨1⟩ : Ln ℤ)).hom = 2 := by
  show (2 : ℂ) ^ ((1 : ℤ) * 1) = 2
  norm_num

/-- The twist of `balancedZ` is not the identity. -/
theorem balancedZ_twist_one_ne_id : (balancedZ.twist (⟨1⟩ : Ln ℤ)).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg v h
  rw [balancedZ_twist_one, v_id] at h'
  norm_num at h'

theorem h3 : (3 : ℂ) ≠ 0 := by norm_num

/-- Inhabitant: the balancing `θ_a = 2 ^ (a a) 3 ^ a` on `ℤ`-graded lines, the closed form of the
non-instance `balanced_not_ribbon`: balanced (BDSV §3.1) but not a ribbon twist, `θ_{-1} ≠ θ_1`. -/
@[instance_reducible] noncomputable def balancedZ3 : BalancedCategory (Ln ℤ) :=
  mkBalZ (fun x => (2 : ℂ) ^ (x * x) * 3 ^ x)
    (fun _ => mul_ne_zero (zpow_ne_zero _ h2) (zpow_ne_zero _ h3)) (fun x y => by
      show (2 : ℂ) ^ ((x + y) * (x + y)) * 3 ^ (x + y) =
        2 ^ (x * y) * (2 ^ (y * x) * (2 ^ (x * x) * 3 ^ x * (2 ^ (y * y) * 3 ^ y)))
      rw [zpow_add₀ h3, show (x + y) * (x + y) = x * y + (y * x + (x * x + y * y)) by ring,
        zpow_add₀ h2, zpow_add₀ h2, zpow_add₀ h2]
      ring)

/-- `balancedZ3` has `θ_1 = 6` and `θ_{-1} = 2/3`, so its twist is not the ribbon twist of
`ribbonZ` and the two balanced structures on `Ln ℤ` differ. -/
theorem balancedZ3_twist_one : v (balancedZ3.twist (⟨1⟩ : Ln ℤ)).hom = 6 := by
  show (2 : ℂ) ^ ((1 : ℤ) * 1) * 3 ^ (1 : ℤ) = 6
  norm_num

theorem balancedZ3_twist_neg_one : v (balancedZ3.twist (⟨-1⟩ : Ln ℤ)).hom = 2 / 3 := by
  show (2 : ℂ) ^ ((-1 : ℤ) * -1) * 3 ^ (-1 : ℤ) = 2 / 3
  norm_num

theorem sz_self_add : ∀ x y : ZMod 2,
    sz (x + y) (x + y) = sz x y * (sz y x * (sz x x * sz y y)) := by decide
theorem sz_neg_neg : ∀ x : ZMod 2, sz (-x) (-x) = sz x x := by decide
theorem sz_one_one : sz 1 1 = -1 := by decide
theorem sz_one_neg_one : sz 1 (-1) = -1 := by decide

/-- The parity twist `θ_g = sz g g = (-1) ^ g` on super lines. -/
noncomputable def twS (X : Ln (ZMod 2)) : X ≅ X :=
  ⟨ofEq rfl (sz X.as X.as : ℂ), ofEq rfl (sz X.as X.as : ℂ)⁻¹,
    hom_ext (mul_inv_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _))),
    hom_ext (inv_mul_cancel₀ (Int.cast_ne_zero.2 (sz_ne_zero _ _)))⟩

/-- Inhabitant: super lines with the parity twist `θ_odd = -1`, `θ_even = 1` — the ribbon
structure of the super vector spaces `sVec` (EGNO Remark 8.10.4 with `b` the super bicharacter
`sz`, `θ_{δ_x} = b(x, x)`; BDSV Definition 3.8). The twist is not the identity, unlike `ribbonS`. -/
@[instance_reducible] noncomputable def ribbonSuper : RibbonCategory (Ln (ZMod 2)) where
  twist := twS
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show (sz (X.as + Y.as) (X.as + Y.as) : ℂ) =
      (sz X.as Y.as : ℂ) * ((sz Y.as X.as : ℂ) * ((sz X.as X.as : ℂ) * (sz Y.as Y.as : ℂ)))
    rw [sz_self_add, Int.cast_mul, Int.cast_mul, Int.cast_mul])
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show (sz (-X.as) (-X.as) : ℂ) = (sz X.as X.as : ℂ)
    rw [sz_neg_neg])

/-- The parity twist is `-1` on the odd line. -/
theorem ribbonSuper_twist_odd : v (ribbonSuper.twist (⟨1⟩ : Ln (ZMod 2))).hom = -1 := by
  show ((sz 1 1 : ℤ) : ℂ) = -1
  rw [sz_one_one]; norm_num

/-- The parity twist is not the identity (so `ribbonSuper ≠ ribbonS`). -/
theorem ribbonSuper_twist_odd_ne_id :
    (ribbonSuper.twist (⟨1⟩ : Ln (ZMod 2))).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg v h
  rw [ribbonSuper_twist_odd, v_id] at h'
  norm_num at h'

/-- The ribbon condition holds non-trivially on the odd line: `(θ_odd)ᘁ = θ_{oddᘁ} = -1`. -/
theorem ribbonSuper_rightDual_odd :
    v ((ribbonSuper.twist (⟨1⟩ : Ln (ZMod 2))).homᘁ) = -1 ∧
      v (ribbonSuper.twist ((⟨1⟩ : Ln (ZMod 2))ᘁ)).hom = -1 := by
  refine ⟨by rw [v_rightAdjointMate, ribbonSuper_twist_odd], ?_⟩
  show ((sz (-1) (-1) : ℤ) : ℂ) = -1
  rw [sz_neg_neg, sz_one_one]; norm_num

/-- With the parity twist the odd line has quantum dimension `+1` (the twist cancels the
Drinfeld loop `-1`), whereas with the trivial twist (`dim_super_odd`) it has dimension `-1`. -/
theorem dim_super_parity_odd : v (@dim (Ln (ZMod 2)) _ _ _ _ ribbonSuper ⟨1⟩) = 1 := by
  simp only [dim, canonicalPivotal, v_comp, v_whiskerLeft, v_whiskerRight, v_rightUnitor_inv,
    v_leftUnitor_hom, v_associator_inv, v_coev_right, v_ev_right, v_braidingS, rightDual_as,
    one_mul, mul_one]
  show ((sz 1 1 : ℤ) : ℂ) * (sz 1 (-1) : ℂ) = 1
  rw [sz_one_one, sz_one_neg_one]; norm_num

section QuantumTrace

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

/-- Agreement with DSPS Definition 2.6.1, `Tr(a) = ev_X ∘ (a ⊗ id_{X*}) ∘ coev` in `Rep U`: for a
basis `b` of `X` the coevaluation is `1 ↦ ∑ᵢ bᵢ ⊗ bⁱ` and the evaluation is the pairing, so the
quantum trace of `f`, with `a = ρ(g) ∘ f` (`g` pivotal, giving `X** ≅ X`), is `∑ᵢ bⁱ(ρ(g)(f bᵢ))`.
Catalogue: qt-def-quantum-trace. -/
theorem quantumTrace_eq_sum_coord (g : HopfAlgebra.PivotalElement k U)
    {X : HopfAlgebra.FDRep k U} (f : X ⟶ X) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι k X) :
    HopfAlgebra.FDRep.quantumTrace g f = ∑ i, b.coord i (X.ρ g.val (f.toLinearMap (b i))) := by
  rw [HopfAlgebra.FDRep.quantumTrace, LinearMap.trace_eq_matrix_trace k b, Matrix.trace]
  simp [LinearMap.toMatrix_apply]

/-- Test of DSPS Definition 2.6.1: the quantum trace of `id_𝟙`, `𝟙` the trivial
representation on `k` (the unit object), is `1 = id_𝟙` (the pivotal element is grouplike,
`ε(g) = 1`).
Catalogue: qt-def-quantum-trace. -/
theorem quantumTrace_trivial_id (g : HopfAlgebra.PivotalElement k U) :
    HopfAlgebra.FDRep.quantumTrace g (𝟙 (HopfAlgebra.FDRep.trivial (k := k) (U := U) k)) = 1 := by
  have hρ : (HopfAlgebra.FDRep.trivial (k := k) (U := U) k).ρ g.val = 1 := by
    have hε : Bialgebra.counitAlgHom k U g.val = 1 := g.isGroupLikeElem.counit_eq_one
    show Algebra.ofId k (Module.End k k) (Bialgebra.counitAlgHom k U g.val) = 1
    rw [hε, map_one]
  rw [HopfAlgebra.FDRep.quantumTrace, hρ]
  show LinearMap.trace k k (1 ∘ₗ LinearMap.id) = 1
  simp

end QuantumTrace

/-- Characterisation: the canonical pivotal morphism `a_X : X ⟶ X**` is an isomorphism. It is the
twist followed by the Drinfeld morphism `u_X`, and `u_X` is the comparison isomorphism between two
right duals of `X*`: `X**`, and `X` with the evaluation `ε_X ∘ c_{X,X*}` given by the braiding.
Catalogue: qt-con-canonical-pivotal-structure-of-a-ribbon-category. -/
theorem canonicalPivotal_isIso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (X : C) :
    IsIso (canonicalPivotal X) := by
  have h : canonicalPivotal X = (BalancedCategory.twist X).hom ≫ ((ρ_ X).inv ≫
      X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ▷ (Xᘁ)ᘁ ≫
        (λ_ (Xᘁ)ᘁ).hom) := by
    simp only [canonicalPivotal, comp_whiskerRight, Category.assoc]
  have hu : (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫
      ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom =
      (rightDualIso (BraidedCategory.exactPairing_swap X Xᘁ)
        (HasRightDual.exact (X := Xᘁ))).hom := by
    simp only [rightDualIso, rightAdjointMate, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
    rfl
  rw [h, hu]
  infer_instance

/-- Characterisation: the canonical pivotal structure is natural, `f ≫ a_Y = a_X ≫ f**`.
Catalogue: qt-con-canonical-pivotal-structure-of-a-ribbon-category. -/
theorem canonicalPivotal_naturality {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] {X Y : C} (f : X ⟶ Y) :
    f ≫ canonicalPivotal Y = canonicalPivotal X ≫ (fᘁ)ᘁ := by
  simp only [canonicalPivotal, Category.assoc]
  rw [reassoc_of% (BalancedCategory.twist_naturality f), rightUnitor_inv_naturality_assoc,
    ← whisker_exchange_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc (f ▷ Yᘁ), BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, ← comp_whiskerRight_assoc (Yᘁ ◁ f),
    ← rightAdjointMate_comp_evaluation, comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc (β_ X Yᘁ).hom, ← BraidedCategory.braiding_naturality_right,
    comp_whiskerRight_assoc, ← associator_inv_naturality_middle_assoc,
    ← whiskerLeft_comp_assoc, ← coevaluation_comp_rightAdjointMate, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, whisker_exchange_assoc,
    id_whiskerLeft_assoc, Iso.inv_hom_id, Category.comp_id]

/-- Characterisation: the loop `dim X` is `ε_X ∘ c_{X,X*} ∘ (θ_X ⊗ id_{X*}) ∘ η_X`: the
coevaluation of `X`, the twist on the strand `X`, the crossing `c_{X,X*}` and the evaluation of
`X`, in Mathlib's right duals (`η_ X Xᘁ : 𝟙 ⟶ X ⊗ Xᘁ`, `ε_ X Xᘁ : Xᘁ ⊗ X ⟶ 𝟙`).
Catalogue: qt-def-quantum-dimension-2. -/
theorem dim_eq_loop {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (X : C) :
    dim X = η_ X Xᘁ ≫ (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  have hzz : ∀ g : X ⊗ Xᘁ ⟶ 𝟙_ C,
      ((ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ g ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom) ▷ Xᘁ ≫
        ε_ Xᘁ (Xᘁ)ᘁ = g := by
    intro g
    calc
      _ = 𝟙 _ ⊗≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ (g ▷ ((Xᘁ)ᘁ ⊗ Xᘁ) ≫ 𝟙_ C ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫ 𝟙 _ := by
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (η_ Xᘁ (Xᘁ)ᘁ ▷ Xᘁ ⊗≫ Xᘁ ◁ ε_ Xᘁ (Xᘁ)ᘁ) ⊗≫ g := by
        rw [← whisker_exchange]; monoidal
      _ = g := by
        rw [ExactPairing.evaluation_coevaluation'']; monoidal
  have hu : canonicalPivotal X = (BalancedCategory.twist X).hom ≫ ((ρ_ X).inv ≫
      X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) ▷ (Xᘁ)ᘁ ≫
        (λ_ (Xᘁ)ᘁ).hom) := by
    simp only [canonicalPivotal, comp_whiskerRight, Category.assoc]
  rw [dim, hu, comp_whiskerRight_assoc, hzz]

/-- Characterisation: isomorphic objects have the same quantum dimension, so `qdim` does not depend
on the representative chosen in an isomorphism class.
Catalogue: qt-not-quantum-dimension-2. -/
theorem qdim_eq_of_iso {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (k : Type*) [Field k]
    [Preadditive C] [Linear k C] [IsAbsolutelySimple k (𝟙_ C)] {X Y : C} (e : X ≅ Y) :
    qdim k X = qdim k Y := by
  have hdim : dim X = dim Y := by
    have ha : canonicalPivotal Y = e.inv ≫ canonicalPivotal X ≫ (e.homᘁ)ᘁ := by
      rw [← canonicalPivotal_naturality, Iso.inv_hom_id_assoc]
    rw [dim, dim, ha, comp_whiskerRight_assoc, comp_whiskerRight_assoc,
      ← coevaluation_comp_rightAdjointMate_assoc e.inv, whisker_exchange_assoc,
      whisker_exchange_assoc, ← rightAdjointMate_comp_evaluation (e.invᘁ),
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
      ← comp_rightAdjointMate, ← comp_rightAdjointMate, Iso.hom_inv_id, rightAdjointMate_id,
      rightAdjointMate_id, Category.comp_id]
  rw [qdim, qdim, hdim]

/-- The scalar of an endomorphism is unique: if `c • 𝟙 = f`, written
`algebraMap k (End X) c = f`, then `IsAbsolutelySimple.scalar k f = c`. The value that
`IsAbsolutelySimple.scalar` picks by choice, and with it `qdim`, does not depend on the choice. -/
theorem scalar_eq_of_algebraMap_eq (k : Type) [Field k] {D : Type u} [Category.{v} D]
    [Preadditive D] [Linear k D] {X : D} [IsAbsolutelySimple k X] (f : X ⟶ X) (c : k)
    (h : algebraMap k (End X) c = f) : IsAbsolutelySimple.scalar k f = c := by
  have : Nontrivial (End X) := ⟨⟨𝟙 X, 0, id_nonzero X⟩⟩
  exact (algebraMap k (End X)).injective ((algebraMap_scalar k f).trans h.symm)

/-- `qdim k X` is the one scalar `c` with `c • 𝟙 = dim X`. -/
theorem qdim_eq_iff {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C] (k : Type) [Field k]
    [Preadditive C] [Linear k C] [IsAbsolutelySimple k (𝟙_ C)] (X : C) (c : k) :
    qdim k X = c ↔ c • 𝟙 (𝟙_ C) = dim X := by
  constructor
  · rintro rfl
    have h := algebraMap_scalar k (dim X)
    rwa [Algebra.algebraMap_eq_smul_one] at h
  · intro h
    refine scalar_eq_of_algebraMap_eq k (dim X) c ?_
    rw [Algebra.algebraMap_eq_smul_one]
    exact h

section Properties

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- Characterisation: the loop labelled by the unit object is the empty diagram, `dim 𝟙 = 𝟙`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem dim_tensorUnit : dim (𝟙_ C) = 𝟙 (𝟙_ C) := by
  rw [dim_eq_loop, twist_tensorUnit, id_whiskerRight, Category.id_comp, braiding_tensorUnit_left,
    Category.assoc]
  exact tensorUnit_loop _

/-- Characterisation: `d_𝟙 = 1`, the value of the empty link.
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_tensorUnit (k : Type) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] : qdim k (𝟙_ C) = 1 :=
  (qdim_eq_iff k _ 1).2 (by rw [one_smul, dim_tensorUnit])

/-- Characterisation: the loop `dim X` may be closed along any exact pairing `(X, Y)`, not only
along the chosen dual `Xᘁ`: `dim X = ε ∘ c_{X,Y} ∘ (θ_X ⊗ id_Y) ∘ η`. The value does not depend
on the choice of duals.
Catalogue: qt-def-quantum-dimension-2. -/
theorem dim_eq_loop_of_pairing (X Y : C) [ExactPairing X Y] :
    dim X = η_ X Y ≫ (BalancedCategory.twist X).hom ▷ Y ≫ (β_ X Y).hom ≫ ε_ X Y := by
  have hη := @coevaluation_comp_rightAdjointMate C _ _ X X ⟨Y⟩ (RightRigidCategory.rightDual X)
    (𝟙 X)
  have hε := @rightAdjointMate_comp_evaluation C _ _ X X ⟨Y⟩ (RightRigidCategory.rightDual X)
    (𝟙 X)
  simp only [MonoidalCategory.whiskerLeft_id, id_whiskerRight, Category.id_comp,
    Category.comp_id] at hη hε
  rw [dim_eq_loop, ← hη, ← hε, Category.assoc, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc]

/-- Characterisation: the loops of `X*` and of `X` agree, `dim X* = dim X`. The loop of `X*` is
closed along the pairing of `X*` with `X` given by the braiding; the ribbon condition
`θ_{X*} = (θ_X)*` then moves the twist to the strand `X`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem dim_rightDual (X : C) : dim Xᘁ = dim X := by
  have h := @dim_eq_loop_of_pairing C _ _ _ _ _ Xᘁ X (BraidedCategory.exactPairing_swap X Xᘁ)
  have hη : @ExactPairing.coevaluation C _ _ Xᘁ X (BraidedCategory.exactPairing_swap X Xᘁ) =
      η_ X Xᘁ ≫ (β_ Xᘁ X).inv := rfl
  have hε : @ExactPairing.evaluation C _ _ Xᘁ X (BraidedCategory.exactPairing_swap X Xᘁ) =
      (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := rfl
  rw [h, hη, hε, Category.assoc, BraidedCategory.braiding_naturality_left_assoc,
    Iso.inv_hom_id_assoc, RibbonCategory.twist_rightDual,
    coevaluation_comp_rightAdjointMate_assoc, dim_eq_loop]

/-- Characterisation: `d_{X*} = d_X`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_rightDual (k : Type) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] (X : C) : qdim k Xᘁ = qdim k X := by
  rw [qdim, qdim, dim_rightDual]

/-- Characterisation: the loop of a tensor product is the composite of the loops,
`dim (X ⊗ Y) = dim X ≫ dim Y`. The loop of `X ⊗ Y` is closed along the pairing with `Y* ⊗ X*`; the
balance equation turns its twist into the two twists and a double braiding, which unlinks the
loop of `Y` nested in the loop of `X`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem dim_tensor (X Y : C) : dim (X ⊗ Y) = dim X ≫ dim Y := by
  have hθ : (β_ X Y).hom ≫ (β_ Y X).hom ≫
        ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) =
      ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom := by
    simp only [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  rw [dim_eq_loop_of_pairing (X ⊗ Y) (Yᘁ ⊗ Xᘁ), BalancedCategory.twist_tensor, hθ,
    comp_whiskerRight_assoc, doubleBraiding_braiding_tensor_evaluation,
    ExactPairing.tensor_coevaluation, MonoidalCategory.tensorHom_def,
    tensorUnit_end_comm (dim X) (dim Y)]
  calc
    _ = η_ X Xᘁ ⊗≫ (X ◁ η_ Y Yᘁ ≫ (BalancedCategory.twist X).hom ▷ (Y ⊗ Yᘁ)) ▷ Xᘁ ⊗≫
          (X ◁ ((BalancedCategory.twist Y).hom ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ)) ▷ Xᘁ ⊗≫
          ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      monoidal
    _ = η_ X Xᘁ ⊗≫ ((BalancedCategory.twist X).hom ▷ 𝟙_ C ≫ X ◁ η_ Y Yᘁ) ▷ Xᘁ ⊗≫
          (X ◁ ((BalancedCategory.twist Y).hom ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ)) ▷ Xᘁ ⊗≫
          ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      rw [whisker_exchange]
    _ = η_ X Xᘁ ⊗≫ ((BalancedCategory.twist X).hom ▷ 𝟙_ C) ▷ Xᘁ ⊗≫
          (X ◁ (η_ Y Yᘁ ≫ (BalancedCategory.twist Y).hom ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫
            ε_ Y Yᘁ)) ▷ Xᘁ ⊗≫ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      monoidal
    _ = η_ X Xᘁ ⊗≫ ((BalancedCategory.twist X).hom ▷ 𝟙_ C) ▷ Xᘁ ⊗≫
          ((ρ_ X).hom ≫ (λ_ X).inv ≫ dim Y ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv) ▷ Xᘁ ⊗≫
          ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      rw [← dim_eq_loop, whiskerLeft_tensorUnit_end]
    _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ (η_ X Xᘁ ≫ (BalancedCategory.twist X).hom ▷ Xᘁ) ≫
            dim Y ▷ (X ⊗ Xᘁ)) ⊗≫ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      monoidal
    _ = 𝟙 _ ⊗≫ (dim Y ▷ 𝟙_ C ≫
            𝟙_ C ◁ (η_ X Xᘁ ≫ (BalancedCategory.twist X).hom ▷ Xᘁ)) ⊗≫
          ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ) := by
      rw [whisker_exchange]
    _ = dim Y ≫ η_ X Xᘁ ≫ (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
      monoidal
    _ = _ := by rw [← dim_eq_loop]

/-- Characterisation: the quantum dimension is multiplicative, `d_{X ⊗ Y} = d_X d_Y`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_tensor (k : Type) [Field k] [Preadditive C] [Linear k C]
    [IsAbsolutelySimple k (𝟙_ C)] (X Y : C) : qdim k (X ⊗ Y) = qdim k X * qdim k Y := by
  rw [qdim_eq_iff, dim_tensor, ← (qdim_eq_iff k X _).1 rfl, ← (qdim_eq_iff k Y _).1 rfl,
    Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul]

end Properties

/-- The primitive cube root of unity `ζ = e^{2πi/3}`. -/
noncomputable def ζ₃ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (3 : ℕ))

theorem ζ₃_pow_three : ζ₃ ^ 3 = 1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).pow_eq_one

theorem ζ₃_ne_one : ζ₃ ≠ 1 := (Complex.isPrimitiveRoot_exp 3 (by norm_num)).ne_one (by norm_num)

theorem ζ₃_ne_zero : ζ₃ ≠ 0 := fun h => by
  have h3 := ζ₃_pow_three
  rw [h] at h3
  norm_num at h3

theorem ζ₃_pow_eq {n m : ℕ} (h : n % 3 = m % 3) : ζ₃ ^ n = ζ₃ ^ m := by
  rw [pow_eq_pow_mod n ζ₃_pow_three, pow_eq_pow_mod m ζ₃_pow_three, h]

theorem val_add_mul : ∀ x y z : ZMod 3,
    ((x + y).val * z.val) % 3 = (x.val * z.val + y.val * z.val) % 3 := by decide
theorem val_mul_add : ∀ x y z : ZMod 3,
    (x.val * (y + z).val) % 3 = (x.val * y.val + x.val * z.val) % 3 := by decide
theorem val_add_sq : ∀ x y : ZMod 3, ((x + y).val * (x + y).val) % 3 =
    (x.val * y.val + (y.val * x.val + (x.val * x.val + y.val * y.val))) % 3 := by decide
theorem val_neg_sq : ∀ x : ZMod 3, ((-x).val * (-x).val) % 3 = (x.val * x.val) % 3 := by decide
theorem val_sq_add_mul_neg : ∀ x : ZMod 3, (x.val * x.val + x.val * (-x).val) % 3 = 0 % 3 := by
  decide

/-- The braiding `c_{a,c} = ζ ^ (a c)` on `ℤ/3`-graded lines, `ζ = e^{2πi/3}`. -/
noncomputable instance braided3 : BraidedCategory (Ln (ZMod 3)) :=
  braided (fun x y => ζ₃ ^ (x.val * y.val)) (fun _ _ => pow_ne_zero _ ζ₃_ne_zero)
    (fun x y z => by rw [← pow_add]; exact ζ₃_pow_eq (val_add_mul x y z))
    (fun x y z => by rw [← pow_add]; exact ζ₃_pow_eq (val_mul_add x y z))

@[simp] theorem v_braiding3 (X Y : Ln (ZMod 3)) :
    v (β_ X Y).hom = ζ₃ ^ (X.as.val * Y.as.val) := rfl

/-- The twist `θ_a = ζ ^ (a a)` on `ℤ/3`-graded lines. -/
noncomputable def tw3 (X : Ln (ZMod 3)) : X ≅ X :=
  ⟨ofEq rfl (ζ₃ ^ (X.as.val * X.as.val)), ofEq rfl (ζ₃ ^ (X.as.val * X.as.val))⁻¹,
    hom_ext (mul_inv_cancel₀ (pow_ne_zero _ ζ₃_ne_zero)),
    hom_ext (inv_mul_cancel₀ (pow_ne_zero _ ζ₃_ne_zero))⟩

/-- Inhabitant: the pointed modular category of `ℤ/3`. Its simple objects are the three lines of
degree `0, 1, 2`; the braiding is `c_{a,c} = ζ ^ (a c)` with `ζ = e^{2πi/3}`, and the twist is
the quadratic form `θ_a = ζ ^ (a a)` (EGNO Remark 8.10.4), so `θ_1 = θ_2 = ζ`. It is modular: the
matrix of the Hopf link values `d_a d_c ζ ^ (2 a c)` is invertible
(`sMatrix_pointedThree_det_ne_zero`). -/
noncomputable instance ribbon3 : RibbonCategory (Ln (ZMod 3)) where
  twist := tw3
  twist_naturality f := hom_ext (by
    rcases deg_cases f with h | h
    · subst h; exact mul_comm _ _
    · simp [h])
  twist_tensor X Y := hom_ext (by
    show ζ₃ ^ ((X.as + Y.as).val * (X.as + Y.as).val) =
      ζ₃ ^ (X.as.val * Y.as.val) * (ζ₃ ^ (Y.as.val * X.as.val) *
        (ζ₃ ^ (X.as.val * X.as.val) * ζ₃ ^ (Y.as.val * Y.as.val)))
    rw [← pow_add, ← pow_add, ← pow_add]
    exact ζ₃_pow_eq (val_add_sq _ _))
  twist_rightDual X := hom_ext (by
    rw [v_rightAdjointMate]
    show ζ₃ ^ ((-X.as).val * (-X.as).val) = ζ₃ ^ (X.as.val * X.as.val)
    exact ζ₃_pow_eq (val_neg_sq _))

@[simp] theorem v_twist3 (X : Ln (ZMod 3)) :
    v (BalancedCategory.twist X).hom = ζ₃ ^ (X.as.val * X.as.val) := rfl

/-- Value: every simple object of the pointed modular category of `ℤ/3` has quantum dimension
`1`, although its twist is not the identity (`twist_pointedThree`).
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_pointedThree (X : Ln (ZMod 3)) : qdim ℂ X = 1 := by
  rw [qdim, scalar_eq, dim_eq_loop]
  simp only [v_comp, v_whiskerRight, v_coev_right, v_ev_right, v_braiding3, v_twist3,
    rightDual_as, one_mul, mul_one]
  rw [← pow_add, ζ₃_pow_eq (val_sq_add_mul_neg X.as), pow_zero]

/-- Value: `d_a = 1` for each label `a` of the pointed modular category of `ℤ/3`, the chosen
representative of an isomorphism class of simple objects (Rowell–Wang's `Π_C`).
Catalogue: qt-not-quantum-dimension-2. -/
theorem qdim_label_pointedThree (a : SimpleClass (Ln (ZMod 3))) : qdim ℂ a.1.out = 1 :=
  qdim_pointedThree _

/-- Value: the pointed modular category of `ℤ/3` has three labels and global dimension
`∑ d_a² = 3`.
Catalogue: qt-not-quantum-dimension-2. -/
theorem sum_qdim_sq_pointedThree :
    ∑ᶠ a : SimpleClass (Ln (ZMod 3)), qdim ℂ a.1.out ^ 2 = 3 := by
  rw [← finsum_comp_equiv (simpleClassEquiv (G := ZMod 3))]
  simp only [qdim_pointedThree, one_pow]
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ZMod.card]
  norm_num

/-- The twist of the pointed modular category of `ℤ/3` is `θ_1 = θ_2 = ζ`. -/
theorem twist_pointedThree :
    v (BalancedCategory.twist (⟨1⟩ : Ln (ZMod 3))).hom = ζ₃ ∧
      v (BalancedCategory.twist (⟨2⟩ : Ln (ZMod 3))).hom = ζ₃ :=
  ⟨(ζ₃_pow_eq (m := 1) (by decide)).trans (pow_one _),
    (ζ₃_pow_eq (m := 1) (by decide)).trans (pow_one _)⟩

/-- That twist is not the identity. -/
theorem twist_pointedThree_ne_id :
    (BalancedCategory.twist (⟨1⟩ : Ln (ZMod 3))).hom ≠ 𝟙 _ := fun h => by
  have h' := congrArg v h
  rw [twist_pointedThree.1, v_id] at h'
  exact ζ₃_ne_one h'

/-- The scalar of the double braiding `c_{Y,X} ∘ c_{X,Y}` is `ζ ^ (2 a c)`. -/
theorem doubleBraiding_pointedThree (X Y : Ln (ZMod 3)) :
    v ((β_ X Y).hom ≫ (β_ Y X).hom) = ζ₃ ^ (2 * (X.as.val * Y.as.val)) := by
  rw [v_comp, v_braiding3, v_braiding3, ← pow_add, two_mul, mul_comm Y.as.val]

/-- The pointed category of `ℤ/3` is modular. The matrix of Hopf link values
`s̃_{a,c} = d_a d_c ζ ^ (2 a c)` (for invertible objects the Hopf link is the double braiding
times the two loops) has the determinant `3 ζ (1 - ζ) ≠ 0`, so the S-matrix is invertible.
Catalogue: qt-def-quantum-dimension-2. -/
theorem sMatrix_pointedThree_det_ne_zero :
    (Matrix.of fun x y : ZMod 3 => qdim ℂ (Ln.mk x) * qdim ℂ (Ln.mk y) *
      v ((β_ (Ln.mk x) (Ln.mk y)).hom ≫ (β_ (Ln.mk y) (Ln.mk x)).hom)).det ≠ 0 := by
  have hdet : (Matrix.of fun x y : ZMod 3 => qdim ℂ (Ln.mk x) * qdim ℂ (Ln.mk y) *
      v ((β_ (Ln.mk x) (Ln.mk y)).hom ≫ (β_ (Ln.mk y) (Ln.mk x)).hom)).det =
        3 * ζ₃ * (1 - ζ₃) := by
    refine (Matrix.det_fin_three (A := (Matrix.of fun x y : ZMod 3 =>
      qdim ℂ (Ln.mk x) * qdim ℂ (Ln.mk y) *
        v ((β_ (Ln.mk x) (Ln.mk y)).hom ≫ (β_ (Ln.mk y) (Ln.mk x)).hom)))).trans ?_
    simp only [qdim_pointedThree, one_mul, doubleBraiding_pointedThree]
    show ζ₃ ^ (2 * (0 * 0)) * ζ₃ ^ (2 * (1 * 1)) * ζ₃ ^ (2 * (2 * 2)) -
      ζ₃ ^ (2 * (0 * 0)) * ζ₃ ^ (2 * (1 * 2)) * ζ₃ ^ (2 * (2 * 1)) -
      ζ₃ ^ (2 * (0 * 1)) * ζ₃ ^ (2 * (1 * 0)) * ζ₃ ^ (2 * (2 * 2)) +
      ζ₃ ^ (2 * (0 * 1)) * ζ₃ ^ (2 * (1 * 2)) * ζ₃ ^ (2 * (2 * 0)) +
      ζ₃ ^ (2 * (0 * 2)) * ζ₃ ^ (2 * (1 * 0)) * ζ₃ ^ (2 * (2 * 1)) -
      ζ₃ ^ (2 * (0 * 2)) * ζ₃ ^ (2 * (1 * 1)) * ζ₃ ^ (2 * (2 * 0)) = 3 * ζ₃ * (1 - ζ₃)
    linear_combination (ζ₃ ^ 7 - 2 * ζ₃ ^ 5 + ζ₃ ^ 4 - 2 * ζ₃ ^ 2 + 3 * ζ₃) * ζ₃_pow_three
  rw [hdet]
  exact mul_ne_zero (mul_ne_zero (by norm_num) ζ₃_ne_zero) (sub_ne_zero.2 (Ne.symm ζ₃_ne_one))

/-- Non-example: the loop of the line of degree `1` closed by the crossing alone, with no twist
(the unknot with one kink), has the value `ζ² = θ_1⁻¹`; it is not the loop `dim`, whose value
is `1`: the quantum dimension is the invariant of the zero-framed unknot.
Catalogue: qt-def-quantum-dimension-2. -/
theorem kinkedLoop_pointedThree :
    v (η_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ ≫
        (β_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ).hom ≫
          ε_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ) = ζ₃ ^ 2 ∧
      η_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ ≫
        (β_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ).hom ≫
          ε_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ ≠ dim (⟨1⟩ : Ln (ZMod 3)) := by
  have hv : v (η_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ ≫
      (β_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ).hom ≫
        ε_ (⟨1⟩ : Ln (ZMod 3)) (⟨1⟩ : Ln (ZMod 3))ᘁ) = ζ₃ ^ 2 := by
    simp only [v_comp, v_coev_right, v_ev_right, v_braiding3, rightDual_as, one_mul, mul_one]
    exact ζ₃_pow_eq (by decide)
  refine ⟨hv, fun h => ?_⟩
  have h1 := congrArg v h
  rw [hv, ← scalar_eq, ← qdim, qdim_pointedThree] at h1
  have h3 := ζ₃_pow_three
  rw [pow_succ, h1, one_mul] at h3
  exact ζ₃_ne_one h3

/-- The unit object of the finite-dimensional complex vector spaces, the line `ℂ`, is
absolutely simple. -/
instance absolutelySimpleVec : IsAbsolutelySimple ℂ (𝟙_ (FGModuleCat ℂ)) where
  toSimple := TensorCat.fgModuleCat_simple_field (k := ℂ)
  surjective_algebraMap f := ⟨f.hom.hom (1 : ℂ), by
    rw [Algebra.algebraMap_eq_smul_one]
    apply FGModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact TensorCat.fgModuleCat_smul_id_unit_apply_one ℂ _⟩

/-- Inhabitant: the finite-dimensional complex vector spaces, braided by the flip
`v ⊗ w ↦ w ⊗ v`, with the identity twist (a symmetric ribbon category whose objects need not be
invertible). -/
noncomputable instance ribbonVec : RibbonCategory (FGModuleCat ℂ) where
  twist X := Iso.refl X
  twist_naturality f := by simp
  twist_tensor X Y := by simp
  twist_rightDual X := by simp [rightAdjointMate_id]

/-- Value: in the finite-dimensional vector spaces with the identity twist the quantum dimension
of `V` is its dimension, the trace of `id_V`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_vec (V : FGModuleCat ℂ) : qdim ℂ V = Module.finrank ℂ V := by
  rw [qdim_eq_iff, dim_eq_loop]
  have h := TensorCat.fgModuleCat_loop_braiding ℂ V (𝟙 V)
  rw [id_whiskerRight, Category.id_comp] at h
  show _ = η_ V Vᘁ ≫ (𝟙 V) ▷ Vᘁ ≫ (β_ V Vᘁ).hom ≫ ε_ V Vᘁ
  rw [id_whiskerRight, Category.id_comp, h]
  congr 1
  simp

/-- Value: the plane `ℂ²`, an object that is not invertible, has quantum dimension `2`.
Catalogue: qt-def-quantum-dimension-2. -/
theorem qdim_vec_plane : qdim ℂ (FGModuleCat.of ℂ (Fin 2 → ℂ)) = 2 := by
  rw [qdim_vec]
  simp

section Pivotal

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- The pairing of the canonical pivotal morphism `δ_X : X ⟶ X**` with `X*` is the braided
evaluation twisted by `θ_X`: `ev_{X*} ∘ (δ_X ⊗ 1) = ev_X ∘ c_{X,X*} ∘ (θ_X ⊗ 1)`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5) (auxiliary; used for the clauses).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_whiskerRight_evaluation (X : C) :
    canonicalPivotal X ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ =
      (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
  have h := (tensorRightHomEquiv X Xᘁ (Xᘁ)ᘁ (𝟙_ C)).left_inv ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ)
  simp only [tensorRightHomEquiv] at h
  conv_rhs => rw [← h]
  simp only [canonicalPivotal, comp_whiskerRight, Category.assoc]
  monoidal

/-- The canonical pivotal morphism `δ_X` is the twist `θ_X` followed by the comparison
isomorphism `X ≅ X**` of two right duals of `X*`: `X`, paired with `X*` by the braided
evaluation `ev_X ∘ c_{X,X*}`, and the chosen double dual `X**`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5) (auxiliary; `δ_V` an isomorphism).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_eq_twist_rightDualIso (X : C) :
    canonicalPivotal X = (BalancedCategory.twist X).hom ≫
      (rightDualIso (BraidedCategory.exactPairing_swap X Xᘁ) HasRightDual.exact).hom := by
  simp only [canonicalPivotal, rightDualIso, rightAdjointMate, id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [← comp_whiskerRight_assoc]
  rfl

/-- `δ_{X*} ≫ (δ_X)* = 𝟙`: one half of Kirillov–Ostrik's `δ_{V*} = (δ_V*)⁻¹`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_rightDual_comp_rightAdjointMate (X : C) :
    canonicalPivotal Xᘁ ≫ (canonicalPivotal X)ᘁ = 𝟙 Xᘁ := by
  have hunit : (BalancedCategory.twist (𝟙_ C)).hom = 𝟙 _ := twist_tensorUnit
  apply whiskerRight_evaluation_injective (Y := X) (Y' := Xᘁ)
  rw [comp_whiskerRight, Category.assoc, rightAdjointMate_comp_evaluation,
    ← whisker_exchange_assoc, canonicalPivotal_whiskerRight_evaluation, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right_assoc, canonicalPivotal_whiskerRight_evaluation,
    ← BraidedCategory.braiding_naturality_right_assoc, ← tensorHom_def_assoc,
    BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality_assoc,
    id_whiskerRight, Category.id_comp]
  have n := BalancedCategory.twist_naturality (ε_ X Xᘁ)
  rw [hunit, Category.comp_id, BalancedCategory.twist_tensor] at n
  simp only [Category.assoc] at n
  exact n.symm

/-- `(δ_X)* ≫ δ_{X*} = 𝟙`: the other half of Kirillov–Ostrik's `δ_{V*} = (δ_V*)⁻¹`.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5) (one composite only).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem rightAdjointMate_comp_canonicalPivotal_rightDual (X : C) :
    (canonicalPivotal X)ᘁ ≫ canonicalPivotal Xᘁ = 𝟙 ((Xᘁ)ᘁ)ᘁ := by
  have := canonicalPivotal_isIso X
  have hr : (canonicalPivotal X)ᘁ ≫ (inv (canonicalPivotal X))ᘁ = 𝟙 _ := by
    rw [← comp_rightAdjointMate, IsIso.inv_hom_id, rightAdjointMate_id]
  calc (canonicalPivotal X)ᘁ ≫ canonicalPivotal Xᘁ
      = (canonicalPivotal X)ᘁ ≫ canonicalPivotal Xᘁ ≫ (canonicalPivotal X)ᘁ ≫
          (inv (canonicalPivotal X))ᘁ := by rw [hr, Category.comp_id]
    _ = (canonicalPivotal X)ᘁ ≫ (inv (canonicalPivotal X))ᘁ := by
          rw [reassoc_of% (canonicalPivotal_rightDual_comp_rightAdjointMate X)]
    _ = 𝟙 _ := hr

/-- Kirillov–Ostrik's third condition `δ_{V*} = (δ_V*)⁻¹` of (1.5), for the canonical pivotal
structure: `δ_{X*} : X* ⟶ X***` and the mate `(δ_X)* : X*** ⟶ X*` are mutually inverse.
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_rightDual (X : C) :
    canonicalPivotal Xᘁ ≫ (canonicalPivotal X)ᘁ = 𝟙 Xᘁ ∧
      (canonicalPivotal X)ᘁ ≫ canonicalPivotal Xᘁ = 𝟙 ((Xᘁ)ᘁ)ᘁ :=
  ⟨canonicalPivotal_rightDual_comp_rightAdjointMate X,
    rightAdjointMate_comp_canonicalPivotal_rightDual X⟩

/-- Kirillov–Ostrik's second condition `δ_𝟙 = id` of (1.5), for the canonical pivotal structure,
the double dual `𝟙**` identified with `𝟙` canonically: with `e : 𝟙* ≅ 𝟙` the comparison of the
rigid structure's right dual of `𝟙` with `𝟙` itself (the self-pairing by unitors),
`δ_𝟙 = e⁻¹ ≫ e*`, the comparison `𝟙 ≅ 𝟙* ≅ 𝟙**`. The duals are those of the rigid structure
throughout (written out: Mathlib's instance `hasRightDualUnit` would read `(𝟙_ C)ᘁ` as `𝟙_ C`).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_unit :
    canonicalPivotal (𝟙_ C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).inv ≫
        @rightAdjointMate C _ _ _ _ (RightRigidCategory.rightDual _)
          (RightRigidCategory.rightDual _)
          (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
  have hunit : (BalancedCategory.twist (𝟙_ C)).hom = 𝟙 _ := twist_tensorUnit
  have h0 := @rightAdjointMate_comp_evaluation C _ _ (𝟙_ C) (𝟙_ C) ⟨𝟙_ C⟩
    (RightRigidCategory.rightDual (𝟙_ C)) (𝟙 _)
  simp only [MonoidalCategory.whiskerLeft_id, Category.id_comp] at h0
  have he : @ExactPairing.evaluation C _ _ (𝟙_ C) _ (RightRigidCategory.rightDual (𝟙_ C)).exact =
      (ρ_ _).hom ≫
        (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).hom := by
    rw [← rightUnitor_naturality]
    exact h0.symm
  apply @whiskerRight_evaluation_injective C _ _ _ _ _
    (RightRigidCategory.rightDual (@HasRightDual.rightDual C _ _ (𝟙_ C)
      (RightRigidCategory.rightDual _))).exact
  rw [canonicalPivotal_whiskerRight_evaluation, hunit, id_whiskerRight, Category.id_comp,
    braiding_tensorUnit_left, comp_whiskerRight]
  simp only [Category.assoc]
  rw [@rightAdjointMate_comp_evaluation C _ _ _ _ (RightRigidCategory.rightDual _)
      (RightRigidCategory.rightDual _),
    he, ← whisker_exchange_assoc, rightUnitor_naturality_assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id, ← unitors_equal, leftUnitor_naturality]

/-- Kirillov–Ostrik's first condition `δ_{V⊗W} = δ_V ⊗ δ_W` of (1.5), for the canonical pivotal
structure, up to the double-dual comparison `X** ⊗ Y** ≅ (Y* ⊗ X*)* ≅ (X ⊗ Y)**` built from the
canonical identification `(X ⊗ Y)* ≅ Y* ⊗ X*` (Mathlib's `rightDualTensorIso`).
See more: Kirillov–Ostrik, On a q-analogue of the McKay correspondence and the ADE classification
of sl₂ conformal field theories, §1, p. 13, equation (1.5).
Catalogue: qt-def-ribbon-balanced-structure-on-a-braided-tensor-category. -/
theorem canonicalPivotal_tensor (X Y : C) :
    canonicalPivotal (X ⊗ Y) = (canonicalPivotal X ⊗ₘ canonicalPivotal Y) ≫
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ := by
  have e1 : (rightDualTensorIso X Y).hom ▷ (X ⊗ Y) ≫ ε_ (X ⊗ Y) (Yᘁ ⊗ Xᘁ) =
      ε_ (X ⊗ Y) (X ⊗ Y)ᘁ :=
    rightDualIso_hom_whiskerRight_evaluation _ _
  have e2 : (rightDualTensorIso Yᘁ Xᘁ).inv ▷ (Yᘁ ⊗ Xᘁ) ≫ ε_ (Yᘁ ⊗ Xᘁ) (Yᘁ ⊗ Xᘁ)ᘁ =
      ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) :=
    rightDualIso_hom_whiskerRight_evaluation _ _
  have hθ : (β_ X Y).hom ≫ (β_ Y X).hom ≫
        ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) =
      ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) ≫
        (β_ X Y).hom ≫ (β_ Y X).hom := by
    simp only [BraidedCategory.braiding_naturality_assoc, BraidedCategory.braiding_naturality]
  have hR : (canonicalPivotal X ⊗ₘ canonicalPivotal Y) ▷ (Yᘁ ⊗ Xᘁ) ≫
        ε_ (Yᘁ ⊗ Xᘁ) ((Xᘁ)ᘁ ⊗ (Yᘁ)ᘁ) =
      ((BalancedCategory.twist X).hom ⊗ₘ (BalancedCategory.twist Y).hom) ▷ (Yᘁ ⊗ Xᘁ) ≫
        (𝟙 _ ⊗≫ X ◁ ((β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) ▷ Xᘁ ⊗≫ ((β_ X Xᘁ).hom ≫ ε_ X Xᘁ)) := by
    calc
      _ = 𝟙 _ ⊗≫ canonicalPivotal X ▷ (Y ⊗ (Yᘁ ⊗ Xᘁ)) ≫
            (Xᘁ)ᘁ ◁ (𝟙 (Y ⊗ (Yᘁ ⊗ Xᘁ)) ⊗≫
              (canonicalPivotal Y ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ Xᘁ ⊗≫ 𝟙 Xᘁ) ≫
            ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [ExactPairing.tensor_evaluation, MonoidalCategory.tensorHom_def]
        monoidal
      _ = 𝟙 _ ⊗≫ X ◁ (𝟙 (Y ⊗ (Yᘁ ⊗ Xᘁ)) ⊗≫
              (canonicalPivotal Y ▷ Yᘁ ≫ ε_ Yᘁ (Yᘁ)ᘁ) ▷ Xᘁ ⊗≫ 𝟙 Xᘁ) ≫
            canonicalPivotal X ▷ Xᘁ ≫ ε_ Xᘁ (Xᘁ)ᘁ := by
        rw [← whisker_exchange_assoc]
      _ = 𝟙 _ ⊗≫ X ◁ (𝟙 (Y ⊗ (Yᘁ ⊗ Xᘁ)) ⊗≫
              ((BalancedCategory.twist Y).hom ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 Xᘁ) ≫
            (BalancedCategory.twist X).hom ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
        rw [canonicalPivotal_whiskerRight_evaluation, canonicalPivotal_whiskerRight_evaluation]
      _ = 𝟙 _ ⊗≫ (BalancedCategory.twist X).hom ▷ (Y ⊗ (Yᘁ ⊗ Xᘁ)) ≫ X ◁ (𝟙 (Y ⊗ (Yᘁ ⊗ Xᘁ)) ⊗≫
              ((BalancedCategory.twist Y).hom ▷ Yᘁ ≫ (β_ Y Yᘁ).hom ≫ ε_ Y Yᘁ) ▷ Xᘁ ⊗≫ 𝟙 Xᘁ) ≫
            (β_ X Xᘁ).hom ≫ ε_ X Xᘁ := by
        rw [whisker_exchange_assoc]
      _ = _ := by
        rw [MonoidalCategory.tensorHom_def]
        monoidal
  apply whiskerRight_evaluation_injective (Y := (X ⊗ Y)ᘁ)
  rw [canonicalPivotal_whiskerRight_evaluation, ← e1, comp_whiskerRight, comp_whiskerRight]
  simp only [Category.assoc]
  rw [rightAdjointMate_comp_evaluation, ← BraidedCategory.braiding_naturality_right_assoc]
  simp only [← whisker_exchange_assoc]
  rw [cancel_epi, e2, hR, BalancedCategory.twist_tensor, hθ, comp_whiskerRight_assoc,
    doubleBraiding_braiding_tensor_evaluation]

/-- The canonical pivotal morphism `a_X = θ_X ≫ u_X` is also `θ_X⁻¹ ≫ ũ_X`, where
`ũ_X : X ⟶ X**` is the Reidemeister-I curl of the opposite crossing: built like the Drinfeld
morphism `u_X`, with the inverse braiding `c_{X*,X}⁻¹` in place of `c_{X,X*}`. This is BDSV's
printed form, the loop composed with the inverse twist. The proof uses naturality of the twist
at the evaluation, `θ_𝟙 = 𝟙`, the balance equation on `X* ⊗ X` and the ribbon condition
`θ_{X*} = (θ_X)*`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, §4, unnumbered (end of section, p. 31).
Catalogue: qt-con-canonical-pivotal-structure-of-a-ribbon-category. -/
theorem canonicalPivotal_eq_invTwist_loop (X : C) :
    canonicalPivotal X = (BalancedCategory.twist X).inv ≫ (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫
      (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ (β_ Xᘁ X).inv ▷ (Xᘁ)ᘁ ≫ ε_ X Xᘁ ▷ (Xᘁ)ᘁ ≫ (λ_ (Xᘁ)ᘁ).hom := by
  have hunit : (BalancedCategory.twist (𝟙_ C)).hom = 𝟙 _ := twist_tensorUnit
  have hev : ((BalancedCategory.twist X).hom ≫ (BalancedCategory.twist X).hom) ▷ Xᘁ ≫
      (β_ X Xᘁ).hom ≫ ε_ X Xᘁ = (β_ Xᘁ X).inv ≫ ε_ X Xᘁ := by
    have n := BalancedCategory.twist_naturality (ε_ X Xᘁ)
    rw [hunit, Category.comp_id, BalancedCategory.twist_tensor, tensorHom_def', Category.assoc,
      Category.assoc, Category.assoc, twist_rightDual, rightAdjointMate_comp_evaluation,
      ← whiskerLeft_comp_assoc] at n
    rw [BraidedCategory.braiding_naturality_left_assoc, Iso.eq_inv_comp]
    exact n.symm
  have hslide : ∀ {Z : C} (h : (X ⊗ Xᘁ) ⊗ (Xᘁ)ᘁ ⟶ Z),
      (BalancedCategory.twist X).hom ≫ (BalancedCategory.twist X).hom ≫ (ρ_ X).inv ≫
        X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫ h =
      (ρ_ X).inv ≫ X ◁ η_ Xᘁ (Xᘁ)ᘁ ≫ (α_ X Xᘁ (Xᘁ)ᘁ).inv ≫
        (((BalancedCategory.twist X).hom ≫ (BalancedCategory.twist X).hom) ▷ Xᘁ) ▷ (Xᘁ)ᘁ ≫ h := by
    intro Z h
    rw [← Category.assoc (BalancedCategory.twist X).hom, rightUnitor_inv_naturality_assoc,
      ← whisker_exchange_assoc, associator_inv_naturality_left_assoc]
  rw [Iso.eq_inv_comp, canonicalPivotal, hslide, ← comp_whiskerRight_assoc,
    ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc, hev,
    comp_whiskerRight_assoc]

end Pivotal

end CategoryTheory.RibbonBalancedSanity
