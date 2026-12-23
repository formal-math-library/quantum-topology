/-
A family of exchanges on graded vector spaces with the first hexagon equation but not the
second, and a twist balanced and even for it.
-/
import Canon.Lemmas.TensorCat.UnitFactor.SimpleUnit
import Canon.Lemmas.TensorCat.VecG.GaussSum
import Canon.Lemmas.TensorCat.VecG.DegreeScalar
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.TwistedHexagon
import Canon.TensorCat.ModularCat
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Exchanges of graded vector spaces with one hexagon equation

On the group `(ℤ/2)³ × (ℤ/2)³` the form `B x y = a ⬝ b'`, for `x = (a, b)` and `y = (a', b')`,
gives an anomaly-free modular category of graded vector spaces. Let `q x = a₀ a₁ a₂` and
`d x y = a₁ a₂ a'₀ + a₂ a₀ a'₁ + a₀ a₁ a'₂`. Then `q (x + y) = q x + q y + d x y + d y x`, and
`d` is additive in `y` but not in `x`. Hence the exchanges with signs `(-1)^(B + d)` and the
twist with signs `(-1)^(B x x + q x)` satisfy the first hexagon equation, the balance equation,
the unit equation and the compatibility with duals, while the second hexagon equation fails.

* `HexagonWitness.category`, `HexagonWitness.isAnomalyFree_category`: the modular category.
* `HexagonWitness.exchange`, `HexagonWitness.evenTwist`: the exchanges and the twist.
* `HexagonWitness.exchange_hexagon`, `HexagonWitness.evenTwist_tensor`,
  `HexagonWitness.evenTwist_unit`, `HexagonWitness.comp_evenTwist_whiskerRight`: the equations
  that hold.
* `HexagonWitness.exists_not_exchange_hexagon'`: the one that fails.
-/

open CategoryTheory MonoidalCategory

namespace BordismPresentation

namespace HexagonWitness

open TensorCat groupCohomology

/-- The group of degrees `(ℤ/2)³ × (ℤ/2)³`. -/
abbrev Degree : Type := (Fin 3 → ZMod 2) × (Fin 3 → ZMod 2)

/-- The form `(a, b), (a', b') ↦ a ⬝ b'`. -/
def form (x y : Degree) : ZMod 2 := x.1 0 * y.2 0 + x.1 1 * y.2 1 + x.1 2 * y.2 2

/-- The cubic `(a, b) ↦ a₀ a₁ a₂`. -/
def cubic (x : Degree) : ZMod 2 := x.1 0 * x.1 1 * x.1 2

/-- The mixed monomials of the cubic which are linear in the second argument. -/
def defect (x y : Degree) : ZMod 2 :=
  x.1 1 * x.1 2 * y.1 0 + x.1 2 * x.1 0 * y.1 1 + x.1 0 * x.1 1 * y.1 2

theorem form_add_left (x y z : Degree) : form (x + y) z = form x z + form y z := by
  simp only [form, Prod.fst_add, Pi.add_apply]; ring

theorem form_add_right (x y z : Degree) : form x (y + z) = form x y + form x z := by
  simp only [form, Prod.snd_add, Pi.add_apply]; ring

theorem defect_add_right (x y z : Degree) : defect x (y + z) = defect x y + defect x z := by
  simp only [defect, Prod.fst_add, Pi.add_apply]; ring

theorem cubic_add (x y : Degree) :
    cubic (x + y) = cubic x + cubic y + defect x y + defect y x := by
  simp only [cubic, defect, Prod.fst_add, Pi.add_apply]; ring

theorem form_self_add_cubic_add (x y : Degree) :
    form (x + y) (x + y) + cubic (x + y) =
      (form x y + defect x y) + ((form y x + defect y x) +
        ((form x x + cubic x) + (form y y + cubic y))) := by
  rw [cubic_add, form_add_left, form_add_right, form_add_right]; ring

theorem eq_zero_of_form_add_eq_zero {x : Degree} (h : ∀ y, form x y + form y x = 0) : x = 0 := by
  have h1 (i : Fin 3) := h (Pi.single i 1, 0)
  have h2 (i : Fin 3) := h (0, Pi.single i 1)
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := h2 i
    fin_cases i <;> simpa [form] using this
  · have := h1 i
    fin_cases i <;> simpa [form] using this

theorem eq_of_add_eq_zero {x y : Degree} (h : x + y = 0) : y = x := by
  have h2 (a b : ZMod 2) : a + b = 0 → b = a := by revert a b; decide
  exact Prod.ext (funext fun i => h2 _ _ (congrFun (congrArg Prod.fst h) i))
    (funext fun i => h2 _ _ (congrFun (congrArg Prod.snd h) i))

/-- The abelian 3-cocycle of the form. -/
def cocycle : mulAbelianCocycles₃ (Multiplicative Degree) ℂˣ :=
  VecG.signCocycle ℂ form form_add_left form_add_right

/-- The graded vector spaces of the form. -/
abbrev Graded : Type 1 := VecG ℂ (mulAbelianCocycles₃.toCocycle cocycle)

theorem isModular_twist : IsModular ℂ (VecG.twist cocycle) := by
  refine (VecG.isModular_twist_iff _).2 fun g h => ?_
  refine Multiplicative.toAdd.injective (eq_zero_of_form_add_eq_zero fun y => ?_)
  have h1 := h (Multiplicative.ofAdd y)
  rw [cocycle, VecG.signCocycle_pairing, VecG.zsign_eq_one_iff _ two_ne_zero] at h1
  exact h1

/-- The modular category of the form. -/
noncomputable def category : ModularCat.{0, 0, 1} ℂ :=
  { carrier := Graded
    twist := VecG.twist cocycle
    isMultimodular := isModular_twist.isMultimodular ℂ }

/-- The twist takes real values, so the category is anomaly-free. -/
theorem isAnomalyFree_category : IsAnomalyFree ℂ category.twist := by
  have := isModular_twist.1.1
  have := IsFusion.simple_unit ℂ Graded
  change IsAnomalyFree ℂ (VecG.twist cocycle)
  rw [isAnomalyFree_iff_isModular_and_gaussSum_eq]
  refine ⟨isModular_twist, ?_⟩
  rw [VecG.gaussSum_twist, VecG.gaussSum_twist]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [cocycle, VecG.signCocycle_braid]
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) (form g.toAdd g.toAdd) with h | h <;>
    simp [h, VecG.zsign_zero, VecG.zsign_one]

/-- The sign `(-1)^(B + d)` of an exchange. -/
noncomputable def sign (g h : Multiplicative Degree) : ℂˣ :=
  VecG.zsign ℂ (form g.toAdd h.toAdd + defect g.toAdd h.toAdd)

theorem sign_mul_right (f g h : Multiplicative Degree) : sign f (g * h) = sign f g * sign f h := by
  simp only [sign, ← VecG.zsign_add, toAdd_mul]
  congr 1
  rw [form_add_right, defect_add_right]; ring

/-- The sign `(-1)^(B x x + q x)` of the twist. -/
noncomputable def evenSign (g : Multiplicative Degree) : ℂˣ :=
  VecG.zsign ℂ (form g.toAdd g.toAdd + cubic g.toAdd)

theorem evenSign_mul (g h : Multiplicative Degree) :
    evenSign (g * h) = sign g h * (sign h g * (evenSign g * evenSign h)) := by
  simp only [evenSign, sign, ← VecG.zsign_add, toAdd_mul, form_self_add_cubic_add]

theorem evenSign_eq_of_mul_eq_one {g h : Multiplicative Degree} (e : g * h = 1) :
    evenSign h = evenSign g := by
  have h1 : g.toAdd + h.toAdd = 0 := congrArg Multiplicative.toAdd e
  rw [evenSign, evenSign, eq_of_add_eq_zero h1]

/-- The exchange of two graded vector spaces with the signs `(-1)^(B + d)`. -/
noncomputable def exchange (X Y : Graded) : X ⊗ Y ≅ Y ⊗ X :=
  VecG.braidingIso sign X Y

theorem exchange_naturality {X₁ Y₁ X₂ Y₂ : Graded} (f : X₁ ⟶ Y₁) (g : X₂ ⟶ Y₂) :
    (f ⊗ₘ g) ≫ (exchange Y₁ Y₂).hom = (exchange X₁ X₂).hom ≫ (g ⊗ₘ f) :=
  VecG.braidingIso_naturality _ f g

/-- The exchanges satisfy the first hexagon equation. -/
theorem exchange_hexagon (X Y Z : Graded) :
    (α_ X Y Z).hom ≫ (exchange X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom =
      (exchange X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫ Y ◁ (exchange X Z).hom := by
  rw [exchange, exchange, exchange, VecG.braidingIso_hom sign X (Y ⊗ Z),
    VecG.braidingIso_hom sign X Y, VecG.braidingIso_hom sign X Z,
    VecG.associator_hom_eq X Y Z, VecG.associator_hom_eq Y Z X, VecG.associator_hom_eq Y X Z,
    VecG.mono_whiskerRight, VecG.whiskerLeft_mono, VecG.mono_comp_mono, VecG.mono_comp_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) fun ⟨⟨x, y⟩, z⟩ => ?_
  change (1 : ℂ) * ((sign (X.deg x) (Y.deg y * Z.deg z) : ℂ) * 1) =
    (sign (X.deg x) (Y.deg y) : ℂ) * (1 * (sign (X.deg x) (Z.deg z) : ℂ))
  rw [sign_mul_right, Units.val_mul]; ring

/-- The twist with the signs `(-1)^(B x x + q x)`. -/
noncomputable def evenTwist : 𝟭 Graded ≅ 𝟭 Graded :=
  NatIso.ofComponents
    (fun X => VecG.monoIso (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X)
      fun i => evenSign (X.deg i))
    fun f => (VecG.degreeScalar fun g => (evenSign g : ℂ)).naturality f

theorem evenTwist_app (X : Graded) :
    evenTwist.hom.app X = VecG.mono (Equiv.refl X.ι) (VecG.Obj.DegPreserving.refl X)
      (fun i => (evenSign (X.deg i) : ℂ)) := rfl

/-- The twist is balanced for the exchanges. -/
theorem evenTwist_tensor (X Y : Graded) :
    evenTwist.hom.app (X ⊗ Y) =
      (exchange X Y).hom ≫ (exchange Y X).hom ≫
        (evenTwist.hom.app X ⊗ₘ evenTwist.hom.app Y) := by
  rw [evenTwist_app, evenTwist_app, evenTwist_app, exchange, exchange, VecG.braidingIso_hom,
    VecG.braidingIso_hom, VecG.tensorHom_mono, VecG.mono_comp_mono, VecG.mono_comp_mono]
  refine VecG.mono_congr (fun _ => rfl) fun ⟨x, y⟩ => ?_
  change (evenSign (X.deg x * Y.deg y) : ℂ) = (sign (X.deg x) (Y.deg y) : ℂ) *
    ((sign (Y.deg y) (X.deg x) : ℂ) * ((evenSign (X.deg x) : ℂ) * (evenSign (Y.deg y) : ℂ)))
  simp only [evenSign_mul, Units.val_mul]

/-- The twist is trivial on the unit object. -/
theorem evenTwist_unit : evenTwist.hom.app (𝟙_ Graded) = 𝟙 (𝟙_ Graded) := by
  rw [evenTwist_app]
  refine (VecG.mono_refl_eq_id_iff _ _).2 fun _ => ?_
  change (evenSign 1 : ℂ) = 1
  simp [evenSign, form, cubic, VecG.zsign_zero]

/-- Out of the unit object the twist passes from one factor of a product to the other. -/
theorem comp_evenTwist_whiskerRight {X Y : Graded} (r : 𝟙_ Graded ⟶ X ⊗ Y) :
    r ≫ evenTwist.hom.app X ▷ Y = r ≫ X ◁ evenTwist.hom.app Y := by
  rw [evenTwist_app, evenTwist_app, VecG.mono_whiskerRight, VecG.whiskerLeft_mono]
  refine VecG.hom_ext fun i p => ?_
  obtain ⟨x, y⟩ := p
  rw [VecG.mat_comp_mono, VecG.mat_comp_mono]
  change VecG.mat r i (x, y) * (evenSign (X.deg x) : ℂ) =
    VecG.mat r i (x, y) * (evenSign (Y.deg y) : ℂ)
  by_cases h : X.deg x * Y.deg y = 1
  · rw [evenSign_eq_of_mul_eq_one h]
  · rw [VecG.mat_eq_zero r (Ne.symm h)]; ring

/-- The exchanges fail the second hexagon equation. -/
theorem exists_not_exchange_hexagon' :
    ∃ X Y Z : Graded, (α_ X Y Z).inv ≫ (exchange (X ⊗ Y) Z).hom ≫ (α_ Z X Y).inv ≠
      X ◁ (exchange Y Z).hom ≫ (α_ X Z Y).inv ≫ (exchange X Z).hom ▷ Y := by
  let δ (i : Fin 3) : Graded :=
    VecG.single ℂ _ (Multiplicative.ofAdd ((Pi.single i 1, 0) : Degree))
  refine ⟨δ 1, δ 2, δ 0, fun h => ?_⟩
  rw [exchange, exchange, exchange, VecG.braidingIso_hom sign (δ 1 ⊗ δ 2) (δ 0),
    VecG.braidingIso_hom sign (δ 2) (δ 0), VecG.braidingIso_hom sign (δ 1) (δ 0),
    VecG.associator_inv_eq (δ 1) (δ 2) (δ 0), VecG.associator_inv_eq (δ 0) (δ 1) (δ 2),
    VecG.associator_inv_eq (δ 1) (δ 0) (δ 2), VecG.mono_whiskerRight, VecG.whiskerLeft_mono,
    VecG.mono_comp_mono, VecG.mono_comp_mono, VecG.mono_comp_mono, VecG.mono_comp_mono] at h
  have h1 := (VecG.mono_eq_mono_iff (fun _ => rfl) _ _).1 h
    (PUnit.unit, (PUnit.unit, PUnit.unit))
  let e (i : Fin 3) : Degree := (Pi.single i 1, 0)
  change ((1 : ℂˣ)⁻¹ : ℂˣ).val * ((VecG.zsign ℂ (form (e 1 + e 2) (e 0) +
      defect (e 1 + e 2) (e 0))).val * ((1 : ℂˣ)⁻¹ : ℂˣ).val) =
    (VecG.zsign ℂ (form (e 2) (e 0) + defect (e 2) (e 0))).val * (((1 : ℂˣ)⁻¹ : ℂˣ).val *
      (VecG.zsign ℂ (form (e 1) (e 0) + defect (e 1) (e 0))).val) at h1
  rw [show form (e 1 + e 2) (e 0) + defect (e 1 + e 2) (e 0) = 1 by decide,
    show form (e 2) (e 0) + defect (e 2) (e 0) = 0 by decide,
    show form (e 1) (e 0) + defect (e 1) (e 0) = 0 by decide,
    VecG.zsign_zero, VecG.zsign_one] at h1
  norm_num at h1

end HexagonWitness

end BordismPresentation
