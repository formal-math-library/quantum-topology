import Canon.CategoryTheory.Monoidal.Fusion.Ising.Explicit
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Tactic.Ring

universe w v u

namespace CategoryTheory

open MonoidalCategory

namespace MonoidalCategory

/-- The fusion rule is DGNO's: `δ_0, δ_1 ⊂ X ⊗ X ∌ X`, `δ_1 ⊗ δ_1 = δ_0`, `δ_1 ⊗ X = X`. -/
theorem isingLabel_fuses_table :
    IsingLabel.fuses .X .X (.δ 0) = true ∧ IsingLabel.fuses .X .X (.δ 1) = true ∧
      IsingLabel.fuses .X .X .X = false ∧ IsingLabel.fuses (.δ 1) (.δ 1) (.δ 0) = true ∧
      IsingLabel.fuses (.δ 1) (.δ 1) (.δ 1) = false ∧ IsingLabel.fuses (.δ 1) .X .X = true ∧
      IsingLabel.fuses (.δ 1) .X (.δ 1) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rfl

/-- For `λ² = 2` the block `F^{XXX}_X = λ⁻¹ [[1, 1], [1, −1]]` squares to the identity. -/
theorem isingFSymbol_XXXX_involutive {k : Type w} [Field k] [CharZero k] (l : k)
    (hl : l ^ 2 = 2) :
    let F := fun s t : ZMod 2 => isingFSymbol l .X .X .X .X (.δ s) (.δ t)
    F 0 0 * F 0 0 + F 0 1 * F 1 0 = 1 ∧ F 0 0 * F 0 1 + F 0 1 * F 1 1 = 0 ∧
      F 1 0 * F 0 0 + F 1 1 * F 1 0 = 0 ∧ F 1 0 * F 0 1 + F 1 1 * F 1 1 = 1 := by
  intro F
  have hm : l⁻¹ * l⁻¹ = 2⁻¹ := by rw [← mul_inv, ← sq, hl]
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h00 : F 0 0 = l⁻¹ := by
    show (if (0 : ZMod 2) * 0 = 1 then (-1 : k) else 1) * l⁻¹ = l⁻¹
    rw [if_neg (by decide), one_mul]
  have h01 : F 0 1 = l⁻¹ := by
    show (if (0 : ZMod 2) * 1 = 1 then (-1 : k) else 1) * l⁻¹ = l⁻¹
    rw [if_neg (by decide), one_mul]
  have h10 : F 1 0 = l⁻¹ := by
    show (if (1 : ZMod 2) * 0 = 1 then (-1 : k) else 1) * l⁻¹ = l⁻¹
    rw [if_neg (by decide), one_mul]
  have h11 : F 1 1 = -l⁻¹ := by
    show (if (1 : ZMod 2) * 1 = 1 then (-1 : k) else 1) * l⁻¹ = -l⁻¹
    rw [if_pos (by decide), neg_one_mul]
  rw [h00, h01, h10, h11]
  refine ⟨?_, by ring, by ring, ?_⟩
  · rw [hm, ← two_mul, mul_inv_cancel₀ h2]
  · rw [neg_mul_neg, hm, ← two_mul, mul_inv_cancel₀ h2]

/-- The pentagon at `(a, b, c, d; p) = (δ_1, X, δ_1, X; δ_0)`, `e = f = g = X`, `h = δ_1`:
`F^{fcd}_p[e,g] F^{abg}_p[f,h] = Σ_q F^{abc}_e[f,q] F^{aqd}_p[e,h] F^{bcd}_h[q,g]`. -/
theorem isingFSymbol_pentagon_δXδX {k : Type w} [Field k] (l : k) :
    isingFSymbol l .X (.δ 1) .X (.δ 0) .X .X * isingFSymbol l (.δ 1) .X .X (.δ 0) .X (.δ 1) =
      isingFSymbol l (.δ 1) .X (.δ 1) .X .X (.δ 0) *
          isingFSymbol l (.δ 1) (.δ 0) .X (.δ 0) .X (.δ 1) *
          isingFSymbol l .X (.δ 1) .X (.δ 1) (.δ 0) .X +
        isingFSymbol l (.δ 1) .X (.δ 1) .X .X (.δ 1) *
          isingFSymbol l (.δ 1) (.δ 1) .X (.δ 0) .X (.δ 1) *
          isingFSymbol l .X (.δ 1) .X (.δ 1) (.δ 1) .X +
        isingFSymbol l (.δ 1) .X (.δ 1) .X .X .X *
          isingFSymbol l (.δ 1) .X .X (.δ 0) .X (.δ 1) *
          isingFSymbol l .X (.δ 1) .X (.δ 1) .X .X := by
  have e1 : isingFSymbol l .X (.δ 1) .X (.δ 0) .X .X = 1 := rfl
  have e2 : isingFSymbol l (.δ 1) .X .X (.δ 0) .X (.δ 1) = 1 := rfl
  have e3 : isingFSymbol l (.δ 1) .X (.δ 1) .X .X (.δ 0) = 0 := rfl
  have e4 : isingFSymbol l (.δ 1) .X (.δ 1) .X .X (.δ 1) = 0 := rfl
  have e5 : isingFSymbol l (.δ 1) .X (.δ 1) .X .X .X = -1 := rfl
  have e6 : isingFSymbol l .X (.δ 1) .X (.δ 1) .X .X = -1 := rfl
  rw [e1, e2, e3, e4, e5, e6]
  ring

section Structure

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]

/-- In any `C` carrying the structure,
`α_{X,X,X} = Σ_{a,b} (−1)^{ab} λ⁻¹ (ι_b ∘ r_b⁻¹ ∘ l_a ∘ π_a)`: the associator is the prescribed
matrix, not only its prescribed entries. -/
theorem ExplicitIsingStructure.associator_XXX {l : k} (s : ExplicitIsingStructure k C l) :
    (α_ s.X s.X s.X).hom = ∑ a, ∑ b, isingFSymbol l .X .X .X .X (.δ a) (.δ b) •
      (s.π a ▷ s.X ≫ (s.leftIso a).hom ≫ (s.rightIso b).inv ≫ s.X ◁ s.ι b) := by
  have h : (α_ s.X s.X s.X).hom =
      (∑ a, s.π a ≫ s.ι a) ▷ s.X ≫ (α_ s.X s.X s.X).hom ≫ s.X ◁ ∑ b, s.π b ≫ s.ι b := by
    rw [s.sum_π_ι]
    simp only [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id]
  rw [h, sum_whiskerRight, whiskerLeft_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  calc (s.π a ≫ s.ι a) ▷ s.X ≫ (α_ s.X s.X s.X).hom ≫ s.X ◁ (s.π b ≫ s.ι b)
      = s.π a ▷ s.X ≫ (s.ι a ▷ s.X ≫ (α_ s.X s.X s.X).hom ≫ s.X ◁ s.π b) ≫ s.X ◁ s.ι b := by
        simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
    _ = _ := by
        rw [s.assoc_XXX]
        simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc]

/-- There is no explicit Ising category with `λ = 0`: the associator `α_{X,X,X}` would vanish. -/
theorem ExplicitIsingStructure.isEmpty_zero : IsEmpty (ExplicitIsingStructure k C (0 : k)) := by
  refine ⟨fun s => ?_⟩
  have h0 : (α_ s.X s.X s.X).hom = 0 := by
    rw [s.associator_XXX]
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    have hF : isingFSymbol (0 : k) .X .X .X .X (.δ a) (.δ b) = 0 := by
      show (if a * b = 1 then (-1 : k) else 1) * (0 : k)⁻¹ = 0
      rw [inv_zero, mul_zero]
    rw [hF, zero_smul]
  have h1 : 𝟙 ((s.X ⊗ s.X) ⊗ s.X) = 0 := by
    rw [← (α_ s.X s.X s.X).hom_inv_id, h0, Limits.zero_comp]
  have h2 : 𝟙 (s.δ 0 ⊗ s.X) = 0 := calc
    𝟙 (s.δ 0 ⊗ s.X) = s.ι 0 ▷ s.X ≫ 𝟙 _ ≫ s.π 0 ▷ s.X := by
      rw [Category.id_comp, ← comp_whiskerRight, s.ι_π_self, id_whiskerRight]
    _ = 0 := by rw [h1, Limits.zero_comp, Limits.comp_zero]
  have h3 : 𝟙 s.X = 0 := calc
    𝟙 s.X = (s.leftIso 0).inv ≫ 𝟙 _ ≫ (s.leftIso 0).hom := by simp
    _ = 0 := by rw [h2, Limits.zero_comp, Limits.comp_zero]
  have := s.simple_X
  exact id_nonzero s.X h3

end Structure

/-- The unit with its canonical self-duality `𝟙 ≅ 𝟙*` has `λ = 1`. -/
theorem selfDualInvariant_unit {C : Type u} [Category.{v} C] [Preadditive C]
    [MonoidalCategory C] :
    selfDualInvariant (Iso.refl (𝟙_ C) : 𝟙_ C ≅ (𝟙_ C)ᘁ) = 𝟙 (𝟙_ C) := by
  show (ρ_ (𝟙_ C)).inv ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (ρ_ (𝟙_ C)).hom = 𝟙 _
  simp

/-- Linear-algebra form of the next check: for `f : W → W*` antisymmetric with right inverse
`g`, contracting `(f ⊗ g)(Σ_i b_i ⊗ b_i*)` gives `−dim W`. -/
theorem contractLeft_map_coevaluation_of_antisymm (W : Type) [AddCommGroup W] [Module ℚ W]
    [FiniteDimensional ℚ W] (f : W →ₗ[ℚ] Module.Dual ℚ W) (g : Module.Dual ℚ W →ₗ[ℚ] W)
    (hfg : ∀ y, f (g y) = y) (h : ∀ x y, f x y = -f y x) :
    contractLeft ℚ W (TensorProduct.map f g (∑ i, (Module.Basis.ofVectorSpace ℚ W) i ⊗ₜ[ℚ]
      (Module.Basis.ofVectorSpace ℚ W).coord i)) = -(Module.finrank ℚ W : ℚ) := by
  rw [map_sum, map_sum, Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℚ W),
    Fintype.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [TensorProduct.map_tmul, contractLeft_apply, h, hfg, neg_inj, Module.Basis.coord_apply,
    Module.Basis.repr_self, Finsupp.single_eq_same]

set_option backward.isDefEq.respectTransparency false in
/-- In `Vec_ℚ`, an antisymmetric self-duality `φ : V ≅ V*` (`φ(x)(y) = −φ(y)(x)`) has
`λ = −dim V`; a symmetric one would give `+dim V`. -/
theorem selfDualInvariant_fgModuleCat_antisymm (V : FGModuleCat.{0} ℚ) (φ : V ≅ Vᘁ)
    (h : ∀ x y : V, (show Module.Dual ℚ V from φ.hom.hom.hom x) y =
      -(show Module.Dual ℚ V from φ.hom.hom.hom y) x) :
    (show ℚ →ₗ[ℚ] ℚ from (selfDualInvariant φ).hom.hom) 1 = -(Module.finrank ℚ V : ℚ) := by
  change (FGModuleCat.FGModuleCatEvaluation ℚ V).hom.hom ((φ.hom ⊗ₘ φ.inv).hom.hom
    ((FGModuleCat.FGModuleCatCoevaluation ℚ V).hom.hom (1 : ℚ))) = _
  rw [FGModuleCat.FGModuleCatCoevaluation_apply_one]
  exact contractLeft_map_coevaluation_of_antisymm V
    (show V →ₗ[ℚ] Module.Dual ℚ V from φ.hom.hom.hom)
    (show Module.Dual ℚ V →ₗ[ℚ] V from φ.inv.hom.hom)
    (fun y => congrArg (fun f : Vᘁ ⟶ Vᘁ => f.hom.hom y) φ.inv_hom_id) h

end MonoidalCategory

end CategoryTheory
