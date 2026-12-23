import Canon.AlgebraicTopology.FundamentalGroupoid.VanKampen
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Product

open CategoryTheory

namespace HT.Witnesses.AlgebraicTopology.FundamentalGroupoid.VanKampen

/-- The first factor `ℤ × 0` of `ℤ × ℤ` (written multiplicatively). -/
abbrev firstFactor : Subgroup (Multiplicative ℤ × Multiplicative ℤ) :=
  (MonoidHom.inl (Multiplicative ℤ) (Multiplicative ℤ)).range

/-- The retracting homomorphism `ℤ × ℤ → ℤ × 0`, `(m, n) ↦ (m, 0)`: the projection onto the first
factor. It is the map induced on `π₁` by the retraction of the torus `S¹ × S¹` onto `S¹ × {1}`.
See more: Friedl, Algebraic Topology I–VI, §15.3, retract example (2) and Lemma 15.9. -/
def retractProdFst : Subgroup.RetractingHom firstFactor where
  toMonoidHom := ((MonoidHom.inl _ _).comp (MonoidHom.fst _ _)).codRestrict firstFactor
    fun g => ⟨g.1, rfl⟩
  map_subgroup' := by
    rintro ⟨_, m, rfl⟩
    rfl

/-- The torus `S¹ × S¹`. -/
abbrev Torus : Type := Circle × Circle

/-- The standard generator of `π₁(S¹, 1)`: `t ↦ e^{2πit}`. -/
noncomputable def circleLoop : Path (1 : Circle) 1 where
  toFun t := Circle.exp (2 * Real.pi * t)
  continuous_toFun := by fun_prop
  source' := by simp [Circle.exp_zero]
  target' := by simp

/-- The two coordinate circles of the torus: `false ↦ S¹ × {1}`, `true ↦ {1} × S¹`. -/
def coordCircle : Bool → Set Torus
  | false => {p | p.2 = 1}
  | true => {p | p.1 = 1}

/-- The base point `(1, 1)` lies on both coordinate circles. -/
theorem one_mem_coordCircle : ∀ b, (1 : Torus) ∈ coordCircle b
  | false => rfl
  | true => rfl

/-- The horizontal generator `t ↦ (e^{2πit}, 1)`, a loop in `S¹ × {1}`. -/
noncomputable def horizontalLoop :
    Path (⟨1, one_mem_coordCircle false⟩ : coordCircle false)
      ⟨1, one_mem_coordCircle false⟩ where
  toFun t := ⟨(circleLoop t, 1), rfl⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

/-- The vertical generator `t ↦ (1, e^{2πit})`, a loop in `{1} × S¹`. -/
noncomputable def verticalLoop :
    Path (⟨1, one_mem_coordCircle true⟩ : coordCircle true)
      ⟨1, one_mem_coordCircle true⟩ where
  toFun t := ⟨(1, circleLoop t), rfl⟩
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

/-- The class of the diagonal loop `t ↦ (e^{2πit}, e^{2πit})` in `π₁(S¹ × S¹, (1, 1))`. -/
noncomputable def diagonalClass :
    FundamentalGroupoid.mk (1 : Torus) ⟶ FundamentalGroupoid.mk (1 : Torus) :=
  ⟦circleLoop.prod circleLoop⟧

/-- The diagonal loop of the torus factors as `[horizontal][vertical]`, a two-letter word with
one letter in each coordinate circle `S¹ × {1}` and `{1} × S¹`.
See more: Friedl, Algebraic Topology I–VI; Møller, From singular chains to Alexander Duality. -/
noncomputable def torusDiagonalFactorization :
    FundamentalGroupoid.Factorization coordCircle 1 one_mem_coordCircle diagonalClass where
  word := [⟨false, ⟦horizontalLoop⟧⟩, ⟨true, ⟦verticalLoop⟧⟩]
  wordProd_eq := by
    have h : FundamentalGroupoid.wordProd coordCircle 1 one_mem_coordCircle
        [⟨false, ⟦horizontalLoop⟧⟩, ⟨true, ⟦verticalLoop⟧⟩] =
        Path.Homotopic.Quotient.trans
          (Path.Homotopic.prod (.mk circleLoop) (Path.Homotopic.Quotient.refl 1))
          (Path.Homotopic.Quotient.trans
            (Path.Homotopic.prod (Path.Homotopic.Quotient.refl 1) (.mk circleLoop))
            (Path.Homotopic.Quotient.refl _)) :=
      rfl
    rw [h, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans]
    rfl

end HT.Witnesses.AlgebraicTopology.FundamentalGroupoid.VanKampen
