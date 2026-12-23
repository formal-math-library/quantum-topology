import Canon.CategoryTheory.Bicategory.Morita.Algebra
import Mathlib.Data.Matrix.Basis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

universe u

open CategoryTheory Opposite

namespace CategoryTheory.MoritaCorepExample

/-- The scalar-matrix functor `ℚ ⥤ M₂(ℚ)` of one-object categories, `r ↦ r·1`, induced by the
algebra map `ℚ →+* M₂(ℚ)`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (the functor `F` of `F^*`).
Catalogue: qt-def-representable-profunctor. -/
abbrev scalarFunctor : SingleObj ℚ ⥤ SingleObj (Matrix (Fin 2) (Fin 2) ℚ) :=
  (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toMonoidHom.toFunctor

/-- The scalar-matrix functor is additive (`algebraMap` is additive).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (linear functors).
Catalogue: qt-def-representable-profunctor. -/
instance scalarFunctor_additive : scalarFunctor.Additive where
  map_add {_ _ f g} := _root_.map_add (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f g

/-- The scalar-matrix functor is `ℚ`-linear (`algebraMap (r f) = r • algebraMap f`).
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9 (linear functors).
Catalogue: qt-def-representable-profunctor. -/
instance scalarFunctor_linear : scalarFunctor.Linear ℚ where
  map_smul f r := by
    change (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (r * f)) =
      r • algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) f
    rw [_root_.map_mul, Algebra.smul_def]

/-- The `(M₂(ℚ), ℚ)`-bimodule `M₂(ℚ)`, as a bimodule `M₂(ℚ) ⇸ ℚ` of one-object categories, is
corepresentable: it is `F^*` for the scalar-matrix functor `F : ℚ ⥤ M₂(ℚ)`, since
`F^*(⋆, ⋆) = Hom(F ⋆, ⋆) = M₂(ℚ)`, with `a ∈ M₂(ℚ)` acting by `x ↦ x ≫ a = a x` and `r ∈ ℚ` by
`x ↦ F r ≫ x = x (r·1) = r • x`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem matrix_bimodule_isCorepresentable :
    (LinearProfunctor.ofBimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
      (Matrix (Fin 2) (Fin 2) ℚ)).IsCorepresentable := by
  have key : ∀ (r : ℚ) (x : Matrix (Fin 2) (Fin 2) ℚ), MulOpposite.op r • x =
      x * algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) r := fun r x => by
    rw [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, mul_one, op_smul_eq_smul]
  refine ⟨scalarFunctor, inferInstance, inferInstance, ⟨InducedCategory.isoMk ?_⟩⟩
  refine NatIso.ofComponents (fun c => NatIso.ofComponents (fun d => Iso.refl _) ?_) ?_
  · intro d d' a
    ext x
    rfl
  · intro c c' b
    ext d x
    exact key b.unop x

/-- In the `(M₂(ℚ), ℚ)`-bimodule `M₂(ℚ)` the matrix variable acts by left multiplication, not
through scalars: `E₁₂` acting on `E₂₁` gives `E₁₂ E₂₁ = E₁₁`, while `E₂₁` acting on `E₁₂` gives
`E₂₂`; the scalar `2` acts as `2 •`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem matrix_bimodule_actions :
    (((LinearProfunctor.ofBimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
        (Matrix (Fin 2) (Fin 2) ℚ)).functor.obj (op (SingleObj.star ℚ))).map
        (X := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
        (Y := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix.single 0 1 1)).hom
        (Matrix.single 1 0 1) = (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    (((LinearProfunctor.ofBimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
        (Matrix (Fin 2) (Fin 2) ℚ)).functor.obj (op (SingleObj.star ℚ))).map
        (X := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
        (Y := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix.single 1 0 1)).hom
        (Matrix.single 0 1 1) = (Matrix.single 1 1 1 : Matrix (Fin 2) (Fin 2) ℚ) ∧
    ((((LinearProfunctor.ofBimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ
        (Matrix (Fin 2) (Fin 2) ℚ)).functor.map (X := op (SingleObj.star ℚ))
        (Y := op (SingleObj.star ℚ)) (show SingleObj.star ℚ ⟶ SingleObj.star ℚ from (2 : ℚ)).op).app
        (SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))).hom (Matrix.single 0 1 1)) =
      (2 : ℚ) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) := by
  refine ⟨?_, ?_, ?_⟩
  · change Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℚ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℚ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1
    rw [Matrix.single_mul_single_same, mul_one]
  · change MulOpposite.op (2 : ℚ) • (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) =
      (2 : ℚ) • Matrix.single 0 1 1
    exact op_smul_eq_smul _ _

/-- Near miss: the zero `K`-`K` bimodule `ofBimodule K K K PUnit` is not corepresentable: every
`F^*(⋆, ⋆) = End(F ⋆) = K` holds `1 ≠ 0`.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem zero_bimodule_not_corepresentable (K : Type u) [Field K] :
    ¬ (LinearProfunctor.ofBimodule K K K PUnit.{u + 1}).IsCorepresentable := by
  rintro ⟨F, _, _, ⟨e⟩⟩
  have h := fun x : K =>
    congrArg (fun φ => ((φ.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom x)
      e.inv_hom_id
  have h1 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K)) = (1 : K) :=
    h 1
  have h0 : ((e.hom.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom
      (((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K)) = (0 : K) :=
    h 0
  have hu : ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (1 : K) =
      ((e.inv.hom.app (op (SingleObj.star K))).app (SingleObj.star K)).hom (0 : K) :=
    rfl
  have h10 : (1 : K) = 0 := h1.symm.trans ((congrArg _ hu).trans h0)
  exact one_ne_zero h10

/-- Near miss: the bimodule `F_* : ℚ ⇸ M₂(ℚ)` of the scalar-matrix functor, which is
representable, is not corepresentable: a corepresenting functor `G : M₂(ℚ) ⥤ ℚ` of one-object
categories would be an additive, multiplicative, unital map `g : M₂(ℚ) → ℚ`; then
`g E₁₁ = g E₁₂ · g E₂₁ = g E₂₂ =: t`, `2t = g 1 = 1` and `t² = g (E₁₁²) = t`, impossible.
See more: Bartlett–Douglas–Schommer-Pries–Vicary, Modular categories as representations of the
3-dimensional bordism 2-category, Definition 2.9.
Catalogue: qt-def-representable-profunctor. -/
theorem scalarFunctor_toLinearProfunctor_not_corepresentable :
    ¬ (scalarFunctor.toLinearProfunctor ℚ).IsCorepresentable := by
  rintro ⟨G, _, _, -⟩
  let g : Matrix (Fin 2) (Fin 2) ℚ → ℚ := fun a =>
    G.map (X := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ))
      (Y := SingleObj.star (Matrix (Fin 2) (Fin 2) ℚ)) a
  have hcomp : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, g (b * a) = g b * g a := fun a b =>
    G.map_comp (X := SingleObj.star _) (Y := SingleObj.star _) (Z := SingleObj.star _) a b
  have hone : g 1 = 1 := G.map_id (SingleObj.star _)
  have hadd : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ, g (a + b) = g a + g b := fun a b =>
    G.map_add (X := SingleObj.star _) (Y := SingleObj.star _) (f := a) (g := b)
  have e11 : (Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) ℚ) * Matrix.single 1 0 1 =
      Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have e22 : (Matrix.single 1 0 1 : Matrix (Fin 2) (Fin 2) ℚ) * Matrix.single 0 1 1 =
      Matrix.single 1 1 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have eidem : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) * Matrix.single 0 0 1 =
      Matrix.single 0 0 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  have esum : (Matrix.single 0 0 1 : Matrix (Fin 2) (Fin 2) ℚ) + Matrix.single 1 1 1 = 1 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.single, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> fin_cases j <;> norm_num
  have h11 : g (Matrix.single 0 0 1) = g (Matrix.single 1 1 1) := by
    rw [← e11, ← e22, hcomp, hcomp, mul_comm]
  have h2 : g (Matrix.single 0 0 1) + g (Matrix.single 1 1 1) = 1 := by
    rw [← hadd, esum, hone]
  have hsq : g (Matrix.single 0 0 1) * g (Matrix.single 0 0 1) = g (Matrix.single 0 0 1) := by
    rw [← hcomp, eidem]
  have ht : g (Matrix.single 0 0 1) = 1 / 2 := by linarith
  rw [ht] at hsq
  norm_num at hsq

end CategoryTheory.MoritaCorepExample
