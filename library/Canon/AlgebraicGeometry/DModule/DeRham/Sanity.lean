import Canon.AlgebraicGeometry.DModule.DeRham

open CategoryTheory Opposite Limits Pretriangulated TopologicalSpace

universe u v

namespace WeylAlgebra

variable (R : Type u) [CommRing R]

/-- `X^0 = 1` in `D(n)`. -/
theorem xPow_zero (n : ℕ) : xPow (R := R) (0 : Fin n →₀ ℕ) = 1 := by
  simp [xPow]

/-- In `D(1)`, `∂^{(1)} X^{(1)} = X^{(1)} ∂^{(1)} + 1`: the multi-indices pick out the
generators `∂ = ∂_1`, `X = X_1` with exponent one. -/
theorem dPow_mul_xPow_single_one :
    (dPow (Finsupp.single (0 : Fin 1) 1) * xPow (Finsupp.single (0 : Fin 1) 1) :
        WeylAlgebra R (Fin 1)) =
      xPow (Finsupp.single 0 1) * dPow (Finsupp.single 0 1) + 1 := by
  simp only [xPow, dPow, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Finsupp.single_eq_same, pow_one]
  simpa only [map_mul, map_add, map_one, X, D] using
    RingQuot.mkAlgHom_rel R (Rel.DXSelf (R := R) (0 : Fin 1))

end WeylAlgebra

namespace MvPolynomial

/-- `∂^{(2)} X^{(3)} = 6 X` in `ℚ[X]`. -/
theorem iteratedPDeriv_single_two_monomial_three :
    iteratedPDeriv (R := ℚ) (Finsupp.single (0 : Fin 1) 2)
        (monomial (Finsupp.single 0 3) 1) = monomial (Finsupp.single 0 1) 6 := by
  simp only [iteratedPDeriv, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Finsupp.single_eq_same, pow_two, Module.End.mul_apply, Derivation.coeFn_coe,
    pderiv_monomial_single]
  norm_num

/-- `∂^{(2)} X = 0` in `ℚ[X]`: too many derivatives kill a monomial. -/
theorem iteratedPDeriv_single_two_monomial_one :
    iteratedPDeriv (R := ℚ) (Finsupp.single (0 : Fin 1) 2)
        (monomial (Finsupp.single 0 1) 1) = 0 := by
  simp only [iteratedPDeriv, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Finsupp.single_eq_same, pow_two, Module.End.mul_apply, Derivation.coeFn_coe,
    pderiv_monomial_single]
  simp

end MvPolynomial

namespace PresheafOfModules.Submodule

variable {X : TopCat.{u}} {R : (Opens X)ᵒᵖ ⥤ RingCat.{u}} {M : PresheafOfModules.{v} R}
  {U : Opens X}

/-- On an open `W` of `U` (an open `j W ⊆ U` of `X`) the canonical extension is `G` itself:
`Ḡ|_U = G`. -/
theorem canonicalExtension_obj_functor_obj
    (G : ((pushforward₀ U.isOpenEmbedding.functor R).obj M).Submodule) (W : Opens U) :
    G.canonicalExtension.obj (op (U.isOpenEmbedding.functor.obj W)) = G.obj (op W) := by
  have comp {A B E : (Opens X)ᵒᵖ} (i : A ⟶ B) (j : B ⟶ E) (x : M.obj A) :
      M.restrictₛₗ j (M.restrictₛₗ i x) = M.restrictₛₗ (i ≫ j) x :=
    (M.map_comp_apply i j x).symm
  have hid (x : M.obj (op (U.isOpenEmbedding.functor.obj W))) : M.restrictₛₗ (𝟙 _) x = x := by
    simp
  have hW := Opens.map_functor_eq W
  ext s
  constructor
  · intro hs
    have key := G.map (CategoryTheory.homOfLE hW.ge).op hs
    change M.restrictₛₗ _ (M.restrictₛₗ _ s) ∈ G.obj _ at key
    rw [comp] at key
    exact (congrArg (· ∈ G.obj (op W)) (hid s)).mp key
  · intro hs
    exact G.map (CategoryTheory.homOfLE hW.le).op hs

/-- The canonical extension of all of `M|_U` is all of `M`. -/
theorem canonicalExtension_top :
    (⊤ : ((pushforward₀ U.isOpenEmbedding.functor R).obj M).Submodule).canonicalExtension = ⊤ :=
  le_antisymm le_top fun _ _ _ => trivial

/-- `Ḡ` is the largest submodule of `M` whose restriction to `U` lies in `G`. -/
theorem le_canonicalExtension
    (G : ((pushforward₀ U.isOpenEmbedding.functor R).obj M).Submodule) (H : M.Submodule)
    (hH : ∀ W : Opens U, H.obj (op (U.isOpenEmbedding.functor.obj W)) ≤ G.obj (op W)) :
    H ≤ G.canonicalExtension :=
  fun _ _ hs => hH _ (H.map _ hs)

end PresheafOfModules.Submodule

namespace DModule.DeRhamDualityDatum

variable {C : Type*} {C' : Type*} [Category C] [Category C'] [Preadditive C'] [HasZeroObject C']
  [HasShift C' ℤ] [∀ n : ℤ, Functor.Additive (shiftFunctor C' n)] [Pretriangulated C']

/-- `Err(F)` is a cone of the comparison `DR(D F) ⟶ D(DR F)` (in this direction). -/
theorem isCone_errorTerm (d : DeRhamDualityDatum C C') (F : C) :
    IsCone (X := d.deRham.obj (d.dual.obj (op F))) (Y := d.dual'.obj (op (d.deRham.obj F)))
      (d.comparison.app (op F)) (d.errorTerm F) :=
  ⟨_, _,
    (distinguished_cocone_triangle (d.comparison.app (op F))).choose_spec.choose_spec.choose_spec⟩

/-- `Err(F) = 0` iff DR commutes with duality at `F`. -/
theorem isZero_errorTerm_iff (d : DeRhamDualityDatum C C') (F : C) :
    IsZero (d.errorTerm F) ↔ IsIso (d.comparison.app (op F)) :=
  Triangle.isZero₃_iff_isIso₁ _
    (distinguished_cocone_triangle (d.comparison.app (op F))).choose_spec.choose_spec.choose_spec

end DModule.DeRhamDualityDatum
