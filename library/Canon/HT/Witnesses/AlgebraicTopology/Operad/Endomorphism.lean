import Canon.AlgebraicTopology.Operad.Endomorphism

open ContinuousMap

namespace HT.Witnesses.AlgebraicTopology.Operad.Endomorphism

/-- The unbased endomorphism operad `E_ℝ` of the real line: `E_ℝ[n] = map(ℝⁿ, ℝ)` with the
compact-open topology, composition of functions, unit `1_ℝ` (Rezk, §11.2). -/
noncomputable def endReal : UnreducedOperad.{0} := UnreducedOperad.End ℝ

/-- The map of operads `ε_ℝ → E_ℝ` from May's based endomorphism operad of `(ℝ, 0)`, viewed as an
unreduced operad, to the unbased one: a based map `ℝⁿ → ℝ` goes to its underlying map. -/
noncomputable def basedEndRealToEndReal :
    (Operad.End ℝ (0 : ℝ)).toUnreducedOperad.Hom endReal where
  app n := ⟨fun f : (Operad.End ℝ (0 : ℝ)).ops n ↦ (f.1 : C(Fin n → ℝ, ℝ)),
    continuous_subtype_val⟩
  map_one := rfl
  map_relabel _ _ := rfl
  map_comp _ _ _ := rfl

/-- The real line as an algebra over the associative operad `M` (`M[n] = Σₙ`, discrete; Rezk,
§11.2: an algebra over `C` is a map of operads `C → E_X`, and `M`-algebras are monoids): the map
of operads `M → E_ℝ` sending every `σ ∈ Σₙ` to the `n`-fold product `(y₀, …, yₙ₋₁) ↦ ∏ᵢ yᵢ`
of the commutative monoid `(ℝ, ·)`; the empty word goes to the constant `1`. -/
noncomputable def assocToEndReal : Operad.associative.toUnreducedOperad.Hom endReal where
  app n := ⟨fun _ ↦ (⟨fun y ↦ ∏ i, y i, by fun_prop⟩ : C(Fin n → ℝ, ℝ)), continuous_const⟩
  map_one := ContinuousMap.ext fun y ↦ Fin.prod_univ_one y
  map_relabel e _ := ContinuousMap.ext fun y ↦ (Equiv.prod_comp e y).symm
  map_comp js _ _ := ContinuousMap.ext fun y ↦ by
    change ∏ j, y j = ∏ i, ∏ l, y (finSigmaFinEquiv ⟨i, l⟩)
    rw [← Fintype.prod_sigma', Equiv.prod_comp finSigmaFinEquiv y]

/-- The algebra structure `assocToEndReal` is not trivial: on the binary operations it is the
multiplication of `ℝ`, so `2 · 3 = 6`. -/
theorem assocToEndReal_app_two :
    (show C(Fin 2 → ℝ, ℝ) from assocToEndReal.app 2 (1 : Operad.associative.ops 2))
      ![2, 3] = 6 := by
  change ∏ i, (![2, 3] : Fin 2 → ℝ) i = 6
  rw [Fin.prod_univ_two]; norm_num

end HT.Witnesses.AlgebraicTopology.Operad.Endomorphism

