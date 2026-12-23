import Canon.AlgebraicTopology.TQFT.Equivariant.BField
import Mathlib.Algebra.GroupWithZero.Units.Fintype

noncomputable section

namespace BFieldRegime

open CategoryTheory

open scoped Classical in
/-- Over `ℂ`, the generators `ε_f` of the category algebra (the operators
`pathAlgebraOp ℂ f`) lie in `categoryAlgebra ℂ C` and multiply as follows:
`ε_{f₁} ε_{f₂} = ε_{f₁ ∘ f₂}` when `f₂` ends where `f₁` starts, and `ε_{f₁} ε_{f₂} = 0` otherwise.
Catalogue: qt-def-category-algebra. -/
theorem categoryAlgebra_complex_mul {C : Type*} [Category C] (a b : Σ x y : C, x ⟶ y) :
    pathAlgebraOp ℂ a ∈ categoryAlgebra ℂ C ∧
      (∀ c, IsComposite a b c → pathAlgebraOp ℂ a * pathAlgebraOp ℂ b = pathAlgebraOp ℂ c) ∧
      (b.2.1 ≠ a.1 → pathAlgebraOp ℂ a * pathAlgebraOp ℂ b = 0) := by
  have hop : ∀ (m n : Σ x y : C, x ⟶ y) (r : ℂ), pathAlgebraOp ℂ m (Finsupp.single n r) =
      if h : n.2.1 = m.1 then Finsupp.single ⟨n.1, m.2.1, n.2.2 ≫ eqToHom h ≫ m.2.2⟩ r
      else 0 := by
    intro m n r
    rw [pathAlgebraOp, Finsupp.lsum_single]
    split_ifs <;> rfl
  refine ⟨NonUnitalAlgebra.subset_adjoin ℂ ⟨a, rfl⟩, ?_, fun hab => ?_⟩
  · rintro c ⟨h, rfl⟩
    obtain ⟨a₀, a₁, fa⟩ := a
    obtain ⟨b₀, b₁, fb⟩ := b
    dsimp only at h
    subst h
    refine Finsupp.lhom_ext fun n r => ?_
    obtain ⟨n₀, n₁, fn⟩ := n
    rw [Module.End.mul_apply]
    by_cases hn : n₁ = b₀
    · subst hn
      simp only [hop, dite_true, eqToHom_refl, Category.id_comp, Category.assoc]
    · rw [hop, dif_neg hn, map_zero, hop, dif_neg hn]
  · refine Finsupp.lhom_ext fun n r => ?_
    rw [Module.End.mul_apply, hop, LinearMap.zero_apply]
    split_ifs
    · rw [hop, dif_neg hab]
    · exact map_zero _

/-- Outside the source's regime for the trace (the regime is a `G`-invariant `θ`): `ℤˣ` acts on
itself by left multiplication and `θ` is
the evaluation at `1`, a linear form on `A(ℤˣ)` that is not `ℤˣ`-invariant. For every B-field,
`littleLoopTrace θ` is `1` on the little loop `ℓ_{1, 1} = χ_1 ⊗ 1` and `0` on its conjugate
`U_σ ℓ_{1, 1} U_σ⁻¹` by `U_σ = 1 ⊗ σ`, `σ = -1`: outside the regime the trace is not invariant
under the action of the group on the little loops.
Catalogue: qt-def-algebra-of-little-loops-loop-subalgebra-of-the-twisted-cross. -/
theorem littleLoopTrace_evalOne_conj (B : ActionBField ℤˣ ℤˣ) :
    ActionBField.littleLoopTrace (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)
        (B.crossedOp (Pi.single 1 1) 1) = 1 ∧
      ActionBField.littleLoopTrace (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)
        (B.conjUnitOp (-1) (B.crossedOp (Pi.single 1 1) 1)) = 0 := by
  have hs : ∀ (f : ℤˣ → ℂ) (g h : ℤˣ) (f' : ℤˣ → ℂ), B.crossedOp f g (Finsupp.single h f') =
      Finsupp.single (g * h) (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) := by
    intro f g h f'
    rw [ActionBField.crossedOp, Finsupp.lsum_single]; rfl
  have hne : (-1 : ℤˣ) ≠ 1 := by decide
  have hinv : (-1 : ℤˣ)⁻¹ = -1 := by decide
  constructor
  · change (B.crossedOp (Pi.single 1 1) 1 (Finsupp.single 1 1)) 1 1 = 1
    rw [hs]
    simp [B.one_left]
  · change (B.crossedOp 1 (-1) (B.crossedOp (Pi.single 1 1) 1
      (B.crossedOp (fun x => ((B.b x (-1)⁻¹ (-1))⁻¹ : ℂˣ)) (-1)⁻¹ (Finsupp.single 1 1)))) 1 1 = 0
    rw [hs, hs, hs]
    simp [hne, hinv]

/-- Outside the source's regime for the Turaev algebra (the regime and the axiom clause): `ℤˣ` acts
on itself by left multiplication and
`θ` is the evaluation at `1`, not `ℤˣ`-invariant. For every B-field the inner product
`η(a, c) = θ(ac)` of `turaevAlgebra θ` is not preserved by its action `α_g(a) = U_g a U_g⁻¹`
(the first clause of a Turaev algebra's axiom on the action fails): at `a = c = ℓ_{1, 1}`,
`η(a, a) = 1` and `η(α_σ a, α_σ a) = 0`.
Catalogue: qt-def-turaev-algebra-of-little-loops-on-a-g-space. -/
theorem turaevAlgebra_evalOne_not_form_map (B : ActionBField ℤˣ ℤˣ) :
    ¬ ∀ (g : ℤˣ)
      (a c : (B.turaevAlgebra (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)).carrier),
      (B.turaevAlgebra (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)).form
          ((B.turaevAlgebra (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)).action g a)
          ((B.turaevAlgebra (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)).action g c) =
        (B.turaevAlgebra (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)).form a c := by
  intro hinv
  have hs : ∀ (f : ℤˣ → ℂ) (g h : ℤˣ) (f' : ℤˣ → ℂ), B.crossedOp f g (Finsupp.single h f') =
      Finsupp.single (g * h) (fun x => (B.b ((g * h)⁻¹ • x) g h : ℂ) * f x * f' (g⁻¹ • x)) := by
    intro f g h f'
    rw [ActionBField.crossedOp, Finsupp.lsum_single]; rfl
  have hT : B.crossedOp (Pi.single 1 1) 1 ∈ B.littleLoops := by
    refine Algebra.subset_adjoin (Set.mem_iUnion.2 ⟨1, ?_⟩)
    refine Submodule.subset_span ⟨1, one_smul _ _, ?_⟩
    congr; exact Subsingleton.elim _ _
  have hTT : B.crossedOp (Pi.single 1 1) 1 * B.crossedOp (Pi.single 1 1) 1 =
      B.crossedOp (Pi.single 1 1) 1 := by
    refine Finsupp.lhom_ext fun k φ => ?_
    rw [Module.End.mul_apply, hs, hs]
    simp only [one_mul, inv_one, one_smul, B.one_left, Units.val_one]
    congr 1
    funext x
    by_cases hx : x = 1
    · subst hx; simp
    · simp [hx]
  have key := hinv (-1) ⟨_, hT⟩ ⟨_, hT⟩
  change ActionBField.littleLoopTrace (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)
      (B.conjUnitOp (-1) (B.crossedOp (Pi.single 1 1) 1) *
        B.conjUnitOp (-1) (B.crossedOp (Pi.single 1 1) 1)) =
    ActionBField.littleLoopTrace (LinearMap.proj (R := ℂ) (φ := fun _ : ℤˣ => ℂ) 1)
      (B.crossedOp (Pi.single 1 1) 1 * B.crossedOp (Pi.single 1 1) 1) at key
  rw [← map_mul, hTT, (littleLoopTrace_evalOne_conj B).1, (littleLoopTrace_evalOne_conj B).2]
    at key
  exact zero_ne_one key

end BFieldRegime
