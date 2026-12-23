import Canon.AlgebraicGeometry.IndCoh.SingularSupport.Hochschild
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# Tests of the convolution on `X ×_V X`

* `exists_pairs_iso`: the groupoid of `HC(X/V)` has only one composition, so that the order of the
  product is fixed.
* `exists_edge_conv`: the convolution of `F` and `F'` is `pr₁₃_* (pr₁₂^! F ⊗^! pr₂₃^! F')`.
-/

section

universe w' u' v u v₂ u₂

open CategoryTheory Opposite Simplicial AlgebraicGeometry

set_option linter.checkUnivs false

namespace RefinedNotions.RelativeHochschild

variable {C₀ : Type u} [Category.{v} C₀] {D : DerivedGeometry.{v, u, v₂, u₂} C₀}
  {V : SSet.{u'}} {μ : V.MonoidalData} {S : SheafCategories.{w'} D.Ho V μ} {σ : μ.SymmetricData}
  {X Y : C₀} {proj : Y ⟶ X} {sec : X ⟶ Y}

/-- The groupoid `X ×_V X` has only one composition: the composable pairs of any two choices are
identified so that the first arrow, the second arrow and the composite agree. -/
theorem exists_pairs_iso (R R' : D.RelativeHochschild S σ proj sec) :
    ∃ e : R.conv.groupoid.pairs ≅ R'.conv.groupoid.pairs,
      e.hom ≫ R'.conv.groupoid.fst = R.conv.groupoid.fst ∧
        e.hom ≫ R'.conv.groupoid.snd = R.conv.groupoid.snd ∧
          e.hom ≫ R'.conv.groupoid.comp = R.conv.groupoid.comp := by
  refine ⟨R.pairs ≪≫ R'.pairs.symm, ?_, ?_, ?_⟩
  · simp [← R.pairs_fst, ← R'.pairs_fst]
  · simp [← R.pairs_snd, ← R'.pairs_snd]
  · simp [← R.pairs_comp, ← R'.pairs_comp]

/-- The convolution of `F` and `F'` is `pr₁₃_* (pr₁₂^! F ⊗^! pr₂₃^! F')`. -/
theorem exists_edge_conv (R : D.RelativeHochschild S σ proj sec)
    (F F' : (S.indCoh (op (D.hoObj (D.derivedFiberProduct sec sec)))).carrier _⦋0⦌) :
    ∃ e : SSet.Edge (R.conv.conv.tensor.app _ (F, F')) (R.conv.compPush.app _
      (R.conv.boxPairs.tensor.app _
        ((S.shriek R.pairs.hom.op).app _ ((S.shriek (D.hoHom (D.triplePr sec 2)).op).app _ F),
          (S.shriek R.pairs.hom.op).app _ ((S.shriek (D.hoHom (D.triplePr sec 0)).op).app _ F')))),
      InfinityCat.IsInvertibleEdge e := by
  have h := R.conv.conv_tensor.exists_edge (F, F')
  rw [← R.pairs_fst, ← R.pairs_snd, op_comp, op_comp, S.shriek_comp, S.shriek_comp] at h
  exact h

end RefinedNotions.RelativeHochschild

end
