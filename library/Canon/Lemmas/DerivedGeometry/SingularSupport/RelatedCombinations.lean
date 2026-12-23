import Canon.Lemmas.DerivedGeometry.SingularSupport.AnnihilatesImageAt

/-!
# Combinations of classes along a map in terms of values on generators

Classes of degree two `ξ l` of a quasi-smooth algebra `A` combine with coefficients `b l` to a
class `ξ'` of `B` along `f : A ⟶ B` exactly when the combination of their values on the
generators of `A` is the image of the values of `ξ'`. Every class of `B` is such a combination.

## Main results

* `DerivedGeometry.exists_isImageValues_of_isRelatedCombination`,
  `DerivedGeometry.isRelatedCombination_of_isImageValues`: the translation.
* `DerivedGeometry.exists_isImageValues_combination`: every class is a combination.
-/

universe u

open CategoryTheory CommDGAlgCat

namespace DerivedGeometry

open DGModule SemifreeModule FreeGenerators DG

attribute [local instance] FreeGenerators.order

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : CommDGAlgCat.{u} k}
  (GA : FreeGenerators A) (GB : FreeGenerators B) (f : A ⟶ B) {m : ℕ}

/-- The image of a class and a combination have the same values up to trivial ones exactly if the
values of the class pull back to those of the combination. -/
theorem valueHom_tangentClassMap_eq_iff [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    (b : Fin m → zeroCycles B) (g : Fin m → homCycles (differentials A) (DGModule.self A.obj) (-1))
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1)) :
    valueHom GA GB f (tangentClassMap f (homClass g')) =
        valueHom GA GB f (∑ l, B.toZeroHomology (b l) • pullbackClass f (homClass (g l))) ↔
      IsImageValues GA GB f (𝟙 B)
        (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology f (classValue GA GA (g l).1 i))
        (classValue GB GB g'.1) := by
  rw [valueHom_sum_smul_pullbackClass, eq_comm]
  refine (Submodule.Quotient.eq (trivialValues GA f)).trans
    (exists_congr fun ψ => forall_congr' fun i => imp_congr_right fun _ => ?_)
  rw [Category.comp_id, evalValues_id, ← classValue_comp_differentialsMap]
  rfl

/-- A combination of classes gives one of values, for some representatives. -/
theorem exists_isImageValues_of_isRelatedCombination [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    {b : Fin m → zeroCycles B} {ξ : Fin m → DegreeTwoClass A} {ξ' : DegreeTwoClass B}
    (h : IsRelatedCombination f b ξ ξ') :
    ∃ (g : Fin m → homCycles (differentials A) (DGModule.self A.obj) (-1))
      (g' : homCycles (differentials B) (DGModule.self B.obj) (-1)),
      (∀ l, homClass (g l) = ξ l) ∧ homClass g' = ξ' ∧
        IsImageValues GA GB f (𝟙 B)
          (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology f (classValue GA GA (g l).1 i))
          (classValue GB GB g'.1) := by
  choose g hg using fun l => QuotientAddGroup.mk_surjective (ξ l)
  obtain ⟨g', rfl⟩ := QuotientAddGroup.mk_surjective ξ'
  obtain rfl : (fun l => homClass (g l)) = ξ := funext hg
  exact ⟨g, g', fun _ => rfl, rfl,
    (valueHom_tangentClassMap_eq_iff GA GB f b g g').1 (congrArg (valueHom GA GB f) h)⟩

variable (hexact : Amplitude.IsExactAfterTensor GA)
  (hcontract : ∀ d, ∃ h : GA.linearPiece (d + 1) →ₗ[A.zeroHomology] GA.linearPiece (d + 2),
    ∀ z, GA.linearDiff (d + 1) (h (GA.linearDiff (d + 1) z)) = GA.linearDiff (d + 1) z)

include hexact hcontract in
/-- A combination of values is one of classes. -/
theorem isRelatedCombination_of_isImageValues [Fact (IsSemifree A)] [Fact (IsSemifree B)]
    (b : Fin m → zeroCycles B) (g : Fin m → homCycles (differentials A) (DGModule.self A.obj) (-1))
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1))
    (h : IsImageValues GA GB f (𝟙 B)
      (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology f (classValue GA GA (g l).1 i))
      (classValue GB GB g'.1)) :
    IsRelatedCombination f b (fun l => homClass (g l)) (homClass g') :=
  valueHom_injective hexact hcontract ((valueHom_tangentClassMap_eq_iff GA GB f b g g').2 h)

include hexact hcontract in
/-- **Every class is a combination.** -/
theorem exists_isImageValues_combination [IsNoetherianRing A.zeroHomology] {n : ℕ}
    {x : Fin n → A.zeroCycles} (hx : Function.Surjective (Presentation.classMap x))
    (hfin : Amplitude.IsFiniteDegreeOne GA)
    (g' : homCycles (differentials B) (DGModule.self B.obj) (-1)) :
    ∃ (m : ℕ) (b : Fin m → zeroCycles B)
      (g : Fin m → homCycles (differentials A) (DGModule.self A.obj) (-1)),
      IsImageValues GA GB f (𝟙 B)
        (fun i => ∑ l, B.toZeroHomology (b l) * mapZeroHomology f (classValue GA GA (g l).1 i))
        (classValue GB GB g'.1) := by
  let φ' := classValue GB GB g'.1
  let τ : GA.Index → B.zeroHomology := fun i =>
    evalValues GB (𝟙 B) φ' (GB.linearPart (f.hom.toAlgHom (GA.gen i)))
  obtain ⟨m, φ, t, ψ, hφ₁, hφ₂, hψ⟩ := Amplitude.exists_values_combination GA hx hexact hfin f τ
    fun i _ => by
      have h := evalValues_linearComplexMap GA GB f (𝟙 B) φ' (GA.linearPart (A.obj.d (GA.gen i)))
      rw [Category.comp_id f] at h
      rw [← h, ← linearD_linearPart_map, evalValues_id, linearCombination_classValue_linearD]
  choose g hg using fun l => exists_homCycles_classValue GA GA (𝟙 A) hexact hcontract (φ l)
    (hφ₁ l) fun i hi => by rw [evalValues_id]; exact hφ₂ l i hi
  choose b hb using fun l => toZeroHomology_surjective (t l)
  refine ⟨m, b, fun l => ⟨(g l).1, (g l).2⟩, -ψ, fun i hi => ?_⟩
  rw [Category.comp_id, evalValues_neg, ← hψ i hi]
  simp only [hb, hg]
  show _ - τ i = -(τ i - _)
  ring

end DerivedGeometry
