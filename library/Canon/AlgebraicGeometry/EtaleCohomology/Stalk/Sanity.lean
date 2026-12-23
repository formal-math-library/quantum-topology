import Canon.AlgebraicGeometry.EtaleCohomology.Stalk
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.GeometricPoint

/-- The empty scheme has no geometric points. Checks `nt-def-geometric-point-of-a-scheme`. -/
theorem isEmpty_empty : IsEmpty (∅ : Scheme.{u}).GeometricPoint :=
  ⟨fun x => IsEmpty.false (x.hom default)⟩

/-- For every field `k`, the separable closure `Spec k^sep → Spec k` is a geometric point of
`Spec k`. Checks `nt-def-geometric-point-of-a-scheme`. -/
theorem exists_field_eq_separableClosure (k : Type u) [Field k] :
    ∃ x : (Spec (.of k)).GeometricPoint, x.field = SeparableClosure k :=
  ⟨⟨SeparableClosure k, Spec.map (CommRingCat.ofHom (algebraMap k (SeparableClosure k)))⟩, rfl⟩

/-- Every point `x` of a scheme `X` is the image of a geometric point, for example of
`Spec κ(x)^sep → Spec κ(x) → X`. Checks `nt-def-geometric-point-of-a-scheme`. -/
theorem exists_hom_apply_default_eq {X : Scheme.{u}} (x : X) :
    ∃ g : X.GeometricPoint, g.hom default = x :=
  ⟨⟨SeparableClosure (X.residueField x),
      Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x) _)) ≫
        X.fromSpecResidueField x⟩,
    by simp; exact X.fromSpecResidueField_apply x _⟩

/-- A geometric point `x̄` of `X` lifts through every étale morphism `f : Y ⟶ X` to a geometric
point of `Y` with the same field over any prescribed point `y` of the fibre over `x̄`. Checks
`nt-def-geometric-point-of-a-scheme` and `GeometricPoint.map`. -/
theorem exists_map_eq_of_etale {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] (x : X.GeometricPoint)
    (y : Y) (hy : f y = x.hom default) :
    ∃ z : Y.GeometricPoint, z.map f = x ∧ z.hom default = y := by
  obtain ⟨Ω, s⟩ := x
  obtain ⟨l, hl, hly⟩ := exists_fac_of_etale_of_isSepClosed f s y hy
  exact ⟨⟨Ω, l⟩, by simp only [GeometricPoint.map, hl], hly⟩

/-- The image of a geometric point under the identity is the geometric point itself. Checks
`GeometricPoint.map`. -/
theorem map_id {X : Scheme.{u}} (x : X.GeometricPoint) : x.map (𝟙 X) = x := by
  obtain ⟨Ω, s⟩ := x
  simp only [GeometricPoint.map, Category.comp_id]

/-- Images of geometric points compose: `g(f(x̄)) = (g ∘ f)(x̄)`. Checks `GeometricPoint.map`. -/
theorem map_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X.GeometricPoint) :
    (x.map f).map g = x.map (f ≫ g) := by
  obtain ⟨Ω, s⟩ := x
  change (⟨Ω, (s ≫ f) ≫ g⟩ : Z.GeometricPoint) = ⟨Ω, s ≫ f ≫ g⟩
  rw [Category.assoc]

/-- The geometric generic point `Spec ℚ̄ → Spec ℤ` of `Spec ℤ`: the field is the algebraic closure
`ℚ̄` of `ℚ`, a separably closed field (through `IsSepClosed.of_isAlgClosed`), and the morphism is
`Spec` of the structure map `ℤ → ℚ̄`. Its image point is the generic point `(0)` of `Spec ℤ`.
Catalogue: nt-def-geometric-point-of-a-scheme. -/
noncomputable def gpt_prepWitness : (Spec (.of ℤ)).GeometricPoint where
  field := AlgebraicClosure ℚ
  hom := Spec.map (CommRingCat.ofHom (algebraMap ℤ (AlgebraicClosure ℚ)))

/-- The field of `gpt_prepWitness` is `ℚ̄`. Catalogue: nt-def-geometric-point-of-a-scheme. -/
theorem gpt_prepWitness_field : gpt_prepWitness.field = AlgebraicClosure ℚ := rfl

end AlgebraicGeometry.Scheme.GeometricPoint
