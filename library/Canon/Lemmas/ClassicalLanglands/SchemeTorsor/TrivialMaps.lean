import Canon.ClassicalLanglands.TorsorMap
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.Equivariant
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints

/-!
# Automorphisms of trivial torsors

A map to the group acts on the trivial torsor by left multiplication. So the trivial torsor of the
multiplicative group on a scheme over `ℚ` with a point has an automorphism besides the identity.

## Main results

* `AlgebraicGeometry.SchemeTorsor.exists_mapOver_trivial`: left multiplication.
* `AlgebraicGeometry.MultiplicativePoint.exists_sq_ne_one`
* `AlgebraicGeometry.SchemeTorsor.exists_mapOver_ne`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace AlgebraicGeometry

/-- On a nonempty scheme over `ℚ` the multiplicative group has a point with a square besides `1`. -/
theorem MultiplicativePoint.exists_sq_ne_one (Z : Over (Spec (CommRingCat.of ℚ)))
    [Nonempty Z.left] : ∃ g : Z ⟶ multiplicativeGroup ℚ, g ^ 2 ≠ 1 := by
  let φ : ℚ →+* Γ(Z.left, ⊤) := (Z.hom.appTop.hom).comp (Scheme.ΓSpecIso (.of ℚ)).inv.hom
  obtain ⟨g, hg⟩ := exists_coordinate_eq
    (Units.map (φ : ℚ →* Γ(Z.left, ⊤)) (Units.mk0 2 two_ne_zero))
  have : Nonempty (⊤ : Z.left.Opens) := ⟨⟨Classical.arbitrary Z.left, trivial⟩⟩
  have : Nontrivial Γ(Z.left, ⊤) := Z.left.component_nontrivial ⊤
  refine ⟨g, fun h => absurd (φ.injective (a₁ := 2 ^ 2) (a₂ := 1) ?_) (by norm_num)⟩
  rw [pow_two] at h
  rw [map_pow, map_one, ← coordinate_one (Z := Z), ← h, coordinate_mul, hg, pow_two]
  rfl

variable {B : Scheme.{u}} {G Y : Over B} [GrpObj G] [Flat G.hom] [LocallyOfFinitePresentation G.hom]

/-- A map to the group acts on the trivial torsor by left multiplication. -/
theorem SchemeTorsor.exists_mapOver_trivial (u : Y ⟶ G) {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    ∃ m : MapOver f (trivial G Y) (trivial G Y),
      m.hom = lift (fst Y G) ((fst Y G ≫ u) * snd Y G) := by
  subst hf
  let q : (trivial G Y).tot ⟶ (trivial G Y).tot := lift (fst Y G) ((fst Y G ≫ u) * snd Y G)
  have h₁ : q ≫ (trivial G Y).proj = (trivial G Y).proj ≫ 𝟙 Y := by
    rw [Category.comp_id]
    exact lift_fst _ _
  have h₂ : (trivial G Y).act ≫ q = lift (fst _ _ ≫ q) (snd _ _) ≫ (trivial G Y).act := by
    change lift (fst (Y ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _) ≫
        lift (fst Y G) ((fst Y G ≫ u) * snd Y G) =
      lift (fst (Y ⊗ G) G ≫ lift (fst Y G) ((fst Y G ≫ u) * snd Y G)) (snd _ _) ≫
        lift (fst (Y ⊗ G) G ≫ fst _ _) ((fst _ _ ≫ snd _ _) * snd _ _)
    apply CartesianMonoidalCategory.hom_ext <;> simp [MonObj.comp_mul, mul_assoc]
  exact ⟨⟨q, isPullback_of_equivariant q h₁ h₂, h₂⟩, rfl⟩

/-- On a scheme over `ℚ` with a point the trivial torsor of the multiplicative group has an
automorphism besides the identity. -/
theorem SchemeTorsor.exists_mapOver_ne (Y : Over (Spec (CommRingCat.of ℚ))) [Nonempty Y.left]
    {f : Y ⟶ Y} (hf : f = 𝟙 Y) :
    ∃ m : MapOver f (trivial (multiplicativeGroup ℚ) Y) (trivial (multiplicativeGroup ℚ) Y),
      m.hom ≠ 𝟙 _ := by
  obtain ⟨u, hu⟩ := MultiplicativePoint.exists_sq_ne_one Y
  obtain ⟨m, hm⟩ := exists_mapOver_trivial u hf
  refine ⟨m, fun h => hu ?_⟩
  have e : lift (fst Y (multiplicativeGroup ℚ)) ((fst Y _ ≫ u) * snd Y _) = 𝟙 (Y ⊗ _) :=
    hm.symm.trans h
  have e' : u = 1 := by simpa [MonObj.comp_mul] using lift (𝟙 Y) 1 ≫= e =≫ snd Y _
  rw [e', one_pow]

end AlgebraicGeometry

end
