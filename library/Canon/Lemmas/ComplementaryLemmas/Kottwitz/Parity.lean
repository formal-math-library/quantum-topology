import Canon.AlgebraicGeometry.Group.Reductive.GeometricSplitting

/-!
# The parity of a cocharacter

For a group with a maximal torus of dimension one and even coroots, such as `PGL₂` or a torus of
dimension one, the parity of a cocharacter depends only on its class in `π₁(G)_Γ`.
-/

open CategoryTheory

noncomputable section

namespace ComplementaryLemmas.Kottwitz

variable {F : Type} [Field F] {G : CommAlgCat.{0} F ⥤ GrpCat.{0}} {Ω : Type} [Field Ω] [Algebra F Ω]
  {ι X : Type} [Finite ι] [AddCommGroup X] [Module.Finite ℤ X] (D : GeometricSplitting G Ω ι X ℤ)

/-- An automorphism of `ℤ` does not change the parity. -/
theorem even_sub_self (a : ℤ ≃ₗ[ℤ] ℤ) (y : ℤ) : Even (a y - y) := by
  have h (b : ℤ ≃ₗ[ℤ] ℤ) (z : ℤ) : b z = z * b 1 := by
    conv_lhs => rw [← mul_one z, ← smul_eq_mul, map_smul, smul_eq_mul]
  have h1 : IsUnit (a 1) := IsUnit.of_mul_eq_one (a.symm 1) <| by
    rw [mul_comm, ← h a, LinearEquiv.apply_symm_apply]
  rw [h a y]
  rcases Int.isUnit_iff.1 h1 with e | e <;> rw [e]
  · simp
  · exact ⟨-y, by ring⟩

/-- The parity on `π₁(G)_Γ`. -/
def parity (h : ∀ i, Even (D.split.rootDatum.coroot i)) : D.FundamentalCoinvariants →ₗ[ℤ] ZMod 2 :=
  Submodule.liftQ _ (Int.castAddHom (ZMod 2)).toIntLinearMap <| sup_le
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun i =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (h i).two_dvd)) <|
    Submodule.span_le.2 <| by
      rintro _ ⟨⟨a, y⟩, rfl⟩
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 (even_sub_self a.1 y).two_dvd

/-- The class of an odd cocharacter is not zero. -/
theorem cocharacterImage_ne_zero (h : ∀ i, Even (D.split.rootDatum.coroot i)) {y : ℤ} (hy : Odd y) :
    D.split.rootDatum.cocharacterImage D.cocharacterGaloisRep y ≠ 0 := fun e => by
  have := (congrArg (parity D h) e).trans (map_zero _)
  exact Int.not_even_iff_odd.2 hy (even_iff_two_dvd.2
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 this))

end ComplementaryLemmas.Kottwitz
