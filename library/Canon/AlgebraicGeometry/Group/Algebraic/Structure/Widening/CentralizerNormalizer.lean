import Canon.AlgebraicGeometry.Group.Algebraic.Structure
import Mathlib.AlgebraicGeometry.Group.Affine
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.RingTheory.Coalgebra.MonoidAlgebra

namespace AlgebraicGeometry.GroupScheme.WideningProbe

open CategoryTheory
open scoped MonObj

/-- Over the base `Spec ℤ`, the multiplicative group `G = Spec ℤ[ℤ]` has centralizer and
normalizer of `𝟙 : G ⟶ G` equal to the whole of `G` (`G` is commutative), and `Spec ℤ` lies over
no field: there is no morphism `Spec ℤ ⟶ Spec k` for a field `k`. -/
theorem centralizer_normalizer_spec_int_laurent :
    centralizer (𝟙 ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))) = ⊤ ∧
    normalizer (𝟙 ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))) = ⊤ ∧
    ∀ (k : Type) [Field k], IsEmpty (Spec (.of ℤ) ⟶ Spec (.of k)) := by
  refine ⟨top_le_iff.mp fun _ _ _ _ _ _ => Commute.all _ _,
    top_le_iff.mp fun _ g _ _ f h => ⟨(f ≫ g) * (h ≫ 𝟙 _) * (f ≫ g)⁻¹,
      (Category.comp_id _).symm⟩, fun k _ => ⟨fun f => ?_⟩⟩
  let φ : k →+* ℤ := (Spec.preimage f).hom
  have h2 : (2 : k) ≠ 0 := fun h => by
    have := congrArg φ h
    rw [map_ofNat, map_zero] at this
    omega
  have h1 := congrArg φ (mul_inv_cancel₀ h2)
  rw [map_mul, map_ofNat, map_one] at h1
  omega

/-- Over the base `Spec ℤ`, for the multiplicative group `G = Spec ℤ[ℤ]` and the first projection
`fst : G × G ⟶ G`, the centralizer and the normalizer of `fst` are the whole of `G`, and `fst` is
not a monomorphism (the `ℤ`-points `1` and `-1` of `G` are distinct), so `G × G ⟶ G` is no
subgroup scheme of `G`. -/
theorem centralizer_normalizer_fst_spec_int_laurent :
    centralizer (CartesianMonoidalCategory.fst
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))) = ⊤ ∧
    normalizer (CartesianMonoidalCategory.fst
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))) = ⊤ ∧
    ¬ Mono (CartesianMonoidalCategory.fst
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))
      ((Spec (.of (AddMonoidAlgebra ℤ ℤ))).asOver (Spec (.of ℤ)))) := by
  refine ⟨top_le_iff.mp fun _ _ _ _ _ _ => Commute.all _ _,
    top_le_iff.mp fun _ g _ _ f h =>
      ⟨CartesianMonoidalCategory.lift
        ((f ≫ g) * (h ≫ CartesianMonoidalCategory.fst _ _) * (f ≫ g)⁻¹)
        (h ≫ CartesianMonoidalCategory.snd _ _),
      (CartesianMonoidalCategory.lift_fst _ _).symm⟩, fun hm => ?_⟩
  let F₁ : Multiplicative ℤ →* ℤ := 1
  let F₂ : Multiplicative ℤ →* ℤ := (Units.coeHom ℤ).comp (zpowersHom ℤˣ (-1))
  let b := Spec.mapMulEquiv (R := ℤ) (S := AddMonoidAlgebra ℤ ℤ) (T := ℤ)
    (WithConv.toConv (AddMonoidAlgebra.lift ℤ ℤ ℤ F₁))
  let c := Spec.mapMulEquiv (R := ℤ) (S := AddMonoidAlgebra ℤ ℤ) (T := ℤ)
    (WithConv.toConv (AddMonoidAlgebra.lift ℤ ℤ ℤ F₂))
  have hl : CartesianMonoidalCategory.lift b b = CartesianMonoidalCategory.lift b c :=
    hm.right_cancellation _ _ (by
      rw [CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.lift_fst])
  have hbc : b = c := by
    simpa using congrArg (· ≫ CartesianMonoidalCategory.snd _ _) hl
  have h2 : AddMonoidAlgebra.lift ℤ ℤ ℤ F₁ (AddMonoidAlgebra.single 1 1) =
      AddMonoidAlgebra.lift ℤ ℤ ℤ F₂ (AddMonoidAlgebra.single 1 1) :=
    congrArg (fun x => (WithConv.ofConv x) (AddMonoidAlgebra.single 1 1))
      (Spec.mapMulEquiv.injective hbc)
  rw [AddMonoidAlgebra.lift_single, AddMonoidAlgebra.lift_single] at h2
  simp [F₁, F₂] at h2

end AlgebraicGeometry.GroupScheme.WideningProbe
