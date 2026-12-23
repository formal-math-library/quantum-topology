import Canon.AlgebraicGeometry.Group.LatticeTorus
import Mathlib.AlgebraicGeometry.Limits

/-!
# The functor of points of the torus of a lattice

The torus `X_Λ` of an abelian group `Λ` represents the functor that takes a scheme `S` to the group
of homomorphisms from `Λ` to the invertible functions on `S`.

## Main results

* `AlgebraicGeometry.torusOfLattice.exists_mulEquiv`
-/

open CategoryTheory Opposite

open scoped MonObj

namespace AlgebraicGeometry.torusOfLattice

/-- The points of the torus of `Λ` with values in a scheme `S` are the homomorphisms from `Λ` to
the invertible functions on `S`, multiplied pointwise: a point goes to the pull-backs of the
functions of the elements of `Λ`. -/
theorem exists_mulEquiv (Λ : Type) [AddCommGroup Λ] (S : Over (Spec (CommRingCat.of ℤ))) :
    ∃ e : (S ⟶ (torusOfLattice Λ).X) ≃* (Multiplicative Λ →* Γ(S.left, ⊤)ˣ), ∀ x v,
      (e x (.ofAdd v) : Γ(S.left, ⊤)) = x.left.appTop
        ((Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℤ Λ))).inv (AddMonoidAlgebra.single v 1)) := by
  let T := Γ(S.left, ⊤)
  let j : S ⟶ (Spec T).asOver (Spec (CommRingCat.of ℤ)) :=
    Over.homMk S.left.toSpecΓ (specZIsTerminal.hom_ext _ _)
  let U : (Multiplicative Λ →* Tˣ) ≃* (Multiplicative Λ →* T) :=
    { toFun f := (Units.coeHom T).comp f
      invFun f := f.toHomUnits
      left_inv f := by ext; rfl
      right_inv f := by ext; rfl
      map_mul' f g := by ext; rfl }
  let L : (Multiplicative Λ →* Tˣ) ≃*
      ((Spec T).asOver (Spec (CommRingCat.of ℤ)) ⟶ (torusOfLattice Λ).X) :=
    (U.trans (AddMonoidAlgebra.liftMulEquiv (R := ℤ) (M := Λ) (A := T))).trans
      (Spec.mapMulEquiv (R := ℤ) (S := AddMonoidAlgebra ℤ Λ) (T := T))
  let φ (f : Multiplicative Λ →* Tˣ) : CommRingCat.of (AddMonoidAlgebra ℤ Λ) ⟶ T :=
    CommRingCat.ofHom (AddMonoidAlgebra.lift ℤ T Λ (U f)).toRingHom
  have hL (f : Multiplicative Λ →* Tˣ) :
      (j ≫ L f).left = ΓSpec.adjunction.homEquiv S.left (op (.of (AddMonoidAlgebra ℤ Λ)))
        (φ f).op :=
    (ΓSpec.adjunction.homEquiv_unit S.left _ (φ f).op).symm
  have hφ (f : Multiplicative Λ →* Tˣ) (v : Λ) :
      (φ f).hom (AddMonoidAlgebra.single v 1) = f (.ofAdd v) :=
    (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul ℤ _)
  have hb : Function.Bijective fun f => j ≫ L f := by
    refine ⟨fun f g h => ?_, fun x => ?_⟩
    · have h' := (hL f).symm.trans ((congrArg (·.left) h).trans (hL g))
      have he : φ f = φ g := Quiver.Hom.op_inj ((ΓSpec.adjunction.homEquiv _ _).injective h')
      exact MonoidHom.ext fun v => Units.ext ((hφ f v.toAdd).symm.trans
        ((congrArg (fun k => k.hom (AddMonoidAlgebra.single v.toAdd 1)) he).trans (hφ g v.toAdd)))
    · let ψ : CommRingCat.of (AddMonoidAlgebra ℤ Λ) ⟶ T :=
        ((ΓSpec.adjunction.homEquiv S.left (op (.of (AddMonoidAlgebra ℤ Λ)))).symm x.left).unop
      refine ⟨U.symm ((AddMonoidAlgebra.lift ℤ T Λ).symm ψ.hom.toIntAlgHom), ?_⟩
      refine Over.OverMorphism.ext ((hL _).trans ?_)
      have he : φ (U.symm ((AddMonoidAlgebra.lift ℤ T Λ).symm ψ.hom.toIntAlgHom)) = ψ := by
        simp only [φ, MulEquiv.apply_symm_apply]
        exact congrArg (fun k : AddMonoidAlgebra ℤ Λ →ₐ[ℤ] T => CommRingCat.ofHom k.toRingHom)
          ((AddMonoidAlgebra.lift ℤ T Λ).apply_symm_apply _)
      rw [he]
      exact (ΓSpec.adjunction.homEquiv _ _).apply_symm_apply _
  let E : (Multiplicative Λ →* Tˣ) ≃* (S ⟶ (torusOfLattice Λ).X) :=
    { Equiv.ofBijective _ hb with
      map_mul' f g := (congrArg (j ≫ ·) (L.map_mul f g)).trans (MonObj.comp_mul _ _ _) }
  refine ⟨E.symm, fun x v => ?_⟩
  obtain ⟨f, rfl⟩ := E.surjective x
  rw [MulEquiv.symm_apply_apply]
  change (f (.ofAdd v) : T) = (j ≫ L f).left.appTop _
  rw [hL]
  have h := congr($(ΓSpecIso_inv_ΓSpec_adjunction_homEquiv (φ f))
    (AddMonoidAlgebra.single v (1 : ℤ)))
  exact (hφ f v).symm.trans h.symm

end AlgebraicGeometry.torusOfLattice
