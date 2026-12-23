import Canon.AlgebraicGeometry.Group.Representation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.TensorProduct.MonoidAlgebra


universe u

open CategoryTheory TensorProduct

noncomputable section

namespace AlgebraicGroup.ReductiveWidening

variable (K : Type u) [Field K]

local notation "K̄" => CommAlgCat.of K (AlgebraicClosure K)

def gm : CommAlgCat.{u} K ⥤ GrpCat.{u} where
  obj A := GrpCat.of Aˣ
  map f := GrpCat.ofHom (Units.map (f.hom : _ →* _))
  map_id _ := rfl
  map_comp _ _ := rfl

def gmCorep :
    (gm K ⋙ forget GrpCat).CorepresentableBy (CommAlgCat.of K (LaurentPolynomial K)) where
  homEquiv {Y} :=
    { toFun := fun f => (⟨f.hom (LaurentPolynomial.T 1), f.hom (LaurentPolynomial.T (-1)),
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp,
        by rw [← map_mul, ← LaurentPolynomial.T_add]; simp⟩ : Yˣ)
      invFun := fun u => CommAlgCat.ofHom (AddMonoidAlgebra.lift K Y ℤ
        ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
      left_inv := fun f => by
        apply CommAlgCat.hom_ext
        rw [CommAlgCat.hom_ofHom]
        conv_rhs => rw [← (AddMonoidAlgebra.lift K Y ℤ).apply_symm_apply f.hom]
        congr 1
        apply MonoidHom.ext_mint
        simp [AddMonoidAlgebra.lift_symm_apply]
      right_inv := fun u => by
        apply Units.ext
        show (AddMonoidAlgebra.lift K Y ℤ ((Units.coeHom Y).comp (zpowersHom Yˣ u)))
          (AddMonoidAlgebra.single 1 1) = Units.val (α := ↑Y) u
        have hz : zpowersHom Yˣ u (Multiplicative.ofAdd 1) = u := zpow_one (u : Yˣ)
        rw [AddMonoidAlgebra.lift_single, one_smul, MonoidHom.comp_apply, hz]
        rfl }
  homEquiv_comp g f := by apply Units.ext; rfl

instance : (gm K ⋙ forget GrpCat).IsCorepresentable := (gmCorep K).isCorepresentable

def gmStd : AlgebraicGeometry.AffineGroupScheme.Representation (gm K) K where
  app R := GrpCat.ofHom (Units.map (algebraMap R (Module.End R (R ⊗[K] K))).toMonoidHom)
  naturality {R S} f := by
    refine GrpCat.hom_ext <| MonoidHom.ext fun g => Units.ext <| LinearMap.ext fun x => ?_
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul s v =>
      change f.hom (Units.val (α := R) g) • (s ⊗ₜ[K] v) =
        Module.End.baseChangeAlgHom f.hom (algebraMap R (Module.End R (R ⊗[K] K))
          (Units.val (α := R) g)) (s ⊗ₜ v)
      simp [Module.End.baseChangeAlgHom, smul_tmul', mul_comm]
    | add x y hx hy => simp only [map_add, hx, hy]

theorem variety_of_corep {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
    [(G ⋙ forget GrpCat).IsCorepresentable] {A : CommAlgCat.{u} K}
    (e : (G ⋙ forget GrpCat).CorepresentableBy A) (h1 : Algebra.FiniteType K A)
    (h2 : Algebra.IsGeometricallyReduced K A) :
    Algebra.FiniteType K (G ⋙ forget GrpCat).coreprX ∧
      Algebra.IsGeometricallyReduced K (G ⋙ forget GrpCat).coreprX := by
  have := h2
  exact ⟨h1.equiv (CommAlgCat.algEquivOfIso e.isoCoreprX),
    Algebra.IsGeometricallyReduced.of_injective
      ((CommAlgCat.algEquivOfIso e.isoCoreprX).symm : _ →ₐ[K] A)
      (CommAlgCat.algEquivOfIso e.isoCoreprX).symm.injective⟩

theorem geomReduced_laurent : Algebra.IsGeometricallyReduced K (LaurentPolynomial K) := by
  let e : AlgebraicClosure K ⊗[K] AddMonoidAlgebra K ℤ ≃ₐ[AlgebraicClosure K]
      AddMonoidAlgebra (AlgebraicClosure K) ℤ :=
    AddMonoidAlgebra.scalarTensorEquiv K (AlgebraicClosure K)
  exact (Algebra.isGeometricallyReduced_field_iff K _).mpr
    (isReduced_of_injective e e.injective)

theorem gm_unipotent_eq_one (h : (AlgebraicClosure K)ˣ)
    (hn : IsNilpotent ((((gmStd K).app K̄).hom h).1 - 1)) : h = 1 := by
  have : Nontrivial (AlgebraicClosure K ⊗[K] K) :=
    (Algebra.TensorProduct.rid K K (AlgebraicClosure K)).toEquiv.nontrivial
  have hn' : IsNilpotent (algebraMap (AlgebraicClosure K)
      (Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] K))
      ((h : AlgebraicClosure K) - 1)) := by
    rw [map_sub, map_one]; exact hn
  have hinj := (algebraMap (AlgebraicClosure K)
    (Module.End (AlgebraicClosure K) (AlgebraicClosure K ⊗[K] K))).injective
  exact Units.ext (sub_eq_zero.mp ((IsNilpotent.map_iff hinj).mp hn').eq_zero)

theorem gm_isReductive [PerfectField K] : IsReductive (gm K) := by
  obtain ⟨h1, h2⟩ := variety_of_corep K (gmCorep K)
    (AddMonoidAlgebra.finiteType_iff_group_fg.mpr inferInstance) (geomReduced_laurent K)
  refine ⟨h1, h2, fun I H _ _ _ _ hu => eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr ?_⟩
  exact gm_unipotent_eq_one K h (hu h hh K (gmStd K))

theorem isReductive_gm_zmod_two : IsReductive (gm (ZMod 2)) :=
  gm_isReductive (ZMod 2)

theorem not_charZero_zmod_two : ¬ CharZero (ZMod 2) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod 2) = ((0 : ℕ) : ZMod 2) := by decide
  exact absurd (Nat.cast_injective h2) (by decide)

theorem isEmpty_ringEquiv_zmod_two_rat : IsEmpty (ZMod 2 ≃+* ℚ) :=
  ⟨fun e => by
    have : Finite ℚ := Finite.of_equiv _ e.toEquiv
    exact not_finite ℚ⟩

theorem isReductive_gm_rat : IsReductive (gm ℚ) :=
  gm_isReductive ℚ

end AlgebraicGroup.ReductiveWidening
