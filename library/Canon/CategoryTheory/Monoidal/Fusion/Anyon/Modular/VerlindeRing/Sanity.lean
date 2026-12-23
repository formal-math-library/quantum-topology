import Canon.CategoryTheory.Monoidal.Fusion.Anyon.Modular.VerlindeRing
import Canon.Models.PointedFusion
import Mathlib.Data.ZMod.Defs

noncomputable section

namespace VerlindeRingSanity

open CategoryTheory MonoidalCategory MonoidalCategory.VerlindeAlgebra PointedFusion
open scoped PointedFusion.HMat PointedFusion.GMat

/-- The trivial sign form on `ZMod 2` (the braiding plays no role here). -/
def trivialForm : SignForm (ZMod 2) where
  b _ _ := 1
  add_left _ _ _ := rfl
  add_right _ _ _ := rfl
  sq _ _ := rfl
  two x := by revert x; decide

/-- The fusion category `Vec_{ℤ/2}`. -/
abbrev V2 : Type 1 := GMat trivialForm

/-- Finitely many simple classes. -/
instance : Finite (SimpleClass V2) := Finite.of_equiv _ GMat.classEquiv

/-- Hom spaces of a fusion category are finite-dimensional. -/
instance (X Y : V2) : FiniteDimensional ℂ (X ⟶ Y) :=
  IsMultifusionCategory.finiteDimensional_hom X Y

/-- Distinct degrees give distinct simple classes. -/
theorem cls_injective : Function.Injective (GMat.cls (σ := trivialForm)) :=
  GMat.classEquiv.injective

/-- The two labels `1 = cls 0` and `ψ = cls 1` differ. -/
theorem cls_one_ne_zero : GMat.cls (σ := trivialForm) 1 ≠ GMat.cls 0 :=
  fun h => absurd (cls_injective h) (by decide)

/-- The class of the unit object `𝟙` of `Vec_{ℤ/2}` is `cls 0`. -/
theorem unit_eq : (SimpleClass.unit : SimpleClass V2) = GMat.cls 0 := Subtype.ext rfl

/-- The unit law of the fusion coefficients at a named input: `N^ψ_{1ψ} = 1`. -/
theorem fusionCoeff_vacuum_psi :
    fusionCoeff ℂ (GMat.cls (σ := trivialForm) 0) (GMat.cls 1) (GMat.cls 1) = 1 := by
  rw [← unit_eq, fusionCoeff_unit_left, if_pos rfl]

/-- The unit law at a named input: `N^1_{1ψ} = 0`. -/
theorem fusionCoeff_vacuum_psi_vacuum :
    fusionCoeff ℂ (GMat.cls (σ := trivialForm) 0) (GMat.cls 1) (GMat.cls 0) = 0 := by
  rw [← unit_eq, fusionCoeff_unit_left, unit_eq, if_neg (Ne.symm cls_one_ne_zero)]

/-- The representative of `cls g` is isomorphic to `ℂ_g`. -/
theorem nonempty_iso_cls (g : ZMod 2) :
    Nonempty ((GMat.cls (σ := trivialForm) g).1.out ≅ GMat.simpleObj trivialForm g) :=
  _root_.Quotient.mk_out (s := isIsomorphicSetoid V2) (GMat.simpleObj trivialForm g)

open scoped Classical in
/-- The fusion rule `ψ × ψ = 1` of `Vec_{ℤ/2}`: `N^c_{ψψ} = δ_{c1}`. -/
theorem fusionCoeff_psi_psi (c : SimpleClass V2) :
    fusionCoeff ℂ (GMat.cls 1) (GMat.cls 1) c = if c = GMat.cls 0 then 1 else 0 := by
  obtain ⟨e⟩ := nonempty_iso_cls 1
  obtain ⟨e0⟩ := nonempty_iso_cls 0
  exact (Linear.homCongr ℂ (Iso.refl c.1.out)
    (tensorIso e e ≪≫ GMat.simpleObjSq 1 ≪≫ e0.symm)).finrank_eq.trans (finrank_hom_out c _)

/-- Every label of `Vec_{ℤ/2}` is self-dual: `ψ̄ = ψ`. -/
theorem dualClass_psi : dualClass (GMat.cls (σ := trivialForm) 1).1 = (GMat.cls 1).1 := by
  rw [dualClass_eq_mk]
  exact _root_.Quotient.out_eq _

/-- `N^1_{ψψ} = 1` and `N^1_{1ψ} = 0` in `Vec_{ℤ/2}`, from `N^1_{ab} = δ_{b ā}`. -/
theorem finrank_unit_psi_psi :
    Module.finrank ℂ (𝟙_ V2 ⟶ (GMat.cls 1).1.out ⊗ (GMat.cls 1).1.out) = 1 ∧
      Module.finrank ℂ (𝟙_ V2 ⟶ (GMat.cls 0).1.out ⊗ (GMat.cls 1).1.out) = 0 := by
  constructor
  · rw [finrank_unit_hom_out_tensor, if_pos dualClass_psi]
  · rw [finrank_unit_hom_out_tensor, if_neg]
    intro h
    have h' : dualClass (GMat.cls (σ := trivialForm) 0).1 = (GMat.cls 0).1 := by
      rw [dualClass_eq_mk]
      exact _root_.Quotient.out_eq _
    exact cls_one_ne_zero (Subtype.ext (h.symm.trans h'))

/-- The cup of `Vec_{ℤ/2}` is adjoint to its cap. -/
theorem dagger_cup (X : V2) : (η_ X X)† = ε_ X X :=
  Subtype.ext (HMat.hom_ext fun p u => by
    change star (HMat.cup X.X u p) = HMat.cap X.X p u
    simp [HMat.cup, HMat.cap])

/-- The inverse right unitor of `Vec_{ℤ/2}` is adjoint to the right unitor. -/
theorem dagger_rightUnitor_inv (X : V2) : ((ρ_ X).inv)† = (ρ_ X).hom := by
  have hu : (ρ_ X).hom ≫ ((ρ_ X).hom)† = 𝟙 _ := IsUnitary.hom_dagger_id
  have h : ((ρ_ X).hom)† = (ρ_ X).inv := by
    rw [← Iso.inv_hom_id_assoc (ρ_ X) (((ρ_ X).hom)†), hu, Category.comp_id]
  rw [← h, DaggerCategory.dagger_dagger]

/-- Kitaev's duality axiom holds in `Vec_{ℤ/2}`: every label is its own antiparticle, the
amplitude of Eq. (186) being the identity (a zigzag). -/
theorem dualityAxiom_V2 : DualityAxiom V2 := by
  intro a
  refine ⟨a, η_ a.1.out a.1.out, η_ a.1.out a.1.out, ?_⟩
  have hwl : (a.1.out ◁ η_ a.1.out a.1.out)† = a.1.out ◁ ε_ a.1.out a.1.out := by
    rw [← id_tensorHom, IsDaggerMonoidal.dagger_tensorHom, DaggerCategory.dagger_id,
      dagger_cup, id_tensorHom]
  rw [DaggerCategory.dagger_comp, hwl, vacuumSplitRight, dagger_rightUnitor_inv, vacuumSplitLeft,
    ExactPairing.evaluation_coevaluation_assoc]
  simp only [Iso.inv_hom_id_assoc, Iso.inv_hom_id]
  have := a.2
  exact id_nonzero _

end VerlindeRingSanity
