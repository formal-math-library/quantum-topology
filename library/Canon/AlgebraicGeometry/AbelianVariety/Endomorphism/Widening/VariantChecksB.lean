import Canon.Algebra.Central.PositiveInvolution.Cone
import Canon.AlgebraicGeometry.Group.Reductive
import Canon.AlgebraicGeometry.AbelianVariety.Isogeny
import Canon.NumberTheory.ComplexMultiplication.CMType
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Canon.AlgebraicGeometry.AbelianVariety.Endomorphism

universe u v w

namespace AlgebraicGeometry

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct

/-- Not the library's main version. A `B`-abelian variety up to `R`-isogeny: an abelian variety `A` up to
`R`-isogeny together with a unital ring map `i : B → End(A)` (automatically `ℚ`-linear).
The source definition is unnumbered. -/
structure BAbelianVarietyOld (K : Type u) [Field K] (R : Type v) [CommRing R] (B : Type w)
    [Ring B] [Algebra ℚ B] where
  /-- The underlying abelian variety up to `R`-isogeny. -/
  toObj : IsogenyCategory K R
  /-- The action `i : B → End(A)`. -/
  action : B →+* End toObj

namespace BAbelianVarietyOld

variable {K : Type u} [Field K]
variable {R : Type v} [CommRing R] {B : Type w} [Ring B] [Algebra ℚ B]

/-- Not the library's main version. `Hom_B(A₁, A₂)` over the old body: the `R`-submodule of the
`f : A₁ → A₂` with `f ∘ i₁(b) = i₂(b) ∘ f` for all `b`. -/
def homB (X Y : BAbelianVarietyOld K R B) : Submodule R (X.toObj ⟶ Y.toObj) where
  carrier := {f | ∀ b : B, X.action b ≫ f = f ≫ Y.action b}
  add_mem' := by
    intro f g hf hg b
    exact (Preadditive.comp_add _ _ _ _ f g).trans ((congrArg₂ (· + ·) (hf b) (hg b)).trans
      (Preadditive.add_comp _ _ _ f g _).symm)
  zero_mem' := fun _ => Limits.comp_zero.trans Limits.zero_comp.symm
  smul_mem' := by
    intro r f hf b
    exact (Linear.comp_smul _ _ _ _ _ _).trans ((congrArg (r • ·) (hf b)).trans
      (Linear.smul_comp _ _ _ _ _ _).symm)

end BAbelianVarietyOld

end AlgebraicGeometry

namespace AlgebraicGeometry.BAbelianVarietyOld.VariantChecks

open CategoryTheory MonoidalCategory
open scoped TensorProduct ComplexConjugate

namespace IsogenyCategory.Sanity

variable {K : Type u} [Field K] {R : Type v} [CommRing R]

/-- As it stood:
The zero abelian variety `Spec K` (the unit group scheme over `K`), an object. -/
noncomputable def zero (K : Type u) [Field K] (R : Type v) [CommRing R] : IsogenyCategory K R where
  toOver := 𝟙_ (Over (Spec (.of K)))
  isProper := by change IsProper (𝟙 _); infer_instance
  geometricallyIntegral := by
    rw [geometricallyIntegral_iff, geometrically]
    intro L _ y Z fst snd h
    have : IsIso snd := h.isIso_snd_of_isIso (inst := inferInstanceAs (IsIso (𝟙 (Spec (.of K)))))
    have : Nonempty Z := ⟨inv snd (IsLocalRing.closedPoint L)⟩
    exact isIntegral_of_isOpenImmersion snd

/-- As it stood:
Degenerate case: the zero abelian variety is terminal, `Hom_R(A, 0) = 0`. -/
theorem subsingleton_hom_zero (A : IsogenyCategory K R) : Subsingleton (A ⟶ zero K R) := by
  have hM : ∀ m : HomGroup A.toOver (zero K R).toOver, m = 0 := fun m =>
    HomGroup.ext (CartesianMonoidalCategory.toUnit_unique _ _)
  have h0 : ∀ t : R ⊗[ℤ] HomGroup A.toOver (zero K R).toOver, t = 0 := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul r m => rw [hM m, TensorProduct.tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun f g => (h0 f).trans (h0 g).symm⟩

end IsogenyCategory.Sanity

variable {K : Type u} [Field K] {R : Type v} [CommRing R] {B : Type w} [Ring B] [Algebra ℚ B]

/-- As it stood:
Every morphism commutes with the images of the integers under unital ring maps
`ℚ → End`. -/
theorem intCast_action_comp {X Y : IsogenyCategory K R} (a : ℚ →+* End X) (c : ℚ →+* End Y)
    (f : X ⟶ Y) (k : ℤ) : a (k : ℚ) ≫ f = f ≫ c (k : ℚ) := by
  have h := AddMonoidHom.ext_int
    (f := (Preadditive.rightComp X f).comp (a.toAddMonoidHom.comp (Int.castAddHom ℚ)))
    (g := (Preadditive.leftComp Y f).comp (c.toAddMonoidHom.comp (Int.castAddHom ℚ)))
    (by
      change a ((1 : ℤ) : ℚ) ≫ f = f ≫ c ((1 : ℤ) : ℚ)
      rw [Int.cast_one, map_one, map_one, End.one_def, End.one_def, Category.id_comp,
        Category.comp_id])
  exact DFunLike.congr_fun h k

/-- As it stood:
Characterisation: for `B = ℚ`, `Hom_B = Hom_R` (every morphism commutes with the unital
`ℚ`-actions). -/
theorem homB_rat_eq_top_old (X Y : BAbelianVarietyOld K R ℚ) : X.homB Y = ⊤ := by
  refine eq_top_iff.2 fun f _ q => ?_
  set a := X.action
  set c := Y.action
  have hd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hq : (q.num : ℚ) = q * q.den := (Rat.mul_den_eq_num q).symm
  have hX : a (q.den : ℚ) ≫ a q = a q.num := by rw [hq, map_mul]; rfl
  have hY : c (q.den : ℚ) ≫ c q = c q.num := by rw [hq, map_mul]; rfl
  have hdX : a (q.den : ℚ) ≫ f = f ≫ c (q.den : ℚ) := by
    simpa using intCast_action_comp a c f q.den
  have hinv : a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ) = 𝟙 _ := by
    calc a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ) = a ((q.den : ℚ) * (q.den : ℚ)⁻¹) := by
          rw [map_mul]; rfl
      _ = 𝟙 _ := by rw [mul_inv_cancel₀ hd, map_one]; rfl
  calc a q ≫ f = (a (q.den : ℚ)⁻¹ ≫ a (q.den : ℚ)) ≫ a q ≫ f := by
        rw [hinv, Category.id_comp]
    _ = a (q.den : ℚ)⁻¹ ≫ (a q.num ≫ f) := by rw [← hX]; simp only [Category.assoc]
    _ = a (q.den : ℚ)⁻¹ ≫ (f ≫ c q.num) := by rw [intCast_action_comp a c f q.num]
    _ = a (q.den : ℚ)⁻¹ ≫ (a (q.den : ℚ) ≫ f) ≫ c q := by
        rw [← hY, hdX]; simp only [Category.assoc]
    _ = f ≫ c q := by
        rw [← Category.assoc, ← Category.assoc, hinv, Category.id_comp]

/-- As it stood:
The action of a central element of `B` is a `B`-endomorphism. -/
theorem action_mem_homB_old (X : BAbelianVarietyOld K R B) (b : B) (hb : ∀ c, c * b = b * c) :
    X.action b ∈ X.homB X := by
  intro c
  change X.action b * X.action c = X.action c * X.action b
  rw [← map_mul, ← map_mul, hb c]

/-- As it stood:
Degenerate case: every morphism to a `B`-abelian variety on the zero abelian variety is a
`B`-homomorphism, `Hom_B(X, Y) = ⊤` when `Y` is zero. -/
theorem homB_eq_top_of_toObj_eq_zero_old (X Y : BAbelianVarietyOld K R B)
    (hY : Y.toObj = IsogenyCategory.Sanity.zero K R) : X.homB Y = ⊤ := by
  obtain ⟨Y, c⟩ := Y
  subst hY
  have := IsogenyCategory.Sanity.subsingleton_hom_zero (R := R) X.toObj
  exact eq_top_iff.2 fun f _ b => Subsingleton.elim _ _

end AlgebraicGeometry.BAbelianVarietyOld.VariantChecks
