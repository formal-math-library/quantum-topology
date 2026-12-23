import Canon.CategoryTheory.Monoidal.Fusion.Extension.Associativity
import Canon.CategoryTheory.Monoidal.Fusion.Extension.Obstruction.Sanity
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

namespace AssociativitySanity

open CategoryTheory MonoidalCategory groupCohomology MulCohomologySanity

/-- `ℚ` as an object of `ModuleCat ℚ`. -/
abbrev Q : ModuleCat.{0} ℚ := ModuleCat.of ℚ ℚ

/-- The zero module. -/
abbrev P0 : ModuleCat.{0} ℚ := ModuleCat.of ℚ PUnit

/-- The constant product `X ⊗ Y = ℚ`: associativity constraints are families of scalars. -/
abbrev constF : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ ⥤ ModuleCat.{0} ℚ :=
  (Functor.const _).obj ((Functor.const _).obj Q)

/-- The constraint `α = id` of `constF`. -/
abbrev idAssoc : ∀ X Y Z : ModuleCat.{0} ℚ,
    (constF.obj ((constF.obj X).obj Y)).obj Z ≅ (constF.obj X).obj ((constF.obj Y).obj Z) :=
  fun _ _ _ => Iso.refl Q

/-- The grading `C_1 = ` zero modules, `C_t = ` nonzero modules. -/
def sgrade : Multiplicative (ZMod 2) → ObjectProperty (ModuleCat.{0} ℚ) :=
  fun g X => if g = 1 then Subsingleton X else Nontrivial X

/-- The constraint `-1` on triples of nonzero modules, `1` otherwise. -/
noncomputable def signAssoc : ∀ X Y Z : ModuleCat.{0} ℚ,
    (constF.obj ((constF.obj X).obj Y)).obj Z ≅ (constF.obj X).obj ((constF.obj Y).obj Z) :=
  fun X Y Z => by
    classical
    exact (Iso.refl Q).unitsSMul
      (if Nontrivial X ∧ Nontrivial Y ∧ Nontrivial Z then (-1 : ℚˣ) else 1)

/-- `ℚ ∈ C_t`. -/
theorem sgrade_Q : sgrade t Q := by
  show (if t = 1 then Subsingleton Q else Nontrivial Q)
  rw [if_neg (by decide)]; infer_instance

/-- `0 ∈ C_1`. -/
theorem sgrade_P0 : sgrade 1 P0 := by
  show (if (1 : Multiplicative (ZMod 2)) = 1 then Subsingleton P0 else Nontrivial P0)
  rw [if_pos rfl]; infer_instance

/-- A scalar endomorphism `c • 𝟙 ℚ` determines `c`. -/
theorem smul_id_Q_injective {c d : ℚ} (h : c • 𝟙 Q = d • 𝟙 Q) : c = d := by
  simpa [ModuleCat.hom_smul, ModuleCat.hom_id] using congrArg (fun φ : Q ⟶ Q => φ.hom (1 : ℚ)) h

open Classical in
/-- The degree of a module for `sgrade`: `t` if it is nonzero, `1` otherwise. -/
noncomputable def degQ (X : ModuleCat.{0} ℚ) : Multiplicative (ZMod 2) :=
  if Nontrivial X then t else 1

/-- `sgrade f X` forces `f = degQ X`. -/
theorem degQ_eq_of_sgrade {f : Multiplicative (ZMod 2)} {X : ModuleCat.{0} ℚ}
    (hX : sgrade f X) : degQ X = f := by
  unfold sgrade at hX
  by_cases hf : f = 1
  · rw [if_pos hf] at hX
    rw [degQ, if_neg (fun h => not_nontrivial X h), hf]
  · rw [if_neg hf] at hX
    have ht : f = t := by revert hf; revert f; decide
    rw [degQ, if_pos hX, ht]

/-- A `2`-cochain on `ℤ/2`: `β(1, t) = 2`, `β = 1` elsewhere. -/
def cobBeta (x : Fin 2 → Multiplicative (ZMod 2)) : ℚˣ :=
  if x 0 = 1 ∧ x 1 = t then Units.mk0 2 two_ne_zero else 1

/-- `∂β(1, 1, t) = 2`, so `∂β ≠ 1`. -/
theorem coboundary_cobBeta_one_one_t :
    ((mulAutCoboundary 1 2 cobBeta ![1, 1, t] : ℚˣ) : ℚ) = 2 := by
  have h1t : (1 : Multiplicative (ZMod 2)) ≠ t := by decide
  rw [mulAutCoboundary_two_apply]
  simp [cobBeta, h1t]

/-- An asymmetric `3`-cochain on `ℤ/2`: `2` when the first argument is `t`. -/
def firstCochain (x : Fin 3 → Multiplicative (ZMod 2)) : ℚˣ :=
  if x 0 = t then Units.mk0 2 two_ne_zero else 1

/-- The hom of a rescaled isomorphism. -/
theorem unitsSMul_hom {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
    (c : kˣ) {X Y : C} (e : X ≅ Y) : (e.unitsSMul c).hom = (c : k) • e.hom := rfl

/-- The inverse of a rescaled isomorphism. -/
theorem unitsSMul_inv {k C : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
    (c : kˣ) {X Y : C} (e : X ≅ Y) : (e.unitsSMul c).inv = ((c⁻¹ : kˣ) : k) • e.inv := rfl

/-- Scalars on five composable morphisms, the third under a `k`-linear functor `F`,
collect in front. Applied by unification, so adjacent objects need only agree up to unfolding
(the faces of (58) meet at `bifunctorComp` objects). -/
theorem smul_comp_five {k C C' : Type*} [Field k] [Category C] [Preadditive C] [Linear k C]
    [Category C'] [Preadditive C'] [Linear k C'] (F : C' ⥤ C) [F.Linear k]
    {X₀ X₁ X₄ X₅ : C} {Y₂ Y₃ : C'} (c₁ c₂ c₃ c₄ c₅ : k) (f₁ : X₀ ⟶ X₁) (f₂ : X₁ ⟶ F.obj Y₂)
    (g₃ : Y₂ ⟶ Y₃) (f₄ : F.obj Y₃ ⟶ X₄) (f₅ : X₄ ⟶ X₅) :
    (c₁ • f₁) ≫ (c₂ • f₂) ≫ F.map (c₃ • g₃) ≫ (c₄ • f₄) ≫ (c₅ • f₅) =
      (c₁ * c₂ * c₃ * c₄ * c₅) • (f₁ ≫ f₂ ≫ F.map g₃ ≫ f₄ ≫ f₅) := by
  simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  ring

end AssociativitySanity

namespace CategoryTheory

open AssociativitySanity MonoidalCategory groupCohomology MulCohomologySanity

section Cube

variable {k : Type*} [Field k] {D : Type*} [Category D] [MonoidalCategory D]
  {G : Type*} [Group G] {C : G → Type*} [∀ g, Category (C g)] [∀ g, Preadditive (C g)]
  [∀ g, Linear k (C g)] [∀ g, MonoidalLeftAction D (C g)] [∀ g, MonoidalRightAction D (C g)]
  (P : ∀ g h l : G, g * h = l → BalancedFunctor k D (C g) (C h) (C l))
  (A : ∀ (f g h u v w : G) (hu : f * g = u) (hv : g * h = v) (hw : u * h = w) (hw' : f * v = w),
    bifunctorComp₁₂ (P f g u hu).functor (P u h w hw).functor ≅
      bifunctorComp₂₃ (P f v w hw').functor (P g h v hv).functor)

attribute [local instance] BalancedFunctor.additive BalancedFunctor.linear
  BalancedFunctor.additive_obj BalancedFunctor.linear_obj

/-- Characterisation (ENO (60)): rescaling every face `α_{f,g,h}` by `β(f,g,h)` multiplies the
composite (58) at `(f, g, h, l)` by `(∂β)(f, g, h, l)` (trivial action). Catches the faces composed
in the opposite orientation (factor `∂β⁻¹`).
Catalogue: rt-con-scalar-f-g-h-k-associativity-cube. -/
theorem associativityCube_rescaled (β : (Fin 3 → G) → kˣ) (f g h l : G) (x : C f) (y : C g)
    (z : C h) (w : C l) :
    associativityCube P
      (fun f g h u v w hu hv hw hw' => (A f g h u v w hu hv hw hw').unitsSMul (β ![f, g, h]))
      f g h l x y z w =
    ((mulAutCoboundary (1 : G →* MulAut kˣ) 3 β ![f, g, h, l] : kˣ) : k) •
      associativityCube P A f g h l x y z w := by
  simp only [associativityCube, unitsSMul_hom, unitsSMul_inv, NatTrans.app_smul, Functor.map_smul]
  refine (smul_comp_five
    ((P f (g * h * l) (f * g * h * l) (by simp only [mul_assoc])).functor.obj x)
    _ _ _ _ _ _ _ _ _ _).trans ?_
  congr 1
  rw [mulAutCoboundary_three_apply]
  push_cast
  ring

/-- Characterisation (ENO (60)): if `ν` is the cube scalar of `A`, then `ν · ∂β` is the cube
scalar of `A` rescaled by `β`. Catches the convention composite `= ν⁻¹ • 𝟙`.
Catalogue: rt-con-scalar-f-g-h-k-associativity-cube. -/
theorem isAssociativityCubeScalar_rescaled (β : (Fin 3 → G) → kˣ) (ν : (Fin 4 → G) → kˣ)
    (hν : IsAssociativityCubeScalar P A ν) :
    IsAssociativityCubeScalar P
      (fun f g h u v w hu hv hw hw' => (A f g h u v w hu hv hw hw').unitsSMul (β ![f, g, h]))
      (ν * mulAutCoboundary (1 : G →* MulAut kˣ) 3 β) := by
  intro a x y z w
  have ha : ![a 0, a 1, a 2, a 3] = a := by
    funext i; fin_cases i <;> rfl
  rw [associativityCube_rescaled, hν a x y z w, smul_smul, ha, Pi.mul_apply, Units.val_mul,
    mul_comm]

/-- Degenerate case: on zero categories every `ν` is a cube scalar (the source's uniqueness of
`ν` needs simple `C_g`). Catches a cube relation that constrains `ν` without reference to the
composite.
Catalogue: rt-con-scalar-f-g-h-k-associativity-cube. -/
theorem isAssociativityCubeScalar_of_isZero (hC : ∀ g (X : C g), Limits.IsZero X)
    (ν : (Fin 4 → G) → kˣ) : IsAssociativityCubeScalar P A ν :=
  fun _ _ _ _ _ => (hC _ _).eq_of_src _ _

variable [∀ g, Limits.HasFiniteBiproducts (C g)] [∀ g, BimoduleAction D D (C g)]

/-- Characterisation (Theorem 8.8, cohomological half): `O4(c, M) = 1` iff `ν ∈ B⁴(G, k×)`.
Catches an `O4` that does not depend on `ν`.
Catalogue: rt-def-associativity-constraint-obstruction-class. -/
theorem SystemOfProducts.associativityObstruction_eq_one_iff (S : SystemOfProducts k D G C)
    (ν : (Fin 4 → G) → kˣ) (hν : IsAssociativityCubeScalar S.product S.associator ν)
    (hc : mulAutCoboundary (1 : G →* MulAut kˣ) 4 ν = 1) :
    S.associativityObstruction ν hν hc = 1 ↔ ν ∈ mulCoboundaries (1 : G →* MulAut kˣ) 4 := by
  rw [SystemOfProducts.associativityObstruction, QuotientGroup.eq_one_iff,
    Subgroup.mem_subgroupOf]

end Cube

section CubeUnit

variable {k : Type*} [Field k] {D : Type*} [Category D] [MonoidalCategory D]
  {C : Unit → Type*} [∀ g, Category (C g)] [∀ g, Preadditive (C g)]
  [∀ g, Linear k (C g)] [∀ g, MonoidalLeftAction D (C g)] [∀ g, MonoidalRightAction D (C g)]
  [∀ g, Limits.HasFiniteBiproducts (C g)] [∀ g, BimoduleAction D D (C g)]

/-- Degenerate: for the trivial group `O4(c, M) = 1` (`H⁴(1, k×) = 0`; every `4`-cochain is
`∂` of the constant `3`-cochain). Catches an `O4` taken in cocycles without the quotient.
Catalogue: rt-def-associativity-constraint-obstruction-class. -/
theorem SystemOfProducts.associativityObstruction_unit (S : SystemOfProducts k D Unit C)
    (ν : (Fin 4 → Unit) → kˣ) (hν : IsAssociativityCubeScalar S.product S.associator ν)
    (hc : mulAutCoboundary (1 : Unit →* MulAut kˣ) 4 ν = 1) :
    S.associativityObstruction ν hν hc = 1 := by
  rw [SystemOfProducts.associativityObstruction_eq_one_iff]
  refine MonoidHom.mem_range.mpr ⟨fun _ => ν fun _ => (), ?_⟩
  funext x
  have hx : x = ![(), (), (), ()] := Subsingleton.elim _ _
  change mulAutCoboundary (1 : Unit →* MulAut kˣ) 3 (fun _ => ν fun _ => ()) x = ν x
  rw [hx, mulAutCoboundary_three_apply]
  simp only [mul_inv_cancel, one_mul]

end CubeUnit

section Twist

/-- Degenerate: twisting by `ω = 1` returns `α`. Catches a twist that rescales even by the
trivial cochain.
Catalogue: rt-con-twisting-associativity-constraint-3-cocycle. -/
theorem twistAssociator_one {k G C : Type*} [Field k] [Group G] [Category C] [Preadditive C]
    [Linear k C] (F : C ⥤ C ⥤ C) (grade : G → ObjectProperty C)
    (α : ∀ X Y Z : C, (F.obj ((F.obj X).obj Y)).obj Z ≅ (F.obj X).obj ((F.obj Y).obj Z))
    {f g h : G} {X Y Z : C} (hX : grade f X) (hY : grade g Y) (hZ : grade h Z) :
    twistAssociator F grade (1 : (Fin 3 → G) → kˣ) α hX hY hZ = α X Y Z := by
  ext
  simp [twistAssociator, Iso.unitsSMul]

/-- On the scalar model `constF`, `α^ω_{X,Y,Z}` for `X ∈ C_t`, `Y, Z ∈ C_1` is
`ω(t, 1, 1) = 2`. Catches `ω⁻¹` and the reversed argument order `ω(h, g, f)`.
Catalogue: rt-con-twisting-associativity-constraint-3-cocycle. -/
theorem twistAssociator_firstCochain :
    (twistAssociator constF (fun _ _ => True) firstCochain idAssoc (f := t) (g := 1) (h := 1)
      (X := Q) (Y := Q) (Z := Q) trivial trivial trivial).hom = (2 : ℚ) • 𝟙 Q := by
  show ((firstCochain ![t, 1, 1] : ℚˣ) : ℚ) • (Iso.refl Q).hom = (2 : ℚ) • 𝟙 Q
  simp [firstCochain]

/-- Degenerate: every constraint is equivalent to itself (`ω = 1 ∈ B³`).
Catalogue: rt-def-equivalent-associativity-constraints. -/
theorem associatorsEquivalent_refl {k G C : Type*} [Field k] [Group G] [Category C]
    [Preadditive C] [Linear k C] (F : C ⥤ C ⥤ C) (grade : G → ObjectProperty C)
    (α : ∀ X Y Z : C, (F.obj ((F.obj X).obj Y)).obj Z ≅ (F.obj X).obj ((F.obj Y).obj Z)) :
    AssociatorsEquivalent k F grade α α :=
  ⟨1, Subgroup.one_mem _, fun hX hY hZ => (twistAssociator_one F grade α hX hY hZ).symm⟩

/-- Non-instance: on `constF` with `C_1 = 0`, `C_t = ` nonzero modules, the constraint equal to
`-1` exactly on `C_t × C_t × C_t` is `id^ω` for the standard `ℤ/2` cocycle `ω`, which is not a
coboundary, so it is not equivalent to `id`. Catches cocycles (or all cochains) in place of
coboundaries.
Catalogue: rt-def-equivalent-associativity-constraints. -/
theorem not_associatorsEquivalent_signAssoc :
    ¬ AssociatorsEquivalent ℚ constF sgrade idAssoc signAssoc := by
  rintro ⟨ω, hω, h⟩
  obtain ⟨β, hβ⟩ := MonoidHom.mem_range.mp hω
  change mulAutCoboundary 1 2 β = ω at hβ
  have hQ : Nontrivial Q := inferInstance
  have hP : ¬ Nontrivial P0 := not_nontrivial PUnit
  have v1 := congrArg Iso.hom (h sgrade_Q sgrade_Q sgrade_Q)
  have v2 := congrArg Iso.hom (h sgrade_Q sgrade_Q sgrade_P0)
  have v3 := congrArg Iso.hom (h sgrade_P0 sgrade_Q sgrade_Q)
  simp only [signAssoc, twistAssociator, Iso.unitsSMul, Iso.refl_hom] at v1 v2 v3
  rw [if_pos ⟨hQ, hQ, hQ⟩] at v1
  rw [if_neg (fun h' => hP h'.2.2)] at v2
  rw [if_neg (fun h' => hP h'.1)] at v3
  have w1 := smul_id_Q_injective v1
  have w2 := smul_id_Q_injective v2
  have w3 := smul_id_Q_injective v3
  have e := congrArg (fun u : ℚˣ => (u : ℚ)) (coboundary_ttt β)
  simp only [hβ, Units.val_mul] at e
  rw [← w1, ← w2, ← w3] at e
  norm_num at e

/-- Instance: on `constF` with `C_1 = 0`, `C_t = ` nonzero modules, `id` is equivalent to the
constraint `∂β(deg X, deg Y, deg Z) • id`, where `β(1, t) = 2` and `β = 1` elsewhere; here
`∂β ≠ 1` (`∂β(1, 1, t) = 2`). Catches a relation that admits only `ω = 1` (`B³ = 1`).
Catalogue: rt-def-equivalent-associativity-constraints. -/
theorem associatorsEquivalent_coboundaryAssoc :
    AssociatorsEquivalent ℚ constF sgrade idAssoc (fun X Y Z =>
      (idAssoc X Y Z).unitsSMul (mulAutCoboundary 1 2 cobBeta ![degQ X, degQ Y, degQ Z])) := by
  refine ⟨mulAutCoboundary 1 2 cobBeta, MonoidHom.mem_range.mpr ⟨cobBeta, rfl⟩,
    fun {f g h X Y Z} hX hY hZ => ?_⟩
  show (idAssoc X Y Z).unitsSMul (mulAutCoboundary 1 2 cobBeta ![degQ X, degQ Y, degQ Z]) =
    (idAssoc X Y Z).unitsSMul (mulAutCoboundary 1 2 cobBeta ![f, g, h])
  rw [degQ_eq_of_sgrade hX, degQ_eq_of_sgrade hY, degQ_eq_of_sgrade hZ]

end Twist

end CategoryTheory
