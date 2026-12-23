import Canon.Algebra.Lie.TraceForm
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Subobject
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Coseparator
import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
import Mathlib.CategoryTheory.GradedObject.Monoidal
import Mathlib.CategoryTheory.Monoidal.Action.End
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape

universe w v v' u v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits
open scoped MonoidalLeftAction

namespace CategoryTheory.MonoidalCategory.MonoidalLeftAction

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- The restriction `Res_Ψ(D)` of a left `C`-module category `D` along a monoidal functor
`Ψ : C' ⥤ C`: `D` with `c' ⊙ d := Ψ c' ⊙ d`, the constraints being transported along `μ_Ψ` and
`ε_Ψ`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §C.8.1, unnumbered.
Catalogue: rt-con-induction-restriction-coinduction-2-functors. -/
@[instance_reducible]
def restriction (Ψ : C' ⥤ C) [Ψ.Monoidal] (D : Type u₃) [Category.{v₃} D]
    [MonoidalLeftAction C D] : MonoidalLeftAction C' D :=
  actionOfMonoidalFunctorToEndofunctorMop (Ψ ⋙ curriedActionMop C D)

/-- The twist `D_φ` of a left `C`-module category `D` by a monoidal automorphism `φ` of `C`: the
same category with `c ⊙_φ d := φ c ⊙ d`, acting through `φ` before the original action.
See more: Gaitsgory, Sheaves of categories and the notion of 1-affineness, Proposition D.4.3,
parenthetical.
Catalogue: rt-def-twist-module-category-monoidal-automorphism. -/
@[instance_reducible]
def twistOfAutoequivalence (φ : C ≌ C) [φ.functor.Monoidal] (D : Type u₃) [Category.{v₃} D]
    [MonoidalLeftAction C D] : MonoidalLeftAction C D :=
  restriction φ.functor D

end CategoryTheory.MonoidalCategory.MonoidalLeftAction

namespace CategoryTheory.Functor.LeftLinear

open MonoidalCategory.MonoidalLeftAction LaxLeftLinear OplaxLeftLinear

variable {C' : Type u₁} [Category.{v₁} C'] [MonoidalCategory C']
  {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C]

/-- `Res_Ψ` on 1-morphisms: a `C`-linear functor `F : N ⥤ P` between left `C`-module categories is
`C'`-linear between `Res_Ψ(N)` and `Res_Ψ(P)`, with lineator at `c'` the lineator of `F` at
`Ψ c'`.
See more: Arinkin–Gaitsgory–Kazhdan–Raskin–Rozenblyum–Varshavsky, The stack of local systems with
restricted variation, §C.8.1, unnumbered.
Catalogue: rt-con-induction-restriction-coinduction-2-functors. -/
@[instance_reducible]
def restriction (Ψ : C' ⥤ C) [Ψ.Monoidal] {N : Type u₃} [Category.{v₃} N]
    {P : Type u₄} [Category.{v₄} P] [MonoidalLeftAction C N] [MonoidalLeftAction C P]
    (F : N ⥤ P) [F.LeftLinear C] :
    letI := MonoidalLeftAction.restriction Ψ N
    letI := MonoidalLeftAction.restriction Ψ P
    F.LeftLinear C' :=
  letI := MonoidalLeftAction.restriction Ψ N
  letI := MonoidalLeftAction.restriction Ψ P
  { μₗ c' d := μₗ F (Ψ.obj c') d
    μₗ_naturality_left f d := μₗ_naturality_left F (Ψ.map f) d
    μₗ_naturality_right c' _ _ f := μₗ_naturality_right F (Ψ.obj c') f
    μₗ_associativity c c' d :=
      show μₗ F (Ψ.obj (c ⊗ c')) d ≫
          F.map (OplaxMonoidal.δ Ψ c c' ⊵ₗ d ≫ (αₗ (Ψ.obj c) (Ψ.obj c') d).hom) =
        (OplaxMonoidal.δ Ψ c c' ⊵ₗ F.obj d ≫ (αₗ (Ψ.obj c) (Ψ.obj c') (F.obj d)).hom) ≫
          Ψ.obj c ⊴ₗ μₗ F (Ψ.obj c') d ≫ μₗ F (Ψ.obj c) (Ψ.obj c' ⊙ₗ d) by
        rw [F.map_comp, ← μₗ_naturality_left_assoc, μₗ_associativity, Category.assoc]
    μₗ_unitality d :=
      show OplaxMonoidal.η Ψ ⊵ₗ F.obj d ≫ (λₗ (F.obj d)).hom =
        μₗ F (Ψ.obj (𝟙_ C')) d ≫ F.map (OplaxMonoidal.η Ψ ⊵ₗ d ≫ (λₗ d).hom) by
        rw [F.map_comp, ← μₗ_naturality_left_assoc, ← μₗ_unitality]
    δₗ c' d := δₗ F (Ψ.obj c') d
    δₗ_naturality_left f d := δₗ_naturality_left F (Ψ.map f) d
    δₗ_naturality_right c' _ _ f := δₗ_naturality_right F (Ψ.obj c') f
    δₗ_associativity c c' d :=
      show δₗ F (Ψ.obj (c ⊗ c')) d ≫
          (OplaxMonoidal.δ Ψ c c' ⊵ₗ F.obj d ≫ (αₗ (Ψ.obj c) (Ψ.obj c') (F.obj d)).hom) =
        F.map (OplaxMonoidal.δ Ψ c c' ⊵ₗ d ≫ (αₗ (Ψ.obj c) (Ψ.obj c') d).hom) ≫
          δₗ F (Ψ.obj c) (Ψ.obj c' ⊙ₗ d) ≫ Ψ.obj c ⊴ₗ δₗ F (Ψ.obj c') d by
        rw [← Category.assoc, ← δₗ_naturality_left, F.map_comp, Category.assoc,
          Category.assoc, δₗ_associativity]
    δₗ_unitality_inv d :=
      show (λₗ (F.obj d)).inv ≫ LaxMonoidal.ε Ψ ⊵ₗ F.obj d =
        F.map ((λₗ d).inv ≫ LaxMonoidal.ε Ψ ⊵ₗ d) ≫ δₗ F (Ψ.obj (𝟙_ C')) d by
        rw [F.map_comp, Category.assoc, δₗ_naturality_left, ← Category.assoc,
          ← δₗ_unitality_inv]
    μₗ_comp_δₗ c' d := μₗ_comp_δₗ F (Ψ.obj c') d
    δₗ_comp_μₗ c' d := δₗ_comp_μₗ F (Ψ.obj c') d }

end CategoryTheory.Functor.LeftLinear

namespace LieHom

attribute [local instance 100] LieRing.ofAssociativeRing

section

variable {R : Type u} {L : Type v} {L' : Type v'} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- The algebra map `U(f) : U(𝔨) → U(𝔨')` induced by a Lie algebra morphism `f`, the
unique one with `U(f)(ι x) = ι (f x)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.2, unnumbered.
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
noncomputable def envelopingAlgHom (f : L →ₗ⁅R⁆ L') :
    UniversalEnvelopingAlgebra R L →ₐ[R] UniversalEnvelopingAlgebra R L' :=
  UniversalEnvelopingAlgebra.lift R ((UniversalEnvelopingAlgebra.ι R).comp f)

/-- The restriction functor from `𝔨'`-modules to `𝔨`-modules along a Lie algebra morphism
`f : 𝔨 → 𝔨'`: a `𝔨'`-module is a `𝔨`-module through `x · m = f(x) · m`, i.e. restriction of
scalars along `U(f)`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Preface §1.2, unnumbered.
Catalogue: rt-def-restriction-modules-along-lie-algebra-homomorphism. -/
noncomputable abbrev restriction (f : L →ₗ⁅R⁆ L') : LieModuleCat R L' ⥤ LieModuleCat R L :=
  ModuleCat.restrictScalars.{w} f.envelopingAlgHom.toRingHom

end

variable {R : Type u} {L : Type u} {L' : Type u} [CommRing R] [LieRing L] [LieAlgebra R L]
  [LieRing L'] [LieAlgebra R L']

/-- Restriction along a Lie algebra morphism is a right adjoint. It preserves limits, and
`𝔨'-mod` is complete, well-powered and has a coseparator (special adjoint functor theorem).
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, Remark 7.6.8(i).
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
instance isRightAdjoint_restriction (f : L →ₗ⁅R⁆ L') :
    (ModuleCat.restrictScalars.{u} f.envelopingAlgHom.toRingHom).IsRightAdjoint := by
  have : PreservesLimits (ModuleCat.restrictScalars.{u} f.envelopingAlgHom.toRingHom) :=
    { preservesLimitsOfShape := { preservesLimit := inferInstance } }
  exact isRightAdjoint_of_preservesLimits_of_isCoseparating
    (isCoseparator_coseparator (ModuleCat.{u} (UniversalEnvelopingAlgebra R L'))) _

/-- See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, Remark 7.6.8(i).
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
noncomputable def induction (f : L →ₗ⁅R⁆ L') :
    LieModuleCat.{u, u, u} R L ⥤ LieModuleCat.{u, u, u} R L' :=
  (ModuleCat.restrictScalars.{u} f.envelopingAlgHom.toRingHom).leftAdjoint

/-- The coinduction functor `c_r : 𝔨-mod → 𝔨'-mod`, `M ↦ Hom_{U(𝔨)}(U(𝔨'), M)`, coextension of
scalars along `U(f)`, right adjoint to restriction.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, Remark 7.6.8(i).
Catalogue: rt-con-left-right-adjoints-c-l-c-r-forgetful-functor-c. -/
noncomputable def coinduction (f : L →ₗ⁅R⁆ L') :
    LieModuleCat.{u, u, u} R L ⥤ LieModuleCat.{u, u, u} R L' :=
  ModuleCat.coextendScalars.{u, u, u} f.envelopingAlgHom.toRingHom

end LieHom

namespace CategoryTheory

/-- A parity (`ℤ/2`-) grading `ε` of a monoidal category `P`: full subcategories `ε j` of objects
of pure parity `j`, closed under isomorphisms and finite coproducts, such that every object is a
coproduct of an even and an odd object, the two parities are disjoint (`P = P_even ⊕ P_odd`: an
object of both parities is initial, a morphism between objects of different parities factors
through an object of both parities, and for `X` of parity `i` every morphism `X ⟶ Y₀ ⨿ Y₁` with
`Yⱼ` of parity `j` factors uniquely through the coprojection of `Yᵢ`, so that
`(X₀, X₁) ↦ X₀ ⨿ X₁` is fully faithful on `P_even × P_odd`), parity is additive under `⊗`, and
the unit is even.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 5.3.21.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
structure ParityGrading (P : Type u) [Category.{v} P] [MonoidalCategory P] where
  /-- `parity j` holds for the objects of pure parity `j`. -/
  parity : ZMod 2 → ObjectProperty P
  isClosedUnderIsomorphisms_parity (j : ZMod 2) : (parity j).IsClosedUnderIsomorphisms
  isClosedUnderColimitsOfShape_parity (j : ZMod 2) (J : Type) [Finite J] :
    (parity j).IsClosedUnderColimitsOfShape (Discrete J)
  exists_isColimit (X : P) : ∃ (X₀ X₁ : P) (ι₀ : X₀ ⟶ X) (ι₁ : X₁ ⟶ X),
    parity 0 X₀ ∧ parity 1 X₁ ∧ Nonempty (IsColimit (BinaryCofan.mk ι₀ ι₁))
  nonempty_isInitial_of_parity (X : P) : parity 0 X → parity 1 X → Nonempty (IsInitial X)
  exists_factorization_of_parity_ne (i j : ZMod 2) (hij : i ≠ j) {X Y : P} (f : X ⟶ Y) :
    parity i X → parity j Y →
      ∃ (Z : P) (g : X ⟶ Z) (h : Z ⟶ Y), parity 0 Z ∧ parity 1 Z ∧ g ≫ h = f
  existsUnique_lift_of_parity (i : ZMod 2) {X : P} (Y : ZMod 2 → P) (c : Cofan Y)
    (hc : IsColimit c) (f : X ⟶ c.pt) :
    parity i X → (∀ j, parity j (Y j)) → ∃! g : X ⟶ Y i, g ≫ c.inj i = f
  parity_tensor (i j : ZMod 2) {X Y : P} : parity i X → parity j Y → parity (i + j) (X ⊗ Y)
  parity_unit : parity 0 (𝟙_ P)

end CategoryTheory

namespace CategoryTheory.GradedObject

variable {P : Type u} [Category.{v} P]

/-- `P^♮ ⊂ P^ε = P ⊗ Vect^ε` (`P^ε` realised as `GradedObject (ZMod 2) P`): the graded objects
`X` of total parity `0`, i.e. with each component `Xⱼ` of pure parity `j` for the parity grading
`ε` of `P`. `P^♮` is `(evenTotalParity ε).FullSubcategory`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 5.3.21.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
def evenTotalParity [MonoidalCategory P] (ε : ParityGrading P) :
    ObjectProperty (GradedObject (ZMod 2) P) :=
  fun X => ∀ j, ε.parity j (X j)

/-- `P^♮` is a tensor subcategory of `P^ε`: it contains the unit and is closed under Mathlib's
graded tensor product (under the hypotheses of `GradedObject.monoidalCategory`), so it is monoidal
by `ObjectProperty.fullMonoidalSubcategory`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 5.3.21.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
instance isMonoidal_evenTotalParity [MonoidalCategory P] (ε : ParityGrading P)
    [∀ (X₁ X₂ : GradedObject (ZMod 2) P), HasTensor X₁ X₂]
    [∀ (X₁ X₂ X₃ : GradedObject (ZMod 2) P), HasGoodTensor₁₂Tensor X₁ X₂ X₃]
    [∀ (X₁ X₂ X₃ : GradedObject (ZMod 2) P), HasGoodTensorTensor₂₃ X₁ X₂ X₃]
    [HasInitial P]
    [∀ X₁, PreservesColimit (Functor.empty.{0} P) ((curriedTensor P).obj X₁)]
    [∀ X₂, PreservesColimit (Functor.empty.{0} P) ((curriedTensor P).flip.obj X₂)]
    [∀ (X₁ X₂ X₃ X₄ : GradedObject (ZMod 2) P), HasTensor₄ObjExt X₁ X₂ X₃ X₄] :
    (evenTotalParity ε).IsMonoidal :=
  have parity_of_isColimit (j : ZMod 2) {J : Type} [Finite J] {F : Discrete J ⥤ P}
      {c : Cocone F} (hc : IsColimit c) (h : ∀ i, ε.parity j (F.obj i)) : ε.parity j c.pt :=
    have := ε.isClosedUnderColimitsOfShape_parity j J
    (ε.parity j).colimitsOfShape_le (Discrete J) _
      ⟨{ diag := F, ι := c.ι, isColimit := hc, prop_diag_obj := h }⟩
  { prop_unit j := by
      by_cases hj : j = 0
      · subst hj
        have := ε.isClosedUnderIsomorphisms_parity 0
        exact (ε.parity 0).prop_of_iso (Monoidal.tensorUnit₀ (I := ZMod 2) (C := P)).symm
          ε.parity_unit
      · exact parity_of_isColimit (J := PEmpty) j
          (Monoidal.isInitialTensorUnitApply (I := ZMod 2) (C := P) j hj) (fun i => i.as.elim)
    prop_tensor X Y hX hY k :=
      parity_of_isColimit k (coproductIsCoproduct _) (fun ⟨⟨⟨i, j⟩, h⟩⟩ => by
        have h : i + j = k := h
        subst h
        exact ε.parity_tensor i j (hX i) (hY j)) }

/-- See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke
eigensheaves, 5.3.21.
Catalogue: rt-con-removing-super-vector-space-signs-subcategory-p-equivalence-. -/
noncomputable def forgetParity [HasBinaryCoproducts P] : GradedObject (ZMod 2) P ⥤ P :=
  (eval (C := P) (0 : ZMod 2)).prod' (eval (C := P) (1 : ZMod 2)) ⋙
    Functor.uncurry.obj coprod.functor

end CategoryTheory.GradedObject
