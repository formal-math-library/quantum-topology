/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.SheafHomExact
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Degreewise split sequences and the complex of homomorphisms

The complex of homomorphisms takes degreewise split sequences to degreewise split ones, so its
square takes them to short exact ones. A natural map between two functors with that property is
invertible in the derived category on a triangulated class of complexes.

## Main results

* `ClassicalLanglands.SheafHomComplex.splitting_map_op`: degreewise splittings are kept.
* `DerivedCategory.isTriangulated_of_natTrans`: the complexes where a natural map is a
  quasi-isomorphism form a triangulated class.
-/

noncomputable section

universe w w' v v' u u'

open CategoryTheory Limits Opposite Pretriangulated ZeroObject TopologicalSpace CochainComplex
  LanglandsStatement

namespace ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  (I : CochainComplex (SheafOfModules.{u} E) ℤ)
  {K L J : CochainComplex (SheafOfModules.{u} R) ℤ}

/-- Composition with a cochain of degree zero, not necessarily a map of complexes, before a cochain. -/
def precompCochain (r : HomComplex.Cochain K L 0) (n : ℤ) :
    cochainSheaf hcomm I L n ⟶ cochainSheaf hcomm I K n :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I L n φ U.unop => r.comp z (zero_add n))
        fun z z' => HomComplex.Cochain.comp_add _ _ _ _)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I L n φ U.unop =>
          (HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain r z
            (HomComplex.Cochain.ofHom (targetRestrict φ I i.unop.le)) (zero_add n)).symm) }
    fun U P (z : Sections I L n φ U.unop) =>
      (HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain r z
        (HomComplex.Cochain.ofHom (targetAction hcomm I U.unop P)) (zero_add n)).symm⟩

theorem precompCochain_ofHom (f : K ⟶ L) (n : ℤ) :
    precompCochain hcomm I (HomComplex.Cochain.ofHom f) n = precomp hcomm I f n :=
  rfl

theorem precompCochain_comp (r : HomComplex.Cochain K L 0) (s : HomComplex.Cochain L J 0)
    (n : ℤ) :
    precompCochain hcomm I s n ≫ precompCochain hcomm I r n =
      precompCochain hcomm I (r.comp s (zero_add 0)) n :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
    fun z : Sections I J n φ U.unop =>
      (HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain r s z (zero_add n)).symm))

theorem precompCochain_add (r r' : HomComplex.Cochain K L 0) (n : ℤ) :
    precompCochain hcomm I (r + r') n =
      precompCochain hcomm I r n + precompCochain hcomm I r' n :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
    fun z : Sections I L n φ U.unop => HomComplex.Cochain.add_comp r r' z (zero_add n)))

theorem precompCochain_id (n : ℤ) :
    precompCochain hcomm I (HomComplex.Cochain.ofHom (𝟙 K)) n = 𝟙 _ :=
  SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
    fun z : Sections I K n φ U.unop => HomComplex.Cochain.id_comp z))

/-- Degreewise splittings of a sequence of sources split the complexes of homomorphisms. -/
def splitting_map_op (S₀ : ShortComplex (CochainComplex (SheafOfModules.{u} R) ℤ))
    (σ : ∀ p, (S₀.map (HomologicalComplex.eval _ _ p)).Splitting) (n : ℤ) :
    ((S₀.op.map (functor hcomm I)).map (HomologicalComplex.eval _ _ n)).Splitting where
  r := precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).s) n
  s := precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).r) n
  f_r := by
    change precompCochain hcomm I (HomComplex.Cochain.ofHom S₀.g) n ≫
      precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).s) n = 𝟙 _
    refine (precompCochain_comp hcomm I _ _ n).trans ?_
    refine Eq.trans ?_ (precompCochain_id hcomm I n)
    refine congrArg (precompCochain hcomm I · n) (HomComplex.Cochain.ext₀ _ _ fun p => ?_)
    simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHoms_v,
      HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f]
    exact (σ p).s_g
  s_g := by
    change precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).r) n ≫
      precompCochain hcomm I (HomComplex.Cochain.ofHom S₀.f) n = 𝟙 _
    refine (precompCochain_comp hcomm I _ _ n).trans ?_
    refine Eq.trans ?_ (precompCochain_id hcomm I n)
    refine congrArg (precompCochain hcomm I · n) (HomComplex.Cochain.ext₀ _ _ fun p => ?_)
    simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHoms_v,
      HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f]
    exact (σ p).f_r
  id := by
    change precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).s) n ≫
        precompCochain hcomm I (HomComplex.Cochain.ofHom S₀.g) n +
      precompCochain hcomm I (HomComplex.Cochain.ofHom S₀.f) n ≫
        precompCochain hcomm I (HomComplex.Cochain.ofHoms fun p => (σ p).r) n = 𝟙 _
    refine (congrArg₂ (· + ·) (precompCochain_comp hcomm I _ _ n)
      (precompCochain_comp hcomm I _ _ n)).trans ?_
    refine ((precompCochain_add hcomm I _ _ n).symm.trans ?_).trans (precompCochain_id hcomm I n)
    refine congrArg (precompCochain hcomm I · n) (HomComplex.Cochain.ext₀ _ _ fun p => ?_)
    simp only [HomComplex.Cochain.add_v, HomComplex.Cochain.comp_zero_cochain_v,
      HomComplex.Cochain.ofHoms_v, HomComplex.Cochain.ofHom_v, HomologicalComplex.id_f]
    exact (add_comm _ _).trans (σ p).id

end ClassicalLanglands.SheafHomComplex

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {C' : Type u'} [Category.{v'} C'] [Abelian C'] [HasDerivedCategory.{w'} C']
  (F G : CochainComplex C ℤ ⥤ CochainComplex C' ℤ) [F.PreservesZeroMorphisms]
  [G.PreservesZeroMorphisms] (τ : F ⟶ G)
  (hF : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.map F).ShortExact)
  (hG : ∀ S : ShortComplex (CochainComplex C ℤ),
    (∀ p, (S.map (HomologicalComplex.eval _ _ p)).Splitting) → (S.map G).ShortExact)
  (P : ObjectProperty (DerivedCategory C)) [P.IsClosedUnderIsomorphisms]
  (hP : ∀ K, P (Q.obj K) ↔ QuasiIso (τ.app K))

include hF hG hP

/-- Two out of three objects of a distinguished triangle determine the third, for a natural
quasi-isomorphism. -/
theorem prop_of_two_of_natTrans {T : Triangle (DerivedCategory C)} (hT : T ∈ distTriang _) :
    (P T.obj₁ → P T.obj₂ → P T.obj₃) ∧ (P T.obj₁ → P T.obj₃ → P T.obj₂) ∧
      (P T.obj₂ → P T.obj₃ → P T.obj₁) := by
  obtain ⟨K, L, φ, ⟨ι⟩⟩ := (mem_distTriang_iff _).1 (inv_rot_of_distTriang T hT)
  let ε : T ≅ Q.mapTriangle.obj (CochainComplex.mappingCone.triangle φ).rotate :=
    ((invRotCompRot (C := DerivedCategory C)).app T).symm ≪≫
      (rotate (DerivedCategory C)).mapIso ι ≪≫ Q.mapTriangleRotateIso.app _
  let S := CochainComplex.mappingCone.triangleRotateShortComplex φ
  have σ := CochainComplex.mappingCone.triangleRotateShortComplexSplitting φ
  let η := triangleOfSES.map (hF S σ) (hG S σ) (S.mapNatTrans τ)
  have h₁ : P T.obj₁ ↔ IsIso η.hom₁ :=
    (P.prop_iff_of_iso (Triangle.π₁.mapIso ε)).trans
      ((hP S.X₁).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have h₂ : P T.obj₂ ↔ IsIso η.hom₂ :=
    (P.prop_iff_of_iso (Triangle.π₂.mapIso ε)).trans
      ((hP S.X₂).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have h₃ : P T.obj₃ ↔ IsIso η.hom₃ :=
    (P.prop_iff_of_iso (Triangle.π₃.mapIso ε)).trans
      ((hP S.X₃).trans (isIso_Q_map_iff_quasiIso (C := C') _).symm)
  have d₁ := triangleOfSES_distinguished (hF S σ)
  have d₂ := triangleOfSES_distinguished (hG S σ)
  rw [h₁, h₂, h₃]
  exact ⟨fun a b => isIso₃_of_isIso₁₂ η d₁ d₂ a b, fun a b => isIso₂_of_isIso₁₃ η d₁ d₂ a b,
    fun a b => isIso₁_of_isIso₂₃ η d₁ d₂ a b⟩

/-- The complexes where a natural map of exact functors is a quasi-isomorphism form a
triangulated class. -/
theorem isTriangulated_of_natTrans (hzero : ∀ Z, IsZero Z → P Z) : P.IsTriangulated where
  exists_zero := ⟨_, isZero_zero _, hzero _ (isZero_zero _)⟩
  isStableUnderShiftBy n := by
    have h1 : ∀ Y, P Y → P (Y⟦(1 : ℤ)⟧) := fun Y hY =>
      (prop_of_two_of_natTrans F G τ hF hG P hP
        (rot_of_distTriang _ (contractible_distinguished Y))).1 hY (hzero _ (isZero_zero _))
    have h2 : ∀ Y, P Y → P (Y⟦(-1 : ℤ)⟧) := fun Y hY =>
      (prop_of_two_of_natTrans F G τ hF hG P hP
        (inv_rot_of_distTriang _ (inv_rot_of_distTriang _ (contractible_distinguished Y)))).2.2
          (hzero _ ((CategoryTheory.shiftFunctor (DerivedCategory C) (-1 : ℤ)).map_isZero (isZero_zero _))) hY
    refine { le_shift := fun Y hY => ?_ }
    induction n using Int.induction_on generalizing Y with
    | zero => exact P.prop_of_iso ((CategoryTheory.shiftFunctorZero _ ℤ).app Y).symm hY
    | succ n ih =>
      exact P.prop_of_iso ((CategoryTheory.shiftFunctorAdd' _ (n : ℤ) 1 (n + 1) rfl).app Y).symm
        (h1 _ (ih _ hY))
    | pred n ih =>
      exact P.prop_of_iso ((CategoryTheory.shiftFunctorAdd' _ (-(n : ℤ)) (-1) (-(n : ℤ) - 1) rfl).app Y).symm
        (h2 _ (ih _ hY))
  ext₂' T hT a b := ObjectProperty.le_isoClosure _ _
    ((prop_of_two_of_natTrans F G τ hF hG P hP hT).2.1 a b)

end DerivedCategory

end
