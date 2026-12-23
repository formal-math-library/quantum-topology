import Canon.Algebra.Homology.ExtAlgebra
import Canon.Algebra.Homology.YonedaRing.Linear.Sanity
import Canon.Lemmas.Algebra.Homology.ExtAlgebraFunctorial
import Canon.Lemmas.RingTheory.ExtAlgebra.Interchange
import Canon.Lemmas.TensorCat.UnitExtCentral
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Tests for the functoriality of the Yoneda algebra

* `mapTo` maps by the functor, transports along the isomorphism and keeps degrees; it respects
  identities and composites.
* Examples: an automorphism of `ℚ²` gives an automorphism of the algebra other than the identity;
  the identity functor keeps the class of the extension of `ℤ/2` by itself.
* Restriction of scalars from `ℤ/4` to `ℤ` keeps the class `x` of the extension `ℤ/4` of `ℤ/2` by
  itself and kills `x²`, which is not zero.
* The Yoneda algebra of the trivial module of a bialgebra, and of the unit object of a multitensor
  category with enough projectives, is graded-commutative over the scalars.
-/

noncomputable section

universe t w w' v v' u u'

open CategoryTheory MonoidalCategory Abelian Limits

namespace CategoryTheory.Abelian.ExtAlgebraSanity

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] {X : C}

section Linear

variable (k : Type t) [CommRing k] [Linear k C]

section Functor

variable {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [Linear k D]
  {Y : D} (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] (e : F.obj X ≅ Y)

/-- In degree zero `mapTo` applies the functor and conjugates by the isomorphism. -/
theorem mapTo_of_mk₀ (f : X ⟶ X) :
    ExtAlgebra.mapTo k F e (ExtAlgebra.of 0 (Ext.mk₀ f)) =
      ExtAlgebra.of 0 (Ext.mk₀ (e.inv ≫ F.map f ≫ e.hom)) := by
  rw [ExtAlgebra.mapTo_of, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]

/-- `mapTo` keeps the degree. -/
theorem mapTo_mem_degree (n : ℕ) (f : Ext X X n) :
    ∃ g : Ext Y Y n, ExtAlgebra.mapTo k F e (ExtAlgebra.of n f) = ExtAlgebra.of n g :=
  ⟨_, ExtAlgebra.mapTo_of k F e n f⟩

/-- The class of an extension goes to the class of the extension that the functor gives. -/
theorem mapTo_of_extClass {E : C} (i : X ⟶ E) (p : E ⟶ X) (w : i ≫ p = 0)
    (hS : (ShortComplex.mk i p w).ShortExact) :
    ExtAlgebra.mapTo k F e (ExtAlgebra.of 1 hS.extClass) =
      ExtAlgebra.of 1 ((Ext.mk₀ e.inv).comp
        ((hS.map_of_exact F).extClass.comp (Ext.mk₀ e.hom) (add_zero 1)) (zero_add 1)) := by
  rw [ExtAlgebra.mapTo_of, Ext.mapExactFunctor_extClass]
  rfl

end Functor

/-- The identity functor and the identity isomorphism give the identity. -/
theorem mapTo_id [EnoughProjectives C] :
    ExtAlgebra.mapTo k (𝟭 C) (Iso.refl X) = AlgHom.id k (ExtAlgebra X) :=
  ExtAlgebra.mapTo_id k X

/-- The homomorphisms of exact functors compose as the functors do. -/
theorem mapTo_comp [EnoughProjectives C]
    {D : Type u'} [Category.{v'} D] [Abelian D] [HasExt.{w'} D] [Linear k D]
    {E : Type u'} [Category.{v'} E] [Abelian E] [HasExt.{w'} E] [Linear k E]
    (F : C ⥤ D) [F.Additive] [F.Linear k] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (G : D ⥤ E) [G.Additive] [G.Linear k] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [(F ⋙ G).Additive] [(F ⋙ G).Linear k] [PreservesFiniteLimits (F ⋙ G)]
    [PreservesFiniteColimits (F ⋙ G)] {Y : D} {Z : E} (e : F.obj X ≅ Y) (e' : G.obj Y ≅ Z) :
    (ExtAlgebra.mapTo k G e').comp (ExtAlgebra.mapTo k F e) =
      ExtAlgebra.mapTo k (F ⋙ G) (G.mapIso e ≪≫ e') :=
  ExtAlgebra.mapTo_comp F G k e e'

end Linear

section Examples

/-- **Example.**  The automorphism of `ℚ²` exchanging the coordinates gives, with the identity
functor, an endomorphism of the Yoneda algebra other than the identity. -/
theorem exists_mapTo_ne_id :
    ∃ e : ModuleCat.of ℚ (Fin 2 → ℚ) ≅ ModuleCat.of ℚ (Fin 2 → ℚ),
      ExtAlgebra.mapTo ℚ (𝟭 (ModuleCat.{0} ℚ)) e ≠ AlgHom.id ℚ _ := by
  let σ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap 0 1)
  refine ⟨σ.toModuleIso, fun h => ?_⟩
  let p : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]
  have h0 := DFunLike.congr_fun h (ExtAlgebra.of 0 (Ext.mk₀ (ModuleCat.ofHom p.toLin')))
  rw [mapTo_of_mk₀, AlgHom.id_apply] at h0
  have h1 := (Ext.mk₀_bijective _ _).1 (of_injective 0 h0)
  have h2 := congrFun (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h1) ![1, 0]) 0
  simp [p, σ, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    LinearEquiv.funCongrLeft, LinearMap.funLeft] at h2

/-- **Example.**  The identity functor keeps the non-zero class of degree one of `ℤ/2` over
`ℤ`. -/
theorem exists_mapTo_degree_one_ne_zero :
    ∃ x : Ext (ModuleCat.of ℤ (ZMod 2)) (ModuleCat.of ℤ (ZMod 2)) 1,
      ExtAlgebra.mapTo ℤ (𝟭 (ModuleCat.{0} ℤ)) (Iso.refl (ModuleCat.of ℤ (ZMod 2)))
        (ExtAlgebra.of 1 x) ≠ 0 := by
  obtain ⟨x, hx⟩ := exists_degree_one_ne_zero
  exact ⟨x, by
    rw [show ExtAlgebra.mapTo ℤ (𝟭 (ModuleCat.{0} ℤ)) (Iso.refl (ModuleCat.of ℤ (ZMod 2))) =
      AlgHom.id ℤ _ from mapTo_id (X := ModuleCat.of ℤ (ZMod 2)) ℤ, AlgHom.id_apply]
    exact hx⟩

/-- Restriction of scalars from `ℤ/4` to `ℤ`. -/
abbrev toInt : ModuleCat.{0} (ZMod 4) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod 4))

/-- An abelian group with no elements but `0` and `m` has no extensions of degree two. -/
theorem ext_two_eq_zero {M N : ModuleCat.{0} ℤ} (m : M) (h : ∀ z : M, z = 0 ∨ z = m)
    (x : Ext M N 2) : x = 0 := by
  have hS := LinearMap.shortExact_shortComplexKer (f := LinearMap.toSpanSingleton ℤ M m) fun z =>
    (h z).elim (fun h => ⟨0, (map_zero _).trans h.symm⟩) fun h =>
      ⟨(1 : ℤ), (LinearMap.toSpanSingleton_apply_one ℤ M m).trans h.symm⟩
  set S := (LinearMap.toSpanSingleton ℤ M m).shortComplexKer
  have h₁ : Projective S.X₁ := (IsProjective.iff_projective (R := ℤ) _).1 Module.Projective.of_free
  have h₂ : Projective S.X₂ := (IsProjective.iff_projective (R := ℤ) ℤ).1 Module.Projective.of_free
  obtain ⟨y, rfl⟩ := Ext.contravariant_sequence_exact₃ hS N x
    (((Ext.mk₀ S.g).comp x (zero_add 2)).eq_zero_of_projective) (rfl : 1 + 1 = 2)
  rw [show y = 0 from y.eq_zero_of_projective]
  exact Ext.comp_zero _ _ _ _ _

/-- **Example.**  Restriction of scalars from `ℤ/4` to `ℤ` takes the class `x` of the extension
`ℤ/4` of `ℤ/2` by itself to a non-zero class whose square is zero, while `x²` is not zero. -/
theorem exists_mapTo_restrictScalars : ∃ x : Ext residueFour residueFour 1,
    ExtAlgebra.of 1 x * ExtAlgebra.of 1 x ≠ 0 ∧
      ExtAlgebra.mapTo ℤ toInt (Iso.refl _) (ExtAlgebra.of 1 x) ≠ 0 ∧
      ExtAlgebra.mapTo ℤ toInt (Iso.refl _) (ExtAlgebra.of 1 x * ExtAlgebra.of 1 x) = 0 := by
  obtain ⟨P, i, p, w, hP, hS, -, hs⟩ := exists_extension_residueFour
  refine ⟨hS.extClass, of_extClass_mul_self_ne_zero hS (extClass_ne_zero hS fun s h => ?_), ?_, ?_⟩
  · obtain ⟨z, hz⟩ := hs s.hom.toAddMonoidHom
    exact hz (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z)
  · rw [mapTo_of_extClass]
    intro h
    have h1 := of_injective 1 (h.trans (map_zero _).symm)
    have h2 : (hS.map_of_exact toInt).extClass = 0 :=
      ((Ext.mk₀_id_comp _).trans (Ext.comp_mk₀_id _)).symm.trans h1
    refine extClass_ne_zero (hS.map_of_exact toInt) (fun s h => ?_) h2
    obtain ⟨z, hz⟩ := hs s.hom.toAddMonoidHom
    exact hz (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) z)
  · rw [of_mul_of_eq _ _ (rfl : 1 + 1 = 2), ExtAlgebra.mapTo_of]
    exact (congrArg _ (ext_two_eq_zero (M := toInt.obj residueFour) (1 : ZMod 2)
      (show ∀ z : ZMod 2, z = 0 ∨ z = 1 by decide) _)).trans (map_zero _)

end Examples

/-- **Graded commutativity.**  For the trivial module of a bialgebra over a field, the unit object
of the category of modules, classes of degrees `i` and `j` commute up to `(-1) ^ (i * j)` in the
`k`-algebra `Ext^•(k, k)`. -/
theorem mul_comm_trivialModule {k H : Type u} [Field k] [Ring H] [Bialgebra k H] {i j : ℕ}
    (a : Ext (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) i)
    (b : Ext (Bialgebra.trivialModule k H) (Bialgebra.trivialModule k H) j) :
    (ExtAlgebra.of i a * ExtAlgebra.of j b : ExtAlgebra (Bialgebra.trivialModule k H)) =
      algebraMap k _ ((-1 : k) ^ (i * j)) * (ExtAlgebra.of j b * ExtAlgebra.of i a) := by
  rw [← Algebra.smul_def]
  exact Bialgebra.of_mul_of_comm a b

/-- **Graded commutativity.**  In a multitensor category with enough projectives the Yoneda
algebra of the unit object is graded-commutative, the sign being the scalar `(-1) ^ (i * j)` of
the base field. -/
theorem mul_comm_unit (k : Type t) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
    [Linear k C] [MonoidalCategory C] [TensorCat.IsMultitensor k C] [HasExt.{w} C]
    [EnoughProjectives C] {i j : ℕ} (a : Ext (𝟙_ C) (𝟙_ C) i) (b : Ext (𝟙_ C) (𝟙_ C) j) :
    ExtAlgebra.of i a * ExtAlgebra.of j b =
      algebraMap k (ExtAlgebra (𝟙_ C)) ((-1 : k) ^ (i * j)) *
        (ExtAlgebra.of j b * ExtAlgebra.of i a) :=
  (TensorCat.unit_of_mul_of_comm k a b).trans (Algebra.smul_def _ _)

end CategoryTheory.Abelian.ExtAlgebraSanity

end
