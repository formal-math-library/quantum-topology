import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.ClassicalLanglands.SixOperations.FunctionsQuotient
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear

/-!
# Extensions of the functions on affine curves with a coordinate

Let `X` be an affine scheme over a field of characteristic zero with one coordinate `t`. The
functions have the resolution `0 → D → D → O → 0` by the derivation `d/dt`, and the operators have
no higher extensions by the functions. So the functions have the horizontal functions as
endomorphisms, their extensions of degree one by themselves are the functions modulo the
derivatives, and there are none in higher degrees.

## Main results

* `ClassicalLanglands.exists_ext_zero_to_functions`: degree zero.
* `ClassicalLanglands.exists_functions_to_ext_one`: degree one.
* `ClassicalLanglands.subsingleton_ext_of_coordinate`: the higher degrees.
-/

noncomputable section

universe w v u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry TopologicalSpace
  Opposite

namespace ClassicalLanglands

open SixOperations SixOperations.RightQuotient SixOperations.SheafRightQuotient
  SixOperations.RelativeDeRham SixOperations.FunctionsQuotient

section Extensions

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C] (T : RegularTower C 1) {Z : C}
  (e : T.obj 1 ≅ Z) (M : C) (R : Type*) [CommRing R] [Linear R C]

include e

/-- Maps out of a quotient by one endomorphism are the maps out of the object that the endomorphism
kills. -/
theorem exists_ext_zero_linearMap :
    ∃ ε : Ext Z M 0 →ₗ[R] (T.obj 0 ⟶ M),
      Function.Injective ε ∧ ∀ f, (∃ x, ε x = f) ↔ T.endo 0 0 ≫ f = 0 := by
  have := T.epi_fromZero 1 le_rfl
  refine ⟨Linear.leftComp R M (T.fromZero 1 ≫ e.hom) ∘ₗ Ext.linearEquiv₀.toLinearMap,
    fun x y h => Ext.linearEquiv₀.injective ((cancel_epi (T.fromZero 1 ≫ e.hom)).1 h),
    fun f => ?_⟩
  refine Iff.trans ⟨fun ⟨x, hx⟩ => ⟨e.hom ≫ Ext.linearEquiv₀ (R := R) x, ?_⟩,
    fun ⟨g, hg⟩ => ⟨Ext.mk₀ (e.inv ≫ g), ?_⟩⟩
    ((T.exists_fromZero_comp_iff f 1 le_rfl).trans
      ⟨fun h => h 0 one_pos, fun h i _ => Subsingleton.elim 0 i ▸ h⟩)
  · exact (Category.assoc _ _ _).symm.trans hx
  · change (T.fromZero 1 ≫ e.hom) ≫ Ext.addEquiv₀ (Ext.addEquiv₀.symm (e.inv ≫ g)) = f
    rw [AddEquiv.apply_symm_apply, Category.assoc, Iso.hom_inv_id_assoc, hg]

variable {M} (hM : ∀ q, q ≠ 0 → ∀ x : Ext (T.obj 0) M q, x = 0)

include hM

/-- Extensions of degree one of a quotient by one injective endomorphism are the maps out of the
object modulo the multiples of the endomorphism, if the object has no higher extensions. -/
theorem exists_linearMap_ext_one :
    ∃ δ : (T.obj 0 ⟶ M) →ₗ[R] Ext Z M 1,
      Function.Surjective δ ∧ ∀ f, δ f = 0 ↔ ∃ g, T.endo 0 0 ≫ g = f := by
  have h₀ : T.endo 0 0 ≫ T.proj 0 = 0 := T.endo_proj_self 0
  let S := ShortComplex.mk (T.endo 0 0) (T.proj 0 ≫ e.hom)
    (by rw [← Category.assoc, h₀, Limits.zero_comp])
  have hS : S.ShortExact := ShortComplex.shortExact_of_iso (S₁ := ShortComplex.mk _ _ h₀)
    (ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp [S]) (by simp [S])) (T.shortExact 0)
  refine ⟨hS.extClass.precompOfLinear R M (add_zero 1) ∘ₗ Ext.linearEquiv₀.symm.toLinearMap,
    fun x => ?_, fun f => ⟨fun hf => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := Ext.contravariant_sequence_exact₃ hS M x (hM 1 one_ne_zero _) (add_zero 1)
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective z
    exact ⟨g, rfl⟩
  · obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₁ hS M (Ext.mk₀ f) (add_zero 1) hf
    obtain ⟨g, rfl⟩ := Ext.addEquiv₀.symm.surjective z
    exact ⟨g, (Ext.mk₀_bijective _ _).1 ((Ext.mk₀_comp_mk₀ _ _).symm.trans hz)⟩
  · rintro ⟨g, rfl⟩
    change hS.extClass.comp (Ext.mk₀ (S.f ≫ g)) (add_zero 1) = 0
    rw [← Ext.mk₀_comp_mk₀]
    exact hS.extClass_comp_assoc _

/-- There are no extensions above degree one. -/
theorem ext_add_two_eq_zero {q : ℕ} (x : Ext Z M (q + 2)) : x = 0 := by
  obtain ⟨z, hz⟩ := Ext.contravariant_sequence_exact₃ (T.shortExact 0) M
    ((Ext.mk₀ e.hom).comp x (zero_add _)) (hM _ (by omega) _) (add_comm 1 (q + 1))
  have h := congrArg ((Ext.mk₀ e.inv).comp · (zero_add _)) hz
  rw [hM (q + 1) (by omega) z, Ext.comp_zero, Ext.comp_zero] at h
  simpa using h.symm

end Extensions

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (hX : IsAffineOpen (⊤ : X.left.Opens)) (c : CoordinateSystem k Γ(X.left, ⊤) (Fin 1))

/-- The operators and their quotient by the coordinate derivation. -/
abbrev curveTower : RegularTower (SheafOfModules.{u} (differentialOperatorSheaf X)) 1 :=
  tower _ (commute_chartOps X hX c id) (isLocallyRightRegular_op X hX c id Function.injective_id)

/-- Maps from the operators to the functions are the functions. -/
def curveFunctions : ((curveTower hX c).obj 0 ⟶ structureModule X) ≃ₗ[k] Γ(X.left, ⊤) :=
  { towerSections _ (commute_chartOps X hX c id)
      (isLocallyRightRegular_op X hX c id Function.injective_id) (structureModule X) with
    map_smul' := fun r g => by
      have h : r • g = g ≫ (r • 𝟙 (structureModule X)) := by
        rw [Linear.comp_smul, Category.comp_id]
      exact (congrArg (sectionsEquiv _ _ _) h).trans (sectionsEquiv_comp _ _ g _) }

/-- The derivation acts on them by the derivative. -/
theorem curveFunctions_endo (g : (curveTower hX c).obj 0 ⟶ structureModule X) :
    curveFunctions hX c ((curveTower hX c).endo 0 0 ≫ g) = c.deriv 0 (curveFunctions hX c g) :=
  (towerSections_endo _ _ _ _ 0 g).trans (differentialFrameOn_op_apply X hX c 0 _)

variable [HasExt.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The operators have no higher extensions by the functions. -/
theorem ext_curveTower_zero_eq_zero (q : ℕ) (hq : q ≠ 0)
    (x : Ext.{w} ((curveTower hX c).obj 0) (structureModule X) q) : x = 0 :=
  ext_quot_zero_eq_zero (a := chartOps X hX c id) _ _ (subsingleton_ext_free X hX _
    (DModule.structureSheaf X).property) q hq x

include hX

/-- **Extensions of degree zero of the functions of an affine curve by themselves** are the
horizontal functions. -/
theorem exists_ext_zero_to_functions :
    ∃ ε : Ext.{w} (structureModule X) (structureModule X) 0 →ₗ[k] Γ(X.left, ⊤),
      Function.Injective ε ∧ ∀ f, (∃ x, ε x = f) ↔ c.deriv 0 f = 0 := by
  let v := curveFunctions hX c
  obtain ⟨ε, hε, h⟩ := exists_ext_zero_linearMap.{w} (curveTower hX c) (quotStructureIso hX c)
    (structureModule X) k
  refine ⟨v.toLinearMap ∘ₗ ε, v.injective.comp hε, fun f => ?_⟩
  obtain ⟨g, rfl⟩ := v.surjective f
  refine Iff.trans (exists_congr fun x => v.injective.eq_iff) ((h g).trans ?_)
  exact v.map_eq_zero_iff.symm.trans (Eq.congr_left (curveFunctions_endo hX c g))

/-- **Extensions of degree one of the functions of an affine curve by themselves** are the functions
modulo the derivatives. -/
theorem exists_functions_to_ext_one :
    ∃ δ : Γ(X.left, ⊤) →ₗ[k] Ext.{w} (structureModule X) (structureModule X) 1,
      Function.Surjective δ ∧ ∀ f, δ f = 0 ↔ ∃ g, c.deriv 0 g = f := by
  let v := curveFunctions hX c
  obtain ⟨δ, hδ, h⟩ := exists_linearMap_ext_one (curveTower hX c) (quotStructureIso hX c) k
    (ext_curveTower_zero_eq_zero hX c)
  refine ⟨δ ∘ₗ v.symm.toLinearMap, hδ.comp v.symm.surjective, fun f => (h _).trans
    ⟨fun ⟨g, hg⟩ => ⟨v g, ?_⟩, fun ⟨g, hg⟩ => ⟨v.symm g, v.injective ?_⟩⟩⟩
  · exact (curveFunctions_endo hX c g).symm.trans ((congrArg v hg).trans (v.apply_symm_apply f))
  · exact (curveFunctions_endo hX c _).trans ((congrArg (c.deriv 0) (v.apply_symm_apply g)).trans
      (hg.trans (v.apply_symm_apply f).symm))

include c in
/-- **There are no extensions above degree one.** -/
theorem subsingleton_ext_of_coordinate (m : ℕ) :
    Subsingleton (Ext.{w} (structureModule X) (structureModule X) (m + 2)) :=
  subsingleton_of_forall_eq 0 (ext_add_two_eq_zero (curveTower hX c) (quotStructureIso hX c)
    (ext_curveTower_zero_eq_zero hX c))

end ClassicalLanglands

end
