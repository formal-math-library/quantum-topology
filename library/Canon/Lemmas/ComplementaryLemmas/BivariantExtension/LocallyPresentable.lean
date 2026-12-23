/-
Categories of bimodules are locally presentable.
-/
import Canon.Lemmas.Morita.Alg2
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.CategoryTheory.Presentable.Adjunction
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.CategoryTheory.Presentable.StrongGenerator
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Categories of bimodules are locally presentable

For a ring `R` the category of `R`-modules is locally finitely presentable: the regular module is
a strong generator and finitely presentable. For two algebras `A`, `B` over a commutative ring,
the `(A, B)`-bimodules are the left modules over `A ⊗ Bᵐᵒᵖ`, so their category is locally
presentable too.

## Main results

* `ComplementaryLemmas.BivariantExtension.isLocallyPresentable_moduleCat`
* `ComplementaryLemmas.BivariantExtension.isLocallyPresentable_bimoduleCat`
-/

universe u

open CategoryTheory Limits Opposite Morita
open scoped TensorProduct

namespace ComplementaryLemmas.BivariantExtension

section

variable (R : Type u) [Ring R]

/-- Maps out of the regular module are elements. -/
def coyonedaRegularIso :
    coyoneda.obj (op (ModuleCat.of R R)) ≅ forget (ModuleCat.{u} R) :=
  NatIso.ofComponents (fun M => Equiv.toIso
    { toFun := fun (f : ModuleCat.of R R ⟶ M) => f.hom (1 : R)
      invFun := fun x => ModuleCat.ofHom (LinearMap.toSpanSingleton R M x)
      left_inv := fun (f : ModuleCat.of R R ⟶ M) => ModuleCat.hom_ext (LinearMap.ext fun r => by
        change r • f.hom (1 : R) = f.hom r
        rw [← map_smul, smul_eq_mul, mul_one])
      right_inv := fun x => one_smul R x }) (fun f => by ext; rfl)

attribute [local instance] Cardinal.fact_isRegular_aleph0

/-- The regular module is finitely presentable. -/
theorem isFinitelyPresentable_regular : IsFinitelyPresentable.{u} (ModuleCat.of R R) := by
  rw [isFinitelyPresentable_iff_preservesFilteredColimits]
  exact ⟨fun J _ _ => preservesColimitsOfShape_of_natIso (coyonedaRegularIso R).symm⟩

/-- The regular module is a strong generator. -/
theorem isStrongGenerator_regular :
    (ObjectProperty.singleton (ModuleCat.of R R)).IsStrongGenerator := by
  rw [ObjectProperty.isStrongGenerator_iff]
  refine ⟨?_, fun X Y i _ hi => ?_⟩
  · rintro X Y f g h
    refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
    have := h (ModuleCat.of R R) (by simp) (ModuleCat.ofHom (LinearMap.toSpanSingleton R X x))
    simpa using congrArg (fun φ => φ.hom (1 : R)) this
  · rw [ConcreteCategory.isIso_iff_bijective]
    refine ⟨(ModuleCat.mono_iff_injective i).1 inferInstance, fun y => ?_⟩
    obtain ⟨f, hf⟩ := hi (ModuleCat.of R R) (by simp)
      (ModuleCat.ofHom (LinearMap.toSpanSingleton R Y y))
    exact ⟨f.hom (1 : R), by simpa using congrArg (fun φ => φ.hom (1 : R)) hf⟩

/-- The category of modules over a ring is locally (finitely) presentable. -/
theorem isLocallyPresentable_moduleCat : IsLocallyPresentable.{u} (ModuleCat.{u} R) where
  exists_cardinal := ⟨Cardinal.aleph0, inferInstance, by
    rw [IsCardinalLocallyPresentable.iff_exists_isStrongGenerator]
    exact ⟨.singleton (ModuleCat.of R R), inferInstance, isStrongGenerator_regular R, by
      simp only [ObjectProperty.singleton_le_iff]
      exact isFinitelyPresentable_regular R⟩⟩

end

section

variable {k : Type u} [CommRing k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- The action of `A ⊗ Bᵐᵒᵖ` on a bimodule. -/
def enveloping {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X) :
    A ⊗[k] Bᵐᵒᵖ →ₐ[k] Module.End k X :=
  Algebra.TensorProduct.lift s.lsmul s.rsmul
    fun a b => (LinearMap.ext fun x => s.lsmul_rsmul a b x : s.lsmul a * s.rsmul b = _)

/-- A pure tensor acts by the two actions. -/
theorem enveloping_tmul {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X)
    (a : A) (b : Bᵐᵒᵖ) (x : X) : enveloping s (a ⊗ₜ[k] b) x = s.lsmul a (s.rsmul b x) :=
  LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul s.lsmul s.rsmul
    (fun a b => (LinearMap.ext fun x => s.lsmul_rsmul a b x : s.lsmul a * s.rsmul b = _)) a b) x

/-- The left factor acts by the left action. -/
theorem enveloping_lsmul {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X)
    (a : A) (x : X) : enveloping s (a ⊗ₜ[k] 1) x = s.lsmul a x := by
  rw [enveloping_tmul, map_one, Module.End.one_apply]

/-- The right factor acts by the right action. -/
theorem enveloping_rsmul {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X)
    (b : Bᵐᵒᵖ) (x : X) : enveloping s (1 ⊗ₜ[k] b) x = s.rsmul b x := by
  rw [enveloping_tmul, map_one, Module.End.one_apply]

/-- The scalars act as scalars. -/
theorem enveloping_algebraMap {X : Type u} [AddCommGroup X] [Module k X] (s : Bimodule k A B X)
    (c : k) (x : X) : enveloping s (algebraMap k _ c) x = c • x := by
  rw [AlgHom.commutes, Module.algebraMap_end_apply]

/-- A bimodule as a left module over `A ⊗ Bᵐᵒᵖ`. -/
def envelopingFunctor : BimoduleCat k A B ⥤ ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ) where
  obj M := letI := Module.compHom M.carrier (enveloping M.str).toRingHom
    ModuleCat.of _ M.carrier
  map {M N} f :=
    letI := Module.compHom M.carrier (enveloping M.str).toRingHom
    letI := Module.compHom N.carrier (enveloping N.str).toRingHom
    ModuleCat.ofHom
    { toFun := f
      map_add' := map_add f
      map_smul' := fun r x => by
        change f (enveloping M.str r x) = enveloping N.str r (f x)
        induction r using TensorProduct.induction_on with
        | zero => simp only [map_zero, LinearMap.zero_apply]
        | tmul a b =>
          rw [enveloping_tmul, enveloping_tmul, BimoduleCat.Hom.map_lsmul,
            BimoduleCat.Hom.map_rsmul]
        | add r s hr hs => simp only [map_add, LinearMap.add_apply, hr, hs] }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A map of bimodules is determined by its map of modules over `A ⊗ Bᵐᵒᵖ`. -/
instance faithful_envelopingFunctor : (envelopingFunctor (k := k) (A := A) (B := B)).Faithful where
  map_injective {_ _ _ _} h := BimoduleCat.Hom.ext (LinearMap.ext fun x =>
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.1 h) x)

/-- The map of carriers under a map of modules over `A ⊗ Bᵐᵒᵖ`. -/
def carrierMap {M N : BimoduleCat k A B} (g : envelopingFunctor.obj M ⟶ envelopingFunctor.obj N)
    (x : M.carrier) : N.carrier := g.hom x

/-- A map of modules over `A ⊗ Bᵐᵒᵖ` commutes with the action. -/
theorem carrierMap_enveloping {M N : BimoduleCat k A B}
    (g : envelopingFunctor.obj M ⟶ envelopingFunctor.obj N) (r : A ⊗[k] Bᵐᵒᵖ) (x : M.carrier) :
    carrierMap g (enveloping M.str r x) = enveloping N.str r (carrierMap g x) :=
  g.hom.map_smul r x

/-- A map of modules over `A ⊗ Bᵐᵒᵖ` is a map of bimodules. -/
instance full_envelopingFunctor : (envelopingFunctor (k := k) (A := A) (B := B)).Full where
  map_surjective {M N} g := by
    refine ⟨BimoduleCat.Hom.mk'
      { toFun := carrierMap g
        map_add' := fun x y => map_add g.hom x y
        map_smul' := fun c x => ?_ } ⟨fun a x => ?_, fun b x => ?_⟩, rfl⟩
    · have := carrierMap_enveloping g (algebraMap k _ c) x
      rwa [enveloping_algebraMap, enveloping_algebraMap] at this
    · have := carrierMap_enveloping g (a ⊗ₜ 1) x
      rwa [enveloping_lsmul, enveloping_lsmul] at this
    · have := carrierMap_enveloping g (1 ⊗ₜ b) x
      rwa [enveloping_rsmul, enveloping_rsmul] at this

section

variable (N : ModuleCat.{u} (A ⊗[k] Bᵐᵒᵖ))

/-- The scalars act on a module over `A ⊗ Bᵐᵒᵖ`. -/
abbrev baseModule : Module k N := Module.compHom N (algebraMap k (A ⊗[k] Bᵐᵒᵖ))

/-- The action of `A ⊗ Bᵐᵒᵖ` on a module, by maps linear over the scalars. -/
def actionHom : letI := baseModule N; A ⊗[k] Bᵐᵒᵖ →ₐ[k] Module.End k N :=
  letI := baseModule N
  { toFun := fun r =>
      { toFun := fun x => r • x
        map_add' := fun x y => smul_add _ x y
        map_smul' := fun c x => by
          change r • (algebraMap k (A ⊗[k] Bᵐᵒᵖ) c) • x = (algebraMap k (A ⊗[k] Bᵐᵒᵖ) c) • r • x
          rw [smul_smul, smul_smul, Algebra.commutes] }
    map_one' := LinearMap.ext fun x => one_smul _ x
    map_mul' := fun r s => LinearMap.ext fun x => mul_smul r s x
    map_zero' := LinearMap.ext fun x => zero_smul (A ⊗[k] Bᵐᵒᵖ) x
    map_add' := fun r s => LinearMap.ext fun x => add_smul r s x
    commutes' := fun c => LinearMap.ext fun x => rfl }

/-- The bimodule of a module over `A ⊗ Bᵐᵒᵖ`. -/
def bimoduleOf : letI := baseModule N; Bimodule k A B N :=
  letI := baseModule N
  { lsmul := (actionHom N).comp Algebra.TensorProduct.includeLeft
    rsmul := (actionHom N).comp Algebra.TensorProduct.includeRight
    lsmul_rsmul := fun a b x => by
      change (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] b) • x =
        ((1 : A) ⊗ₜ[k] b) • (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • x
      rw [smul_smul, smul_smul, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, one_mul, mul_one] }

/-- The bimodule of a module over `A ⊗ Bᵐᵒᵖ` gives back its action. -/
theorem enveloping_bimoduleOf (r : A ⊗[k] Bᵐᵒᵖ) (x : N) :
    letI := baseModule N; enveloping (bimoduleOf N) r x = r • x := by
  let := baseModule N
  change enveloping (bimoduleOf N) r x = r • x
  induction r using TensorProduct.induction_on with
  | zero =>
    exact (LinearMap.congr_fun (map_zero (enveloping (bimoduleOf N))) x).trans
      (zero_smul (A ⊗[k] Bᵐᵒᵖ) x).symm
  | tmul a b =>
    rw [enveloping_tmul]
    change (a ⊗ₜ[k] (1 : Bᵐᵒᵖ)) • ((1 : A) ⊗ₜ[k] b) • x = _
    rw [smul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  | add r t hr ht => rw [map_add, LinearMap.add_apply, hr, ht, add_smul]

/-- An isomorphism of modules over `A ⊗ Bᵐᵒᵖ` from a bijection compatible with the actions. -/
def isoOfEquiv (M : BimoduleCat k A B) (e : M.carrier ≃+ N)
    (he : ∀ r x, e (enveloping M.str r x) = r • e x) : envelopingFunctor.obj M ≅ N where
  hom := ModuleCat.ofHom (X := envelopingFunctor.obj M) (Y := N)
    { toFun := e
      map_add' := e.map_add
      map_smul' := he }
  inv := ModuleCat.ofHom (X := N) (Y := envelopingFunctor.obj M)
    { toFun := e.symm
      map_add' := e.symm.map_add
      map_smul' := fun r x => e.symm_apply_eq.2 (by
        conv_lhs => rw [← e.apply_symm_apply x]
        exact (he r _).symm) }
  hom_inv_id := by ext x; exact e.symm_apply_apply x
  inv_hom_id := by ext x; exact e.apply_symm_apply x

/-- The module of the bimodule of a module. -/
def envelopingIso :
    envelopingFunctor.obj (letI := baseModule N; BimoduleCat.of (bimoduleOf N)) ≅ N :=
  letI := baseModule N
  isoOfEquiv N (BimoduleCat.of (bimoduleOf N)) (AddEquiv.refl N) (enveloping_bimoduleOf N)

end

/-- Each module over `A ⊗ Bᵐᵒᵖ` comes from a bimodule. -/
instance essSurj_envelopingFunctor : (envelopingFunctor (k := k) (A := A) (B := B)).EssSurj where
  mem_essImage N := ⟨_, ⟨envelopingIso N⟩⟩

/-- The `(A, B)`-bimodules are the left modules over `A ⊗ Bᵐᵒᵖ`. -/
instance isEquivalence_envelopingFunctor :
    (envelopingFunctor (k := k) (A := A) (B := B)).IsEquivalence where

/-- The category of `(A, B)`-bimodules is locally presentable. -/
theorem isLocallyPresentable_bimoduleCat : IsLocallyPresentable.{u} (BimoduleCat k A B) :=
  have := isLocallyPresentable_moduleCat (A ⊗[k] Bᵐᵒᵖ)
  (envelopingFunctor (k := k) (A := A) (B := B)).asEquivalence.symm.isLocallyPresentable

end

end ComplementaryLemmas.BivariantExtension
