import Canon.Lemmas.ComplementaryLemmas.RelativeExt.CohomologicalFunctor
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Ext groups as a cohomological functor

The functors `Extⁿ(O, -)` vanish on injective objects in positive degrees, so they are determined
by `Hom(O, -)` and the connecting morphisms.

## Main definitions

* `ComplementaryLemmas.CohomologicalFunctor.ext`: the cohomological functor.

## Main results

* `ComplementaryLemmas.CohomologicalFunctor.IsEffaceable.existsUnique_ext_iso`: the comparison with another
  cohomological functor that vanishes on injective objects.
-/

universe w t v u

open CategoryTheory Limits CategoryTheory.Abelian

noncomputable section

namespace ComplementaryLemmas.CohomologicalFunctor

section Ext

variable (R : Type t) [CommRing R] {A : Type u} [Category.{v} A] [Abelian A] [Linear R A]
  [HasExt.{w} A] (O : A)

/-- The functor `Extⁿ(O, -)` with values in modules. -/
def extFunctor (n : ℕ) : A ⥤ ModuleCat.{w} R where
  obj M := ModuleCat.of R (Ext O M n)
  map f := ModuleCat.ofHom ((Ext.mk₀ f).postcompOfLinear R O (add_zero n))
  map_id M := ModuleCat.hom_ext (LinearMap.ext fun x => Ext.comp_mk₀_id x)
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x => by simp)

instance (n : ℕ) : (extFunctor R O n).PreservesZeroMorphisms where
  map_zero M N := ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O M n) =>
    (congrArg (fun y => x.comp y (add_zero n)) (Ext.mk₀_zero M N)).trans (Ext.comp_zero x N 0 n _))

/-- The functors `Extⁿ(O, -)`, where the class of a short exact sequence gives the connecting
morphism. -/
def ext : CohomologicalFunctor A (ModuleCat.{w} R) where
  functor := extFunctor R O
  δ hS n := ModuleCat.ofHom (hS.extClass.postcompOfLinear R O rfl)
  δ_naturality {S S'} hS hS' u n := ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O S.X₃ n) =>
    (Ext.comp_assoc_of_third_deg_zero x _ _ rfl).trans
      ((congrArg (fun y => x.comp y rfl) (hS.extClass_naturality hS' u)).trans
        (Ext.comp_assoc_of_second_deg_zero x _ _ rfl).symm))
  map_δ {S} hS n := ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O S.X₂ n) =>
    (Ext.comp_assoc_of_second_deg_zero x _ _ rfl).trans
      ((congrArg (fun y => x.comp y rfl) hS.comp_extClass).trans (Ext.comp_zero x _ 1 _ _)))
  δ_map {S} hS n := ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O S.X₃ n) =>
    (Ext.comp_assoc_of_third_deg_zero x _ _ rfl).trans
      ((congrArg (fun y => x.comp y rfl) hS.extClass_comp).trans (Ext.comp_zero x _ 1 _ _)))
  mono_map hS := by
    have := hS.mono_f
    exact (ModuleCat.mono_iff_injective _).2 (Ext.postcomp_mk₀_injective_of_mono O _)
  exact₂ hS n := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
    Ext.covariant_sequence_exact₂ O hS x hx
  exact₃ hS n := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
    Ext.covariant_sequence_exact₃ O hS x rfl hx
  exact₁ hS n := (ShortComplex.moduleCat_exact_iff _).2 fun x hx =>
    Ext.covariant_sequence_exact₁ O hS x hx rfl

theorem isEffaceable_ext : (ext R O).IsEffaceable := fun n I _ =>
  @ModuleCat.isZero_of_subsingleton _ _ _ (Ext.subsingleton_of_injective O I n)

variable {R O} {T : CohomologicalFunctor A (ModuleCat.{w} R)}

omit [Linear R A] [HasExt.{w} A] in
/-- An element of the functor in degree zero that represents it on injective objects represents it
on all objects. -/
theorem bijective_map_of_injective [EnoughInjectives A] {u : (T.functor 0).obj O}
    (hu : ∀ (I : A) [Injective I],
      Function.Bijective fun f : O ⟶ I => ((T.functor 0).map f).hom u) (M : A) :
    Function.Bijective fun f : O ⟶ M => ((T.functor 0).map f).hom u := by
  have := T.preservesZeroMorphisms 0
  have hS := shortExact_injectiveSequence M
  have hi := (ModuleCat.mono_iff_injective _).1 (T.mono_map hS)
  have e {M N : A} (f : O ⟶ M) (g : M ⟶ N) : ((T.functor 0).map (f ≫ g)).hom u =
      ((T.functor 0).map g).hom (((T.functor 0).map f).hom u) := by
    rw [Functor.map_comp]
    rfl
  refine ⟨fun f g h => ?_, fun y => ?_⟩
  · exact (cancel_mono (Injective.ι M)).1
      ((hu _).1 ((e f _).trans ((congrArg _ h).trans (e g _).symm)))
  · obtain ⟨g, hg⟩ := (hu _).2 (((T.functor 0).map (Injective.ι M)).hom y)
    let p := cokernel.π (Injective.ι M) ≫ Injective.ι (cokernel (Injective.ι M))
    have hp : Injective.ι M ≫ p = 0 := by rw [cokernel.condition_assoc, zero_comp]
    have h₀ : g ≫ p = 0 := (hu _).1 <| by
      refine (e g p).trans ((congrArg _ hg).trans ?_)
      change ((T.functor 0).map (Injective.ι M) ≫ (T.functor 0).map p).hom y =
        ((T.functor 0).map 0).hom u
      rw [← Functor.map_comp, hp, Functor.map_zero, Functor.map_zero]
      rfl
    have h₁ : g ≫ cokernel.π (Injective.ι M) = 0 := by
      rw [← cancel_mono (Injective.ι (cokernel (Injective.ι M))), Category.assoc, h₀, zero_comp]
    have := hS.mono_f
    refine ⟨hS.exact.lift g h₁, hi ?_⟩
    exact (e _ _).symm.trans ((congrArg (fun f => ((T.functor 0).map f).hom u)
      (hS.exact.lift_f g h₁)).trans hg)

variable [(T.functor 0).Additive] [Functor.Linear R (T.functor 0)] [EnoughInjectives A]

/-- The morphism from the groups `Ext⁰(O, -)` given by an element. -/
def extZeroEval (u : (T.functor 0).obj O) (M : A) : Ext O M 0 →ₗ[R] (T.functor 0).obj M where
  toFun x := ((T.functor 0).map (Ext.addEquiv₀ x)).hom u
  map_add' x y := by
    rw [map_add, Functor.map_add]
    rfl
  map_smul' r x := by
    rw [show Ext.addEquiv₀ (r • x) = r • Ext.addEquiv₀ x from
      (Ext.linearEquiv₀ (R := R)).map_smul r x, Functor.map_smul]
    rfl

omit [EnoughInjectives A] in
theorem extZeroEval_mk₀ (u : (T.functor 0).obj O) {M : A} (f : O ⟶ M) :
    extZeroEval u M (Ext.mk₀ f) = ((T.functor 0).map f).hom u :=
  congrArg (fun g => ((T.functor 0).map g).hom u) (Ext.addEquiv₀.apply_symm_apply f)

/-- The isomorphism in degree zero. -/
def extZeroIso {u : (T.functor 0).obj O}
    (hu : ∀ M : A, Function.Bijective fun f : O ⟶ M => ((T.functor 0).map f).hom u) :
    extFunctor R O 0 ≅ T.functor 0 :=
  NatIso.ofComponents (fun M => (LinearEquiv.ofBijective (extZeroEval u M)
      ((hu M).comp Ext.addEquiv₀.bijective)).toModuleIso) fun {M N} g =>
    ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O M 0) => by
      obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
      change extZeroEval u N ((Ext.mk₀ f).comp (Ext.mk₀ g) (add_zero 0)) =
        ((T.functor 0).map g).hom (extZeroEval u M (Ext.mk₀ f))
      rw [Ext.mk₀_comp_mk₀, extZeroEval_mk₀, extZeroEval_mk₀, Functor.map_comp]
      rfl)

/-- **Ext groups are determined by degree zero.** Let `u` represent a cohomological functor in
degree zero on injective objects, and let the functor vanish on them in positive degrees. Then
exactly one family of natural isomorphisms from `Extⁿ(O, -)` commutes with the connecting morphisms
and carries the identity of `O` to `u`. -/
theorem IsEffaceable.existsUnique_ext_iso (hT : T.IsEffaceable) {u : (T.functor 0).obj O}
    (hu : ∀ (I : A) [Injective I],
      Function.Bijective fun f : O ⟶ I => ((T.functor 0).map f).hom u) :
    ∃! e : ∀ n, extFunctor R O n ≅ T.functor n,
      ((e 0).hom.app O).hom (Ext.mk₀ (𝟙 O)) = u ∧
      ∀ {S : ShortComplex A} (hS : S.ShortExact) (n : ℕ) (x : Ext O S.X₃ n),
        ((e (n + 1)).hom.app S.X₁).hom (x.comp hS.extClass rfl) =
          (T.δ hS n).hom (((e n).hom.app S.X₃).hom x) := by
  obtain ⟨e, he₀, he⟩ :=
    (isEffaceable_ext R O).exists_iso hT (extZeroIso (bijective_map_of_injective hu))
  have hid : ((e 0).hom.app O).hom (Ext.mk₀ (𝟙 O)) = u := by
    rw [he₀]
    refine (extZeroEval_mk₀ u (𝟙 O)).trans ?_
    rw [CategoryTheory.Functor.map_id]
    rfl
  refine ⟨e, ⟨hid, fun hS n x => congr(($(he hS n)).hom x)⟩, fun e' ⟨h₀, h₁⟩ => ?_⟩
  funext n
  refine Iso.ext ?_
  induction n with
  | zero =>
    refine NatTrans.ext <| funext fun M => ModuleCat.hom_ext <| LinearMap.ext
      fun (x : Ext O M 0) => ?_
    obtain ⟨f, rfl⟩ := Ext.addEquiv₀.symm.surjective x
    have key (e : ∀ n, extFunctor R O n ≅ T.functor n) : ((e 0).hom.app M).hom (Ext.mk₀ f) =
        ((T.functor 0).map f).hom (((e 0).hom.app O).hom (Ext.mk₀ (𝟙 O))) := by
      refine Eq.trans ?_ congr(($((e 0).hom.naturality f)).hom (Ext.mk₀ (𝟙 O)))
      exact congrArg ((e 0).hom.app M).hom (Ext.mk₀_id_comp (Ext.mk₀ f)).symm
    exact (key e').trans ((congrArg _ (h₀.trans hid.symm)).trans (key e).symm)
  | succ n ih =>
    refine ((isEffaceable_ext R O).existsUnique_succ n (e n).hom).unique (fun {S} hS => ?_) (he · n)
    refine ModuleCat.hom_ext (LinearMap.ext fun (x : Ext O S.X₃ n) => (h₁ hS n x).trans ?_)
    rw [ih]
    rfl

end Ext

end ComplementaryLemmas.CohomologicalFunctor

end
