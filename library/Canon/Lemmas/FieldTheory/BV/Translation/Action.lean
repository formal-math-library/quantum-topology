/-
The action of translations on the observables of a translation-invariant theory.
-/
import Canon.Lemmas.FieldTheory.AlgebraOfElementsHom
import Canon.Lemmas.FieldTheory.AlgebraOfElementsProduct
import Canon.Lemmas.FieldTheory.BV.Convenient.Algebra
import Canon.Lemmas.FieldTheory.BV.Translation.Invariant
import Canon.Lemmas.FieldTheory.BV.Translation.Sections

/-!
# Translations of the observables of a translation-invariant theory

When a theory on `ℝⁿ` does not change under translations, translating the arguments of the
observables gives a smooth action of the translations on the prefactorization algebra of
observables.

## Main results

* `BVTheory.LInfinityTheory.IsTranslationInvariant.exists_translationAction`: the action.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

namespace BVTheory.LInfinityTheory.IsTranslationInvariant

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))} (hT : T.IsTranslationInvariant)
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} (hF : T.IsObservablesAlgebra F e)
include hT hF

/-- The translation from the observables of an open to those of its translate. -/
def translate {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) : F.obj U ⟶ F.obj V :=
  IsAlgebraOfElements.hom hF (translateJet x)
    (fun _ _ hO => h ▸ translateJet_mem hT.proj_eq x hO)
    fun _ O _ => (hT.ceDifferential_translateJet x O).symm

theorem translate_apply {x : EuclideanSpace ℝ (Fin n)} {U V : Opens (EuclideanSpace ℝ (Fin n))}
    (h : translateOpens x U = V) (p : ℤ) (a : (F.obj U).X p) :
    e V p ((hT.translate hF h).f p a) = translateJet x (e U p a) :=
  IsAlgebraOfElements.hom_apply hF _ _ _ p a

/-- The infinitesimal translation of the observables. -/
def deriv (i : Fin n) : F.Derivation 0 :=
  IsAlgebraOfElements.derivation hF (derivJet i)
    (fun U p O hO => (add_zero p).symm ▸ derivJet_mem hT.proj_eq i hO)
    fun U p q A hA B hB => by
      rw [zero_mul, Int.negOnePow_zero, one_smul]
      exact derivJet_observableMul hT.proj_eq i hA hB

theorem deriv_apply (i : Fin n) (U : Opens (EuclideanSpace ℝ (Fin n))) {p q : ℤ} (h : p + 0 = q)
    (a : (F.obj U).X p) :
    e U q ((hT.deriv hF i).app U h a) = derivJet i (e U p a) :=
  IsAlgebraOfElements.derivation_app hF _ _ _ U h a

/-- **The translations act smoothly on the observables.** -/
theorem exists_translationAction : ∃ τ : F.TranslationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
    (∀ x U V (h : translateOpens x U = V) p (a : (F.obj U).X p),
      e V p ((τ.translate h).f p a) = translateJet x (e U p a)) ∧
    ∀ i U p q (h : p + 0 = q) (a : (F.obj U).X p),
      e U q ((τ.deriv i).app U h a) = derivJet i (e U p a) := by
  have hm : ∀ U p (a : (F.obj U).X p), IsClassicalObservable (U : Set _) p (e U p a) :=
    fun U p a => IsAlgebraOfElements.apply_mem hF U p a
  refine ⟨{
    isConvenientOn := hF.isConvenientOn
    isScalarlyBoundedMap_d := hF.isScalarlyBoundedMap_d
    isScalarlyBounded_mul := hF.isScalarlyBounded_mul
    translate := fun h => hT.translate hF h
    isScalarlyBoundedMap_translate := fun {x U V} h p => ?_
    translate_zero := fun {U} h => ?_
    translate_add := fun {x y U V W} h h' h'' => ?_
    translate_extend := fun {x U U' V V'} h h' hU hV => ?_
    translate_mul := fun {x U V W U' V' W'} hx hy hz hU hV hd hU' hV' hd' {p q r} hr a b => ?_
    translate_one := fun {x} h => ?_
    deriv := hT.deriv hF
    isScalarlyBoundedMap_deriv := fun i U p => ?_
    deriv_d := fun i U p a => ?_
    deriv_comm := fun i j U p a => ?_
    smooth := fun {k} U W {p r} hr a φ hφ => ?_ },
    fun x U V h p a => hT.translate_apply hF h p a, fun i U p q h a => hT.deriv_apply hF i U h a⟩
  · refine (isScalarlyBoundedMap_comp U.isOpen V.isOpen p
      (fun m => isLocalArrayMap_shiftKernel hT.proj_eq x) fun m y hy j _ => ?_).of_identification
        (hm U p) (hT.translate_apply hF h p) rfl rfl
    subst h
    simpa [translateOpens] using hy j trivial
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF U p ?_
    exact (hT.translate_apply hF h p a).trans (translateJet_zero hT.proj_eq (hm U p a))
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF W p ?_
    refine (hT.translate_apply hF h' p _).trans ?_
    refine (congrArg _ (hT.translate_apply hF h p a)).trans ?_
    exact (translateJet_translateJet x y _).trans (hT.translate_apply hF h'' p a).symm
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF V' p ?_
    refine (IsAlgebraOfElements.map_extend hF hV p _).trans ?_
    refine (hT.translate_apply hF h p a).trans ?_
    refine Eq.trans ?_ (hT.translate_apply hF h' p _).symm
    exact congrArg _ (IsAlgebraOfElements.map_extend hF hU p a).symm
  · refine IsAlgebraOfElements.injective hF W' r ?_
    rw [hT.translate_apply hF, IsAlgebraOfElements.map_mul hF, IsAlgebraOfElements.map_mul hF,
      translateJet_observableMul hT.proj_eq x (hm V q b), hT.translate_apply hF,
      hT.translate_apply hF]
  · refine IsAlgebraOfElements.injective hF ⊥ 0 ?_
    rw [hT.translate_apply hF, IsAlgebraOfElements.map_one hF, translateJet_observableOne]
  · exact (isScalarlyBoundedMap_comp U.isOpen U.isOpen p
      (fun m => isLocalArrayMap_diagonalDeriv hT.proj_eq i) fun m => mapsTo_id _).of_identification
        (hm U p) (hT.deriv_apply hF i U _) rfl rfl
  · refine IsAlgebraOfElements.injective hF U (p + 1) ?_
    rw [hT.deriv_apply hF, IsAlgebraOfElements.map_d hF, IsAlgebraOfElements.map_d hF,
      hT.deriv_apply hF, hT.ceDifferential_derivJet i (hm U p a)]
  · refine IsAlgebraOfElements.injective hF U p ?_
    rw [hT.deriv_apply hF, hT.deriv_apply hF, hT.deriv_apply hF, hT.deriv_apply hF,
      derivJet_comm hT.proj_eq i j (hm U p a)]
  · obtain ⟨s, rfl⟩ := hφ
    have hprod : ∀ x (hx : x ∈ translationDomain U W) (a : ∀ j, (F.obj (U j)).X (p j)),
        observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s
          (prodTranslates (fun j => e (U j) (p j) (a j)) x) =
        observableValue (W : Set (EuclideanSpace ℝ (Fin n))) s (e W r
          (F.prod _ hx.1 hx.2 hr fun j => (hT.translate hF rfl).f (p j) (a j))) := fun x hx a => by
      rw [IsAlgebraOfElements.map_prod hF, prodTranslates_eq_foldr]
      simp only [hT.translate_apply hF]
    have hS : ∀ x ∈ interior (translationDomain U W), ∀ j, ∀ y ∈ (U j : Set _), y + x j ∈ W :=
      fun x hx j y hy => (interior_subset hx).1 j (by simpa [translateOpens] using hy)
    have hd := fun x hx => hasFDerivAt_observableValue_translates hT.proj_eq W.isOpen
      (fun j => hm (U j) (p j) (a j)) s isOpen_interior hS (x := x) hx
    refine ⟨_, fun x hx => hprod x hx a, fun x hx => (hd x hx).1.contDiffWithinAt,
      fun x hx j i => ((hd x hx).2 j i).trans (Eq.trans ?_ (hprod x (interior_subset hx) _))⟩
    refine congrArg (fun A => observableValue _ s (prodTranslates A x)) (funext fun l => ?_)
    obtain rfl | hl := eq_or_ne l j
    · rw [Function.update_self, Function.update_self, hT.deriv_apply hF]
    · rw [Function.update_of_ne hl, Function.update_of_ne hl]

end BVTheory.LInfinityTheory.IsTranslationInvariant
