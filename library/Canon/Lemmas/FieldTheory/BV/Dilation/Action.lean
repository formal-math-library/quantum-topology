/-
The action of dilations on the observables of a dilation-invariant theory.
-/
import Canon.FieldTheory.BV.LocalConstancy.DilationAction
import Canon.Lemmas.FieldTheory.AlgebraOfElementsHom
import Canon.Lemmas.FieldTheory.BV.Convenient.Algebra
import Canon.Lemmas.FieldTheory.BV.Dilation.Invariant
import Canon.Lemmas.FieldTheory.BV.Dilation.Sections
import Canon.Lemmas.FieldTheory.BV.Translation.Homotopy

/-!
# Dilations of the observables of a dilation-invariant theory

When the brackets of a theory on `ℝⁿ` commute with the pull-back of fields along dilations, the
dilations act smoothly on the prefactorization algebra of observables.

## Main results

* `BVTheory.LInfinityTheory.exists_dilationAction`: the action.
-/

open scoped Manifold ContDiff Topology
open TopologicalSpace Set PrefactorizationAlgebra

noncomputable section

namespace BVTheory.LInfinityTheory

variable {n : ℕ} {T : LInfinityTheory n (EuclideanSpace ℝ (Fin n))}
  {F : PrefactorizationAlgebra.{0} ℝ (EuclideanSpace ℝ (Fin n))}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle} {w : Fin T.bundle.size → ℕ}

/-- The differential commutes with infinitesimal dilations. -/
theorem ceDifferential_coderivation_eulerOp (hE : ∀ x, T.bundle.proj x = 1)
    (hw : ∀ k, IsDilationInvariant w (T.bracket k)) {U : Set (EuclideanSpace ℝ (Fin n))} {d : ℤ}
    {O : Jet T.bundle} (hO : IsClassicalObservable U d O) :
    T.ceDifferential (coderivation 0 (linearInsertion (eulerOp w)) O) =
      coderivation 0 (linearInsertion (eulerOp w)) (T.ceDifferential O) := by
  have hP := (isFieldOperator_eulerOp hE w).isLocalVectorField
  refine (T.ceDifferential_mem (hP.mem hO)).ext (hP.mem (T.ceDifferential_mem hO)) fun m s hs => ?_
  refine HasDerivAt.unique ?_ (hasDerivAt_dilateJet (T.ceDifferential_mem hO) hs)
  simp only [← T.ceDifferential_dilateJet hw, T.ceDifferential_apply _ hs]
  exact HasDerivAt.fun_sum fun p _ => HasDerivAt.fun_sum fun π _ => hasDerivAt_dilateJet hO
    (T.isSmoothKernel_ceArray (Finset.mem_antidiagonal.mp p.2) π hs)

/-- The dilation from the observables of an open to those of one that contains its dilate. -/
def dilate (hF : T.IsObservablesAlgebra F e) (hE : ∀ x, T.bundle.proj x = 1)
    (hw : ∀ k, IsDilationInvariant w (T.bracket k)) {t : ℝ}
    {U V : Opens (EuclideanSpace ℝ (Fin n))} (h : t ∈ dilationDomain U V) : F.obj U ⟶ F.obj V :=
  IsAlgebraOfElements.hom hF (dilateJet w t) (fun _ _ hO => dilateJet_mem hE h.2 hO)
    fun _ O _ => (T.ceDifferential_dilateJet hw t O).symm

/-- **The dilations act smoothly on the observables** of a theory whose brackets commute with the
pull-back of fields along dilations. -/
theorem exists_dilationAction (hF : T.IsObservablesAlgebra F e) (hE : ∀ x, T.bundle.proj x = 1)
    (hw : ∀ k, IsDilationInvariant w (T.bracket k)) : ∃ δ : F.DilationAction fun U p =>
      {φ | ∃ s, φ = fun a => observableValue (U : Set (EuclideanSpace ℝ (Fin n))) s (e U p a)},
    (∀ t U V (h : t ∈ dilationDomain U V) p (a : (F.obj U).X p),
      e V p ((δ.dilate h).f p a) = dilateJet w t (e U p a)) ∧
    ∀ U p q (h : p + 0 = q) (a : (F.obj U).X p),
      e U q (δ.deriv.app U h a) = coderivation 0 (linearInsertion (eulerOp w)) (e U p a) := by
  have hm : ∀ U p (a : (F.obj U).X p), IsClassicalObservable (U : Set _) p (e U p a) :=
    fun U p a => IsAlgebraOfElements.apply_mem hF U p a
  have hP := (isFieldOperator_eulerOp hE w).isLocalVectorField
  have hd : ∀ {t U V} (h : t ∈ dilationDomain U V) p (a : (F.obj U).X p),
      e V p ((dilate hF hE hw h).f p a) = dilateJet w t (e U p a) :=
    fun h p a => IsAlgebraOfElements.hom_apply hF _ _ _ p a
  have he := derivationOfField_app hF hP
  refine ⟨{
    isConvenientOn := hF.isConvenientOn
    isScalarlyBoundedMap_d := hF.isScalarlyBoundedMap_d
    isScalarlyBounded_mul := hF.isScalarlyBounded_mul
    dilate := dilate hF hE hw
    isScalarlyBoundedMap_dilate := fun {t U V} h p => ?_
    dilate_one := fun {U V} h hUV => ?_
    dilate_comp := fun {s t U V W} h h' h'' => ?_
    dilate_mul := fun {t U V W U' V' W'} hx hy hz hU hV hd' hU' hV' hd'' {p q r} hr a b => ?_
    dilate_unit := fun {t} h => ?_
    deriv := derivationOfField hF hP
    isScalarlyBoundedMap_deriv := fun U p => ?_
    deriv_d := fun U p a => ?_
    smooth := fun U V p a φ hφ => ?_ }, fun t U V h p a => hd h p a, fun U p q h a => he U h a⟩
  · exact (isScalarlyBoundedMap_comp U.isOpen V.isOpen p
      (fun m => isLocalArrayMap_dilateKernel hE w t) fun m y hy j _ => h.2 _ (hy j trivial)
        ).of_identification (hm U p) (hd h p) rfl rfl
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF V p ((hd h p a).trans ?_)
    exact (dilateJet_one hE (hm U p a)).trans (IsAlgebraOfElements.map_extend hF hUV p a).symm
  · refine HomologicalComplex.hom_ext _ _ fun p => ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
    refine IsAlgebraOfElements.injective hF W p ((hd h' p _).trans ?_)
    refine (congrArg _ (hd h p a)).trans ?_
    exact (dilateJet_dilateJet s t _).trans (hd h'' p a).symm
  · refine IsAlgebraOfElements.injective hF W' r ?_
    rw [hd, IsAlgebraOfElements.map_mul hF, IsAlgebraOfElements.map_mul hF,
      dilateJet_observableMul hE t (hm V q b), hd, hd]
  · refine IsAlgebraOfElements.injective hF ⊥ 0 ?_
    rw [hd, IsAlgebraOfElements.map_one hF, dilateJet_observableOne]
  · exact isScalarlyBoundedMap_of_observables hF (hP.isScalarlyBoundedMap_coderivation U.isOpen)
      (he U (add_zero p))
  · refine IsAlgebraOfElements.injective hF U (p + 1) ?_
    rw [he, IsAlgebraOfElements.map_d hF, IsAlgebraOfElements.map_d hF, he,
      ceDifferential_coderivation_eulerOp hE hw (hm U p a)]
  · obtain ⟨s, rfl⟩ := hφ
    have h := fun t (ht : t ∈ dilationDomain U V) => hasDerivAt_observableValue_dilateJet (w := w)
      hE V.isOpen (hm U p a) s ht.1.ne' ht.2
    refine ⟨fun t => observableValue (V : Set _) s (dilateJet w t (e U p a)),
      fun t ht => (h t ht).1.contDiffWithinAt, fun t ht => ?_⟩
    beta_reduce
    rw [hd, hd, he]
    exact ⟨rfl, (h t ht).2.hasDerivWithinAt⟩

end BVTheory.LInfinityTheory
