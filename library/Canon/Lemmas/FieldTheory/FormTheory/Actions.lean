/-
Translations and dilations of free theories of forms.
-/
import Canon.Lemmas.FieldTheory.BV.Dilation.Homotopy
import Canon.Lemmas.FieldTheory.BV.Insertion.Linear
import Canon.Lemmas.FieldTheory.BV.Translation.Action
import Canon.Lemmas.FieldTheory.FormTheory.Contraction
import Canon.Lemmas.FurtherTheory.BV.LinearTheory

/-!
# Translations and dilations of free theories of forms

The classical observables of a free theory of forms on `ℝⁿ` have smooth actions of the translations
and of the dilations.  Both are trivial up to homotopy, by contractions with vector fields.

## Main results

* `BVTheory.PairedForms.exists_translationAction`: the translations.
* `BVTheory.PairedForms.exists_dilationAction`: the dilations.
* `BVTheory.exists_translationAction_dilationAction`: theories with such actions in all dimensions.
-/

open scoped Manifold ContDiff Matrix
open FurtherTheory.BVExamples TopologicalSpace

noncomputable section

namespace BVTheory

namespace PairedForms

variable {n N : ℕ} (X : PairedForms n (Fin N)) {u : Rn n → Fin N → ℝ} {v : Rn n → Rn n}

theorem bracket_linearTheory : X.theory.linearTheory.bracket = linearInsertion X.deRham :=
  funext fun k => by rcases k with _ | _ | k <;> rfl

theorem deRham_comp_add (u : Rn n → Fin N → ℝ) (x y : Rn n) :
    X.deRham (fun z => u (z + x)) y = X.deRham u (y + x) := by
  show ∑ i, X.wedgeMap i (partialDeriv i (fun z => u (z + x)) y) =
    ∑ i, X.wedgeMap i (partialDeriv i u (y + x))
  refine Finset.sum_congr rfl fun i _ => congrArg (X.wedgeMap i) ?_
  exact DFunLike.congr_fun (fderiv_comp_add_right (𝕜 := ℝ) (f := u) (x := y) x) _

/-- The theory is invariant under translations. -/
theorem isTranslationInvariant_linearTheory : X.theory.linearTheory.IsTranslationInvariant := by
  refine ⟨fun _ _ => rfl, fun k x s _ y => ?_⟩
  rw [X.bracket_linearTheory]
  rcases k with _ | _ | k
  · rfl
  · exact X.deRham_comp_add (fun y b => s (fun _ => y) fun _ => b) x y
  · rfl

/-- The pull-back of the value of a form along a dilation. -/
def dilateMap (t : ℝ) : (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  .pi fun a => t ^ X.weight a • .proj a

theorem wedgeMap_dilateMap (i : Fin n) (t : ℝ) (w : Fin N → ℝ) :
    X.wedgeMap i (X.dilateMap t (t • w)) = X.dilateMap t (X.wedgeMap i w) := by
  funext a
  show ∑ b, X.wedge i a b * (t ^ X.weight b * (t * w b)) =
    t ^ X.weight a * ∑ b, X.wedge i a b * w b
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : X.wedge i a b = 0
  · simp [hb]
  · rw [X.weight_wedge i a b hb]
    ring

theorem contractMap_dilateMap (a : Rn n) (t : ℝ) (w : Fin N → ℝ) :
    X.contractMap a (X.dilateMap t w) = X.dilateMap t (X.contractMap (t • a) w) := by
  rw [map_smul, smul_apply, contractMap_apply, contractMap_apply, Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, smul_comm]
  refine congrArg (a i • ·) (funext fun c => ?_)
  show ∑ b, X.contract i c b * (t ^ X.weight b * w b) =
    t * (t ^ X.weight c * ∑ b, X.contract i c b * w b)
  rw [← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : X.contract i c b = 0
  · simp [hb]
  · rw [X.weight_contract i c b hb]
    ring

/-- The contraction with a vector field as a vector field of degree `-1` on the space of fields. -/
theorem compositeFamily_contraction (hv : ContDiff ℝ ∞ v) {k : ℕ} {s : Kernel X.fields k}
    (hs : IsSmoothKernel s) :
    compositeFamily (linearInsertion (X.contraction v)) X.theory.linearTheory.bracket k s +
      compositeFamily X.theory.linearTheory.bracket (linearInsertion (X.contraction v)) k s =
        linearInsertion (X.lieDeriv v) k s := by
  have h1 : X.contraction v 0 = 0 := funext fun x => map_zero _
  have h2 : X.deRham 0 = 0 := by
    obtain ⟨r, hr⟩ := X.isEllipticComplex_deRham.isFieldOperator.isDiffOp
    simpa using hr.map_smul 0 0 contMDiff_const
  rw [X.bracket_linearTheory, compositeFamily_linearInsertion_linearInsertion h1,
    compositeFamily_linearInsertion_linearInsertion h2]
  rcases k with _ | _ | k
  · exact add_zero _
  · exact X.contraction_deRham_add hv (contMDiff_iff_contDiff.1 hs.contMDiff_const_slot)
  · exact add_zero _

/-- Contractions anticommute. -/
theorem compositeFamily_contraction_contraction (v w : Rn n → Rn n) (k : ℕ)
    (s : Kernel X.fields k) :
    compositeFamily (linearInsertion (X.contraction v)) (linearInsertion (X.contraction w)) k s +
      compositeFamily (linearInsertion (X.contraction w)) (linearInsertion (X.contraction v)) k s =
        0 := by
  have h (v : Rn n → Rn n) : X.contraction v 0 = 0 := funext fun x => map_zero _
  rw [compositeFamily_linearInsertion_linearInsertion (h v),
    compositeFamily_linearInsertion_linearInsertion (h w)]
  rcases k with _ | _ | k
  · exact add_zero _
  · exact funext fun x => X.contractMap_anticomm _ _ _
  · exact add_zero _

theorem deRham_dilateMap (t : ℝ) (hu : ContDiff ℝ ∞ u) (y : Rn n) :
    X.deRham (fun z => X.dilateMap t (u (t • z))) y = X.dilateMap t (X.deRham u (t • y)) := by
  have hu' : ContDiff ℝ ∞ fun z => u (t • z) := hu.comp (contDiff_const_smul t)
  have hu'' : ContDiff ℝ ∞ fun z => X.dilateMap t (u (t • z)) := (X.dilateMap t).contDiff.comp hu'
  have h (i : Fin n) : partialDeriv i (fun z => X.dilateMap t (u (t • z))) y =
      X.dilateMap t (t • partialDeriv i u (t • y)) := by
    rw [congrFun (partialDeriv_comp (X.dilateMap t) hu' i) y]
    exact congrArg _ (DFunLike.congr_fun (fderiv_comp_smul (𝕜 := ℝ) (f := u) (x := y) t) _)
  rw [deRham, firstOrder_apply _ _ hu'', firstOrder_apply _ _ hu]
  simp only [ContinuousLinearMap.id_apply, h, X.wedgeMap_dilateMap, map_sum]

theorem isDilationInvariant_deRham (k : ℕ) :
    IsDilationInvariant X.weight (linearInsertion (E := X.fields) X.deRham k) :=
  isDilationInvariant_linearInsertion (fun t _ hu y => congrFun (X.deRham_dilateMap t hu y)) k

/-- The contraction with the radial vector field that points inwards is invariant. -/
theorem isDilationInvariant_contraction (k : ℕ) :
    IsDilationInvariant X.weight (linearInsertion (E := X.fields) (X.contraction fun x => -x) k) :=
  isDilationInvariant_linearInsertion (fun t u _ y a => by
    refine (congrFun (X.contractMap_dilateMap (-y) t (u (t • y))) a).trans ?_
    rw [smul_neg]
    rfl) k

/-- The Lie derivative along the radial vector field that points inwards. -/
theorem lieDeriv_neg : X.lieDeriv (fun x => -x) = -eulerOp (E := X.fields) X.weight := by
  funext u x a
  have h (j : Fin n) : partialDeriv j (fun y : Rn n => -y) x = -EuclideanSpace.single j 1 := by
    rw [partialDeriv, fderiv_fun_neg, fderiv_fun_id]
    rfl
  have h' : ∑ j, X.wedge j *ᵥ X.contractMap (EuclideanSpace.single j 1) (u x) =
      fun a => X.weight a * u x a := by
    have e (j : Fin n) : X.contractMap (EuclideanSpace.single j 1) (u x) = X.contract j *ᵥ u x := by
      rw [contractMap_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
      simp
    simp only [e, Matrix.mulVec_mulVec, ← Matrix.sum_mulVec, X.sum_wedge_contract]
    exact funext fun a => Matrix.mulVec_diagonal _ _ _
  rw [lieDeriv]
  simp only [h, map_neg, neg_apply, wedgeMap_apply, Finset.sum_neg_distrib, h', ← neg_add]
  rfl

theorem lieDeriv_single (i : Fin n) :
    X.lieDeriv (fun _ => -EuclideanSpace.single i 1) = -partialDeriv i := by
  funext u x
  simp [lieDeriv, partialDeriv]

variable {F : PrefactorizationAlgebra.{0} ℝ (Rn n)}
  {e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet X.theory.linearTheory.bundle}

/-- **The translations act smoothly on the observables, trivially up to homotopy.** -/
theorem exists_translationAction (hF : X.theory.linearTheory.IsObservablesAlgebra F e) :
    ∃ τ : F.TranslationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn n)) s (e U p a)},
      Nonempty τ.TrivialisingHomotopy := by
  obtain ⟨τ, -, h⟩ := X.isTranslationInvariant_linearTheory.exists_translationAction hF
  have hv (i : Fin n) : ContDiff ℝ ∞ fun _ : Rn n => -EuclideanSpace.single i (1 : ℝ) :=
    contDiff_const
  obtain ⟨H, -⟩ := LInfinityTheory.exists_trivialisingHomotopy hF (fun _ => rfl) τ
    (fun i U p a => h i U p p (add_zero p) a)
    (fun i => (X.isFieldOperator_contraction (hv i)).isLocalVectorField)
    (fun i j k s _ => X.compositeFamily_contraction_contraction _ _ k s) fun i k s hs => by
      rw [X.compositeFamily_contraction (hv i) hs, X.lieDeriv_single, linearInsertion_neg]
  exact ⟨τ, ⟨H⟩⟩

/-- **The dilations act smoothly on the observables, trivially up to homotopy.** -/
theorem exists_dilationAction (hF : X.theory.linearTheory.IsObservablesAlgebra F e) :
    ∃ δ : F.DilationAction fun U p =>
        {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn n)) s (e U p a)},
      Nonempty δ.TrivialisingHomotopy := by
  obtain ⟨δ, h1, h2⟩ := LInfinityTheory.exists_dilationAction (w := X.weight) hF (fun _ => rfl)
    fun k => by
      rw [X.bracket_linearTheory]
      exact X.isDilationInvariant_deRham k
  obtain ⟨H, -⟩ := LInfinityTheory.exists_dilationHomotopy hF (fun _ => rfl) δ h1 h2
    (X.isFieldOperator_contraction contDiff_neg).isLocalVectorField
    X.isDilationInvariant_contraction (fun k s _ => self_eq_neg.1 (eq_neg_of_add_eq_zero_left
        (X.compositeFamily_contraction_contraction _ _ k s))) fun k s hs => by
      rw [X.compositeFamily_contraction contDiff_neg hs, X.lieDeriv_neg, linearInsertion_neg]
  exact ⟨δ, ⟨H⟩⟩

end PairedForms

/-- **Theories with translations and dilations that are trivial up to homotopy** exist in all
dimensions: the free theory of the action `∫ B dA` for forms `A` and `B`. -/
theorem exists_translationAction_dilationAction (n : ℕ) : ∃ T : LInfinityTheory n (Rn n),
    0 < T.bundle.size ∧ ∀ (F : PrefactorizationAlgebra.{0} ℝ (Rn n))
      (e : ∀ U p, (F.obj U).X p →ₗ[ℝ] Jet T.bundle), T.IsObservablesAlgebra F e →
        (∃ τ : F.TranslationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn n)) s (e U p a)},
            Nonempty τ.TrivialisingHomotopy) ∧
        ∃ δ : F.DilationAction fun U p =>
          {φ | ∃ s, φ = fun a => observableValue (U : Set (Rn n)) s (e U p a)},
            Nonempty δ.TrivialisingHomotopy := by
  obtain ⟨ι, _, _, _, ⟨X⟩⟩ := exists_formOperators n
  let Y := X.cotangent.reindex (Fintype.equivFin (ι ⊕ ι)).symm
  exact ⟨Y.theory.linearTheory, Fintype.card_pos, fun F e hF =>
    ⟨Y.exists_translationAction hF, Y.exists_dilationAction hF⟩⟩

end BVTheory
