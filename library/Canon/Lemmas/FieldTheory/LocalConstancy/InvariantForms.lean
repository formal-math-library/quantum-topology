/-
Linear forms of translated elements of a prefactorization algebra.
-/
import Canon.FieldTheory.TranslationAction
import Canon.FieldTheory.WeissDescent
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Forms of translated elements

A linear form of the translates of a global element of a prefactorization algebra is differentiable
in the translation.  If it vanishes on all derivatives along the axes it is invariant.

## Main results

* `PrefactorizationAlgebra.IsAlgebraOfElements.map_prod_one`: products of one element.
* `PrefactorizationAlgebra.TranslationAction.exists_hasFDerivAt`: the derivative.
* `PrefactorizationAlgebra.TranslationAction.apply_translate_eq`: invariant forms.
-/

open scoped ContDiff
open Set Function TopologicalSpace

namespace PrefactorizationAlgebra

section One

variable {R : Type*} [CommRing R] {X : Type*} [TopologicalSpace X] {V : Type*} [AddCommGroup V]
  [Module R V] {F : PrefactorizationAlgebra R X} {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens X → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}

/-- The product of a family of one element is that element. -/
theorem IsAlgebraOfElements.map_prod_one (hF : F.IsAlgebraOfElements e S one mul d)
    (U : Fin 1 → Opens X) {W : Opens X} (hU : ∀ i, U i ≤ W)
    (h : Pairwise fun i j => Disjoint (U i) (U j)) {p : Fin 1 → ℤ} {r : ℤ}
    (hr : ∑ i, p i = r) (a : ∀ i, (F.obj (U i)).X (p i)) :
    e W r (F.prod U hU h hr a) = e (U 0) (p 0) (a 0) := by
  obtain rfl : p 0 = r := by simpa using hr
  have key : ∀ (U' V' W' : Opens X) (h1 : U' ≤ W') (h2 : V' ≤ W') (h3 : Disjoint U' V') (q q' : ℤ)
      (hq : 0 = q') (hr' : q + q' = q) (b : (F.obj U').X q),
      e W' q (F.mul h1 h2 h3 hr' b
        ((F.extend bot_le).f q' (((F.obj ⊥).XIsoOfEq hq).hom F.one))) = e U' q b := by
    rintro U' V' W' h1 h2 h3 q _ rfl hr' b
    have hone : ((F.obj ⊥).XIsoOfEq (rfl : (0 : ℤ) = 0)).hom F.one = F.one := by simp
    have h := F.mul_extend (le_refl U') bot_le h1 h2 h3 hr' b F.one
    rw [F.extend_refl] at h
    rw [hone, show F.mul h1 h2 h3 hr' b ((F.extend bot_le).f 0 F.one) = _ from h,
      F.mul_comm, mul_zero, Int.negOnePow_zero, one_smul, F.one_mul, hF.map_extend]
  exact key _ _ _ _ _ _ _ _ _ _ (a 0)

end One

variable {n : ℕ}

/-- The whole space is its own translate. -/
theorem translateOpens_top (x : EuclideanSpace ℝ (Fin n)) : translateOpens x ⊤ = ⊤ := by
  ext
  simp [translateOpens]

variable {R : Type*} [CommRing R] [Algebra ℝ R]
  {F : PrefactorizationAlgebra.{0} R (EuclideanSpace ℝ (Fin n))} {V : Type*} [AddCommGroup V]
  [Module R V] {e : ∀ U p, (F.obj U).X p →ₗ[R] V}
  {S : Opens (EuclideanSpace ℝ (Fin n)) → ℤ → Set V} {one : V} {mul : V → V → V} {d : V → V}
  {probe : ∀ (U : Opens (EuclideanSpace ℝ (Fin n))) (p : ℤ), Set ((F.obj U).X p → ℝ)}

/-- **A form of the translates of an element is differentiable**, with partial derivatives given by
the infinitesimal translations. -/
theorem TranslationAction.exists_hasFDerivAt (τ : F.TranslationAction probe)
    (hF : F.IsAlgebraOfElements e S one mul d) {p : ℤ} {φ : (F.obj ⊤).X p → ℝ} (hφ : φ ∈ probe ⊤ p)
    (a : (F.obj ⊤).X p) (x : EuclideanSpace ℝ (Fin n)) :
    ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasFDerivAt (fun x => φ ((τ.translate (translateOpens_top x)).f p a)) L x ∧
        ∀ i, L (EuclideanSpace.single i 1) =
          φ ((τ.translate (translateOpens_top x)).f p ((τ.deriv i).app ⊤ (add_zero p) a)) := by
  let Us : Fin 1 → Opens (EuclideanSpace ℝ (Fin n)) := fun _ => ⊤
  have hdom : translationDomain Us ⊤ = univ :=
    eq_univ_of_forall fun x => ⟨fun _ => le_top, fun i j h => (h (Subsingleton.elim i j)).elim⟩
  obtain ⟨g, hg, hgs, hgd⟩ := τ.smooth Us ⊤ (p := fun _ => p) (r := p) (by simp) (fun _ => a) φ hφ
  rw [hdom, interior_univ, contDiffOn_univ] at hgs
  -- the product of one translate
  have hprod : ∀ (y : Fin 1 → EuclideanSpace ℝ (Fin n)) (h1 h2 h3) (b : Fin 1 → (F.obj ⊤).X p),
      F.prod (fun j => translateOpens (y j) (Us j)) (W := ⊤) h1 h2 (r := p) h3
          (fun j => (τ.translate rfl).f p (b j)) =
        (τ.translate (translateOpens_top (y 0))).f p (b 0) :=
    fun y h1 h2 h3 b => hF.injective ⊤ p <| by
      have hc := congr($(τ.translate_extend (rfl : translateOpens (y 0) ⊤ = _)
        (translateOpens_top (y 0)) le_rfl le_top).f p (b 0))
      rw [F.extend_refl, CategoryTheory.Category.id_comp] at hc
      rw [hF.map_prod_one, ← hc]
      exact (hF.map_extend le_top p _).symm
  have hcurve : ∀ y, φ ((τ.translate (translateOpens_top y)).f p a) = g fun _ => y := fun y => by
    rw [hg _ (hdom ▸ mem_univ _)]
    exact congrArg φ (hprod (fun _ => y) _ _ _ fun _ => a).symm
  refine ⟨(fderiv ℝ g fun _ => x).comp (ContinuousLinearMap.pi fun _ => .id ℝ _), ?_, fun i => ?_⟩
  · rw [funext hcurve]
    exact ((hgs.differentiable (by simp)) fun _ => x).hasFDerivAt.comp x
      (ContinuousLinearMap.pi fun _ : Fin 1 => .id ℝ (EuclideanSpace ℝ (Fin n))).hasFDerivAt
  · set v : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1
    have hv : (fun _ => v : Fin 1 → EuclideanSpace ℝ (Fin n)) = Pi.single 0 v := funext fun j => by
      rw [Subsingleton.elim j 0, Pi.single_eq_same]
    show fderiv ℝ g (fun _ => x) (fun _ => v) = _
    rw [hv, hgd _ (by rw [hdom, interior_univ]; trivial), hprod, update_self]

/-- **A form that the infinitesimal translations kill is invariant under translations.** -/
theorem TranslationAction.apply_translate_eq (τ : F.TranslationAction probe)
    (hF : F.IsAlgebraOfElements e S one mul d) {p : ℤ} {φ : (F.obj ⊤).X p → ℝ} (hφ : φ ∈ probe ⊤ p)
    (h : ∀ i a, φ ((τ.deriv i).app ⊤ (add_zero p) a) = 0) (x : EuclideanSpace ℝ (Fin n))
    (a : (F.obj ⊤).X p) : φ ((τ.translate (translateOpens_top x)).f p a) = φ a := by
  have hzero : ∀ b, (τ.translate (translateOpens_top 0)).f p b = b := fun b => by
    rw [τ.translate_zero (translateOpens_top 0)]
    rfl
  have hderiv : ∀ x, HasFDerivAt (fun x => φ ((τ.translate (translateOpens_top x)).f p a))
      (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x := fun x => by
    obtain ⟨L, hL, hL'⟩ := τ.exists_hasFDerivAt hF hφ ((τ.translate (translateOpens_top x)).f p a) 0
    obtain rfl : L = 0 := ContinuousLinearMap.coe_injective <|
      (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.ext fun i => by
        simpa [hzero, h] using hL' i
    rw [← add_zero x, ← hasFDerivAt_comp_add_left]
    exact hL.congr_of_eventuallyEq <| Filter.Eventually.of_forall fun y => congrArg φ
      congr($(τ.translate_add (translateOpens_top x) (translateOpens_top y)
        (translateOpens_top (x + y))).f p a).symm
  have := is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun x => (hderiv x).differentiableAt)
    (fun x => (hderiv x).fderiv) x 0
  exact this.trans (congrArg φ (hzero a))

end PrefactorizationAlgebra
