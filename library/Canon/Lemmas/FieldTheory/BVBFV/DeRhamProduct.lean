/-
Products of several forms in the de Rham algebra.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.WedgeList
import Canon.Published3.Manifold.DeRhamPullback

/-!
# Products in the de Rham algebra

The product in the de Rham algebra of a list of smooth forms on a manifold is at each point the
wedge product of their values.

## Main results

* `Published3.DeRhamForms.prod_map_of_apply`: the values of a product.
* `Published3.DeRhamForms.mul_prod_pullback_apply`: products with pulled back forms.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.DeRhamForms

section Product

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The value of a homogeneous form at a point. -/
def formAt (x : M) (a : (q : ℕ) × smoothForms I M q) : HomForm E := ⟨a.1, a.2.1 x⟩

private theorem exists_prod_map_of_eq (L : List ((q : ℕ) × smoothForms I M q)) :
    ∃ η : smoothForms I M (L.map Sigma.fst).sum,
      (L.map fun a => of I M a.1 a.2).prod = of I M _ η ∧
        ∀ (x : M) (v : Fin _ → E), η.1 x v = wedgeValue (L.map (formAt x)) v := by
  induction L with
  | nil => exact ⟨unit I M, rfl, fun x v => ((wedgeValue_nil v).trans (if_pos rfl)).symm⟩
  | cons a L ih =>
    obtain ⟨η, h1, h2⟩ := ih
    refine ⟨wedge I M _ _ a.2 η, ?_, fun x v => ?_⟩
    · rw [List.map_cons, List.prod_cons, h1, of_mul_of]
      rfl
    · refine (WedgeAlgebra.wedgeAt_apply (E := E) (a.2.1 x) (η.1 x) v).trans (Eq.trans ?_
        (wedgeValue_cons (formAt x a) (L.map (formAt x))
          (degreeSum_map L Sigma.fst fun a => (formAt x a).2) rfl v).symm)
      exact congrArg _ (Finset.sum_congr rfl fun σ _ =>
        congrArg (fun r : ℝ => _ * (_ * r)) (h2 x _))

/-- **The values of a product** of homogeneous forms, in any degree. -/
theorem prod_map_of_apply (L : List ((q : ℕ) × smoothForms I M q)) (N : ℕ) (x : M)
    (v : Fin N → E) :
    ((L.map fun a => of I M a.1 a.2).prod N).1 x v = wedgeValue (L.map (formAt x)) v := by
  obtain ⟨η, h1, h2⟩ := exists_prod_map_of_eq L
  rw [h1]
  by_cases h : (L.map Sigma.fst).sum = N
  · subst h
    exact (congrArg (fun α : smoothForms I M _ => α.1 x v) (of_apply η)).trans (h2 x v)
  · refine (congrArg (fun α : smoothForms I M N => α.1 x v) (show of I M _ η N = 0 from
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm h))).trans (wedgeValue_of_degree_ne _ ?_ v).symm
    rwa [show degreeSum (L.map (formAt x)) = _ from
      degreeSum_map L Sigma.fst fun a => (formAt x a).2]

end Product

universe u v

variable {E E' W : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [NormedAddCommGroup W] [NormedSpace ℝ W] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {M N : Type v}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace N]
  [ChartedSpace H' N] [IsManifold J ∞ N] {d k l : ℕ} {q : Fin k → ℕ}

/-- The values of the product of a form and of pulled back forms, for maps whose derivatives factor
through one linear map. -/
theorem mul_prod_pullback_apply (θ : smoothForms I M d) (f : Fin k → C^∞⟮I, M; J, N⟯)
    (β : ∀ a, smoothForms J N (q a)) {x : M} (D : E →L[ℝ] W) (π : Fin k → W →L[ℝ] E')
    {γ : W [⋀^Fin d]→L[ℝ] ℝ} (hθ : ∀ v : Fin d → E, θ.1 x v = γ fun j => D (v j))
    (hf : ∀ a (v : E), (mfderiv I J (f a) x v : E') = π a (D v)) (v : Fin l → E) :
    ((of I M d θ * (List.ofFn fun a => pullback (f a) (of J N (q a) (β a))).prod) l).1 x v =
      wedgeValue (⟨d, γ⟩ :: List.ofFn fun a => (⟨q a, (show E' [⋀^Fin (q a)]→L[ℝ] ℝ from
        (β a).1 (f a x)).compContinuousLinearMap (π a)⟩ : HomForm W)) fun j => D (v j) := by
  let L : List ((q : ℕ) × smoothForms I M q) :=
    ⟨d, θ⟩ :: List.ofFn fun a => ⟨q a, pullbackForm (f a) (q a) (β a)⟩
  have h1 : of I M d θ * (List.ofFn fun a => pullback (f a) (of J N (q a) (β a))).prod =
      (L.map fun a => of I M a.1 a.2).prod := by
    rw [List.map_cons, List.prod_cons, List.map_ofFn]
    simp only [pullback_of]
    rfl
  have h2 : L.map (formAt x) = List.map (fun a => HomForm.comp a D) (⟨d, γ⟩ :: List.ofFn fun a =>
      (⟨q a, (show E' [⋀^Fin (q a)]→L[ℝ] ℝ from
        (β a).1 (f a x)).compContinuousLinearMap (π a)⟩ : HomForm W)) := by
    rw [List.map_cons, List.map_cons, List.map_ofFn, List.map_ofFn]
    exact congrArg₂ List.cons (congrArg (Sigma.mk d) (ContinuousAlternatingMap.ext hθ))
      (congrArg List.ofFn (funext fun a => congrArg (Sigma.mk (q a)) (ContinuousAlternatingMap.ext
        fun v => congrArg ((β a).1 (f a x)) (funext fun j => hf a (v j)))))
  rw [h1]
  exact (prod_map_of_apply L l x v).trans ((congrArg (fun l : List (HomForm E) =>
    wedgeValue l v) h2).trans (wedgeValue_map_comp _ D v))

end Published3.DeRhamForms

end
