/-
Equations of maps with more parameters.
-/
import Canon.Lemmas.BareCurves.CurveFamily.Variation
import Canon.Lemmas.BareCurves.MapFamily.Lift
import Canon.Lemmas.BareCurves.Neck.Times

/-!
# Equations of maps with more parameters

The structures do not depend on the further parameters, but these are coefficients of terms in the
complement of the tangent spaces.

## Main definition

* `BareCurves.IsExtension`: such equations.  It is for lemmas only.

## Main results

* `BareCurves.IsExtension.mapVariation_eq`: the linearised equation of the maps does not change.
* `BareCurves.IsTangentSummand.linearTerm_comp`: the linearised equation of the functions.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] {Q Q' : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
  [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {J' : Q → S → EndoField E X}
  {j : Q → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {u : S → X}

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- Structures that depend on the sheets, with more parameters. -/
theorem IsSheetFamily.comp (hJ : IsSheetFamily J' 0 u) (l : Q' →L[ℝ] Q) :
    IsSheetFamily (fun q => J' (l q)) 0 u := by
  refine ⟨fun p => IsSmoothFamily.comp (J' := fun q => J' q p) (g := l) (e₀ := 0) ?_ univ_mem
    l.contDiff.contDiffOn, fun p => ?_⟩
  · simpa using hJ.1 p
  · have h1 : ContinuousAt (fun q : Q' × S × X => (l q.1, q.2.1, q.2.2)) (0, p, u p) := by fun_prop
    exact h1.eventually (by simpa using hJ.2 p)

/-- Structures of the surface with more parameters. -/
theorem IsSurfaceFamily.comp [IsManifold (𝓡∂ 2) ∞ S] (hj : IsSurfaceFamily j) (l : Q' →L[ℝ] Q) :
    IsSurfaceFamily fun q => j (l q) := by
  obtain ⟨O, hO, h1, h2⟩ := hj.exists_nhds
  refine ⟨fun p => by rw [map_zero, hj.apply_zero], l ⁻¹' O,
    l.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero]), fun q hq => h1 _ hq, ?_⟩
  exact h2.comp ((l.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun x hx => ⟨hx.1, mem_univ _⟩

/-- The derivative of a function of fewer parameters. -/
theorem fderiv_comp_of_rightInverse {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : Q → F)
    {l : Q' →L[ℝ] Q} {m : Q →L[ℝ] Q'} (hm : ∀ q, l (m q) = q) (q c : Q') :
    fderiv ℝ (fun q => g (l q)) q c = fderiv ℝ g (l q) (l c) := by
  by_cases h : DifferentiableAt ℝ g (l q)
  · exact DFunLike.congr_fun (h.hasFDerivAt.comp q l.hasFDerivAt).fderiv c
  · have h1 : ¬DifferentiableAt ℝ (fun q => g (l q)) q := fun h1 => h <| by
      have h2 : g = (fun q => g (l q)) ∘ fun x => m x + (q - m (l q)) :=
        funext fun x => by simp [hm]
      rw [h2]
      refine DifferentiableAt.comp (l q) ?_ (m.differentiableAt.add_const _)
      simpa using h1
    rw [fderiv_zero_of_not_differentiableAt h, fderiv_zero_of_not_differentiableAt h1]
    rfl

section Extension

variable {P Y Y' : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Y'] [NormedSpace ℝ Y'] {n : ℕ}

/-- The structures `J'` and `j` with more parameters, which are coefficients of the terms `τ`.  The
parameters `l' y` are those without such terms. -/
structure IsExtension (J' : P × Y → S → EndoField E X)
    (j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (l : Y' →L[ℝ] Y)
    (l' : Y →L[ℝ] Y') (J₁ : P × Y' → S → EndoField E X)
    (j₁ : P × Y' → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (τ : P × Y' → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) : Prop where
  apply_apply : ∀ y, l (l' y) = y
  structure_eq : ∀ q, J₁ q = J' (q.1, l q.2)
  surface_eq : ∀ q, j₁ q = j (q.1, l q.2)
  eq_zero : ∀ e y, τ (e, l' y) = 0

variable {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)} {l : Y' →L[ℝ] Y}
  {l' : Y →L[ℝ] Y'} {J₁ : P × Y' → S → EndoField E X}
  {j₁ : P × Y' → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
  {τ : P × Y' → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [NormedSpace ℝ P] in
/-- The structures for the parameter zero. -/
theorem IsExtension.structure_zero (he : IsExtension J' j l l' J₁ j₁ τ) : J₁ 0 = J' 0 :=
  (he.structure_eq 0).trans (congrArg J' (Prod.ext rfl (map_zero l)))

omit [ChartedSpace (EuclideanHalfSpace 2) S] in
/-- The structures depend on the sheets. -/
theorem IsExtension.isSheetFamily (he : IsExtension J' j l l' J₁ j₁ τ) (hJ : IsSheetFamily J' 0 u) :
    IsSheetFamily J₁ 0 u := by
  obtain rfl : J₁ = _ := funext he.structure_eq
  exact hJ.comp ((ContinuousLinearMap.id ℝ P).prodMap l)

/-- The linearised equation of the maps does not change. -/
theorem IsExtension.mapVariation_eq (he : IsExtension J' j l l' J₁ j₁ τ) (q : P × Y') (w : S → X)
    (c : P × Y') (ξ : S → E) (p : S) (v : EuclideanSpace ℝ (Fin 2)) :
    mapVariation J₁ j₁ q w c ξ p v = mapVariation J' j (q.1, l q.2) w (c.1, l c.2) ξ p v := by
  obtain rfl : J₁ = _ := funext he.structure_eq
  obtain rfl : j₁ = _ := funext he.surface_eq
  exact congrArg (_ + ·) (fderiv_comp_of_rightInverse
    (fun q => structureAt (J' q p) (w p) (curveDeriv (E := E) w p (j q p v)))
    (l := (ContinuousLinearMap.id ℝ P).prodMap l) (m := (ContinuousLinearMap.id ℝ P).prodMap l')
    (fun q => Prod.ext rfl (he.apply_apply _)) q c)

end Extension

variable [BorderedRiemannSurface S] {n : ℕ} {L : Set X} {I : S → E →L[ℝ] E} {R : S → Set E}
  {a : S → E →L[ℝ] (Fin n → ℂ)} {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {r r' : ℝ}
  {τ : Q' → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}

/-- **The linearised equation of the functions**, with terms in the complement. -/
theorem IsTangentSummand.linearTerm_comp (h : IsTangentSummand u I R a b)
    (hC : IsCurveFamily r j (mapStructure J' a b F) (mapForm J' j a b F 0)) {l : Q' →L[ℝ] Q}
    (hC' : IsCurveFamily r' (fun q => j (l q)) (mapStructure (fun q => J' (l q)) a b F)
      (mapForm (fun q => J' (l q)) (fun q => j (l q)) a b F τ))
    (hτ : ∀ q (s : ℝ), τ (s • q) = s • τ q) (hτf : ∀ q, τ q ∈ antilinearForms S n)
    (hbτ : ∀ q p v, b p (τ q p v) = 0) (q : Q') (z : S → Fin n → ℂ) (p : S)
    (v : EuclideanSpace ℝ (Fin 2)) :
    linearTerm (mapForm (fun q => J' (l q)) (fun q => j (l q)) a b F τ) q z p v =
      linearTerm (mapForm J' j a b F 0) (l q) z p v + (2 : ℝ) • τ q p v := by
  let H (s : ℝ) : Fin n → ℂ := τ q p v + Complex.I • τ q p (j (s • l q) p v)
  have h1 : ContinuousAt H 0 := by
    have e1 : ContinuousAt (fun s : ℝ => j (s • l q) p v) 0 :=
      ContinuousAt.comp_of_eq (differentiableAt_surface hC (mem_ball_self hC.pos) p v).continuousAt
        (f := fun s : ℝ => s • l q) (by fun_prop) (zero_smul ℝ _)
    exact continuousAt_const.add (((τ q p).continuous.continuousAt.comp e1).const_smul Complex.I)
  have h2 {Q : Type} [NormedAddCommGroup Q] (q : Q) [NormedSpace ℝ Q] :
      HasDerivAt (fun s : ℝ => (s • q, s • z p)) (q, z p) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const q).prodMk
      ((hasDerivAt_id (0 : ℝ)).smul_const (z p))
  have h3 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (differentiableAt_inhomogeneous hC ⟨p, v⟩).hasFDerivAt (h2 (l q))
      (by rw [zero_smul, zero_smul]; rfl)
  have h4 := HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
    (differentiableAt_inhomogeneous hC' ⟨p, v⟩).hasFDerivAt (h2 q)
      (by rw [zero_smul, zero_smul]; rfl)
  have h5 := h4.unique ((h3.add (hasDerivAt_smul_zero h1)).congr_of_eventuallyEq
    (.of_forall fun s => ?_))
  · have h6 : H 0 = (2 : ℝ) • τ q p v := by
      simp only [H, zero_smul, (hC.zero p).1, (hτf q).2, smul_smul, mul_neg, Complex.I_mul_I]
      module
    exact (congrArg (dbar z p v + ·) (h5.trans (congrArg (_ + ·) h6))).trans (add_assoc _ _ _).symm
  · have h6 (w w') : b p (τ q p w + Complex.I • τ q p w') = 0 := by
      rw [map_add, h.map_smul, hbτ, hbτ, map_zero, add_zero]
    change mapForm (fun q => J' (l q)) (fun q => j (l q)) a b F τ (s • q) (⟨p, v⟩, s • z p) =
      mapForm J' j a b F 0 (s • l q) (⟨p, v⟩, s • z p) + s • H s
    have h7 (A : E →L[ℝ] E) (B : (Fin n → ℂ) →L[ℝ] E)
        (j : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        (G : EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (f g : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) :
        pullbackForm (a p) (b p) B A j G (f - g) v = pullbackForm (a p) (b p) B A j G (0 - g) v +
          (f v + Complex.I • f (j v) - a p (b p (f v + Complex.I • f (j v)))) := by
      simp only [pullbackForm, add_apply, sub_apply, ContinuousLinearMap.comp_apply, smul_apply,
        map_add, map_sub, smul_sub, zero_apply, ContinuousLinearMap.id_apply, smul_zero, map_zero]
      abel
    have h8 := _root_.map_smul l s q
    refine (h7 _ _ _ _ _ _).trans (congrArg₂ (· + ·) (by rw [← h8]; rfl) ?_)
    simp only [h8, hτ, Pi.smul_apply, smul_apply, H]
    rw [smul_comm Complex.I s, ← smul_add, _root_.map_smul, h6, smul_zero, map_zero, sub_zero]

end BareCurves
