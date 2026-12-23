import Canon.Lemmas.ComplementaryLemmas.GeometricBimodule.DualBasis
import Canon.Lemmas.Khovanov.ArcAlgebra.Sweet

/-!
# Geometric bimodules are projective as left modules

The bimodule of a code has a dual basis as a left module: the mirror images of the generators of the
right module of its reflection.  So every geometric bimodule has one.
-/

open CategoryTheory TangleB KhovanovArc
open Published.Links.ArcAlgebra (arcEquiv arcEquiv_mul mem_arcRingGrading_iff)

noncomputable section

namespace ComplementaryLemmas.GeometricBimodule

variable {m n : ℕ} {D₀ : PD (2 * m) (2 * n)} {s₀ : D₀.State} {D : PD (2 * n) (2 * m)} {s : D.State}
  {e : Point D ≃ Point D₀}

/-- The coefficients of a homogeneous element are homogeneous. -/
theorem degree_of_leftSection_ne_zero (h : IsMirror D₀ s₀ D s e) {j : ℤ} {v : Generator D s → ℤ}
    (hv : ∀ w, v w ≠ 0 → w.degree = j) (i : MiddleIndex D₀ s₀)
    {q : Generator (vertical m) (verticalState m)} (hq : leftSection h v i q ≠ 0) :
    q.degree = j - ((middleGenerator D₀ s₀ i).degree + n - m) := by
  have hq' : Function.extend (splitRight D₀ s₀) (v ∘ h.gen.symm) 0
      (i, (isMirror_vertical m).gen q) ≠ 0 := hq
  obtain ⟨w, hw⟩ : (i, (isMirror_vertical m).gen q) ∈ Set.range (splitRight D₀ s₀) := by
    by_contra hn
    exact hq' (Function.extend_apply' _ _ _ hn)
  rw [← hw, (splitRight_injective D₀ s₀).extend_apply] at hq'
  have h1 := hv _ hq'
  have h2 := h.degree_gen (h.gen.symm w)
  rw [Equiv.apply_symm_apply] at h2
  have h3 := (isMirror_vertical m).degree_gen q
  have h4 := degree_of_rightCoeff_ne_zero D₀ s₀ (v := middleGenerator D₀ s₀ i)
    (h := (isMirror_vertical m).gen q) (w := w)
    (by rw [rightCoeff_middleGenerator, if_pos hw]; exact one_ne_zero)
  omega

/-- The dual basis of the bimodule of a code. -/
def codeDualBasis (h : IsMirror D₀ s₀ D s e) : DualBasis (codeBimodule D s) where
  ι := MiddleIndex D₀ s₀
  fintype := inferInstance
  degree i := (middleGenerator D₀ s₀ i).degree + n - m
  elt i := (Pi.single (middleGenerator D₀ s₀ i) 1 : Generator D₀ s₀ → ℤ) ∘ h.gen
  coeff i := (AddMonoidHom.mk' (fun v : Generator D s → ℤ => arcEquiv m (leftSection h v i))
    fun v w => (congrArg (arcEquiv m) (congrFun (leftSection_add h v w) i)).trans
      (map_add _ _ _)).toIntLinearMap
  elt_mem i w hw := by
    have h1 : h.gen w = middleGenerator D₀ s₀ i := by
      by_contra hn
      exact hw (Pi.single_eq_of_ne hn 1)
    have h2 := h.degree_gen w
    rw [h1] at h2
    omega
  coeff_mem i j v hv := (mem_arcRingGrading_iff _ _).2 fun q hq =>
    degree_of_leftSection_ne_zero h hv i hq
  coeff_act i x v := by
    obtain ⟨x, rfl⟩ := (arcEquiv m).surjective x
    refine (congrArg (fun x => arcEquiv m (leftSection h (leftMul D s x v) i))
      ((arcEquiv m).symm_apply_apply x)).trans ?_
    exact (congrArg (arcEquiv m) (leftSection_leftMul h x v i)).trans (arcEquiv_mul x _)
  sum_eq v := by
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (sum_leftSection h v)
    exact congrArg (fun x => leftMul D s x _) ((arcEquiv m).symm_apply_apply _)

/-- Every geometric bimodule has a dual basis. -/
theorem nonempty_dualBasis {M : Khovanov.ArcBimodule m n} (hM : M.IsGeometric) :
    Nonempty (DualBasis M) :=
  isGeometric_induction (P := fun M => Nonempty (DualBasis M)) (fun e ⟨b⟩ => ⟨b.ofIso e⟩)
    ⟨DualBasis.zero⟩ (fun ⟨b⟩ ⟨c⟩ => ⟨b.prod c⟩) (fun T s => by
      obtain ⟨κ, h⟩ := exists_isCode T
      let s₀ : (crossinglessCode κ T.numCircles).State := fun k => k.elim0
      exact ⟨((codeDualBasis (isMirror_reflect _ s₀).symm).ofIso (flatIso h)).shift s⟩) hM

/-- **A geometric bimodule is projective as a graded left module.** -/
theorem projective_toModule {M : Khovanov.ArcBimodule m n} (hM : M.IsGeometric)
    (h : Module.Finite ℤ M.carrier) : Projective (toModule M h) :=
  (nonempty_dualBasis hM).some.projective h

end ComplementaryLemmas.GeometricBimodule
