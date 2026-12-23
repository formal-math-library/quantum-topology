/-
Hamilton's equations for the canonical symplectic form of a cotangent bundle.
-/
import Canon.Geometry.Manifold.CotangentBundle.SymplecticForm
import Canon.Lemmas.ComplementaryLemmas.Cotangent.ModelDerivative
import Canon.Lemmas.ComplementaryLemmas.Cotangent.VectorField
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hamilton's equations

The Hamiltonian vector field of a function on the cotangent bundle in coordinates, the solutions of
Hamilton's equations on the cotangent bundle of a vector space, and the conservation of energy and
of momentum.
-/

open Set Manifold Filter
open MicrolocalSheaf (ofPair toPair chartAt_cotangentModel_apply chartAt_cotangentModel_symm_apply
  continuous_ofPair continuous_toPair)
open scoped Manifold ContDiff Topology

noncomputable section

namespace ComplementaryLemmas

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The canonical symplectic form is `dξ ∧ dx`. -/
theorem cotangentSymplecticForm_apply (p : CotangentBundle I M) (u v : E × (E →L[ℝ] ℝ)) :
    (cotangentSymplecticForm I M).toFun p ![u, v] = u.2 v.1 - v.2 u.1 :=
  extDeriv_cotangentOneForm I p u v

/-- The Hamiltonian vector field is zero or satisfies its equation. -/
theorem hamiltonianVectorField_cases (F : CotangentBundle I M → ℝ) (p : CotangentBundle I M) :
    (cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) p = 0 ∨
    ∀ w, (cotangentSymplecticForm I M).toFun p
        ![(cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) p, w] =
      -mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p w := by
  unfold SymplecticForm.hamiltonianVectorField
  split_ifs with h
  · right
    intro w
    refine (h.choose_spec w).trans ?_
    exact DFunLike.congr_fun (mfderiv_neg (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f := F) (x := p)) w
  · exact Or.inl rfl

/-- **Hamilton's equations**: the Hamiltonian vector field. -/
theorem hamiltonianVectorField_cotangent {F : CotangentBundle I M → ℝ} {p : CotangentBundle I M}
    {v : E × (E →L[ℝ] ℝ)} (h : ∀ w : E × (E →L[ℝ] ℝ),
      mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p w = w.2 v.1 - v.2 w.1) :
    (cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) p = v := by
  refine hamiltonianVectorField_eq _ fun w => (cotangentSymplecticForm_apply p v w).trans ?_
  refine Eq.trans ?_ (DFunLike.congr_fun
    (mfderiv_neg (I := I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) (f := F) (x := p)) w).symm
  exact (neg_sub _ _).symm.trans (congrArg Neg.neg (h w).symm)

/-- The derivative of a function along the solutions of its own equations is zero. -/
theorem mfderiv_hamiltonianVectorField (F : CotangentBundle I M → ℝ) (p : CotangentBundle I M) :
    mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F p
      ((cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) p) = 0 := by
  rcases hamiltonianVectorField_cases F p with h | h
  · rw [h, map_zero]
  · have h1 := h ((cotangentSymplecticForm I M).hamiltonianVectorField (fun q => -F q) p)
    rw [((cotangentSymplecticForm I M).toFun p).map_eq_zero_of_eq _ (i := 0) (j := 1) rfl
      (by simp)] at h1
    exact neg_eq_zero.1 h1.symm

/-- At time `0` the flow is the identity. -/
theorem mem_hamiltonianFlow_zero_iff {F : CotangentBundle I M → ℝ} {p q : CotangentBundle I M} :
    (p, q) ∈ hamiltonianFlow I F 0 ↔ q = p := by
  constructor
  · rintro ⟨c, -, rfl, rfl⟩
    rfl
  · rintro rfl
    refine ⟨fun _ => q, fun s _ => ⟨continuousWithinAt_const, ?_⟩, rfl, rfl⟩
    have h : ∀ (f : ℝ → E × (E →L[ℝ] ℝ)) (L : ℝ →L[ℝ] E × (E →L[ℝ] ℝ)) (S : Set ℝ),
        S.Subsingleton → HasFDerivWithinAt f L S s := fun _ _ _ h => .of_subsingleton h
    exact h _ _ _ (by simp [chartAt_self_eq])

/-- **Conservation of energy.** -/
theorem eq_of_mem_hamiltonianFlow {F : CotangentBundle I M → ℝ}
    (hF : MDifferentiable (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F) {t : ℝ} {p q : CotangentBundle I M}
    (h : (p, q) ∈ hamiltonianFlow I F t) : F q = F p := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  refine eq_of_hasDerivWithinAt_zero (f := fun s => F (c s)) (fun s hs => ?_) right_mem_uIcc
  have h1 := (hF (c s)).hasMFDerivAt.comp_hasMFDerivWithinAt s (hc s hs)
  have h2 : HasFDerivWithinAt (fun s => F (c s)) (0 : ℝ →L[ℝ] ℝ) (uIcc 0 t) s := by
    refine HasFDerivWithinAt.congr_fderiv (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1) ?_
    refine ContinuousLinearMap.ext_ring ?_
    refine Eq.trans ?_ (mfderiv_hamiltonianVectorField F (c s))
    change mfderiv (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F (c s) ((1 : ℝ) • _) = _
    rw [one_smul]
  exact h2.hasDerivWithinAt

end General

section Model

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Hamilton's equations on a vector space**: a curve with `x' = ∂F/∂ξ` and `ξ' = -∂F/∂x` joins
two covectors related by the flow. -/
theorem mem_hamiltonianFlow_of_hasDerivWithinAt {F : CotangentBundle 𝓘(ℝ, E) E → ℝ} {t : ℝ}
    {z : ℝ → E × (E →L[ℝ] ℝ)} {z' : ℝ → E × (E →L[ℝ] ℝ)}
    (hz : ∀ s ∈ uIcc 0 t, HasDerivWithinAt z (z' s) (uIcc 0 t) s)
    (hF : ∀ s ∈ uIcc 0 t, ∀ w : E × (E →L[ℝ] ℝ),
      mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ) F (ofPair (z s)) w =
        w.2 (z' s).1 - (z' s).2 w.1) :
    (ofPair (z 0), ofPair (z t)) ∈ hamiltonianFlow 𝓘(ℝ, E) F t := by
  refine ⟨fun s => ofPair (z s), fun s hs => ?_, rfl, rfl⟩
  rw [hamiltonianVectorField_cotangent (hF s hs)]
  exact hasMFDerivWithinAt_cotangentModel_iff.2 (hz s hs)

/-- A curve that joins covectors related by the flow satisfies Hamilton's equations. -/
theorem exists_of_mem_hamiltonianFlow {F : CotangentBundle 𝓘(ℝ, E) E → ℝ} {t : ℝ}
    {p q : CotangentBundle 𝓘(ℝ, E) E} (h : (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E) F t) :
    ∃ z : ℝ → E × (E →L[ℝ] ℝ), ofPair (z 0) = p ∧ ofPair (z t) = q ∧ ∀ s ∈ uIcc 0 t,
      HasDerivWithinAt z ((cotangentSymplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField
        (fun q => -F q) (ofPair (z s))) (uIcc 0 t) s := by
  obtain ⟨c, hc, rfl, rfl⟩ := h
  exact ⟨fun s => toPair (c s), rfl, rfl, fun s hs =>
    hasMFDerivWithinAt_cotangentModel_iff.1 (hc s hs)⟩

/-- **Conservation of momentum.** -/
theorem apply_eq_of_mem_hamiltonianFlow {F : CotangentBundle 𝓘(ℝ, E) E → ℝ} {e : E}
    (hF : ∀ (x : E) (ξ : E →L[ℝ] ℝ) (s : ℝ), F (ofPair (x + s • e, ξ)) = F (ofPair (x, ξ))) {t : ℝ}
    {p q : CotangentBundle 𝓘(ℝ, E) E} (h : (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E) F t) :
    (toPair q).2 e = (toPair p).2 e := by
  obtain ⟨z, rfl, rfl, hz⟩ := exists_of_mem_hamiltonianFlow h
  refine eq_of_hasDerivWithinAt_zero (f := fun s => (z s).2 e) (fun s hs => ?_) right_mem_uIcc
  have h1 := (((ContinuousLinearMap.apply ℝ ℝ e).comp
    (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ))).hasFDerivAt (x := z s)).comp_hasDerivWithinAt s
    (hz s hs)
  refine h1.congr_deriv ?_
  rcases hamiltonianVectorField_cases F (ofPair (z s)) with h2 | h2
  · rw [h2]
    exact map_zero _
  · have h3 := h2 ((e, 0) : E × (E →L[ℝ] ℝ))
    rw [mfderiv_cotangentModel_eq_zero hF] at h3
    have h4 := (cotangentSymplecticForm_apply (ofPair (z s)) _
      ((e, 0) : E × (E →L[ℝ] ℝ))).symm.trans h3
    rw [zero_apply, sub_zero, neg_zero] at h4
    exact h4

/-- **The flow of a function of the momentum**: the momentum `ξ` stays, and the base point moves
with the constant velocity `v ξ`, the derivative of the function. -/
theorem mem_hamiltonianFlow_momentum_iff {f : (E →L[ℝ] ℝ) → ℝ} {v : (E →L[ℝ] ℝ) → E}
    (hf : ∀ z w : E × (E →L[ℝ] ℝ), mfderiv (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] ℝ)) 𝓘(ℝ, ℝ)
      (fun r : CotangentBundle 𝓘(ℝ, E) E => f r.2) (ofPair z) w = w.2 (v z.2))
    {t : ℝ} {p q : CotangentBundle 𝓘(ℝ, E) E} :
    (p, q) ∈ hamiltonianFlow 𝓘(ℝ, E) (fun r => f r.2) t ↔
      toPair q = ((toPair p).1 + t • v (toPair p).2, (toPair p).2) := by
  constructor
  · intro h
    obtain ⟨z, rfl, rfl, hz⟩ := exists_of_mem_hamiltonianFlow h
    have h1 : ∀ s, (cotangentSymplecticForm 𝓘(ℝ, E) E).hamiltonianVectorField
        (fun q => -f q.2) (ofPair (z s)) = (v (z s).2, (0 : E →L[ℝ] ℝ)) := fun s =>
      hamiltonianVectorField_cotangent fun w => by
        rw [hf, zero_apply, sub_zero]
    have h2 : ∀ s ∈ uIcc 0 t, HasDerivWithinAt z (v (z s).2, (0 : E →L[ℝ] ℝ)) (uIcc 0 t) s :=
      fun s hs => (hz s hs).congr_deriv (h1 s)
    have h3 : ∀ s ∈ uIcc 0 t, (z s).2 = (z 0).2 := fun s hs =>
      eq_of_hasDerivWithinAt_zero (f := fun s => (z s).2) (fun s hs =>
        (ContinuousLinearMap.snd ℝ E (E →L[ℝ] ℝ)).hasFDerivAt.comp_hasDerivWithinAt s (h2 s hs)) hs
    have h4 := eq_of_hasDerivWithinAt_zero
      (f := fun s => z s - s • ((v (z 0).2, 0) : E × (E →L[ℝ] ℝ))) (fun s hs => by
        have h5 := (h2 s hs).sub ((hasDerivWithinAt_id s (uIcc 0 t)).smul_const
          ((v (z 0).2, 0) : E × (E →L[ℝ] ℝ)))
        rwa [h3 s hs, one_smul, sub_self] at h5) right_mem_uIcc
    have h5 : z t = z 0 + t • ((v (z 0).2, 0) : E × (E →L[ℝ] ℝ)) := by
      have h6 : z t - t • ((v (z 0).2, 0) : E × (E →L[ℝ] ℝ)) = z 0 := by simpa using h4
      exact sub_eq_iff_eq_add.1 h6
    change z t = ((z 0).1 + t • v (z 0).2, (z 0).2)
    rw [h5]
    refine Prod.ext rfl ?_
    simp
  · intro h
    have h1 := mem_hamiltonianFlow_of_hasDerivWithinAt (F := fun r => f r.2) (t := t)
      (z := fun s => ((toPair p).1 + s • v (toPair p).2, (toPair p).2))
      (z' := fun _ => (v (toPair p).2, 0)) (fun s _ => ?_) fun s _ w => by
        rw [hf, zero_apply, sub_zero]
    · have h2 : q = ofPair ((toPair p).1 + t • v (toPair p).2, (toPair p).2) := by
        rw [← h]
      have h3 : p = ofPair ((toPair p).1 + (0 : ℝ) • v (toPair p).2, (toPair p).2) := by
        rw [zero_smul, add_zero]
      rw [h2]
      exact Eq.subst (motive := fun r => (r, _) ∈ _) h3.symm h1
    · exact HasDerivWithinAt.prodMk ((((hasDerivWithinAt_id s (uIcc 0 t)).smul_const
        (v (toPair p).2)).const_add _).congr_deriv (one_smul _ _)) (hasDerivWithinAt_const _ _ _)

end Model

end ComplementaryLemmas
