/-
The operators and signs of the complex along a diffeomorphism of framed manifolds.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Trajectories
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Natural.BorderEquiv
import Canon.InstantonFloer.Closed.Complex

/-!
# Naturality under diffeomorphisms: orientations and signs

Composition with a diffeomorphism which carries the frames is a linear equivalence of paths of
pairs under which orientation sections, evaluations, complex structures, operators and hence
framings and signs of trajectories correspond.

* `Carries.borderEquiv`: the equivalence.
* `Carries.isFraming_endOperator_pull`: framings of the operators of critical points.
* `Carries.isTrajectorySign_pull_iff`: the signs of trajectories.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory
open SingularInstanton (Border TransportSign)

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The complex structures correspond. -/
theorem pairI_pairPull (u : Pair N) : pairI (pairPull f u) = pairPull f (pairI u) := by
  refine Prod.ext rfl (funext fun a => funext fun x => ?_)
  fin_cases a <;> rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The deformed operators of corresponding operators correspond. -/
theorem deformedOperator_pairPull {L : Pair N → Pair N} {L' : Pair M → Pair M}
    (h : ∀ u, L' (pairPull f u) = pairPull f (L u)) (s : ℝ) (u : Pair N) :
    deformedOperator L' s (pairPull f u) = pairPull f (deformedOperator L s u) := by
  simp only [deformedOperator, pairI_pairPull, h]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- The operators of corresponding paths of operators correspond. -/
theorem pathOperator_pathPull {L : ℝ → Pair N → Pair N} {L' : ℝ → Pair M → Pair M}
    (h : ∀ t u, L' t (pairPull f u) = pairPull f (L t u)) (s : ℝ → ℝ) (u : PairPath N) :
    pathOperator L' s (pathPull f u) = pathPull f (pathOperator L s u) := by
  funext t
  simp only [pathOperator, timeDeriv_pathPull, pathPull, deformedOperator_pairPull f (h t)]
  rfl

/-- Composition with the diffeomorphism as a linear equivalence of paths of pairs. -/
def pathPullEquiv : PairPath N ≃ₗ[ℝ] PairPath M where
  toFun := pathPull f
  invFun := pathPull f.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv u := pathPull_symm f.symm u
  right_inv u := pathPull_symm f u

variable {f} {e : OrientedFrame o} {e' : OrientedFrame o'}

namespace Carries

/-- Orientation sections correspond. -/
theorem pathPull_mem_orientationSections_iff (hf : Carries f e e') (u : PairPath N) :
    pathPull f u ∈ orientationSections e ↔ u ∈ orientationSections e' := by
  refine and_congr ?_ (and_congr (forall_congr' fun a => ?_) (and_congr (forall_congr' fun t => ?_)
    (and_congr (hf.isExpSmall_pull_iff _ u) ?_)))
  · exact contMDiff_comp_snd_iff f (φ := fun q => (u q.1).1 q.2)
  · exact contMDiff_comp_snd_iff f (φ := fun q => (u q.1).2 a q.2)
  · exact ⟨fun h y => by simpa [pathPull, pairPull, formPull] using h (f.symm y),
      fun h x => h (f x)⟩
  · refine forall₂_congr fun η _ => forall₂_congr fun j w => exists_congr fun C =>
      forall₂_congr fun t _ => ⟨fun h y => ?_, fun h x => ?_⟩
    · obtain ⟨h1, h2⟩ := hf.iteratedDeriv_timeDeriv_pull j w u t (f.symm y)
      simpa [h1, h2] using h (f.symm y)
    · obtain ⟨h1, h2⟩ := hf.iteratedDeriv_timeDeriv_pull j w u t x
      simpa [h1, h2] using h (f x)

/-- The change of sections of the diffeomorphism. -/
def borderEquiv (hf : Carries f e e') :
    BorderEquiv (orientationSections e') (orientationSections e') (evalForms N)
      (orientationSections e) (orientationSections e) (evalForms M) where
  unknown := pathPullEquiv f
  rhs := pathPullEquiv f
  mem_unknown := hf.pathPull_mem_orientationSections_iff
  mem_rhs := hf.pathPull_mem_orientationSections_iff
  mem_form q := by
    refine ⟨?_, ?_⟩
    · rintro ⟨p, w, hq⟩
      refine ⟨(p.1, f p.2), w, funext fun u => ?_⟩
      exact (congrArg q ((pathPullEquiv f).symm_apply_apply u)).symm.trans
        (congrFun hq (pathPullEquiv f u))
    · rintro ⟨p, w, rfl⟩
      exact ⟨(p.1, f.symm p.2), w, funext fun u => rfl⟩

/-- A pushed border determines the border. -/
theorem push_bijective (hf : Carries f e e') : Function.Bijective hf.borderEquiv.push := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun b => ⟨b.m, b.n,
    fun j => (pathPullEquiv f).symm (b.ψ j), fun u => b.Q (pathPullEquiv f u), b.M⟩, ?_, ?_⟩
  all_goals
    rintro ⟨m, n, ψ, Q, A⟩
    simp [BorderEquiv.push, borderEquiv, Border.ψ, Border.Q, Border.M, Border.m, Border.n]
    rfl

/-- Pushed borders transported by corresponding maps. -/
theorem transport_push (hf : Carries f e e') {k l : PairPath N → PairPath N}
    {k' l' : PairPath M → PairPath M} (hk : ∀ u, k' (pathPull f u) = pathPull f (k u))
    (hl : ∀ u, l' (pathPull f u) = pathPull f (l u)) (b : Border (PairPath N) (PairPath N)) :
    (hf.borderEquiv.push b).transport k' l' = hf.borderEquiv.push (b.transport k l) := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  have hl' : ∀ u, pathPull f.symm (l' u) = l (pathPull f.symm u) := fun u => by
    obtain ⟨v, rfl⟩ := (pathPull_bijective f).2 u
    rw [hl]
    exact (pathPull_symm f.symm _).trans (congrArg l (pathPull_symm f.symm v)).symm
  simp only [BorderEquiv.push, Border.transport, borderEquiv, Border.ψ, Border.Q, Border.M,
    Border.m, Border.n]
  congr 4
  · exact funext fun j => hk (ψ j)
  · exact funext fun u => congrArg Q (hl' u)

/-- Pushed borders joined. -/
theorem append_push (hf : Carries f e e') (b c : Border (PairPath N) (PairPath N)) :
    (hf.borderEquiv.push b).append (hf.borderEquiv.push c) =
      hf.borderEquiv.push (b.append c) := by
  obtain ⟨m, n, ψ, Q, A⟩ := b
  obtain ⟨m', n', ψ', Q', A'⟩ := c
  simp only [BorderEquiv.push, Border.append, Border.ψ, Border.Q, Border.M, Border.m, Border.n]
  congr 4
  exact funext fun j => Fin.addCases (fun i => by simp) (fun i => by simp) j

/-- Complex framings correspond. -/
theorem isComplexFraming_push_iff (hf : Carries f e e') {D : PairPath N → PairPath N}
    {D' : PairPath M → PairPath M} (hD : ∀ u, D' (pathPull f u) = pathPull f (D u))
    (b : Border (PairPath N) (PairPath N)) :
    (hf.borderEquiv.push b).IsComplexFraming D' (fun u t => pairI (u t)) (fun u t => pairI (u t))
        (orientationSections e) (orientationSections e) (evalForms M) ↔
      b.IsComplexFraming D (fun u t => pairI (u t)) (fun u t => pairI (u t))
        (orientationSections e') (orientationSections e') (evalForms N) := by
  have hI : ∀ v : PairPath N, (fun t => pairI (pathPull f v t)) =
      pathPull f fun t => pairI (v t) := fun v => funext fun t => pairI_pairPull f (v t)
  have hb := hf.borderEquiv.isFraming_push_iff (D := D) (D' := D') hD
  have key : ∀ k l (ψ : Fin k → PairPath N) (Q : PairPath N → Fin l → ℂ) A,
      hf.borderEquiv.push (Border.ofComplex (fun u t => pairI (u t)) k l ψ Q A) =
        Border.ofComplex (fun u t => pairI (u t)) k l (fun j => pathPull f (ψ j))
          (fun u => Q (pathPull f.symm u)) A := by
    intro k l ψ Q A
    simp only [BorderEquiv.push, Border.ofComplex, borderEquiv, Border.ψ, Border.Q, Border.M,
      Border.m, Border.n]
    congr 4
    funext j
    split
    · rfl
    · exact (hI _).symm
  constructor
  · rintro ⟨k, l, ψ, Q, A, hbe, hQ, hfr⟩
    refine ⟨k, l, fun j => pathPull f.symm (ψ j), fun u => Q (pathPull f u), A, ?_, fun u hu i => ?_,
      (hb b).1 hfr⟩
    · refine hf.push_bijective.1 (hbe.trans ?_)
      rw [key]
      simp [pathPull_symm]
    · simp only [← hI]
      exact hQ _ ((hf.pathPull_mem_orientationSections_iff u).2 hu) i
  · rintro ⟨k, l, ψ, Q, A, rfl, hQ, hfr⟩
    refine ⟨k, l, _, _, A, key k l ψ Q A, fun u hu i => ?_, (hb _).2 hfr⟩
    obtain ⟨v, rfl⟩ := (pathPull_bijective f).2 u
    have hs : ∀ v : PairPath N, pathPull f.symm (pathPull f v) = v := fun v => pathPull_symm f.symm v
    simp only [hI, hs]
    exact hQ v ((hf.pathPull_mem_orientationSections_iff v).1 hu) i

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {P' : PerturbationFamily e'} (π : P'.Element)

/-- **Framings of the operators of critical points correspond.** -/
theorem isFraming_endOperator_pull (hf : Carries f e e') (α : Form N)
    (b : Border (PairPath N) (PairPath N)) :
    (hf.borderEquiv.push b).IsFraming
        (endOperator (hf.familyPull P') (hf.elementPull π) (formPull f α))
        (orientationSections e) (orientationSections e) (evalForms M) ↔
      b.IsFraming (endOperator P' π α) (orientationSections e') (orientationSections e')
        (evalForms N) :=
  hf.borderEquiv.isFraming_push_iff
    (fun u => pathOperator_pathPull f (fun _ v => hf.hessian_pull π α v) _ u) b

/-- The auxiliary borders of corresponding paths correspond. -/
theorem isAuxiliaryPair_push_iff (hf : Carries f e e') (bA c : Border (PairPath N) (PairPath N))
    (A : ℝ → Form N) :
    IsAuxiliaryPair (hf.familyPull P') (hf.elementPull π) (hf.borderEquiv.push bA)
        (hf.borderEquiv.push c) (fun t => formPull f (A t)) ↔
      IsAuxiliaryPair P' π bA c A := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · exact hf.borderEquiv.isFraming_push_iff (hf.linearizedOperator_pull π A) bA
  · have hv : pathPull f.symm (velocity fun t => formPull f (A t)) = velocity A :=
      (congrArg (pathPull f.symm) (show velocity (fun t => formPull f (A t)) =
        pathPull f (velocity A) from rfl)).trans (pathPull_symm f.symm _)
    simp only [IsPositiveOn]
    show (∀ i, 0 < bA.Q (pathPull f.symm (velocity fun t => formPull f (A t))) i) ↔ _
    rw [hv]
  · exact hf.isComplexFraming_push_iff
      (fun u => pathOperator_pathPull f (fun t v => hf.hessian_pull π (A t) v) _ u) c

/-- The gluing relations of corresponding paths correspond. -/
theorem gluesWithSign_push_iff (hf : Carries f e e')
    (bA c fα fβ : Border (PairPath N) (PairPath N)) (A : ℝ → Form N) (σ : ℤ) :
    GluesWithSign (hf.familyPull P') (hf.elementPull π) (hf.borderEquiv.push bA)
        (hf.borderEquiv.push c) (hf.borderEquiv.push fα) (hf.borderEquiv.push fβ)
        (fun t => formPull f (A t)) σ ↔
      GluesWithSign P' π bA c fα fβ A σ := by
  refine exists_congr fun T₀ => forall₂_congr fun T _ => ?_
  have hop : ∀ (r : ℝ) (u : PairPath N),
      pathOperator (fun t => hessian (hf.familyPull P') (hf.elementPull π)
          (formPull f (A (switchTime T r t))))
        (fun t => Real.smoothTransition (-switchTime (-T) r t)) (pathPull f u) =
      pathPull f (pathOperator (fun t => hessian P' π (A (switchTime T r t)))
        (fun t => Real.smoothTransition (-switchTime (-T) r t)) u) := fun r u =>
    pathOperator_pathPull f (fun t v => hf.hessian_pull π (A (switchTime T r t)) v) _ u
  have hs : ∀ (k : ℝ) (u : PairPath N), shift k (pathPull f u) = pathPull f (shift k u) :=
    fun _ _ => rfl
  rw [hf.transport_push (hs T) (hs (-T)), hf.transport_push (hs (-T)) (hs T),
    hf.transport_push (hs (-T)) (hs T), hf.transport_push (hs T) (hs (-T)), hf.append_push,
    hf.append_push]
  constructor
  · intro h
    obtain ⟨-, F, hF⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
    set C := hf.borderEquiv
    let Cs : BorderEquiv (orientationSections e) (orientationSections e) (evalForms M)
        (orientationSections e') (orientationSections e') (evalForms N) :=
      { unknown := C.unknown.symm
        rhs := C.rhs.symm
        mem_unknown := fun u => by rw [← C.mem_unknown, LinearEquiv.apply_symm_apply]
        mem_rhs := fun u => by rw [← C.mem_rhs, LinearEquiv.apply_symm_apply]
        mem_form := fun q => by
          simpa using (C.mem_form fun u => q (C.unknown u)).symm }
    have hback : ∀ b, Cs.push (C.push b) = b := fun b => by
      obtain ⟨m, n, ψ, Q, R⟩ := b
      simp [Cs, BorderEquiv.push, Border.ψ, Border.Q, Border.M, Border.m, Border.n]
      rfl
    rw [← hback ((bA.transport (shift T) (shift (-T))).append
      (fα.transport (shift (-T)) (shift T))), ← hback ((c.transport (shift (-T)) (shift T)).append
      (fβ.transport (shift T) (shift (-T))))]
    refine Cs.transportSign_push (fun w hw w' hw' => ?_) ?_ (fun r u => ?_) h
    · rw [← hF] at hw hw' ⊢
      exact F.sub_mem hw hw'
    · rw [← hF]
      exact F.zero_mem
    · show _ = (pathPullEquiv f).symm _
      refine ((LinearEquiv.symm_apply_eq _).2 ?_).symm
      show _ = pathPull f _
      rw [← hop]
      congr 1
      exact ((pathPullEquiv f).apply_symm_apply u).symm
  · intro h
    obtain ⟨-, F, hF⟩ := h.1 0 ⟨le_rfl, zero_le_one⟩
    refine hf.borderEquiv.transportSign_push (fun w hw w' hw' => ?_) ?_ hop h
    · rw [← hF] at hw hw' ⊢
      exact F.sub_mem hw hw'
    · rw [← hF]
      exact F.zero_mem

/-- **Signs of trajectories correspond.** -/
theorem isTrajectorySign_pull_iff (hf : Carries f e e')
    (fα fβ : Border (PairPath N) (PairPath N)) (A : ℝ → Form N) (σ : ℤ) :
    IsTrajectorySign (hf.familyPull P') (hf.elementPull π) (hf.borderEquiv.push fα)
        (hf.borderEquiv.push fβ) (fun t => formPull f (A t)) σ ↔
      IsTrajectorySign P' π fα fβ A σ := by
  refine and_congr Iff.rfl (and_congr ⟨?_, ?_⟩ ⟨fun h bA c hp τ hτ hg => ?_, fun h bA c hp τ hτ hg => ?_⟩)
  · rintro ⟨bA, c, hp, hg⟩
    obtain ⟨bA, rfl⟩ := hf.push_bijective.2 bA
    obtain ⟨c, rfl⟩ := hf.push_bijective.2 c
    exact ⟨bA, c, (hf.isAuxiliaryPair_push_iff π bA c A).1 hp,
      (hf.gluesWithSign_push_iff π bA c fα fβ A σ).1 hg⟩
  · rintro ⟨bA, c, hp, hg⟩
    exact ⟨_, _, (hf.isAuxiliaryPair_push_iff π bA c A).2 hp,
      (hf.gluesWithSign_push_iff π bA c fα fβ A σ).2 hg⟩
  · exact h _ _ ((hf.isAuxiliaryPair_push_iff π bA c A).2 hp) τ hτ
      ((hf.gluesWithSign_push_iff π bA c fα fβ A τ).2 hg)
  · obtain ⟨bA, rfl⟩ := hf.push_bijective.2 bA
    obtain ⟨c, rfl⟩ := hf.push_bijective.2 c
    exact h bA c ((hf.isAuxiliaryPair_push_iff π bA c A).1 hp) τ hτ
      ((hf.gluesWithSign_push_iff π bA c fα fβ A τ).1 hg)

end Carries

end FarTopology.InstantonClosed
