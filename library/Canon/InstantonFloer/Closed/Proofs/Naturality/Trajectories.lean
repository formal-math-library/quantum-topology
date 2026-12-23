/-
Critical points, trajectories and admissibility along a diffeomorphism of framed manifolds.
-/
import Canon.InstantonFloer.Closed.Proofs.Naturality.Family

/-!
# Naturality under diffeomorphisms: critical points and trajectories

Along a diffeomorphism carrying the frames, critical points, Hessians, trajectories and their
linearisations correspond, and with them smallness, genericity and admissibility.

* `Carries.formPull_mem_criticalSet_iff`, `Carries.isFlowLine_pull_iff`,
  `Carries.isRegular_pull_iff`: the three notions.
* `Carries.isAdmissible_pull_iff`, `Carries.isGeneric_pull_iff`, `Carries.isSmall_pull_iff`.
-/

open scoped Manifold ContDiff Quaternion
open Set MeasureTheory

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) N}
  (f : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ N)

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition with the inverse undoes composition, on the target. -/
theorem formPull_symm' (A : Form N) : formPull f.symm (formPull f A) = A := by
  funext a y; simp [formPull]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Composition of paths of pairs is a bijection. -/
theorem pathPull_bijective : Function.Bijective (pathPull f : PairPath N → PairPath M) := by
  refine ⟨Function.LeftInverse.injective (g := pathPull f.symm) fun u => ?_,
    fun u => ⟨_, pathPull_symm f u⟩⟩
  exact pathPull_symm f.symm u

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Derivatives in time commute with composition. -/
theorem timeDeriv_pathPull (u : PairPath N) : timeDeriv (pathPull f u) = pathPull f (timeDeriv u) :=
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- Iterated derivatives in time commute with composition. -/
theorem timeDeriv_iterate_pathPull (j : ℕ) (u : PairPath N) :
    timeDeriv^[j] (pathPull f u) = pathPull f (timeDeriv^[j] u) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      timeDeriv_pathPull]

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ N] in
/-- A function of time and place is smooth exactly when its composite is. -/
theorem contMDiff_comp_snd_iff {φ : ℝ × N → ℍ[ℝ]} :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun p : ℝ × M => φ (p.1, f p.2)) ↔
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ φ := by
  refine ⟨fun h => ?_, fun h => h.comp (contMDiff_fst.prodMk (f.contMDiff.comp contMDiff_snd))⟩
  simpa [Function.comp_def] using
    h.comp (contMDiff_fst.prodMk (f.symm.contMDiff.comp (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := 𝓡 3))))

variable {f} {e : OrientedFrame o} {e' : OrientedFrame o'}

namespace Carries

/-- Bounds on derivatives in time and along the frames correspond. -/
theorem iteratedDeriv_timeDeriv_pull (hf : Carries f e e') (j : ℕ) (w : List (Fin 3))
    (u : PairPath N) (t : ℝ) (x : M) :
    e.iteratedDeriv w (timeDeriv^[j] (pathPull f u) t).1 x =
        e'.iteratedDeriv w (timeDeriv^[j] u t).1 (f x) ∧
      ∀ a, e.iteratedDeriv w ((timeDeriv^[j] (pathPull f u) t).2 a) x =
        e'.iteratedDeriv w ((timeDeriv^[j] u t).2 a) (f x) := by
  rw [timeDeriv_iterate_pathPull]
  exact ⟨congrFun (hf.iteratedDeriv_comp w _) x, fun a => congrFun (hf.iteratedDeriv_comp w _) x⟩

/-- Exponential smallness corresponds. -/
theorem isExpSmall_pull_iff (hf : Carries f e e') (S : Set ℝ) (u : PairPath N) :
    IsExpSmall e S (pathPull f u) ↔ IsExpSmall e' S u := by
  refine exists_congr fun δ => and_congr_right fun _ => forall₂_congr fun j w => exists_congr
    fun C => forall₂_congr fun t _ => ⟨fun h y => ?_, fun h x => ?_⟩
  · obtain ⟨h1, h2⟩ := hf.iteratedDeriv_timeDeriv_pull j w u t (f.symm y)
    simpa [h1, h2] using h (f.symm y)
  · obtain ⟨h1, h2⟩ := hf.iteratedDeriv_timeDeriv_pull j w u t x
    simpa [h1, h2] using h (f x)

/-- Decaying sections correspond. -/
theorem pathPull_mem_sections_iff (hf : Carries f e e') (u : PairPath N) :
    pathPull f u ∈ sections e ↔ u ∈ sections e' := by
  refine and_congr ?_ (and_congr (forall_congr' fun a => ?_)
    (and_congr (forall_congr' fun t => ?_) (hf.isExpSmall_pull_iff univ u)))
  · exact contMDiff_comp_snd_iff f (φ := fun q => (u q.1).1 q.2)
  · exact contMDiff_comp_snd_iff f (φ := fun q => (u q.1).2 a q.2)
  · exact ⟨fun h y => by simpa [pathPull, pairPull, formPull] using h (f.symm y),
      fun h x => h (f x)⟩

variable [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
  {P' : PerturbationFamily e'} (π : P'.Element)

/-- The vector fields correspond. -/
theorem vectorField_pull (hf : Carries f e e') (A : Form N) :
    vectorField (hf.familyPull P') (hf.elementPull π) (formPull f A) =
      formPull f (vectorField P' π A) := by
  rw [vectorField, hf.starCurvature_pull, hf.gradient_pull]
  rfl

/-- **Critical points correspond.** -/
theorem formPull_mem_criticalSet_iff (hf : Carries f e e') (A : Form N) :
    formPull f A ∈ criticalSet (hf.familyPull P') (hf.elementPull π) ↔
      A ∈ criticalSet P' π := by
  refine and_congr (isConnection_formPull_iff f) ?_
  rw [hf.vectorField_pull]
  exact ⟨fun h => (formPull_bijective f).1 h, fun h => by rw [h]; rfl⟩

/-- The Hessians correspond. -/
theorem hessian_pull (hf : Carries f e e') (A : Form N) (u : Pair N) :
    hessian (hf.familyPull P') (hf.elementPull π) (formPull f A) (pairPull f u) =
      pairPull f (hessian P' π A u) := by
  rw [InstantonFloer.Closed.hessian, hf.extendedHessian_pull,
    show (pairPull f u).2 = formPull f u.2 from rfl, hf.gradientDeriv_pull]
  rfl

/-- Non-degeneracy corresponds. -/
theorem isNondegenerate_pull_iff (hf : Carries f e e') (A : Form N) :
    IsNondegenerate (hf.familyPull P') (hf.elementPull π) (formPull f A) ↔
      IsNondegenerate P' π A := by
  constructor
  · intro h u hu hk
    obtain ⟨h1, h2⟩ := h (pairPull f u) ((isSmoothPair_pairPull_iff f).2 hu)
      (by rw [hf.hessian_pull, hk]; rfl)
    refine ⟨(formPull_bijective f).1 (h1.trans rfl), (formPull_bijective f).1 ?_⟩
    rw [← hf.covDeriv_pull]
    exact h2.trans rfl
  · intro h u hu hk
    obtain ⟨v, rfl⟩ : ∃ v, pairPull f v = u := ⟨_, pairPull_symm f u⟩
    rw [hf.hessian_pull] at hk
    have hk' : hessian P' π A v = 0 := by
      exact (pairPull_symm f.symm _).symm.trans
        ((congrArg (pairPull f.symm) hk).trans rfl)
    obtain ⟨h1, h2⟩ := h v ((isSmoothPair_pairPull_iff f).1 hu) hk'
    refine ⟨congrArg (formPull f) h1, ?_⟩
    show covDeriv e (formPull f A) (v.1 ∘ f) = 0
    rw [hf.covDeriv_pull, h2]
    rfl

/-- Linearised operators correspond. -/
theorem linearizedOperator_pull (hf : Carries f e e') (A : ℝ → Form N) (u : PairPath N) :
    linearizedOperator (hf.familyPull P') (hf.elementPull π) (fun t => formPull f (A t))
        (pathPull f u) =
      pathPull f (linearizedOperator P' π A u) := by
  funext t
  simp only [linearizedOperator, timeDeriv_pathPull, pathPull, hf.hessian_pull]
  rfl

/-- **Trajectories correspond.** -/
theorem isFlowLine_pull_iff (hf : Carries f e e') (α β : Form N) (A : ℝ → Form N) :
    IsFlowLine (hf.familyPull P') (hf.elementPull π) (formPull f α) (formPull f β)
        (fun t => formPull f (A t)) ↔
      IsFlowLine P' π α β A := by
  refine and_congr (forall_congr' fun t => isConnection_formPull_iff f)
    (and_congr (forall_congr' fun a => contMDiff_comp_snd_iff f (φ := fun q => A q.1 a q.2))
      (and_congr (forall_congr' fun t => forall_congr' fun a => ?_)
        (and_congr (hf.isExpSmall_pull_iff _ fun t => (0, A t - α))
          (hf.isExpSmall_pull_iff _ fun t => (0, A t - β)))))
  rw [hf.vectorField_pull]
  exact ⟨fun h y => by simpa [formPull] using h (f.symm y), fun h x => h (f x)⟩

/-- **Regularity of trajectories corresponds.** -/
theorem isRegular_pull_iff (hf : Carries f e e') (A : ℝ → Form N) :
    InstantonFloer.Closed.IsRegular (hf.familyPull P') (hf.elementPull π)
        (fun t => formPull f (A t)) ↔
      InstantonFloer.Closed.IsRegular P' π A := by
  constructor
  · intro h w hw
    obtain ⟨u, hu, hu'⟩ := h _ ((hf.pathPull_mem_sections_iff w).2 hw)
    obtain ⟨v, rfl⟩ := (pathPull_bijective f).2 u
    refine ⟨v, (hf.pathPull_mem_sections_iff v).1 hu, fun t => (formPull_bijective f).1 ?_⟩
    have := hu' t
    rwa [hf.linearizedOperator_pull] at this
  · intro h w hw
    obtain ⟨w, rfl⟩ := (pathPull_bijective f).2 w
    obtain ⟨v, hv, hv'⟩ := h w ((hf.pathPull_mem_sections_iff w).1 hw)
    refine ⟨_, (hf.pathPull_mem_sections_iff v).2 hv, fun t => ?_⟩
    rw [hf.linearizedOperator_pull]
    exact congrArg (formPull f) (hv' t)

/-- The trivial connection stands for itself, so the three conditions on reducibles correspond. -/
theorem hasOnlyTrivialReducible_pull_iff (hf : Carries f e e') :
    HasOnlyTrivialReducible (hf.familyPull P') (hf.elementPull π) ↔
      HasOnlyTrivialReducible P' π := by
  refine and_congr (hf.formPull_mem_criticalSet_iff π 0)
    (and_congr (hf.isNondegenerate_pull_iff π 0) ⟨fun h A hA hi => ?_, fun h A hA hi => ?_⟩)
  · obtain ⟨g, hg, he⟩ := h (formPull f A) ((hf.formPull_mem_criticalSet_iff π A).2 hA)
      (mt (hf.isIrreducible_pull_iff A).1 hi)
    have hg' : (g ∘ f.symm) ∘ f = g := by funext x; simp
    refine ⟨g ∘ f.symm, (mem_gaugeGroup_comp_iff f).1 (by rwa [hg']),
      (formPull_bijective f).1 (he.trans ?_)⟩
    rw [← hf.gaugeTransform_pull, hg']
    rfl
  · obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
    obtain ⟨g, hg, he⟩ := h A ((hf.formPull_mem_criticalSet_iff π A).1 hA)
      (mt (hf.isIrreducible_pull_iff A).2 hi)
    exact ⟨g ∘ f, (mem_gaugeGroup_comp_iff f).2 hg, (congrArg (formPull f) he).trans
      (hf.gaugeTransform_pull g 0).symm⟩

/-- Smallness corresponds. -/
theorem isSmall_pull_iff (hf : Carries f e e') :
    IsSmall (hf.familyPull P') (hf.elementPull π) ↔ IsSmall P' π := by
  refine exists_congr fun r => and_congr_right fun _ => ⟨fun h π' hn => ?_, fun h π' hn => ?_⟩
  · exact (hf.hasOnlyTrivialReducible_pull_iff π').1 (h (hf.elementPull π') hn)
  · obtain ⟨π', rfl⟩ := hf.elementPull_surjective P' π'
    exact (hf.hasOnlyTrivialReducible_pull_iff π').2 (h π' hn)

/-- Transversality of the trajectories with ends in a set corresponds. -/
theorem hasRegularTrajectories_pull_iff (hf : Carries f e e') (S : Set (Form N)) :
    HasRegularTrajectories (hf.familyPull P') (hf.elementPull π) (formPull f '' S) ↔
      HasRegularTrajectories P' π S := by
  constructor
  · intro h α hα β hβ A hA
    exact (hf.isRegular_pull_iff π A).1 (h _ (mem_image_of_mem _ hα) _ (mem_image_of_mem _ hβ) _
      ((hf.isFlowLine_pull_iff π α β A).2 hA))
  · rintro h _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩ A hA
    obtain ⟨A, rfl⟩ : ∃ B : ℝ → Form N, (fun t => formPull f (B t)) = A :=
      ⟨fun t => formPull f.symm (A t), funext fun t => formPull_symm f (A t)⟩
    exact (hf.isRegular_pull_iff π A).2 (h α hα β hβ A ((hf.isFlowLine_pull_iff π α β A).1 hA))

/-- The critical set is the image of that on the target. -/
theorem criticalSet_pull (hf : Carries f e e') :
    criticalSet (hf.familyPull P') (hf.elementPull π) = formPull f '' criticalSet P' π := by
  ext A
  obtain ⟨A, rfl⟩ := (formPull_bijective f).2 A
  rw [hf.formPull_mem_criticalSet_iff, (formPull_bijective f).1.mem_set_image]

/-- **Genericity corresponds.** -/
theorem isGeneric_pull_iff (hf : Carries f e e') :
    IsGeneric (hf.familyPull P') (hf.elementPull π) ↔ IsGeneric P' π := by
  refine and_congr ?_ ?_
  · simp only [hf.criticalSet_pull, forall_mem_image, hf.isNondegenerate_pull_iff]
  · rw [hf.criticalSet_pull]
    exact hf.hasRegularTrajectories_pull_iff π _

/-- **Admissibility corresponds.** -/
theorem isAdmissible_pull_iff (hf : Carries f e e') :
    IsAdmissible (hf.familyPull P') (hf.elementPull π) ↔ IsAdmissible P' π :=
  and_congr (hf.isSmall_pull_iff π) (hf.isGeneric_pull_iff π)

end Carries

end FarTopology.InstantonClosed
