/-
Further terms that make the linearised equation onto for all functions.
-/
import Canon.Lemmas.BareCurves.Linear.Realisation
import Canon.Lemmas.BareCurves.MapFamily.CurveFamily
import Canon.Lemmas.BareCurves.MapFamily.Parameters
import Canon.Lemmas.BareCurves.MapFamily.Variation
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Supplement

/-!
# Terms in the complement of the tangent spaces

If the linearised equation of holomorphic maps is onto, then that of functions with values in a
trivial bundle is onto up to terms in the complement of the tangent spaces.  Finitely many such
terms suffice, and they are added to the equation with further parameters.

## Main results

* `BareCurves.IsAddition.exists_terms`: finitely many terms suffice.
* `BareCurves.IsAddition.exists_isExtension`: the equation with further parameters.
-/

open Filter Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {P Y : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {n : ℕ}
  {L : Set X} {T : X → Set E} {u : S → X} {a : S → E →L[ℝ] (Fin n → ℂ)}
  {b : S → (Fin n → ℂ) →L[ℝ] E} {F : S → (Fin n → ℂ) → X} {ρ r : ℝ}
  {J' : P × Y → S → EndoField E X}
  {j : P × Y → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}

/-- The linearised equation of the functions is onto up to terms in the complement. -/
theorem IsAddition.exists_linearTerm_add (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) (fun p => T (u p)) a b)
    (hJ : IsSheetFamily J' 0 u)
    (hC : IsCurveFamily r j (mapStructure J' a b F) (mapForm J' j a b F 0))
    (hs : IsOntoAt T J' j 0 u) {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)}
    (hf : f ∈ antilinearForms S n) :
    ∃ c : Y, ∃ z ∈ realFunctions S n, ∃ g ∈ antilinearForms S n, (∀ p v, b p (g p v) = 0) ∧
      ∀ p v, linearTerm (mapForm J' j a b F 0) (0, c) z p v + g p v = f p v := by
  have e1 : (fun p => F p 0) = u := funext hF.apply_zero
  have e2 (p : S) : fibreDeriv F p 0 = b p := (hF.hasMFDerivAt p).mfderiv
  obtain ⟨c, ξ, hξ, hcξ⟩ := hs (fun p => (b p).comp (f p)) (fun v => by
    refine (hF.contMDiffAt_fibreDeriv_apply ((Bundle.contMDiff_proj _) v) contMDiffAt_const
      (mem_ball_self hF.pos) (hf.1 v)).congr_of_eventuallyEq (.of_forall fun v => ?_)
    exact congrArg₂ (fun (x : X) (e : E) => (⟨x, e⟩ : TangentBundle 𝓘(ℝ, E) X))
      (hF.apply_zero v.1).symm
        (congrArg (fun L : (Fin n → ℂ) →L[ℝ] E => L (f v.1 v.2)) (e2 v.1).symm)) fun p v => by
    have h1 : b p (f p (j 0 p v)) = -structureAt (J' 0 p) (u p) (b p (f p v)) := by
      rw [(hC.zero p).1, hf.2, neg_smul, map_neg, h.map_smul]
    exact h1
  have hz : (fun p => a p (ξ p)) ∈ realFunctions S n :=
    ⟨h.contMDiff _ hξ.1, fun p hp => h.im_eq_zero p hp _ (hξ.2 p hp)⟩
  obtain ⟨ε, hε, hv⟩ := hF.exists_hasVariation h hJ hC
  have h0 := familyTerm_zero hC
  obtain ⟨f', hf', hf'', -⟩ :=
    hv 0 0 (by simpa) (fun p => by simpa) contMDiff_const h0 (0, c) _ hz.1
  have h1 (p v) : f' p v = linearTerm (mapForm J' j a b F 0) (0, c) (fun p => a p (ξ p)) p v :=
    (hf' p v).unique (hasVariation_zero hC (0, c) (hz.1.mdifferentiable (by simp)) p v)
  have h2 (p v) : b p (f' p v) = b p (f p v) := by
    refine Eq.trans ?_ (hcξ p v)
    simp only [Pi.zero_apply, e1, e2, h.apply_apply] at hf''
    exact hf'' p v
  obtain ⟨A, hA, g, hg⟩ := exists_linearTerm_eq hC
  refine ⟨c, _, hz, f - ((fun p => dbar (fun p => a p (ξ p)) p + A p (a p (ξ p))) + (g (0, c)).1),
    sub_mem hf (add_mem ((realises_operator ⟨A, hA⟩).mapsTo ⟨_, hz⟩) (g (0, c)).2), fun p v => ?_,
      fun p v => ?_⟩
  · exact (congrArg (b p) (congrArg (f p v - ·) (((h1 p v).trans (hg _ _ p v).1).symm))).trans
      ((map_sub _ _ _).trans (sub_eq_zero.2 (h2 p v).symm))
  · rw [(hg _ _ p v).1]
    exact add_sub_cancel _ _

/-- **Finitely many terms in the complement** make the linearised equation onto for all
functions. -/
theorem IsAddition.exists_terms (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) (fun p => T (u p)) a b)
    (hJ : IsSheetFamily J' 0 u)
    (hC : IsCurveFamily r j (mapStructure J' a b F) (mapForm J' j a b F 0))
    (hs : IsOntoAt T J' j 0 u) :
    ∃ (k : ℕ) (τ : Fin k → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)),
      (∀ i, τ i ∈ antilinearForms S n ∧ ∀ p v, b p (τ i p v) = 0) ∧
      ∀ f ∈ antilinearForms S n, ∃ (c : Y) (t : Fin k → ℝ), ∃ z ∈ realFunctions S n, ∀ p v,
        linearTerm (mapForm J' j a b F 0) (0, c) z p v + ∑ i, t i • τ i p v = f p v := by
  obtain ⟨A, hA, g, hg⟩ := exists_linearTerm_eq hC
  obtain ⟨k, ζ, hζ, hk⟩ := (realisation S n).exists_supplement (realises_operator ⟨A, hA⟩)
    (isFredholm_operator ⟨A, hA⟩) (Z := {ζ | ∃ c : Y, ∃ τ ∈ antilinearForms S n,
      (∀ p v, b p (τ p v) = 0) ∧ (g (0, c)).1 + τ = ζ}) fun f ε hε => by
    obtain ⟨c, z, hz, τ, hτ, hbτ, hf⟩ := hF.exists_linearTerm_add h hJ hC hs f.2
    refine ⟨f, by simpa, z, hz, _, ⟨c, τ, hτ, hbτ, rfl⟩, funext fun p =>
      ContinuousLinearMap.ext fun v => ?_⟩
    rw [← hf p v, (hg _ _ p v).1]
    exact (add_assoc _ _ _).symm
  choose c τ hτ hbτ hcζ using hζ
  refine ⟨k, τ, fun i => ⟨hτ i, hbτ i⟩, fun f hf => ?_⟩
  obtain ⟨t, z, hz, h1⟩ := hk f hf
  refine ⟨∑ i, t i • c i, t, z, hz, fun p v => ?_⟩
  have h2 : ((0 : P), ∑ i, t i • c i) = ∑ i, t i • (0, c i) := by
    ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have h3 := congrArg (fun f => f p v) h1
  rw [← h3, (hg _ _ p v).1, h2, map_sum]
  simp only [map_smul, ← hcζ]
  simp [Finset.sum_add_distrib, add_assoc]

/-- **More parameters** make the linearised equation of the functions onto. -/
theorem IsAddition.exists_isExtension [FiniteDimensional ℝ Y] (hF : IsAddition L u a b F ρ)
    (h : IsTangentSummand u (fun p => structureAt (J' 0 p) (u p)) (fun p => T (u p)) a b)
    (hJ : IsSheetFamily J' 0 u) (hj : IsSurfaceFamily j) (hu : IsMapSolution L (J' 0) (j 0) u)
    (hs : IsOntoAt T J' j 0 u) :
    ∃ (m : ℕ) (l : (Fin m → ℝ) →L[ℝ] Y) (l' : Y →L[ℝ] (Fin m → ℝ))
      (J₁ : P × (Fin m → ℝ) → S → EndoField E X)
      (j₁ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (τ : P × (Fin m → ℝ) → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ)) (r : ℝ),
      IsExtension J' j l l' J₁ j₁ τ ∧
        IsCurveFamily r j₁ (mapStructure J₁ a b F) (mapForm J₁ j₁ a b F τ) ∧
        ∀ f ∈ antilinearForms S n, ∃ y, ∃ z ∈ realFunctions S n, ∀ p v,
          linearTerm (mapForm J₁ j₁ a b F τ) (0, y) z p v = f p v := by
  have hh (p v) : curveDeriv (E := E) u p (turn v) =
      structureAt (J' 0 p) (u p) (curveDeriv u p v) := by
    simpa only [hj.apply_zero] using hu.isHolomorphic p v
  obtain ⟨r₀, -, -, hC₀⟩ := hF.isCurveFamily_maps h hh hJ hj (τ := 0) contMDiff_const fun p => rfl
  obtain ⟨k, τ, hτ, hk⟩ := hF.exists_terms h hJ hC₀ hs
  obtain ⟨m, ⟨e⟩⟩ : ∃ m, Nonempty ((Fin m → ℝ) ≃L[ℝ] Y × (Fin k → ℝ)) :=
    ⟨Module.finrank ℝ (Y × (Fin k → ℝ)), ⟨.ofFinrankEq (by simp)⟩⟩
  let l := (ContinuousLinearMap.fst ℝ Y (Fin k → ℝ)).comp e.toContinuousLinearMap
  let l' := e.symm.toContinuousLinearMap.comp (.inl ℝ Y (Fin k → ℝ))
  let l₀ := (ContinuousLinearMap.id ℝ P).prodMap l
  let τ' (q : P × (Fin m → ℝ)) (p : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin n → ℂ) :=
    (1 / 2 : ℝ) • ∑ i, (e q.2).2 i • τ i p
  have hτv (q p v) : τ' q p v = (1 / 2 : ℝ) • ∑ i, (e q.2).2 i • τ i p v := by
    simp [τ']
  have hl' (y) : e (l' y) = (y, 0) := e.apply_symm_apply (y, 0)
  have he : IsExtension J' j l l' (fun q => J' (l₀ q)) (fun q => j (l₀ q)) τ' :=
    ⟨fun y => congrArg Prod.fst (hl' y), fun _ => rfl, fun _ => rfl, fun q y => funext fun p =>
      ContinuousLinearMap.ext fun v => by simp [hτv, hl']⟩
  have hτs : ContMDiff (𝓘(ℝ, P × (Fin m → ℝ)).prod (𝓡∂ 2).tangent) 𝓘(ℝ, Fin n → ℂ) ∞
      (fun x : (P × (Fin m → ℝ)) × TangentBundle (𝓡∂ 2) S => τ' x.1 x.2.1 x.2.2) := by
    have h1 (i) : ContDiff ℝ ∞ fun q : P × (Fin m → ℝ) => (e q.2).2 i := by fun_prop
    exact ((contDiff_const_smul (1 / 2 : ℝ)).contMDiff.comp (contMDiff_finsetSum fun i _ =>
      ((h1 i).contMDiff.comp contMDiff_fst).smul ((hτ i).1.1.comp contMDiff_snd))).congr
        fun x => hτv x.1 x.2.1 x.2.2
  obtain ⟨r, -, -, hC⟩ := hF.isCurveFamily_maps (J' := fun q => J' (l₀ q)) (j := fun q => j (l₀ q))
    (τ := τ') (by simpa only [he.structure_zero] using h)
      (by simpa only [he.structure_zero] using hh) (hJ.comp l₀) (hj.comp l₀) hτs fun p => by
        have h1 := congrFun (he.eq_zero 0 0) p
        rwa [map_zero] at h1
  refine ⟨m, l, l', _, _, τ', r, he, hC, fun f hf => ?_⟩
  obtain ⟨c, t, z, hz, hf⟩ := hk f hf
  refine ⟨e.symm (c, t), z, hz, fun p v => ?_⟩
  have h1 : e (e.symm (c, t)) = (c, t) := e.apply_symm_apply _
  have h2 : l₀ (0, e.symm (c, t)) = (0, c) := congrArg (fun y => ((0 : P), y.1)) h1
  have h3 (q) : τ' q ∈ antilinearForms S n := by
    have h4 : τ' q = (1 / 2 : ℝ) • ∑ i, (e q.2).2 i • τ i := funext fun p => by simp [τ']
    exact h4 ▸ Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (hτ i).1)
  refine (h.linearTerm_comp hC₀ hC (fun q s => funext fun p => ContinuousLinearMap.ext fun v => by
    simp [hτv, Finset.smul_sum, smul_smul, mul_left_comm]) h3 (fun q p v => by simp [hτv, (hτ _).2])
      (0, e.symm (c, t)) z p v).trans (Eq.trans ?_ (hf p v))
  rw [h2, hτv, h1, smul_smul, mul_one_div_cancel two_ne_zero, one_smul]

end BareCurves
