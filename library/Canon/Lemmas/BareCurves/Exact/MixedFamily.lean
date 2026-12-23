/-
Perturbations between a given one and one that is given by labels.
-/
import Canon.Lemmas.BareCurves.Exact.BranchLimits
import Canon.Lemmas.BareCurves.Exact.MixedStructure
import Canon.Lemmas.BareCurves.Labels.Family
import Canon.Lemmas.BareCurves.MapTopology
import Canon.Lemmas.BareCurves.NaturalOperations
import Canon.Lemmas.BareCurves.NearbyFamily

/-!
# Mixed perturbations

Mixed structures depend smoothly and uniformly continuously on their arguments.  So a perturbation
can be replaced on an open set of maps by one that is given by labels.

## Main definitions

* `BareCurves.mixedField`: mixed structures of a manifold.
* `BareCurves.Family.mix`: the mixed perturbation.

## Main results

* `BareCurves.exists_forall_isWithin_mixedStructure`: mixed structures are uniformly continuous.
* `BareCurves.contMDiffAt_mixedStructure`: they are smooth.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem one_sub_smul_one_mul (s : ℝ) (A : E →L[ℝ] E) : (1 - s • 1) * A = (1 - s) • A := by
  rw [sub_mul, one_mul, smul_mul_assoc, one_mul, sub_smul, one_smul]

/-- Mixed structures as a function of five endomorphisms. -/
private def mixture (a : Fin 5 → E →L[ℝ] E) : E →L[ℝ] E :=
  conjugateStructure (a 0) (a 1 + (1 - a 4) * correction (a 0) (a 1) (a 2) + a 3)

private theorem mixture_eq {a : Fin 5 → E →L[ℝ] E} {s : ℝ} (h : a 4 = s • 1) :
    mixture a = mixedStructure (a 0) (a 1) (a 2) (a 3) s := by
  rw [mixture, mixedStructure, h, one_sub_smul_one_mul]

private theorem mixture_conj (T : E ≃L[ℝ] E) (a : Fin 5 → E →L[ℝ] E) :
    mixture (fun j => (T : E →L[ℝ] E) ∘L a j ∘L (T.symm : E →L[ℝ] E)) =
      (T : E →L[ℝ] E) ∘L mixture a ∘L (T.symm : E →L[ℝ] E) := by
  show mixture (fun j => T.conjContinuousAlgEquiv (a j)) = T.conjContinuousAlgEquiv (mixture a)
  simp only [mixture, correction, coefficient, conjugateStructure, map_add, map_sub, map_mul,
    map_one, map_ringInverse]

private theorem contDiffAt_mixture [CompleteSpace E] {a : Fin 5 → E →L[ℝ] E}
    (h1 : IsUnit (1 + a 1)) (h2 : IsUnit (conjugateStructure (a 0) (a 1) + a 2))
    (h3 : IsUnit (1 + (a 1 + (1 - a 4) * correction (a 0) (a 1) (a 2) + a 3))) :
    ContDiffAt ℝ ∞ mixture a := by
  have h (j : Fin 5) : ContDiffAt ℝ ∞ (fun a : Fin 5 → E →L[ℝ] E => a j) a :=
    (contDiff_apply ℝ _ j).contDiffAt
  have h4 : ContDiffAt ℝ ∞ (fun a : Fin 5 → E →L[ℝ] E => correction (a 0) (a 1) (a 2)) a :=
    (contDiffAt_correction h1 h2).comp a (f := fun a : Fin 5 → E →L[ℝ] E => (a 0, a 1, a 2))
      ((h 0).prodMk ((h 1).prodMk (h 2)))
  exact (contDiffAt_conjugateStructure h3).comp a (f := fun a : Fin 5 → E →L[ℝ] E =>
    (a 0, a 1 + (1 - a 4) * correction (a 0) (a 1) (a 2) + a 3))
    ((h 0).prodMk (((h 1).add ((contDiffAt_const.sub (h 4)).mul h4)).add (h 3)))

end Pointwise

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- **Mixed structures** of the manifold `X`. -/
def mixedField (A C B Y : EndoField E X) (s : ℝ) : EndoField E X := fun x =>
  mixedStructure (E := E) (A x) (C x) (B x) (Y x) s

variable [IsManifold 𝓘(ℝ, E) ∞ X]

section Fields

variable [FiniteDimensional ℝ E] {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
  (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J)
include hJ hσ

private theorem contDiffAt_mixture_of_isWithin {x : X} {a : Fin 5 → E →L[ℝ] E} {η s : ℝ}
    (hA : a 0 * a 0 = -1) (hB : a 2 * a 2 = -1) (hη : 0 ≤ η) (hη' : η ≤ 1 / 100)
    (hs : s ∈ Icc (0 : ℝ) 1) (h : IsWithin σ J η x (a 0) (J x) ∧ IsWithin σ J η x (a 1) 0 ∧
      IsWithin σ J η x (a 2) (J x) ∧ IsWithin σ J η x (a 3) 0) (h' : a 4 = s • 1) :
    ContDiffAt ℝ ∞ mixture a := by
  have := FiniteDimensional.complete ℝ E
  have hp (v : E) : structureNorm hσ x v = 0 → v = 0 := eq_zero_of_structureNorm_eq_zero hσ
  have hC := (isWithin_zero_iff_structureNorm hσ hη).1 h.2.1
  have h1 := (isWithin_iff_structureNorm hσ hη).1 h.1
  have h2 := (isWithin_iff_structureNorm hσ hη).1 h.2.2.1
  refine contDiffAt_mixture (isUnit_one_add_of_le hp (by linarith) hC)
    (isUnit_add (structureNorm_apply hσ hJ) hp (by linarith)
      (apply_correction_le (structureNorm_apply hσ hJ) hp hη hη' h1 h2 hC).1 h2) ?_
  rw [h', one_sub_smul_one_mul]
  exact (isWithin_mixedStructure hJ hσ hA hB hη hη' h.1 h.2.2.1 h.2.1 h.2.2.2 hs).1

omit [FiniteDimensional ℝ E] hσ in
/-- Multiples of the identity are smooth. -/
private theorem isSmoothEndoAt_smul_one (s : ℝ) (x : X) :
    IsSmoothEndoAt (E := E) (fun _ => s • 1) x :=
  StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun _ _ => s • 1) (fun T a b => by ext; simp)
    (fun T => by fun_prop) (hJ.contMDiff x) (hJ.contMDiff x)

/-- **Mixed structures are smooth.** -/
theorem contMDiffAt_mixedStructure {F H P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [TopologicalSpace P] [ChartedSpace H P]
    {A C B Y : P → EndoField E X} {q : P × X}
    (hsm : ∀ D ∈ ({A, C, B, Y} : Set (P → EndoField E X)),
      ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
        (fun q : P × X => Bundle.TotalSpace.mk'
          (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
          (D q.1 q.2)) q)
    (hA : structureAt (A q.1) q.2 * structureAt (A q.1) q.2 = -1)
    (hB : structureAt (B q.1) q.2 * structureAt (B q.1) q.2 = -1) {η s : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 100) (hs : s ∈ Icc (0 : ℝ) 1)
    (hsmall : IsWithin σ J η q.2 (A q.1 q.2) (J q.2) ∧ IsWithin σ J η q.2 (C q.1 q.2) 0 ∧
      IsWithin σ J η q.2 (B q.1 q.2) (J q.2) ∧ IsWithin σ J η q.2 (Y q.1 q.2) 0) :
    ContMDiffAt (I.prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (mixedStructure (E := E) (A q.1 q.2) (C q.1 q.2) (B q.1 q.2) (Y q.1 q.2) s)) q := by
  have h1 (q : P × X) : mixture (fun j => structureAt (![A, C, B, Y, fun _ _ => s • 1] j q.1) q.2) =
      mixedStructure (E := E) (A q.1 q.2) (C q.1 q.2) (B q.1 q.2) (Y q.1 q.2) s := mixture_eq rfl
  simp only [← h1]
  refine contMDiffAt_of_conj mixture_conj (fun j => ?_) ?_
  · fin_cases j
    exacts [hsm A (by simp), hsm C (by simp), hsm B (by simp), hsm Y (by simp),
      (isSmoothEndoAt_smul_one hJ s q.2).comp q contMDiffAt_snd]
  · exact contDiffAt_mixture_of_isWithin hJ hσ hA hB hη hη' hs hsmall rfl

/-- **Mixed structures are uniformly continuous** on compact sets. -/
theorem exists_forall_isWithin_mixedStructure {P : Type} [TopologicalSpace P]
    {A C B Y : P → EndoField E X} {Q : Set (P × X)} (hQ : IsCompact Q)
    (hcont : ∀ D ∈ ({A, C, B, Y} : Set (P → EndoField E X)), ∀ q ∈ Q,
      ContinuousAt (fun q : P × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (D q.1 q.2)) q)
    (hA : ∀ q ∈ Q, structureAt (A q.1) q.2 * structureAt (A q.1) q.2 = -1)
    (hB : ∀ q ∈ Q, structureAt (B q.1) q.2 * structureAt (B q.1) q.2 = -1) {η s : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ 1 / 100) (hs : s ∈ Icc (0 : ℝ) 1)
    (hsmall : ∀ q ∈ Q, IsWithin σ J η q.2 (A q.1 q.2) (J q.2) ∧ IsWithin σ J η q.2 (C q.1 q.2) 0 ∧
      IsWithin σ J η q.2 (B q.1 q.2) (J q.2) ∧ IsWithin σ J η q.2 (Y q.1 q.2) 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ q ∈ Q, ∀ (A' C' B' Y' : TangentSpace 𝓘(ℝ, E) q.2 →L[ℝ] TangentSpace 𝓘(ℝ, E) q.2) s',
      IsWithin σ J δ q.2 A' (A q.1 q.2) → IsWithin σ J δ q.2 C' (C q.1 q.2) →
      IsWithin σ J δ q.2 B' (B q.1 q.2) → IsWithin σ J δ q.2 Y' (Y q.1 q.2) → |s' - s| ≤ δ →
        IsWithin σ J ε q.2 (mixedStructure (E := E) A' C' B' Y' s')
          (mixedStructure (E := E) (A q.1 q.2) (C q.1 q.2) (B q.1 q.2) (Y q.1 q.2) s) := by
  obtain ⟨δ, hδ, h⟩ := exists_forall_isWithin_of_conj (Φ := mixture) mixture_conj hJ hσ
    (A := ![A, C, B, Y, fun _ _ => s • 1]) hQ (fun j q hq => by
      fin_cases j
      exacts [hcont A (by simp) q hq, hcont C (by simp) q hq, hcont B (by simp) q hq,
        hcont Y (by simp) q hq, ContinuousAt.comp (f := Prod.snd)
          (isSmoothEndoAt_smul_one hJ s q.2).continuousAt continuousAt_snd])
    (fun q hq => (contDiffAt_mixture_of_isWithin hJ hσ (hA q hq) (hB q hq) hη hη' hs (hsmall q hq)
      rfl).continuousAt) hε
  refine ⟨δ, hδ, fun q hq A' C' B' Y' s' h1 h2 h3 h4 h5 => ?_⟩
  have h6 : IsWithin σ J δ q.2 (s' • 1) (s • 1) :=
    (isWithin_iff_structureNorm hσ hδ.le).2 fun v => by
      rw [← sub_smul]
      refine (map_smul_eq_mul (structureNorm hσ q.2) (s' - s) v).trans_le ?_
      exact mul_le_mul_of_nonneg_right h5 (apply_nonneg _ _)
  have h7 := h q hq ![A', C', B', Y', s' • 1] fun j => by
    fin_cases j
    exacts [h1, h2, h3, h4, h6]
  have h8 : mixture (E := E) ![A', C', B', Y', s' • 1] =
      mixedStructure (E := E) A' C' B' Y' s' := mixture_eq rfl
  have h9 : mixture (fun j => structureAt (![A, C, B, Y, fun _ _ => s • 1] j q.1) q.2) =
      mixedStructure (E := E) (A q.1 q.2) (C q.1 q.2) (B q.1 q.2) (Y q.1 q.2) s := mixture_eq rfl
  exact h8 ▸ h9 ▸ h7

end Fields

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : ℝ → EndoField E X} {L : Set X}

/-- The fields that are mixed are smooth. -/
private theorem contMDiffAt_of_mem (Λ : Family σ J J₀ L) {m₀ m : ℕ} {R₀ : Fin m₀ → EndoField E X}
    {R : Fin m → EndoField E X} (D : Labels σ J L Λ.number ((Fin m₀ → ℝ) × (Fin m → ℝ))) {t : ℝ}
    (hJ₀ : IsAlmostComplexStructure (J₀ t)) (hR₀ : IsTemplate L R₀) (hR : IsTemplate L R)
    (u : BareMap L) (k : Fin Λ.number) (q : u.carrier × X) : ∀ C ∈ ({fun _ => J₀ t,
      fun p x => ∑ j, (D.label t u k p).1 j • R₀ j x, Λ.branch t u k,
      fun p x => ∑ j, (D.label t u k p).2 j • R j x} : Set (u.carrier → EndoField E X)),
    ContMDiffAt ((𝓡∂ 2).prod 𝓘(ℝ, E)) (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun q : u.carrier × X => Bundle.TotalSpace.mk'
        (E := fun x : X => TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x) (E →L[ℝ] E) q.2
        (C q.1 q.2)) q := by
  rintro _ (rfl | rfl | rfl | rfl)
  exacts [(hJ₀.contMDiff q.2).comp q contMDiffAt_snd,
    contMDiffAt_sum_smul ((contDiff_fst.contMDiff _).comp q.1 (D.contMDiff t u k q.1))
      fun j => hR₀.isSmoothEndoAt j q.2,
    Λ.contMDiff t u k q,
    contMDiffAt_sum_smul ((contDiff_snd.contMDiff _).comp q.1 (D.contMDiff t u k q.1))
      fun j => hR.isSmoothEndoAt j q.2]

variable [FiniteDimensional ℝ E] [T2Space X]

open Classical in
/-- **The mixed perturbation**: the family `Λ` where the function `s` of maps is zero, and a family
given by the labels `D` where it is one. -/
def Family.mix (Λ : Family σ J J₀ L) {m₀ m : ℕ} {R₀ : Fin m₀ → EndoField E X}
    {R : Fin m → EndoField E X} (D : Labels σ J L Λ.number ((Fin m₀ → ℝ) × (Fin m → ℝ)))
    {s : ℝ → BareMap L → ℝ} {δ : ℝ} (hJ : ∀ t, IsAlmostComplexStructure (J t))
    (hσ : ∀ t, (σ t).IsTamed (J t)) (hJ₀ : ∀ t, IsSmoothFamily J₀ t) (hR₀ : IsTemplate L R₀)
    (hR : IsTemplate L R) (hD : Λ.IsLabelledBy D) (hs : IsMapContinuous σ J L s)
    (hs' : ∀ t u, s t u ∈ Icc (0 : ℝ) 1) (hs0 : ∀ t ∉ Icc (0 : ℝ) 1, ∀ u, s t u = 0)
    (hD0 : ∀ t u, s t u = 0 → ∀ k p, (D.label t u k p).2 = 0) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1 / 100)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x) ∧
      IsWithin (σ t) (J t) δ x (Λ.branch t u k p x) (J t x) ∧
      IsWithin (σ t) (J t) δ x (∑ j, (D.label t u k p).1 j • R₀ j x) 0 ∧
      IsWithin (σ t) (J t) δ x (∑ j, (D.label t u k p).2 j • R j x) 0) :
    Family σ J J₀ L where
  number := Λ.number
  number_pos := Λ.number_pos
  branch t u k := if s t u = 0 then Λ.branch t u k else fun p =>
    mixedField (J₀ t) (fun x => ∑ j, (D.label t u k p).1 j • R₀ j x) (Λ.branch t u k p)
      (fun x => ∑ j, (D.label t u k p).2 j • R j x) (s t u)
  comp_self t u k p x := by
    by_cases h0 : s t u = 0
    · simp only [if_pos h0]
      exact Λ.comp_self t u k p x
    · simp only [if_neg h0]
      have ht : t ∈ Icc (0 : ℝ) 1 := by_contra fun ht => h0 (hs0 t ht u)
      obtain ⟨h1, h2, h3, h4⟩ := h t ht u k p x
      have hA := (hJ₀ t).isAlmostComplexStructure.comp_self x
      exact conjugateStructure_mul_self (E := E) (isWithin_mixedStructure (hJ t) (hσ t) hA
        (Λ.comp_self t u k p x) hδ hδ' h1 h2 h3 h4 (hs' t u)).1 hA
  contMDiff t u k := by
    by_cases h0 : s t u = 0
    · simp only [if_pos h0]
      exact Λ.contMDiff t u k
    · simp only [if_neg h0]
      intro q
      obtain ⟨h1, h2, h3, h4⟩ := h t (by_contra fun ht => h0 (hs0 t ht u)) u k q.1 q.2
      exact contMDiffAt_mixedStructure (hJ t) (hσ t)
        (contMDiffAt_of_mem Λ D (hJ₀ t).isAlmostComplexStructure hR₀ hR u k q)
        ((hJ₀ t).isAlmostComplexStructure.comp_self q.2) (Λ.comp_self t u k q.1 q.2) hδ hδ'
        (hs' t u) ⟨h1, h3, h2, h4⟩
  exists_support := by
    obtain ⟨K, hK, hKL, hΛ⟩ := Λ.exists_support
    obtain ⟨C₀, hC₀, hCL₀, hRC₀⟩ := hR₀.exists_support
    obtain ⟨C, hC, hCL, hRC⟩ := hR.exists_support
    refine ⟨K ∪ (C₀ ∪ C), hK.union (hC₀.isClosed.union hC.isClosed),
      disjoint_union_left.2 ⟨hKL, disjoint_union_left.2 ⟨hCL₀, hCL⟩⟩, fun t u k p x hx => ?_⟩
    rw [mem_union, mem_union, not_or, not_or] at hx
    by_cases h0 : s t u = 0
    · simp only [if_pos h0]
      exact hΛ t u k p x hx.1
    · simp only [if_neg h0, mixedField, hRC₀ _ x hx.2.1, hRC _ x hx.2.2, smul_zero,
        Finset.sum_const_zero, hΛ t u k p x hx.1]
      exact mixedStructure_self _ _
  continuity t u P O hO hPO K hK ε hε := by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    swap
    · filter_upwards [Λ.continuity t u P O hO hPO K hK ε hε,
        tendsto_fst.eventually (isClosed_Icc.isOpen_compl.mem_nhds ht)] with q ⟨π, hπ⟩ hq
      refine ⟨π, ?_⟩
      simp only [if_pos (hs0 t ht u), if_pos (hs0 q.1 hq q.2.1)]
      exact hπ
    have h0 := (hJ₀ t).isAlmostComplexStructure
    choose η hη h1 using fun k => exists_forall_isWithin_mixedStructure (hJ t) (hσ t)
      (hO.isClosed_compl.isCompact.prod hK)
      (fun C hC q _ => (contMDiffAt_of_mem Λ D h0 hR₀ hR u k q C hC).continuousAt)
      (fun q _ => h0.comp_self q.2) (fun q _ => Λ.comp_self t u k q.1 q.2) hδ hδ' (hs' t u)
      (fun q _ => ⟨(h t ht u k q.1 q.2).1, (h t ht u k q.1 q.2).2.2.1, (h t ht u k q.1 q.2).2.1,
        (h t ht u k q.1 q.2).2.2.2⟩) hε
    obtain ⟨r, hr, hrε, hrη⟩ : ∃ r > 0, r ≤ ε ∧ ∀ k, r ≤ η k := by
      have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ ε ∧ ∀ k, r ≤ η k := nhdsWithin_le_nhds
        ((eventually_le_nhds hε).and (eventually_all.2 fun k => eventually_le_nhds (hη k)))
      obtain ⟨r, h2, hr⟩ := (h2.and self_mem_nhdsWithin).exists
      exact ⟨r, hr, h2⟩
    obtain ⟨c₀, hc₀, h2⟩ := hR₀.exists_forall_isWithin_sum (hJ t) (hσ t) hr
    obtain ⟨c, hc, h3⟩ := hR.exists_forall_isWithin_sum (hJ t) (hσ t) hr
    have h4 : ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, s q.1 q.2.1 = 0 → s t u = 0 := by
      by_cases hu : s t u = 0
      · exact .of_forall fun _ _ => hu
      · exact ((hs t u P).eventually_ne hu).mono fun q hq h => (hq h).elim
    filter_upwards [hD t u P O hO hPO K hK (min r (min c₀ c)) (lt_min hr (lt_min hc₀ hc)),
      tendsto_fst.eventually ((hJ₀ t).eventually_forall_isWithin (hJ t) (hσ t) hK hr),
      (hs t u P).eventually (Metric.closedBall_mem_nhds _ hr), h4] with q ⟨π, hπ⟩ hq hsq hsq'
    refine ⟨π, fun k p hp x hx => ?_⟩
    obtain ⟨h5, h6⟩ := hπ k p hp
    have h6 := isWithin_mono (hσ t) (by positivity) (min_le_left _ _) (h6 x hx)
    by_cases hs1 : s q.1 q.2.1 = 0
    · simp only [if_pos hs1, if_pos (hsq' hs1)]
      exact isWithin_mono (hσ t) hr.le hrε h6
    have h7 {A B : TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
        (h : IsWithin (σ t) (J t) r x A B) : IsWithin (σ t) (J t) (η k) x A B :=
      isWithin_mono (hσ t) hr.le (hrη k) h
    have h8 := h1 k (p, x) ⟨hp, hx⟩ _ _ _ _ _ (h7 (hq x hx)) (h7 (h2 _ _ ((norm_fst_le _).trans
      (h5.trans ((min_le_right _ _).trans (min_le_left _ _)))) x)) (h7 h6) (h7 (h3 _ _
        ((norm_snd_le _).trans (h5.trans ((min_le_right _ _).trans (min_le_right _ _)))) x))
      ((Real.dist_eq _ _).symm.trans_le (hsq.trans (hrη k)))
    simp only [if_neg hs1]
    by_cases hs2 : s t u = 0
    · simp only [if_pos hs2]
      obtain ⟨h9, h10, h11, h12⟩ := h t ht u k p x
      have h13 := (isWithin_mixedStructure (hJ t) (hσ t) (h0.comp_self x) (Λ.comp_self t u k p x)
        hδ hδ' h9 h10 h11 h12 (hs' t u)).2.2.2.1
      simp only [hs2, hD0 t u hs2, Pi.zero_apply, zero_smul, Finset.sum_const_zero] at h8
      exact h13 ▸ h8
    · simp only [if_neg hs2]
      exact h8

end BareCurves
