/-
Templates for the curves of a compact set.
-/
import Canon.Lemmas.BareCurves.Chain.Templates
import Canon.Lemmas.BareCurves.ChartTransfer
import Canon.Lemmas.BareCurves.Exact.MixedStructure
import Canon.Lemmas.BareCurves.Exact.TemplateLists
import Canon.Lemmas.BareCurves.Freezing.Isolated
import Canon.Lemmas.BareCurves.MapFamily.ChartExists
import Canon.Lemmas.BareCurves.NearCurveMaps

/-!
# Templates for a compact set of curves

The almost complex structures along a path are moved by finitely many templates.  With finitely many
more templates the linearised equation is onto at all curves of a compact set of clean curves.

## Main results

* `BareCurves.IsOntoFor.eventually_of_isClean`: the equation stays onto at nearby curves.
* `BareCurves.exists_isTemplate_forall_isOntoFor`: there are enough templates for a compact set.
-/

open Filter Function Manifold Set SkeinCount Topology
open BorderedRiemannSurface (isBiholomorphism_refl)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {N N' : ℕ} {R : Fin N → EndoField E X} {R' : Fin N' → EndoField E X}

/-- Conjugation by two maps; the first one is invertible. -/
theorem conjugateStructure_conjugateStructure_of_isUnit {A B C : E →L[ℝ] E}
    (hC : IsUnit (1 + C)) :
    conjugateStructure (conjugateStructure A C) B = conjugateStructure A (C + B * (1 + C)) := by
  by_cases hB : IsUnit (1 + B)
  · exact conjugateStructure_conjugateStructure hB hC
  · have h : 1 + (C + B * (1 + C)) = (1 + B) * (1 + C) := by noncomm_ring
    have h' : ¬ IsUnit (1 + (C + B * (1 + C))) := by
      rwa [h, hC.mul_right_iff]
    rw [conjugateStructure, Ring.inverse_non_unit _ hB, mul_zero, conjugateStructure,
      Ring.inverse_non_unit _ h', mul_zero]

variable [FiniteDimensional ℝ E] [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {w : X → V}

/-- **The linearised equation stays onto** at the curves near a clean curve. -/
theorem IsOntoFor.eventually_of_isClean {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {J' : P → EndoField E X} {e₀ : P} {u : BareMap (range i)}
    (h : IsOntoFor i (fun e _ => J' e) e₀ u.toFun) (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hJ' : IsSmoothFamily J' e₀) (hσ' : σ.IsTamed (J' e₀))
    (hu : IsClean E u) (hh : u.IsHolomorphic fun _ => J' e₀) (Q : Finset u.carrier) :
    ∀ᶠ q in 𝓝 e₀ ×ˢ nearly σ J u Q, q.2.1.IsHolomorphic (fun _ => J' q.1) →
      IsOntoFor i (fun e _ => J' e) q.1 q.2.1.toFun := by
  have hev : ∀ᶠ e in 𝓝 e₀, IsSmoothFamily J' e := by
    obtain ⟨O, hO, h1, h2⟩ := hJ'
    exact (eventually_mem_nhds_iff.2 hO).mono fun e he => ⟨O, he, h1, h2⟩
  have h0 : Tendsto (fun e => e₀ + e) (𝓝 0) (𝓝 e₀) :=
    Continuous.tendsto' (by fun_prop) _ _ (add_zero e₀)
  have hs : ∀ᶠ e in 𝓝 0, IsSmoothFamily (fun e => J' (e₀ + e)) e := (h0.eventually hev).mono
    fun e he => IsSmoothFamily.comp (g := fun e => e₀ + e) he univ_mem (by fun_prop)
  obtain ⟨d, r, y, v, θ, hv⟩ := exists_isChart (J' := fun e _ => J' (e₀ + e)) hi
    (hs.mono fun e he _ => he) ⟨fun _ => hs.self_of_nhds, fun _ => .of_forall fun _ => rfl⟩
    (fun _ => by simpa using hσ') (by simpa using hh)
    (h.transfer (g := .refl _ _ _) (f := .id ℝ P) isBiholomorphism_refl rfl
      (fun _ => hs.self_of_nhds) fun _ => .of_forall fun q => by simp)
  -- nearby curves have the same domain
  let l : Filter (P × Σ v : BareMap (range i), u.carrier → v.carrier) :=
    (𝓝 e₀ ×ˢ nearly σ J u Q) ⊓ 𝓟 {q | q.2.1.IsHolomorphic fun _ => J' q.1}
  have hl : Tendsto Prod.fst l (𝓝 e₀) := tendsto_fst.mono_left inf_le_left
  have h1 := eventually_inf_principal.1 (exists_diffeomorph_of_approach (l := l)
    (J' := fun q => J' q.1) (v := Prod.snd) hi hc hJ'.isAlmostComplexStructure hσ' hh hu
    ((hl.eventually hev).mono fun q hq => hq.isAlmostComplexStructure) (hJ'.tendsto_structureAt hl)
    (hJ'.exists_lipschitzOnWith hl) ((tendsto_snd.mono_left inf_le_left).mono_right inf_le_left)
    (mem_inf_of_right (mem_principal_self _)) univ_mem)
  have h2 : Tendsto (fun q : P × Σ v : BareMap (range i), u.carrier → v.carrier => (q.1 - e₀, q.2))
      (𝓝 e₀ ×ˢ nearly σ J u Q) (𝓝 0 ×ˢ nearly σ J u Q) :=
    Tendsto.prodMap (Continuous.tendsto' (f := fun e => e - e₀) (by fun_prop) _ _ (sub_self e₀))
      tendsto_id
  filter_upwards [h1, h2.eventually (hv.eventually_exists_eq hw hJ hσ hi hc
    (Metric.ball_mem_nhds 0 hv.pos)), tendsto_fst.eventually hev] with q h3 h4 h5 hq
  obtain ⟨e, -⟩ := h3 hq
  obtain ⟨z, hz, hyz, g, hg, hgz⟩ := h4
    (AlgebraicTopology.eulerCharacteristic_eq_of_homeomorph e.toHomeomorph).le (by simpa using hq)
  refine (hv.isOntoFor z hz).transfer (f := .id ℝ P) hg hgz (fun _ => h5) fun _ =>
    .of_forall fun x => congrArg (fun e => J' e x.2) ?_
  rw [hyz, ← add_assoc, add_sub_cancel]
  rfl

section Curve

variable {σ : SymplecticForm 𝓘(ℝ, E) X} {J₀ : ℝ → EndoField E X} {t : ℝ} {c : Fin N → ℝ}
  {u : BareMap (range i)} (hJ₀ : IsSmoothFamily J₀ t) (hR : IsTemplate (range i) R)
  (hc : ∀ x, IsUnit (1 + ∑ j, c j • structureAt (R j) x : E →L[ℝ] E))

include hJ₀ hR hc

omit [T2Space X] [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] in
/-- The structures moved by more templates are a smooth family. -/
private theorem isSmoothFamily_append (hR' : IsTemplate (range i) R') :
    IsSmoothFamily (fun e : ℝ × (Fin (N + N') → ℝ) => movedField (Fin.append R R') (J₀ e.1) e.2)
      (t, Fin.append c 0) :=
  (hR.append hR').isSmoothFamily_movedField hJ₀ fun x => by
    rw [sum_append_smul]
    simpa using hc x

omit [T2Space X] [IsManifold (𝓡 3) ∞ M] in
/-- **Further templates do no harm**: the linearised equation stays onto. -/
theorem IsOntoFor.append {N₁ : ℕ} {R₁ : Fin N₁ → EndoField E X} (hR' : IsTemplate (range i) R')
    (hRR : range R₁ ⊆ range R')
    (h : IsOntoFor i (fun (e : ℝ × (Fin (N + N₁) → ℝ)) _ =>
      movedField (Fin.append R R₁) (J₀ e.1) e.2) (t, Fin.append c 0) u.toFun) :
    IsOntoFor i (fun (e : ℝ × (Fin (N + N') → ℝ)) _ =>
      movedField (Fin.append R R') (J₀ e.1) e.2) (t, Fin.append c 0) u.toFun := by
  choose ι hι using fun j => hRR (mem_range_self j)
  let f : ℝ × (Fin (N + N₁) → ℝ) →L[ℝ] ℝ × (Fin (N + N') → ℝ) :=
    (ContinuousLinearMap.id ℝ ℝ).prodMap (.pi fun l => Fin.addCases
      (fun j => .proj (Fin.castAdd N₁ j)) (fun k => ∑ j with ι j = k, .proj (Fin.natAdd N j)) l)
  have hf (e : ℝ × (Fin (N + N₁) → ℝ)) : f e = (e.1, Fin.append (fun j => e.2 (Fin.castAdd N₁ j))
      fun k => ∑ j with ι j = k, e.2 (Fin.natAdd N j)) := by
    refine Prod.ext rfl (funext fun l => ?_)
    refine Fin.addCases (fun j => ?_) (fun k => ?_) l <;> simp [f]
  refine h.transfer (g := .refl _ _ _) (f := f) isBiholomorphism_refl rfl
    (fun _ => isSmoothFamily_append hJ₀ hR hc hR') fun p => .of_forall fun q => ?_
  have h1 : ∑ l, (Fin.append c (0 : Fin N' → ℝ) + (f q.1).2) l •
        structureAt (Fin.append R R' l) q.2 =
      ∑ l, (Fin.append c (0 : Fin N₁ → ℝ) + q.1.2) l • structureAt (Fin.append R R₁ l) q.2 := by
    simp [hf, Fin.sum_univ_add, sum_sum_smul_structureAt hι]
  exact congrArg (conjugateStructure _) h1

/-- **Templates for one curve**, in addition to given ones. -/
theorem exists_isTemplate_isOntoFor (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hi' : IsClosed (range i)) (hσ : σ.IsTamed (movedField R (J₀ t) c)) (hu : IsClean E u)
    (hh : u.IsHolomorphic fun _ => movedField R (J₀ t) c) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X), IsTemplate (range i) R' ∧
      IsOntoFor i (fun (e : ℝ × (Fin (N + N') → ℝ)) _ =>
        movedField (Fin.append R R') (J₀ e.1) e.2) (t, Fin.append c 0) u.toFun := by
  obtain ⟨N', R', hR', h⟩ := exists_isTemplate hi hi'
    (hR.isSmoothFamily_movedField hJ₀ hc).isAlmostComplexStructure hσ hu isCompact_empty
      (.inl (empty_subset _)) hh isOpen_univ fun _ => trivial
  replace hR' := hR'.mono subset_union_left
  have h := (h N' R' hR' subset_rfl).1
  -- the fields for the structures that are not moved
  let A (x : X) : E →L[ℝ] E := ∑ j, c j • structureAt (R j) x
  let B (j : Fin N') (x : X) : E →L[ℝ] E := structureAt (R' j) x * (1 + A x)
  let R₁ : Fin N' → EndoField E X := B
  have hR₁ : IsTemplate (range i) R₁ := by
    obtain ⟨C, hC, hCi, hRC⟩ := hR'.exists_support
    refine ⟨fun j x => ?_, C, hC, hCi, fun j x hx => ?_⟩
    · refine StatementNotions.OpenModuli.contMDiffAt_of_conj (Φ := fun A B => A * (1 + B))
        (fun T a b => ?_) (fun T => by fun_prop) (hR'.isSmoothEndoAt j x)
          (ContMDiffAt.sum_section fun j _ => (hR.isSmoothEndoAt j x).smul contMDiffAt_const)
      ext v
      simp
    · have h : structureAt (R' j) x = 0 := hRC j x hx
      exact (congrArg (· * (1 + A x)) h).trans (zero_mul _)
  refine ⟨N', R₁, hR₁, ?_⟩
  let f : (Fin N' → ℝ) →L[ℝ] ℝ × (Fin (N + N') → ℝ) :=
    (0 : (Fin N' → ℝ) →L[ℝ] ℝ).prod (.pi fun l => Fin.addCases (fun _ => 0) .proj l)
  have hf (a : Fin N' → ℝ) : f a = (0, Fin.append 0 a) := by
    refine Prod.ext rfl (funext fun l => ?_)
    refine Fin.addCases (fun j => ?_) (fun k => ?_) l <;> simp [f]
  refine h.transfer (g := .refl _ _ _) (f := f) isBiholomorphism_refl rfl
    (fun _ => isSmoothFamily_append hJ₀ hR hc hR₁) fun p => .of_forall fun q => ?_
  have h1 : ∑ l, (Fin.append c (0 : Fin N' → ℝ) + (f q.1).2) l •
        structureAt (Fin.append R R₁ l) q.2 =
      A q.2 + (∑ j, (0 + q.1) j • structureAt (R' j) q.2) * (1 + A q.2) := by
    have h2 : Fin.append c (0 : Fin N' → ℝ) + (f q.1).2 = Fin.append c q.1 := by
      rw [hf]
      refine funext fun l => ?_
      refine Fin.addCases (fun j => ?_) (fun k => ?_) l <;> simp
    rw [h2, sum_append_smul, zero_add, Finset.sum_mul]
    simp only [smul_mul_assoc]
    rfl
  exact (congrArg₂ conjugateStructure (by simp [hf]) h1).trans
    (conjugateStructure_conjugateStructure_of_isUnit (hc q.2)).symm

end Curve

/-- **Templates for a compact set** of clean curves with coefficients, in addition to given ones. -/
theorem exists_isTemplate_forall_isOntoFor {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
    {J J₀ : ℝ → EndoField E X} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hi' : IsClosed (range i))
    (hJ₀ : ∀ t, IsSmoothFamily J₀ t) (hR : IsTemplate (range i) R)
    {Q : Set ((ℝ × (Fin N → ℝ)) × BareMap (range i))}
    (hQ : ∀ l : Ultrafilter ((ℝ × (Fin N → ℝ)) × BareMap (range i)), Q ∈ l → ∃ x ∈ Q,
      ↑l ≤ ⨆ P : Finset x.2.carrier, (𝓝 x.1 ×ˢ nearly (σ x.1.1) (J x.1.1) x.2 P).map fun q =>
        (q.1, q.2.1))
    (hQ' : ∀ x ∈ Q, (∀ y, IsUnit (1 + ∑ j, x.1.2 j • structureAt (R j) y : E →L[ℝ] E)) ∧
      (σ x.1.1).IsTamed (movedField R (J₀ x.1.1) x.1.2) ∧ IsClean E x.2 ∧
        x.2.IsHolomorphic fun _ => movedField R (J₀ x.1.1) x.1.2) :
    ∃ (N' : ℕ) (R' : Fin N' → EndoField E X), IsTemplate (range i) R' ∧ ∀ x ∈ Q,
      IsOntoFor i (fun (e : ℝ × (Fin (N + N') → ℝ)) _ =>
        movedField (Fin.append R R') (J₀ e.1) e.2) (x.1.1, Fin.append x.1.2 0) x.2.toFun := by
  choose N₁ R₁ hR₁ h₁ using fun x : Q => exists_isTemplate_isOntoFor (hJ₀ x.1.1.1) hR
    (hQ' x x.2).1 (hi _) hi' (hQ' x x.2).2.1 (hQ' x x.2).2.2.1 (hQ' x x.2).2.2.2
  let G (x : Q) : Set ((ℝ × (Fin N → ℝ)) × BareMap (range i)) :=
    {y | IsOntoFor i (fun (e : ℝ × (Fin (N + N₁ x) → ℝ)) _ =>
      movedField (Fin.append R (R₁ x)) (J₀ e.1) e.2) (y.1.1, Fin.append y.1.2 0) y.2.toFun}
  -- finitely many of these sets are enough
  obtain ⟨s, hs, hQs⟩ : ∃ s : Set Q, s.Finite ∧ Q ⊆ ⋃ x ∈ s, G x := by
    by_contra! h
    have hne : (𝓟 Q ⊓ ⨅ x, 𝓟 (G x)ᶜ).NeBot := by
      refine inf_neBot_iff.2 fun A hA B hB => ?_
      obtain ⟨s, hs, hsB⟩ := (hasBasis_iInf_principal_finite _).mem_iff.1 hB
      obtain ⟨y, hy, hys⟩ := not_subset.1 (h s hs)
      exact ⟨y, hA hy, hsB (by simpa using hys)⟩
    obtain ⟨l, hl⟩ := @Ultrafilter.exists_le _ _ hne
    have hQl := le_principal_iff.1 (hl.trans inf_le_left)
    obtain ⟨x, hx, hlx⟩ := hQ l hQl
    obtain ⟨h1, h2, h3, h4⟩ := hQ' x hx
    have hT : Continuous fun q : ℝ × (Fin N → ℝ) =>
        (q.1, Fin.append q.2 (0 : Fin (N₁ ⟨x, hx⟩) → ℝ)) := by
      refine continuous_fst.prodMk (continuous_pi fun l => ?_)
      refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · simp only [Fin.append_left]
        fun_prop
      · simpa using continuous_const
    have h5 : ∀ᶠ y in ⨆ P : Finset x.2.carrier, (𝓝 x.1 ×ˢ nearly (σ x.1.1) (J x.1.1) x.2 P).map
        fun q => (q.1, q.2.1), y.2.IsHolomorphic (fun _ => movedField R (J₀ y.1.1) y.1.2) →
          y ∈ G ⟨x, hx⟩ := by
      refine mem_iSup.2 fun P => mem_map.2 ?_
      have h6 := (h₁ ⟨x, hx⟩).eventually_of_isClean hw (hJ _) (hσ _) (hi _) hi'
        (isSmoothFamily_append (hJ₀ _) hR h1 (hR₁ _)) (by rwa [movedField_append_zero]) h3
        (by rwa [movedField_append_zero]) P
      refine (((hT.tendsto x.1).prodMap tendsto_id).eventually h6).mono fun q hq hq' => hq ?_
      simpa only [Prod.map_fst, Prod.map_snd, id_eq, movedField_append_zero] using hq'
    have h2 : G ⟨x, hx⟩ ∈ l := by
      filter_upwards [hlx h5, hQl] with y h6 h7 using h6 (hQ' y h7).2.2.2
    have h3 := le_principal_iff.1 ((hl.trans inf_le_right).trans (iInf_le _ ⟨x, hx⟩))
    exact Ultrafilter.compl_mem_iff_notMem.1 h3 h2
  have := hs.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin s
  obtain ⟨N', R', hR', hRR⟩ := exists_isTemplate_forall_subset fun j : Fin n => hR₁ (e.symm j)
  refine ⟨N', R', hR', fun y hy => ?_⟩
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hQs hy)
  have h := hRR (e ⟨x, hx⟩)
  rw [e.symm_apply_apply] at h
  exact IsOntoFor.append (hJ₀ _) hR (hQ' y hy).1 hR' h hyx

end BareCurves
