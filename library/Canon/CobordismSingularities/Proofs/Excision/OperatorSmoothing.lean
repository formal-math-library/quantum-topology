import Canon.Bridge.Proofs.HigherBord.Smoothing.Perturbation
import Canon.CobordismSingularities.Proofs.Excision.ParamOperator

/-!
# Smoothing a fibrewise submanifold by an operator in the parameter

A fibrewise submanifold over an open set of times and parameters, compact over its compact
subsets, with a defect, is smoothed by the segment from the defect to its image under an operator
in the parameter: the zeros of the equation of the segment are the family of smoothings.  The
operator and the zero set are explicit, so that what the operator commutes with is kept.

## Main definitions

* `CobordismSingularities.Excision.ParamOperator.segment`
* `CobordismSingularities.Excision.operatorJets`

## Main results

* `CobordismSingularities.Excision.exists_regularNhd`
* `CobordismSingularities.Excision.ParamOperator.isFamilySmoothing_segment`
* `CobordismSingularities.Excision.exists_operatorSmoothing`
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology unitInterval

namespace CobordismSingularities.Excision

variable {E F T V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup V]
  [NormedSpace ℝ V] {Bx : Set (T × V)}

/-- The segment from a map to its image under the operator. -/
noncomputable def ParamOperator.segment (A : ParamOperator Bx) (τ : E →L[ℝ] T) (g : E × V → F)
    (z : E × (V × I)) : F :=
  g (z.1, z.2.1) + (z.2.2 : ℝ) • (A.apply τ g (z.1, z.2.1) - g (z.1, z.2.1))

/-- The segment is smooth along fibres and its jets are the segments between the jets. -/
theorem ParamOperator.segment_spec (A : ParamOperator Bx) (τ : E →L[ℝ] T) {g : E × V → F}
    {D : Set (E × V)} (hD : IsOpen D) (hg : IsSmoothAlongFibres g D)
    (hA : IsSmoothAlongFibres (A.apply τ g) D) :
    IsSmoothAlongFibres (A.segment τ g) ((fun z : E × (V × I) ↦ (z.1, z.2.1)) ⁻¹' D) ∧
      ∀ q ∈ D, ∀ t : I, fibreJet (A.segment τ g) (q.1, (q.2, t)) =
        fibreJet g q + (t : ℝ) • (fibreJet (A.apply τ g) q - fibreJet g q) := by
  let π : E × (V × I) → E × V := fun z ↦ (z.1, z.2.1)
  have hD' : IsOpen (π ⁻¹' D) := hD.preimage (continuous_fst.prodMk continuous_snd.fst)
  have hgD : IsSmoothAlongFibres (fun z ↦ g (π z)) (π ⁻¹' D) := hg.pullback continuous_fst
  have hAD : IsSmoothAlongFibres (fun z ↦ A.apply τ g (π z)) (π ⁻¹' D) :=
    hA.pullback continuous_fst
  have hsub : IsSmoothAlongFibres (fun z ↦ A.apply τ g (π z) - g (π z)) (π ⁻¹' D) :=
    IsSmoothAlongFibres.congr (hAD.add (hgD.comp_left (-ContinuousLinearMap.id ℝ F))) hD'
      fun x _ ↦ by simp [sub_eq_add_neg]
  have hsmul : IsSmoothAlongFibres
      (fun z : E × (V × I) ↦ (z.2.2 : ℝ) • (A.apply τ g (π z) - g (π z))) (π ⁻¹' D) :=
    isSmoothAlongFibres_smul hD'
      (IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd
        (continuous_subtype_val.comp continuous_snd) _) hsub
  refine ⟨hgD.add hsmul, fun q hq t ↦ ?_⟩
  have hz : (q.1, (q.2, t)) ∈ π ⁻¹' D := hq
  have hsum : A.segment τ g = fun x ↦ ∑ i : Fin 2, ![fun z ↦ g (π z),
      fun z : E × (V × I) ↦ (z.2.2 : ℝ) • (A.apply τ g (π z) - g (π z))] i x := by
    funext x
    simp [ParamOperator.segment, π]
  rw [hsum, fibreJet_sum _ hD' (by simp [Fin.forall_fin_two, hgD, hsmul]) hz]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fibreJet_const_smul (c := fun p : V × I ↦ (p.2 : ℝ)) hD' hsub hz,
    fibreJet_sub hD' hAD hgD hz]
  rfl

variable {n : ℕ} {O : Set (E →L[ℝ] E)} {Q : (E →L[ℝ] E) → E →L[ℝ] E} {g : E × V → E}
  {W : Set (E × V)} {S : Set (E × V)}

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- At a zero of a defect with idempotent derivative the equation vanishes, is completed to the
identity, and has the complementary projection. -/
theorem defectJet_spec (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P) {q : E × V}
    (hq0 : g q = 0) (hPi : IsIdempotentElem (fibreDeriv g q)) :
    eqMap Q (fibreJet g q) = 0 ∧ eqFrame Q (fibreJet g q) = 1 ∧
      eqProj Q (fibreJet g q) = 1 - fibreDeriv g q := by
  obtain ⟨-, hQP⟩ := hfixP _ hPi
  have hframe : eqFrame Q (fibreJet g q) = 1 := by
    show (Q (fibreDeriv g q)).comp (fibreDeriv g q) +
      ((fderiv ℝ Q (fibreDeriv g q)).comp (fibreDeriv (fibreDeriv g) q)).flip (g q) +
        (1 - Q (fibreDeriv g q)) = 1
    rw [hq0, map_zero, hQP, add_zero]
    exact (congrArg (· + (1 - fibreDeriv g q)) hPi.eq).trans (add_sub_cancel _ _)
  refine ⟨?_, hframe, ?_⟩
  · show Q (fibreDeriv g q) (g q) = 0
    rw [hq0, map_zero]
  · show Ring.inverse (eqFrame Q (fibreJet g q)) * (1 - Q (fibreDeriv g q)) = _
    rw [hframe, hQP, Ring.inverse_one, one_mul]

variable [FiniteDimensional ℝ E]

omit [NormedSpace ℝ V] in
/-- A fibrewise submanifold has, in the domain of a defect, a neighbourhood on which the jets are
regular and the zeros of the equation lie in it. -/
theorem exists_regularNhd (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A))
    (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P) (hS : IsFibrewiseSubmanifold n S)
    (hW : IsOpen W) (hSW : S ⊆ W) (hg : IsSmoothAlongFibres g W)
    (hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1)) :
    ∃ W₁ : Set (E × V), IsOpen W₁ ∧ S ⊆ W₁ ∧ W₁ ⊆ W ∧
      ∀ q ∈ W₁, fibreJet g q ∈ regularJets n O Q ∧
        (eqMap Q (fibreJet g q) = 0 → q ∈ S) := by
  let W₀ : Set (E × V) := W ∩ fibreJet g ⁻¹' regularJets n O Q
  have hW₀ : IsOpen W₀ :=
    (continuousOn_fibreJet hW hg).isOpen_inter_preimage hW (isOpen_regularJets hO hQ hidem)
  have hS₀ : ∀ q ∈ S, q ∈ W₀ ∧ eqMap Q (fibreJet g q) = 0 := fun q hq ↦ by
    obtain ⟨hq0, hPi, hker⟩ := hgS q hq
    obtain ⟨hmap, hframe, -⟩ := defectJet_spec hfixP hq0 hPi
    obtain ⟨hPO, hQP⟩ := hfixP _ hPi
    refine ⟨⟨hSW hq, hPO, hframe ▸ isUnit_one, ?_⟩, hmap⟩
    show Module.finrank ℝ (LinearMap.ker (Q (fibreDeriv g q)).toLinearMap) = n
    rw [hQP, hker, hS.finrank_span_tangentConeAt hq]
  obtain ⟨hfib, -⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hW₀
    (hg.mono inter_subset_left) fun q hq ↦ hq.2
  refine ⟨interior {q | q ∈ W₀ ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S)}, isOpen_interior,
    fun p hp ↦ mem_interior_iff_mem_nhds.2 ?_, fun q hq ↦ (interior_subset hq).1.1,
    fun q hq ↦ ⟨(interior_subset hq).1.2, (interior_subset hq).2⟩⟩
  filter_upwards [hW₀.mem_nhds (hS₀ p hp).1,
    hfib.eventually_mem_of_subset hS (fun q hq ↦ hS₀ q hq) hp] with q hq hq'
  exact ⟨hq, fun h0 ↦ hq' ⟨hq, h0⟩⟩

/-- The jets which either give no zero or give, over `U₁`, a regular zero whose point and
projection satisfy `R`, all within `Ω₀`. -/
def operatorJets (n : ℕ) (O : Set (E →L[ℝ] E)) (Q : (E →L[ℝ] E) → E →L[ℝ] E) (U₁ : Set (E × V))
    (Ω₀ : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))))
    (R : Set ((E × V) × (E →L[ℝ] E))) :
    Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
  ({x | x.2.2.1 ∈ O ∧ eqMap Q x.2 ≠ 0} ∪
    (Prod.fst ⁻¹' U₁ ∩ {x | x.2 ∈ regularJets n O Q ∧ (x.1, eqProj Q x.2) ∈ R})) ∩ Ω₀

variable {H : Set V} {N₀ U₁ : Set (E × V)}
  {Ω₀ : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)))}
  {R : Set ((E × V) × (E →L[ℝ] E))}

omit [NormedSpace ℝ V] in
/-- The regular jets whose point and projection satisfy an open condition form an open set. -/
theorem isOpen_regularJets_proj (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) (hR : IsOpen R) :
    IsOpen {x : (E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) | x.2 ∈ regularJets n O Q ∧
      (x.1, eqProj Q x.2) ∈ R} := by
  have hc : ContinuousOn (fun x : (E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)) ↦
      (x.1, eqProj Q x.2)) (Prod.snd ⁻¹' regularJets n O Q) :=
    continuous_fst.continuousOn.prodMk
      ((contDiffOn_eqProj hO hQ).continuousOn.comp continuous_snd.continuousOn
        fun x hx ↦ ⟨hx.1, hx.2.1⟩)
  exact hc.isOpen_inter_preimage ((isOpen_regularJets hO hQ hidem).preimage continuous_snd) hR

omit [NormedSpace ℝ V] in
/-- These jets form an open set. -/
theorem isOpen_operatorJets (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A)) (hU₁ : IsOpen U₁) (hΩ₀ : IsOpen Ω₀)
    (hR : IsOpen R) : IsOpen (operatorJets n O Q U₁ Ω₀ R) := by
  refine (IsOpen.union ?_ ((hU₁.preimage continuous_fst).inter
    (isOpen_regularJets_proj hO hQ hidem hR))).inter hΩ₀
  exact ((continuousOn_eqMap hQ).comp continuous_snd.continuousOn
    fun x hx ↦ hx).isOpen_inter_preimage ((hO.preimage continuous_snd.fst).preimage
      continuous_snd) isOpen_compl_singleton

omit [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ E] in
/-- A defect with regular jets and its zeros in the family has its jets among them. -/
theorem fibreJet_mem_operatorJets (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P)
    (hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1))
    (hreg : ∀ q ∈ W, fibreJet g q ∈ regularJets n O Q ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S))
    (hSU₁ : S ⊆ U₁) (hgΩ₀ : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω₀)
    (hSR : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ R) :
    ∀ q ∈ W, (q, fibreJet g q) ∈ operatorJets n O Q U₁ Ω₀ R := by
  intro q hq
  refine ⟨?_, hgΩ₀ q hq⟩
  by_cases h : eqMap Q (fibreJet g q) = 0
  · have hqS := (hreg q hq).2 h
    obtain ⟨hq0, hPi, hker⟩ := hgS q hqS
    refine Or.inr ⟨hSU₁ hqS, (hreg q hq).1, ?_⟩
    rw [(defectJet_spec hfixP hq0 hPi).2.2]
    refine hSR q hqS _ hPi.one_sub ?_
    rw [← hker]
    exact (LinearMap.IsIdempotentElem.ker_eq_range_one_sub
      (congrArg ContinuousLinearMap.toLinearMap hPi.eq)).symm
  · exact Or.inl ⟨(hreg q hq).1.1, h⟩

/-- **Zeros of a segment.** When an operator smooths a defect and the jets along the segment are
among `operatorJets`, the zeros of the equation of the segment are a smoothing. -/
theorem ParamOperator.isFamilySmoothing_segment (A : ParamOperator Bx) (τ : E →L[ℝ] T)
    (hBx : IsOpen Bx) (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A))
    (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P)
    (hSB : S ⊆ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) (hg : IsSmoothAlongFibres g W)
    (hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1))
    (hreg : ∀ q ∈ W, fibreJet g q ∈ regularJets n O Q ∧ (eqMap Q (fibreJet g q) = 0 → q ∈ S))
    (hSU₁ : S ⊆ U₁) (hU₁N : ∀ q ∈ closure U₁, (τ q.1, q.2) ∈ Bx → q ∈ interior N₀)
    (hR : IsOpen R) {W' : Set (E × V)} (hW'W : W' ⊆ W)
    (hN₀W' : ∀ q ∈ N₀, (τ q.1, q.2) ∈ Bx → q ∈ W')
    (hAs : ContDiffOn ℝ ∞ (A.apply τ g) W')
    (hAH : EqOn (A.apply τ g) g (W' ∩ Prod.snd ⁻¹' H))
    (hseg : ∀ q ∈ W', ∀ t ∈ Icc (0 : ℝ) 1, (q, fibreJet g q +
      t • (fibreJet (A.apply τ g) q - fibreJet g q)) ∈ operatorJets n O Q U₁ Ω₀ R) :
    IsSmoothAlongFibres (A.segment τ g)
        {z | (z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx} ∧
      (∀ z : E × (V × I), (z.1, z.2.1) ∈ interior N₀ → (τ z.1, z.2.1) ∈ Bx →
        fibreDeriv (A.segment τ g) z ∈ O ∧ ((z.1, z.2.1), fibreJet (A.segment τ g) z) ∈ Ω₀) ∧
      (∀ z : E × (V × I), (z.1, z.2.1) ∈ interior N₀ → (τ z.1, z.2.1) ∈ Bx →
        eqMap Q (fibreJet (A.segment τ g) z) = 0 →
          (z.1, z.2.1) ∈ U₁ ∧ fibreJet (A.segment τ g) z ∈ regularJets n O Q) ∧
      IsFamilySmoothing n S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) H R
        {z | ((z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx) ∧
          eqMap Q (fibreJet (A.segment τ g) z) = 0}
        (fun z ↦ eqProj Q (fibreJet (A.segment τ g) z)) := by
  let B : Set (E × V) := (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx
  have hB : IsOpen B :=
    hBx.preimage ((τ.continuous.comp continuous_fst).prodMk continuous_snd)
  let good : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
    {x | x.2 ∈ regularJets n O Q ∧ (x.1, eqProj Q x.2) ∈ R}
  have hgood : IsOpen good := isOpen_regularJets_proj hO hQ hidem hR
  let D : Set (E × V) := interior N₀ ∩ B
  have hD : IsOpen D := isOpen_interior.inter hB
  have hDW' : D ⊆ W' := fun q hq ↦ hN₀W' q (interior_subset hq.1) hq.2
  have hgD : IsSmoothAlongFibres g D := hg.mono (hDW'.trans hW'W)
  have hAD : IsSmoothAlongFibres (A.apply τ g) D :=
    isSmoothAlongFibres_of_contDiffOn hD (hAs.mono hDW')
  obtain ⟨hh, hjet⟩ := A.segment_spec τ hD hgD hAD
  let π : E × (V × I) → E × V := fun z ↦ (z.1, z.2.1)
  have hπ : Continuous π := continuous_fst.prodMk continuous_snd.fst
  let h := A.segment τ g
  have hΩh : ∀ z ∈ π ⁻¹' D, (π z, fibreJet h z) ∈ operatorJets n O Q U₁ Ω₀ R := fun z hz ↦ by
    rw [show fibreJet h z = _ from hjet (π z) hz z.2.2]
    exact hseg _ (hDW' hz) _ z.2.2.2
  have hzero : ∀ z ∈ π ⁻¹' D, eqMap Q (fibreJet h z) = 0 →
      π z ∈ U₁ ∧ (π z, fibreJet h z) ∈ good := fun z hz h0 ↦
    (hΩh z hz).1.resolve_left fun h' ↦ h'.2 h0
  have hπD : IsOpen (π ⁻¹' D) := hD.preimage hπ
  let Z : Set (E × (V × I)) := {z | π z ∈ D ∧ eqMap Q (fibreJet h z) = 0}
  let D' : Set (E × (V × I)) := (π ⁻¹' D) ∩ (fun z ↦ (π z, fibreJet h z)) ⁻¹' good
  have hD' : IsOpen D' := (hπ.continuousOn.prodMk
    (continuousOn_fibreJet hπD hh)).isOpen_inter_preimage hπD hgood
  have hZ : Z = {z ∈ D' | eqMap Q (fibreJet h z) = 0} :=
    Set.ext fun z ↦ ⟨fun hz ↦ ⟨⟨hz.1, (hzero z hz.1 hz.2).2⟩, hz.2⟩, fun hz ↦ ⟨hz.1.1, hz.2⟩⟩
  obtain ⟨hfib, hproj⟩ := isFibrewiseSubmanifold_eqMap hO hQ hidem hD'
    (hh.mono inter_subset_left) fun z hz ↦ hz.2.1
  rw [← hZ] at hfib hproj
  -- over `H` nothing moves
  have hgg' : EqOn (A.apply τ g) g (D ∩ Prod.snd ⁻¹' H) := fun q hq ↦ hAH ⟨hDW' hq.1, hq.2⟩
  have heq : ∀ q ∈ D, q.2 ∈ H → fibreJet (A.apply τ g) q = fibreJet g q := by
    intro q hq hqH
    have hnhds : ∀ e, (e, q.2) ∈ D → {e' | (e', q.2) ∈ D} ∈ 𝓝 e := fun e he ↦
      (hD.preimage (continuous_id.prodMk continuous_const)).mem_nhds he
    have h1 : ∀ e, (e, q.2) ∈ D →
        fibreDeriv (A.apply τ g) (e, q.2) = fibreDeriv g (e, q.2) := fun e he ↦
      EventuallyEq.fderiv_eq (eventually_of_mem (hnhds e he) fun e' he' ↦ hgg' ⟨he', hqH⟩)
    exact Prod.ext (hgg' ⟨hq, hqH⟩) (Prod.ext (h1 q.1 hq)
      (EventuallyEq.fderiv_eq (eventually_of_mem (hnhds q.1 hq) fun e' he' ↦ h1 e' he')))
  have hjet₁ : ∀ q ∈ D, fibreJet h (q.1, (q.2, (1 : I))) = fibreJet (A.apply τ g) q :=
    fun q hq ↦ by
      rw [show fibreJet h (q.1, (q.2, (1 : I))) = _ from hjet q hq 1]
      simp
  have hSD : S ⊆ D := fun q hq ↦ ⟨hU₁N q (subset_closure (hSU₁ hq)) (hSB hq), hSB hq⟩
  have hmem : ∀ z, π z ∈ D → fibreJet h z = fibreJet g (π z) → (z ∈ Z ↔ π z ∈ S) := by
    intro z hz hj
    show π z ∈ D ∧ eqMap Q (fibreJet h z) = 0 ↔ _
    rw [hj]
    exact ⟨fun h' ↦ (hreg _ (hW'W (hDW' hz))).2 h'.2, fun h' ↦
      ⟨hz, (defectJet_spec hfixP (hgS _ h').1 (hgS _ h').2.1).1⟩⟩
  refine ⟨hh,
    fun z hz hzB ↦ ⟨(hΩh z ⟨hz, hzB⟩).1.elim (fun h' ↦ h'.1) fun h' ↦ h'.2.1.1,
      (hΩh z ⟨hz, hzB⟩).2⟩,
    fun z hz hzB h0 ↦ ⟨(hzero z ⟨hz, hzB⟩ h0).1, (hzero z ⟨hz, hzB⟩ h0).2.1⟩,
    ⟨hfib, fun z hz ↦ ⟨hz.1.2, (hzero z hz.1 hz.2).2.2⟩, fun z hz hzB ↦ ?_, ?_,
      fun z hz ↦ (hproj z ⟨hz.1, (hzero z hz.1 hz.2).2⟩ hz.2).1,
      fun z hz ↦ (hproj z ⟨hz.1, (hzero z hz.1 hz.2).2⟩ hz.2).2,
      fun e v ↦ ?_, ?_, fun v hv e t ↦ ?_, fun v hv e t hS' ↦ ?_⟩⟩
  · have hzU : π z ∈ closure U₁ := map_mem_closure hπ hz fun x hx ↦ (hzero x hx.1 hx.2).1
    have hzD : π z ∈ D := ⟨hU₁N _ hzU hzB, hzB⟩
    refine ⟨hzD, ?_⟩
    have hc : ContinuousAt (fun x ↦ eqMap Q (fibreJet h x)) z :=
      (((continuousOn_eqMap hQ).comp (continuousOn_fibreJet hπD hh) fun x hx ↦
        (hΩh x hx).1.elim (fun h' ↦ h'.1) fun h' ↦ h'.2.1.1)).continuousAt (hπD.mem_nhds hzD)
    have h0 := hc.continuousWithinAt.mem_closure hz (t := {0})
      fun x hx ↦ show _ ∈ ({0} : Set E) from hx.2
    rwa [closure_singleton] at h0
  · exact (contDiffOn_eqProj hO hQ).continuousOn.comp
      ((continuousOn_fibreJet hπD hh).mono fun z hz ↦ hz.1)
      fun z hz ↦ ⟨(hzero z hz.1 hz.2).2.1.1, (hzero z hz.1 hz.2).2.1.2.1⟩
  · by_cases hq : (e, v) ∈ D
    · exact hmem (e, (v, (0 : I))) hq (by
        rw [show fibreJet h _ = _ from hjet (e, v) hq 0]
        refine add_eq_left.2 ?_
        ext <;> simp)
    · exact ⟨fun h' ↦ absurd h'.1 hq, fun h' ↦ absurd (hSD h') hq⟩
  · -- smooth at time one
    let M : Set (E × V) := D ∩ (fun q ↦ (q, fibreJet (A.apply τ g) q)) ⁻¹' good
    have hM : IsOpen M := (continuousOn_id.prodMk
      (continuousOn_fibreJet hD hAD)).isOpen_inter_preimage hD hgood
    have hset : {q : E × V | (q.1, (q.2, (1 : I))) ∈ Z} =
        {q ∈ M | eqMap Q (fibreJet (A.apply τ g) q) = 0} := by
      ext q
      constructor
      · rintro ⟨hq, h0⟩
        have hd : (q, fibreJet h (q.1, (q.2, (1 : I)))) ∈ good :=
          (hzero (q.1, (q.2, (1 : I))) hq h0).2
        rw [hjet₁ q hq] at hd h0
        exact ⟨⟨hq, hd⟩, h0⟩
      · rintro ⟨⟨hq, -⟩, h0⟩
        exact ⟨hq, (congrArg (eqMap Q) (hjet₁ q hq)).trans h0⟩
    change IsSmoothFamilyOn n {q : E × V | (q.1, (q.2, (1 : I))) ∈ Z} univ
    rw [hset]
    have hAM : IsSmoothAlongFibres (A.apply τ g) M := hAD.mono inter_subset_left
    have hregM : ∀ q ∈ M, fibreJet (A.apply τ g) q ∈ regularJets n O Q := fun q hq ↦ hq.2.1
    exact isSmoothFamilyOn_zeroSet (Qf := fun x ↦ Q (fibreDeriv (A.apply τ g) x)) hM
      (((hQ.comp (contDiff_fst.comp contDiff_snd).contDiffOn fun J hJ ↦ hJ).clm_apply
        contDiff_fst.contDiffOn).comp
          ((contDiffOn_fibreJet hD (hAs.mono hDW')).mono inter_subset_left)
          fun q hq ↦ (hregM q hq).1)
      (hQ.continuousOn.comp (hAM.fibreDeriv hM).continuousOn fun x hx ↦ (hregM x hx).1)
      (fun x hx ↦ hidem _ (hregM x hx).1)
      (fun x hx ↦ DFunLike.congr_fun (hidem _ (hregM x hx).1).eq (A.apply τ g x))
      (fun x hx h0 ↦ eqMap_zero_spec hO hQ hidem hM hAM hregM hx h0)
  · by_cases hq : (e, v) ∈ D
    · exact hmem (e, (v, t)) hq (by
        rw [show fibreJet h _ = _ from hjet (e, v) hq t, heq _ hq hv]
        simp [π])
    · exact ⟨fun h' ↦ absurd h'.1 hq, fun h' ↦ absurd (hSD h') hq⟩
  · show eqProj Q (fibreJet h (e, (v, t))) = eqProj Q (fibreJet h (e, (v, 0)))
    rw [show fibreJet h (e, (v, t)) = _ from hjet (e, v) (hSD hS') t,
      show fibreJet h (e, (v, 0)) = _ from hjet (e, v) (hSD hS') 0, heq _ (hSD hS') hv]
    simp

/-- **Smoothing by an operator.** A family with a defect whose equation has regular jets and its
zeros in the family, over an open set of times and parameters, inside a set compact over compact
subsets of it, is smoothed by an operator in the parameter: the zeros of the equation of the
segment are a smoothing, keeping an open condition on jets and one on points and projections, and
staying in a given neighbourhood of the family; the reparametrisations that matter stay in a
given neighbourhood of the diagonal of parameters. -/
theorem exists_operatorSmoothing [FiniteDimensional ℝ T] [FiniteDimensional ℝ V]
    (τ : E →L[ℝ] T) (hBx : IsOpen Bx) (hO : IsOpen O) (hQ : ContDiffOn ℝ ∞ Q O)
    (hidem : ∀ A ∈ O, IsIdempotentElem (Q A))
    (hfixP : ∀ P, IsIdempotentElem P → P ∈ O ∧ Q P = P)
    (hSB : S ⊆ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx)
    (hW : IsOpen W) (hg : IsSmoothAlongFibres g W)
    (hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1))
    (hreg : ∀ q ∈ W, fibreJet g q ∈ regularJets n O Q ∧
      (eqMap Q (fibreJet g q) = 0 → q ∈ S))
    {H : Set V} (hH : IsClosed H)
    (hgH : IsCommonRelSmooth (ι := Unit) (fun _ ↦ g) (fun _ ↦ W) H)
    {N₀ : Set (E × V)} (hN₀W : N₀ ⊆ W)
    (hN₀ : ∀ K ⊆ Bx, IsCompact K → IsCompact (N₀ ∩ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' K))
    {U₁ : Set (E × V)} (hU₁ : IsOpen U₁) (hSU₁ : S ⊆ U₁)
    (hU₁N : ∀ q ∈ closure U₁, (τ q.1, q.2) ∈ Bx → q ∈ interior N₀)
    {Ω₀ : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)))} (hΩ₀ : IsOpen Ω₀)
    (hgΩ₀ : ∀ q ∈ W, (q, fibreJet g q) ∈ Ω₀)
    {Dg : Set ((E × V) × V)} (hDg : IsOpen Dg) (hgDg : ∀ q ∈ W, (q, q.2) ∈ Dg)
    {R : Set ((E × V) × (E →L[ℝ] E))} (hR : IsOpen R)
    (hSR : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ R) :
    ∃ A : ParamOperator Bx,
      (∀ q ∈ interior N₀, (τ q.1, q.2) ∈ Bx → ∀ a i, A.weight a (τ q.1, q.2) ≠ 0 →
        (q.1, A.shift a i q.2) ∈ W ∧ (q, A.shift a i q.2) ∈ Dg) ∧
      IsSmoothAlongFibres (A.segment τ g)
        {z | (z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx} ∧
      (∀ z : E × (V × I), (z.1, z.2.1) ∈ interior N₀ → (τ z.1, z.2.1) ∈ Bx →
        ((z.1, z.2.1), fibreJet (A.segment τ g) z) ∈ Ω₀) ∧
      (∀ z : E × (V × I), (z.1, z.2.1) ∈ interior N₀ → (τ z.1, z.2.1) ∈ Bx →
        eqMap Q (fibreJet (A.segment τ g) z) = 0 →
          (z.1, z.2.1) ∈ U₁ ∧ fibreJet (A.segment τ g) z ∈ regularJets n O Q) ∧
      IsFamilySmoothing n S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) H R
        {z | ((z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx) ∧
          eqMap Q (fibreJet (A.segment τ g) z) = 0}
        (fun z ↦ eqProj Q (fibreJet (A.segment τ g) z)) := by
  obtain ⟨A, hA⟩ := exists_paramOperator (ι := Unit) (fun _ ↦ τ) hBx (fun _ ↦ hW) (fun _ ↦ hg)
    hH hgH (N := fun _ ↦ N₀) (fun _ ↦ hN₀W) (fun _ ↦ hN₀)
    (fun _ ↦ isOpen_operatorJets (n := n) hO hQ hidem hU₁ hΩ₀ hR)
    (fun _ ↦ fibreJet_mem_operatorJets hfixP hgS hreg hSU₁ hgΩ₀ hSR)
    (D := fun _ ↦ Dg) (fun _ ↦ hDg) fun _ ↦ hgDg
  obtain ⟨W', -, hW'W, -, hN₀W', hshift, hAs, hAH, hseg⟩ := hA ()
  obtain ⟨hh, hΩh, hz, hsm⟩ := A.isFamilySmoothing_segment τ hBx hO hQ hidem hfixP hSB hg hgS
    hreg hSU₁ hU₁N hR hW'W hN₀W' hAs hAH hseg
  exact ⟨A, fun q hq hqB ↦ hshift q (hN₀W' q (interior_subset hq) hqB), hh,
    fun z hz hzB ↦ (hΩh z hz hzB).2, hz, hsm⟩

end CobordismSingularities.Excision
