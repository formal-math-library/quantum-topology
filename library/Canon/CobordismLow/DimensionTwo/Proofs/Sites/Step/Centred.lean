import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Extremum.Centre
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Model.Coordinates
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.Extrema
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Step.MorseAttached

/-!
# The Morse steps have one new point in each member

The bordisms which are one allowed part of a step have one new point in each member, as soon as a
part with the new form has one critical point in each member and no old data there.  This holds at
the steps of minima and of maxima: the centres of extremum forms are unique and continuous, and
the Hessian there has the sign of the form.

## Main results

* `CobordismLow.Sites.not_surjects_of_not_isCriticalIn`: points off a condition are critical.
* `CobordismLow.Sites.isCentredStep_singleSub`: the criterion.
* `CobordismLow.Sites.IsPatchOf.extremum_criticalData`: the Hessian at a centre.
* `CobordismLow.Sites.isCentredStep_minimumStepSub`, `isCentredStep_maximumStepSub`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism HigherCat
open CobordismLow.DimensionTwo.Framed
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.Sites

open Opens (fieldBord value)
open CobordismLow.DimensionTwo.Generation (noCriticalSub birthSub)

variable {m N : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
  {σ : StructuredFamily (fieldStructure labelType) m k a}

/-- A point where a condition on critical data fails is critical for the last time. -/
theorem not_surjects_of_not_isCriticalIn {Q : CriticalData → Prop} {p : σ.family.total}
    (h : ¬ IsCriticalIn Q σ p) :
    ¬ SurjectsOntoTimesFrom (verticalTangent σ.family.total p.1) 1 := fun hs ↦
  h fun c hc hcrit ↦ absurd hcrit ((Slices.forall_frameChart_iff_surjects σ p).2 hs c hc)

/-- The bordisms which are one allowed part at a step have one new point in each member when a
part with the new form has one critical point in each member, continuously, with data which are
not old. -/
theorem isCentredStep_singleSub {Q Q₀ : CriticalData → Prop} {Φ : Tower.PartProperty labelType}
    (hQ₀ : IsOpenCondition Q₀) (hG : Tower.IsPartProperty (stepPart Q Q₀ Φ))
    (hle : ∀ J, Q₀ J → Q J)
    (hres : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure labelType) m k a) (W : Set (Point 2 a.len)),
        σ.family.total ⊆ W → Φ σ W → Φ σ univ)
    (hcentre : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure labelType) m k a), Φ σ univ → ∀ e s, IsCentre σ e s →
        ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient 2, Continuous c ∧
          ∀ q : Point 2 a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2)
    (hnew : ∀ {m : ℕ} {k : Fin 2 → ℕ} {a : SimplexCategory}
      (σ : StructuredFamily (fieldStructure labelType) m k a), Φ σ univ →
        ∀ (p : σ.family.total) (c : ℝ × ℝ → Bordism.Ambient 2),
          IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
          fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0 →
          Q (criticalData c (value σ p).2) → ¬ Q₀ (criticalData c (value σ p).2)) :
    IsCentredStep (isPointProperty_isCriticalIn hQ₀) (Tower.singleSub hG) where
  le := criticalSub_le_singleSub hG hle
  isBetweenAll {d L z p} _ hp := by
    obtain ⟨hmem, hne⟩ := hp
    exact ⟨hmem, fun i ↦ isBetween_of_not_surjects hmem (Fin.le_last i)
      (not_surjects_of_not_isCriticalIn (p := ⟨p, hmem⟩) hne)⟩
  exists_centre {d L z p} hz hp := by
    obtain ⟨hmem, hne⟩ := hp
    obtain ⟨hQ, hQ₀'⟩ := (mem_singleSub_stepPart_iff hG hres).1 hz
    have hΦ := hQ₀'.resolve_left fun h ↦ hne (h ⟨p, hmem⟩ trivial)
    obtain ⟨c, hc, hiff⟩ := hcentre _ hΦ p.1 p.2
      ⟨hmem, not_surjects_of_not_isCriticalIn (p := ⟨p, hmem⟩) hne⟩
    refine ⟨c, hc, fun q ↦ ?_⟩
    rw [← hiff q]
    refine ⟨fun ⟨hq, hq'⟩ ↦ ⟨hq, not_surjects_of_not_isCriticalIn (p := ⟨q, hq⟩) hq'⟩,
      fun ⟨hq, hns⟩ ↦ ⟨hq, fun hcrit ↦ ?_⟩⟩
    obtain ⟨ch, hch, hzero⟩ : ∃ ch, IsFrameChart _ _ _ ch ∧
        fderiv ℝ (fun ξ ↦ (ch ξ).2 1) 0 = 0 := by
      by_contra hno
      push Not at hno
      exact hns ((Slices.forall_frameChart_iff_surjects _ ⟨q, hq⟩).1 hno)
    exact hnew _ hΦ ⟨q, hq⟩ ch hch hzero (hQ ⟨q, hq⟩ trivial ch hch hzero) (hcrit ch hch hzero)

/-- An extremum form has at most one centre in each member, continuously. -/
theorem exists_centre_extremumFormPart {ε : ℝ} (h : extremumFormPart ε σ univ)
    (e : Bordism.Ambient 2) (s : Canon.TopologicalSimplex a.len) (he : IsCentre σ e s) :
    ∃ c : Canon.TopologicalSimplex a.len → Bordism.Ambient 2, Continuous c ∧
      ∀ q : Point 2 a.len, IsCentre σ q.1 q.2 ↔ q.1 = c q.2 :=
  have hσ := IsExtremum.of_exists h he
  ⟨centre σ, hσ.continuous_centre, fun _ ↦
    ⟨hσ.eq_centre, fun e ↦ e ▸ hσ.isCentre_centre _⟩⟩

/-- Along a plane chart the Hessian of the last time of an extremum form has the sign of the
form. -/
theorem IsPatchOf.extremum_planeChart_posDef {M : Set (Point 2 a.len)}
    {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ} {ε : ℝ}
    (hφ : IsPatchOf M univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (ht : ∀ q ∈ dom, (φ q).2 1 = F q) {q : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len}
    (hq : q ∈ dom) {u : Fin 2 → Fin 2 → ℝ} (hu : LinearIndependent ℝ u) {w : ℝ × ℝ} (hw : w ≠ 0) :
    0 < ε * fderiv ℝ (fderiv ℝ fun η ↦ (planeChart φ q u η).2 1) 0 w w := by
  have hA : ∀ ξ, HasFDerivAt (fun ξ ↦ q.1 + frameMap u ξ) (frameMap u) ξ := fun ξ ↦
    (frameMap u).hasFDerivAt.const_add q.1
  have hev : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), (planeChart φ q u ξ).2 1 = F (q.1 + frameMap u ξ, q.2) := by
    filter_upwards [((hA 0).continuousAt.prodMk continuousAt_const).eventually
      (hφ.isOpen.mem_nhds (show (q.1 + frameMap u 0, q.2) ∈ dom by simpa using hq))] with ξ hξ
    exact ht _ hξ
  have hd : fderiv ℝ (fun ξ ↦ (planeChart φ q u ξ).2 1) =ᶠ[𝓝 0]
      fun ξ ↦ (fibreDeriv F (q.1 + frameMap u ξ, q.2)).comp (frameMap u) := by
    filter_upwards [hev.eventually_nhds] with ξ hξ
    rw [EventuallyEq.fderiv_eq (hξ : (fun ξ ↦ (planeChart φ q u ξ).2 1) =ᶠ[𝓝 ξ] _)]
    exact (HasFDerivAt.comp (g := fun x ↦ F (x, q.2)) ξ
      (hF.hasFDerivAt (q := (q.1 + frameMap u ξ, q.2)) trivial) (hA ξ)).fderiv
  have h₂ : HasFDerivAt
      (fun ξ ↦ (fibreDeriv F (q.1 + frameMap u ξ, q.2)).comp (frameMap u))
      ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (Fin 2 → ℝ) ℝ).flip (frameMap u) ∘L
        (fibreDeriv (fibreDeriv F) q ∘L frameMap u)) 0 := by
    have h' : HasFDerivAt (fun x ↦ fibreDeriv F (x, q.2)) (fibreDeriv (fibreDeriv F) q)
        (q.1 + frameMap u 0) := by
      rw [map_zero, add_zero]
      exact (hF.fibreDeriv isOpen_univ).hasFDerivAt (q := q) trivial
    exact ((ContinuousLinearMap.compL ℝ (ℝ × ℝ) (Fin 2 → ℝ) ℝ).flip
      (frameMap u)).hasFDerivAt.comp (0 : ℝ × ℝ)
        (HasFDerivAt.comp (g := fun x ↦ fibreDeriv F (x, q.2)) (0 : ℝ × ℝ) h' (hA 0))
  rw [hd.fderiv_eq, h₂.fderiv]
  refine hsign q (frameMap u w) fun h0 ↦ hw ?_
  have := Fintype.linearIndependent_iff.1 hu ![w.1, w.2]
    (by simpa [Fin.sum_univ_two, frameMap_apply] using h0)
  exact Prod.ext (this 0) (this 1)

/-- **The Hessian at a critical point of an extremum form** has the sign of the form and positive
determinant. -/
theorem IsPatchOf.extremum_criticalData {dom : Set ((Fin 2 → ℝ) × Canon.TopologicalSimplex a.len)}
    {φ : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → (Fin N → ℝ) × (Fin 2 → ℝ)}
    {F : (Fin 2 → ℝ) × Canon.TopologicalSimplex a.len → ℝ} {ε : ℝ}
    (hφ : IsPatchOf σ.family.total univ dom φ) (hF : IsSmoothAlongFibres F univ)
    (hsign : ∀ q v, v ≠ 0 → 0 < ε * fibreDeriv (fibreDeriv F) q v v)
    (ht : ∀ q ∈ dom, (φ q).2 1 = F q)
    {p : σ.family.total} {c : ℝ × ℝ → Bordism.Ambient 2}
    (hc : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 1) 0 = 0) :
    0 < ε * (criticalData c (value σ p).2).hessVV ∧ 0 < (criticalData c (value σ p).2).det := by
  obtain ⟨q, hq, hqp⟩ : p.1 ∈ (fun q ↦ inclPoint N (φ q, q.2)) '' dom := by
    rw [hφ.image_eq]
    exact ⟨trivial, p.2⟩
  obtain rfl : ⟨_, (hφ.mem_inter hq).2⟩ = p := Subtype.ext hqp
  set p : σ.family.total := ⟨_, (hφ.mem_inter hq).2⟩
  set M := coordinateFrame σ φ q
  have hM : ∀ j, inclLinear 2 N (fibreDeriv φ q (M j)) = (value σ p).1 j :=
    fun j ↦ hφ.fibreDeriv_frame hq j
  have hMli : LinearIndependent ℝ M := by
    refine LinearIndependent.of_comp ((inclLinear 2 N).comp (fibreDeriv φ q)).toLinearMap ?_
    convert ((σ.str : TangentField labelType σ.family.total).isAdmissible p).1 using 1
    exact funext hM
  set c₀ := planeChart φ q M
  have hc₀ : IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c₀ := by
    rw [show p.1.1 = inclLinear 2 N (φ q) by simp [p, inclPoint_eq],
      show p.1.2 = q.2 by simp [p, inclPoint_eq]]
    refine isFrameChart_planeChart hφ.smooth hφ.isOpen hq (fun e he ↦ ?_) hM
    have := (hφ.mem_inter he).2
    rwa [inclPoint_eq] at this
  have hQ : IsKernelDetermined fun J : CriticalData ↦ 0 < ε * J.hessVV ∧ 0 < J.det :=
    fun z z' _ h₁ _ _ h ↦ by
      simpa [ofJet, CriticalData.hessVV, CriticalData.det, CriticalData.hessXX,
        CriticalData.hessXV, h₁] using h
  refine (criticalData_congr hQ p hc hc₀ hcrit).2 ?_
  have hpos : ∀ w : ℝ × ℝ, w ≠ 0 →
      0 < ε * fderiv ℝ (fderiv ℝ fun η ↦ (c₀ η).2 1) 0 w w :=
    fun _ ↦ hφ.extremum_planeChart_posDef hF hsign ht hq hMli
  have hcd := criticalData_eq_ofJet hc₀.contDiffAt_snd (value σ p).2
  rw [hcd]
  have hsym : fderiv ℝ (fderiv ℝ fun η ↦ (c₀ η).2 1) 0 (0, 1) (1, 0) =
      fderiv ℝ (fderiv ℝ fun η ↦ (c₀ η).2 1) 0 (1, 0) (0, 1) :=
    ((contDiffAt_lastTime hc₀.contDiffAt_snd).of_le (m := 2)
      (by norm_num)).isSymmSndFDerivAt (by simp) _ _
  simp only [CriticalData.det, CriticalData.hessVV, CriticalData.hessXX, CriticalData.hessXV,
    ofJet, chartJet]
  set B := fderiv ℝ (fderiv ℝ fun η ↦ (c₀ η).2 1) 0
  have hvv : 0 < ε * B (0, 1) (0, 1) := hpos (0, 1) (by simp)
  have h := hpos (B (0, 1) (0, 1), - B (1, 0) (0, 1)) fun e ↦ by
    simp [show B (0, 1) (0, 1) = 0 from congrArg Prod.fst e] at hvv
  have hw : ((B (0, 1) (0, 1), - B (1, 0) (0, 1)) : ℝ × ℝ) =
      B (0, 1) (0, 1) • (1, 0) + (- B (1, 0) (0, 1)) • (0, 1) := by ext <;> simp
  rw [hw] at h
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym] at h
  refine ⟨hvv, (mul_pos_iff_of_pos_left hvv).1 (h.trans_eq ?_)⟩
  ring

/-- **The step of minima** has one new point in each member. -/
theorem isCentredStep_minimumStepSub :
    IsCentredStep (isPointProperty_isCriticalIn isOpenCondition_false) minimumStepSub :=
  isCentredStep_singleSub isOpenCondition_false isPartProperty_minimumStep
    (fun _ ↦ False.elim) (fun σ W hW h ↦ extremumFormPart_univ σ W hW h)
    (fun _ h e s he ↦ exists_centre_extremumFormPart h e s he)
    fun _ _ _ _ _ _ _ ↦ not_false

/-- **The step of maxima** has one new point in each member. -/
theorem isCentredStep_maximumStepSub :
    IsCentredStep (isPointProperty_isCriticalIn isOpenCondition_birthZeroOne) maximumStepSub :=
  isCentredStep_singleSub isOpenCondition_birthZeroOne isPartProperty_maximumStep
    (fun _ h ↦ h.imp_right fun h ↦ h.imp_right Or.inl)
    (fun σ W hW h ↦ extremumFormPart_univ σ W hW h)
    (fun _ h e s he ↦ exists_centre_extremumFormPart h e s he)
    fun σ h p c hc hcrit _ hold ↦ by
      obtain ⟨N, dom, φ, F, hφ, hF, hsign, ht⟩ := h
      obtain ⟨hvv, hdet⟩ := hφ.extremum_criticalData hF hsign ht hc hcrit
      rcases hold with h₀ | h₀ | h₀
      · linarith [h₀.1]
      · linarith [h₀.1]
      · linarith [h₀.1]

end CobordismLow.Sites
