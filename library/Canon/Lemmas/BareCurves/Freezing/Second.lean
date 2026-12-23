/-
A path of almost complex structures for which a holomorphic curve stays rigid.
-/
import Canon.Lemmas.BareCurves.Freezing.FormFields
import Canon.Lemmas.BareCurves.Freezing.OperatorPath
import Canon.Lemmas.BareCurves.Freezing.RigidSections
import Canon.Lemmas.BareCurves.Freezing.TubeFields
import Canon.Lemmas.BareCurves.RealVolumes

/-!
# From structures that depend on the curve to one structure

A holomorphic curve is rigid for structures that depend on the curve.  The structures move, and so
does the way in which they depend on the curve, until there is one structure for all curves; the
curve stays holomorphic and rigid all the time.

## Main results

* `BareCurves.exists_familyForms`: the terms of the parameters in the equation of a curve.
* `BareCurves.IsRigidFor.exists_path`
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {J : EndoField E X} {i : M → X} {P : Type}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {J' : P → EndoField E X}

/-- The terms of the equation of a curve for the parameters of a family are combinations of finitely
many forms. -/
theorem exists_familyForms {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {u : S → X}
    (hJ' : IsSmoothFamily J' 0) (hu : IsBorderedCurve (J' 0) i u) {π : S → E →L[ℝ] E}
    (hπ : IsSubbundle (J' 0) i u π) {C : Set X} (hC : IsClosed C)
    (hJC : ∀ᶠ e in 𝓝 0, ∀ x ∉ C, J' e x = J x) :
    ∃ (n : ℕ) (h : Fin n → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (β : P →L[ℝ] Fin n → ℝ),
      (∀ l, h l ∈ bundleForms (J' 0) u π ∧ tsupport (h l) ⊆ u ⁻¹' C) ∧ ∀ e p b,
        π p (fderiv ℝ (fun e => structureAt (J' e) (u p) (curveDeriv u p (turn b))) 0 e) =
          ∑ l, β e l • h l p b := by
  obtain ⟨g, hg⟩ := IsSheetFamily.exists_form (J' := fun e _ => J' e) (e₀ := 0)
    ⟨fun _ => hJ', fun _ => .of_forall fun _ => rfl⟩ hu fun _ => .of_forall fun _ => rfl
  have hg' (e : P) (p b) : fderiv ℝ (fun e => structureAt (J' e) (u p)
      (curveDeriv u p (turn b))) 0 e = (g e).1 p b := by
    have h1 := hg e 0 p b
    rwa [sheetEquation, add_right_inj] at h1
  have hgC (e : P) (p) (hp : u p ∉ C) : (g e).1 p = 0 := by
    refine ContinuousLinearMap.ext fun b => ?_
    have h2 : (fun e => structureAt (J' e) (u p) (curveDeriv u p (turn b))) =ᶠ[𝓝 0]
        fun _ => structureAt J (u p) (curveDeriv u p (turn b)) :=
      hJC.mono fun e he => congrArg (fun L : E →L[ℝ] E => L _) (he _ hp)
    rw [← hg', h2.fderiv_eq, fderiv_const_apply]
    rfl
  let b := Module.finBasis ℝ P
  refine ⟨_, fun l p => (π p).comp ((g (b l)).1 p), b.equivFunL, fun l => ⟨⟨contMDiff_field_apply
    hu.contMDiff hπ.isSmoothAlong (Bundle.contMDiff_proj _) (g (b l)).2.1, fun p v =>
      ⟨hπ.apply_apply p _, ?_⟩⟩, closure_minimal (fun p hp => by_contra fun h1 => hp ?_)
        (hC.preimage hu.contMDiff.continuous)⟩, fun e p v => ?_⟩
  · rw [ContinuousLinearMap.comp_apply, ((g (b l)).2.2 p v).2, map_neg, hπ.map_structure]
    rfl
  · simp only [hgC _ p h1, ContinuousLinearMap.comp_zero]
  · rw [hg']
    conv_lhs => rw [← b.sum_equivFun e, map_sum]
    simp

variable [T2Space X] [IsManifold (𝓡 3) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V}
  {u : BareMap (range i)} {m : ℕ} {f : Fin m → X → ℝ}

/-- **A path to one structure**: the curve `u` is rigid for the structures `J'`, which depend on the
values of the functions `f` on the curve.  Then there are further fields and functions, and a path
of structures and of such dependences for which `u` stays rigid, to one structure for all curves. -/
theorem IsRigidFor.exists_path (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : IsAlmostComplexStructure J) (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i)
    (hc : IsClosed (range i)) (hu : IsClean E u) [Nonempty u.carrier] (hJ' : IsSmoothFamily J' 0)
    (hσ' : σ.IsTamed (J' 0)) {Ω : ∀ x : X, TangentSpace 𝓘(ℝ, E) x [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolumeForm (J' 0) i Ω) (huJ : u.IsHolomorphic fun _ => J' 0) {O : Set X}
    (hO : IsOpen O) (huO : ∀ p, ∃ q ∈ connectedComponent p, u.toFun q ∈ O) {C : Set X}
    (hC : IsClosed C) (hCi : Disjoint C (range i)) (hCO : C ⊆ O)
    (hJC : ∀ᶠ e in 𝓝 0, ∀ x ∉ C, J' e x = J x) {q : Fin m → u.carrier}
    (hq : IsPeak (E := E) u.toFun f q) {B₀ : (Fin m → ℝ) →L[ℝ] P}
    (h : IsRigidFor i J' 0 u.toFun fun ξ => B₀ (peakDeriv u.toFun f q ξ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (N k : ℕ) (R : Fin N → EndoField E X) (g : Fin k → X → ℝ) (q' : Fin k → u.carrier)
      (s : Fin m → Fin k) (c : ℝ → Fin N → ℝ) (B : ℝ → (Fin k → ℝ) →L[ℝ] P × (Fin N → ℝ)),
      (∀ j x, IsSmoothEndoAt (R j) x) ∧
      (∃ C ⊆ O, IsCompact C ∧ Disjoint C (range i) ∧ ∀ j, ∀ x ∉ C, R j x = 0) ∧
      IsPeak (E := E) u.toFun g q' ∧ (∀ j, g (s j) = f j) ∧ Continuous c ∧ Continuous B ∧
      c 0 = 0 ∧ (∀ x, B 0 x = (B₀ (x ∘ s), 0)) ∧ B 1 = 0 ∧ ∀ t,
        IsSmoothFamily (fun e : P × (Fin N → ℝ) => movedField R (J' e.1) e.2) (0, c t) ∧
        (∀ p, movedField R (J' 0) (c t) (u.toFun p) = J' 0 (u.toFun p)) ∧
        (∀ x, IsWithin σ J ε x (movedField R (J' 0) (c t) x) (J' 0 x)) ∧
        IsRigidFor i (fun e : P × (Fin N → ℝ) => movedField R (J' e.1) e.2) (0, c t) u.toFun
          fun ξ => B t (peakDeriv u.toFun g q' ξ) := by
  obtain ⟨O₁, hO₁, hJO₁, -⟩ := id hJ'
  have hJ0 := hJO₁ 0 (mem_of_mem_nhds hO₁)
  have hu' : IsBorderedCurve (J' 0) i u.toFun :=
    isBorderedCurve_of_isHolomorphic hi hJ0 hσ' huJ hu.2.2.1
  obtain ⟨K, hK⟩ := exists_isNormalProjection hu'
  obtain ⟨hI, -⟩ := hK.isNormalRotation hu' hK.isSmoothAlong hK.apply_apply hK.apply_apply
    hK.map_structure
  set I : u.carrier → E →L[ℝ] E := fun p => (structureAt (J' 0) (u.toFun p)).comp (K p)
  obtain ⟨hπ, -⟩ := isSubbundle_normal hu' hI
  have hker := neg_comp_apply_eq_zero_iff hI
  have hΩ' := hΩ.isRealVolume hu.1
  -- the open set of the curve
  let O' : Set u.carrier := (𝓡∂ 2).interior u.carrier ∩ u.toFun ⁻¹' O
  have hO' : IsOpen O' := ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)).inter
    (hO.preimage hu.1.continuous)
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) u.carrier
  have hne (p : u.carrier) : (connectedComponent p ∩ O').Nonempty := by
    obtain ⟨q, hq, hqO⟩ := huO p
    obtain ⟨r, ⟨hr, hrO⟩, hri⟩ := ((𝓡∂ 2).dense_interior (M := u.carrier)).inter_open_nonempty _
      (isOpen_connectedComponent.inter (hO.preimage hu.1.continuous)) ⟨q, hq, hqO⟩
    exact ⟨r, hr, hri, hrO⟩
  have hOi (p) (hp : p ∈ O') : u.toFun p ∈ O \ range i := ⟨hp.2, hu.2.2.2 p hp.1⟩
  -- the terms of the given family
  obtain ⟨n₀, h₀, β₀, hh₀, hβ₀⟩ := exists_familyForms hJ' hu' hπ hC hJC
  have hCO' : u.toFun ⁻¹' C ⊆ O' := fun p hp => ⟨by_contra fun h1 => by
    rw [← mem_compl_iff, (𝓡∂ 2).compl_interior] at h1
    exact hCi.notMem_of_mem_left hp (u.mapsTo_boundary h1), hCO hp⟩
  let a₀ (j : Fin m) : E →L[ℝ] ℝ := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (f j) (u.toFun (q j))
  have hβ₀' (w : u.carrier → E) (p b) : pointTerm q a₀ h₀ (β₀.comp B₀) w p b =
      (-(I p).comp (I p)) (fderiv ℝ (fun e => structureAt (J' e) (u.toFun p)
        (curveDeriv u.toFun p (turn b))) 0 (B₀ (peakDeriv u.toFun f q w))) := by
    rw [hβ₀]
    simp [pointTerm]
    rfl
  obtain ⟨R₀, hR₀, k, n, q₁, a₁, h₁, hq₁, hh₁, c, B, hcc, hBc, hc0, hB1, hc1, hB0, hrig⟩ :=
    exists_operatorPath hu' hI hΩ' hO' hne (q₀ := q) (a₀ := a₀) (h₀ := h₀)
      (fun j => ⟨hq.mem_interior j, fun e => congrFun (hq.peakDeriv_eq_zero hu.1
        (ξ := fun p => curveDeriv u.toFun p e) fun p => ⟨e, rfl⟩) j⟩)
      (fun l => ⟨(hh₀ l).1, (hh₀ l).2.trans hCO'⟩) (B₀ := β₀.comp B₀) fun w hw hw' =>
        (isRigidFor_iff hu' hI hJ0 (fun _ => rfl) fun ξ w h =>
          congrArg B₀ (hq.peakDeriv_eq hu.1 h)).1 h w hw fun p b => by
            have h1 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L b) (hw' p)
            rw [sheetEquation, ← hker, map_add, ← hβ₀']
            refine Eq.trans ?_ h1
            simp [bundleOperator]
  -- the fields of endomorphisms and the new peaks
  obtain ⟨T, hT, ⟨C₁, hC₁, hC₁c, hTC⟩, hTu, hTc⟩ := exists_tubeFields hJ hσ hσ' hu' hI
    (fun k => (hR₀ k).1) (hO.sdiff hc) (fun k p hp => ⟨((hR₀ k).2 hp).1, hOi p ((hR₀ k).2 hp),
      fun q hq => hu.2.1 hq⟩) hε
  obtain ⟨N', R', Λ, hR', ⟨C₂, hC₂, hC₂c, hRC⟩, hΛ⟩ := exists_formFields hJ0 hu.1
    (fun p _ q hq => hu.2.1 hq) hu.2.2.1 hu'.isHolomorphic (hO.sdiff hc) (h := h₁) fun l =>
      ⟨⟨(hh₁ l).1.1, fun p v => ⟨rfl, ((hh₁ l).1.2 p v).2⟩⟩, fun p hp =>
        ⟨((hh₁ l).2 hp).1, hOi p ((hh₁ l).2 hp)⟩⟩
  choose f₁ hf₁ hf₁q hf₁a using fun j => exists_forall_lt hw hu.1 (hq₁ j).1 (hu.2.2.1 _)
    (fun p hp => hu.2.1 hp) (hq₁ j).2
  -- the path
  let φ (t : ℝ) : ℝ := max 0 (min 1 (2 * t))
  let ψ (t : ℝ) : ℝ := max 0 (2 * t - 1)
  let r₁ : (Fin (m + k) → ℝ) →L[ℝ] Fin m → ℝ := .pi fun j => .proj (Fin.castAdd k j)
  let r₂ : (Fin (m + k) → ℝ) →L[ℝ] Fin k → ℝ := .pi fun j => .proj (Fin.natAdd m j)
  let ι : (Fin N' → ℝ) →L[ℝ] Fin (2 + N') → ℝ := .pi (Fin.append (fun _ => 0) .proj)
  let c' (t : ℝ) : Fin (2 + N') → ℝ := Fin.append (c (ψ t)) 0
  let B' (t : ℝ) : (Fin (m + k) → ℝ) →L[ℝ] P × (Fin (2 + N') → ℝ) :=
    (1 - φ t) • (ContinuousLinearMap.inl ℝ P _).comp (B₀.comp r₁) +
      φ t • (ContinuousLinearMap.inr ℝ P _).comp (ι.comp (Λ.comp ((B (ψ t)).comp r₂)))
  have hmoved (t : ℝ) : movedField (Fin.append T R') (J' 0) (c' t) =
      movedField T (J' 0) (c (ψ t)) := by
    funext x
    simp only [movedField, Fin.sum_univ_add, c', Fin.append_left, Fin.append_right, Pi.zero_apply,
      zero_smul, Finset.sum_const_zero, add_zero]
    rfl
  have hRs (j x) : IsSmoothEndoAt (Fin.append T R' j) x :=
    Fin.addCases (fun j => by simpa using hT j x) (fun j => by simpa using hR' j x) j
  have hRC' (j) (x) (hx : x ∉ C₁ ∪ C₂) : Fin.append T R' j x = 0 :=
    Fin.addCases (fun j => by simpa using hTC j x fun h => hx (.inl h))
      (fun j => by simpa using hRC j x fun h => hx (.inr h)) j
  have hdisj : Disjoint (C₁ ∪ C₂) (range i) :=
    disjoint_left.2 fun x hx => (union_subset hC₁ hC₂ hx).2
  have hpeak : IsPeak (E := E) u.toFun (Fin.append f f₁) (Fin.append q q₁) :=
    { contMDiff := Fin.addCases (fun j => by simpa using hq.contMDiff j) fun j => by
        simpa using hf₁ j
      mem_interior := Fin.addCases (fun j => by simpa using hq.mem_interior j) fun j => by
        simpa using (hq₁ j).1
      lt := Fin.addCases (fun j => by simpa using hq.lt j) fun j => by simpa using hf₁q j }
  have hu₀ (t p) : movedField (Fin.append T R') (J' 0) (c' t) (u.toFun p) = J' 0 (u.toFun p) := by
    rw [hmoved]
    exact movedField_eq fun k => .inr (hTu k p)
  have hψ : Continuous ψ := by fun_prop
  have hφ : Continuous φ := by fun_prop
  have hφψ (t) : φ t = 1 ∨ ψ t = 0 := by
    obtain h | h := le_total 1 (2 * t)
    · exact .inl (by simp [φ, h])
    · exact .inr (by simpa [ψ] using h)
  have hr₁ (w : u.carrier → E) :
      r₁ (peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) w) = peakDeriv u.toFun f q w :=
    congrArg₂ (fun f q => peakDeriv u.toFun f q w) (funext (Fin.append_left f f₁))
      (funext (Fin.append_left q q₁))
  have hr₂ (w : u.carrier → E) : r₂ (peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) w) =
      fun j => a₁ j (w (q₁ j)) :=
    (congrArg₂ (fun f q => peakDeriv u.toFun f q w) (funext (Fin.append_right f f₁))
      (funext (Fin.append_right q q₁))).trans (funext fun j => hf₁a j _)
  refine ⟨2 + N', m + k, Fin.append T R', Fin.append f f₁, Fin.append q q₁, Fin.castAdd k, c', B',
    hRs, ⟨C₁ ∪ C₂, fun x hx => (union_subset hC₁ hC₂ hx).1, hC₁c.union hC₂c, hdisj, hRC'⟩, hpeak,
    fun j => Fin.append_left f f₁ j, ?_, ?_, ?_, ?_, ?_, fun t => ⟨?_, hu₀ t, fun x => ?_, ?_⟩⟩
  · have h1 : Continuous fun t => c (ψ t) := hcc.comp hψ
    refine continuous_pi (Fin.addCases (fun j => ?_) fun j => ?_)
    · simpa only [c', Fin.append_left] using continuous_pi_iff.1 h1 j
    · simpa only [c', Fin.append_right] using continuous_const
  · exact ((continuous_const.sub hφ).smul continuous_const).add (hφ.smul (continuous_const.clm_comp
      (continuous_const.clm_comp (continuous_const.clm_comp
        ((hBc.comp hψ).clm_comp continuous_const)))))
  · exact funext (Fin.addCases (fun j => by simp [c', ψ, hc0]) fun j => by simp [c'])
  · intro x
    simp [B', φ]
    rfl
  · have h1 : ψ 1 = 1 := by norm_num [ψ]
    simp [B', φ, h1, hB1]
  · refine IsTemplate.isSmoothFamily_movedField (L := range i) ⟨hRs, C₁ ∪ C₂, hC₁c.union hC₂c,
      hdisj, hRC'⟩ hJ' (isUnit_of_movedField (J := J' 0) ?_)
    rw [hmoved]
    exact (hTc _ (hc1 _)).1
  · rw [hmoved]
    exact (hTc _ (hc1 _)).2.2.1 x
  · let β (ξ : u.carrier → E) : P × (Fin (2 + N') → ℝ) :=
      B' t (peakDeriv u.toFun (Fin.append f f₁) (Fin.append q q₁) ξ)
    refine (isRigidFor_iff (B := β) hu' hI ?_ (hu₀ t) fun ξ w h =>
      congrArg (B' t) (hpeak.peakDeriv_eq hu.1 h)).2 fun w hw h1 => hrig (ψ t) w hw fun p =>
        ContinuousLinearMap.ext fun v => ?_
    · rw [hmoved]
      exact (hTc _ (hc1 _)).1
    · have h2 := (hker p _).2 (h1 p v)
      let y : Fin n → ℝ := B (ψ t) fun j => a₁ j (w (q₁ j))
      have hβ₁ : (β w).1 = (1 - φ t) • B₀ (peakDeriv u.toFun f q w) := by
        simp [β, B', hr₁]
      have hβ₂ : (β w).2 = ι (Λ (φ t • y)) := by
        simp [β, B', hr₂, y]
      have hA : ∑ j, (β w).2 j • structureAt (Fin.append T R' j) (u.toFun p) =
          ∑ j, Λ (φ t • y) j • structureAt (R' j) (u.toFun p) := by
        simp [hβ₂, ι, Fin.sum_univ_add]
      have hII : I p (I p (w p)) = -w p := hw.2.1 p
      rw [sheetEquation_movedField hJ' ?_, hmoved, (hTc _ (hc1 _)).2.2.2, hA, hΛ, hβ₁, hII] at h2
      · have hRπ (k) : I p (I p (R₀ k p (w p) v)) = -R₀ k p (w p) v :=
          neg_eq_iff_eq_neg.1 (((hR₀ k).1 w hw.1).2 p v).1
        have hhπ (l) : I p (I p (h₁ l p v)) = -h₁ l p v :=
          neg_eq_iff_eq_neg.1 ((hh₁ l).1.2 p v).1
        have hmix : (1 - φ t) • pointTerm q a₀ h₀ (β₀.comp B₀) w p v +
            φ t • pointTerm q₁ a₁ h₁ (B (ψ t)) w p v = pointTerm q₁ a₁ h₁ (B (ψ t)) w p v := by
          obtain h | h := hφψ t
          · rw [h]
            module
          · rw [h, hB0 w hw]
            module
        rw [hβ₀'] at hmix
        have hpt : pointTerm q₁ a₁ h₁ (B (ψ t)) w p v = ∑ l, y l • h₁ l p v := by
          simp [pointTerm, y]
        refine Eq.trans ?_ h2
        rw [add_apply, ← hmix, hpt]
        simp only [bundleOperator, add_apply, sum_apply, smul_apply, map_neg, neg_apply, smul_neg,
          Finset.sum_neg_distrib, sub_neg_eq_add, map_add, map_sum, map_smul, neg_neg, hRπ, hhπ,
          ContinuousLinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]
      · exact Finset.sum_eq_zero fun j _ => Fin.addCases (fun j => by
          rw [Fin.append_left, show structureAt (T j) (u.toFun p) = 0 from hTu j p, smul_zero])
            (fun j => by simp [c']) j

end BareCurves
