/-
The sign of a curve changes where the kernel of the linearised equation passes a line.
-/
import Canon.Lemmas.BareCurves.Family
import Canon.Lemmas.BareCurves.Linear.Adapted
import Canon.Lemmas.BareCurves.Linear.AdaptedRotation
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.RotationPath
import Canon.Lemmas.BareCurves.Linear.RotationSign
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SimpleCrossing

/-!
# The sign of a curve where the kernel passes a line

Almost complex structures that agree along a holomorphic curve have linearised equations that
differ by a term of order zero.  On a line of such terms, the sign of the curve changes at a
structure for which the kernel of the linearised equation is a line that is passed transversally.

## Main results

* `BareCurves.eventually_hasRotationSign_neg`: the sign for a rotation of the normal planes.
* `BareCurves.eventually_hasSignFor_neg`: **the sign of a curve**.
-/

open Filter Manifold Set SingularInstanton SkeinCount Topology FloerAnalysis.Orientation
open ContinuousLinearMap (IsFredholm)
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {J : EndoField E X} {i : M → X} {u : S → X} {I : S → E →L[ℝ] E} {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}
  {R : Fin 2 → S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} {κ : S → E}

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The sign for a rotation** changes where the kernel passes a line. -/
theorem eventually_hasRotationSign_neg (hu : IsBorderedCurve J i u)
    (hI : IsBoundaryRotation J i u I) (hΩ : IsRealVolume J i u Ω)
    (hR : ∀ k, R k ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hκ : κ ∈ normalSections u i I) (hκ0 : κ ≠ 0) (hκR : ∀ w ∈ normalSections u i I,
      bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w = 0 ↔ ∃ c : ℝ, w = c • κ)
    (hR1 : ∀ w ∈ normalSections u i I, bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w ≠
      fun p => R 1 p (κ p)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ J' : Fin 2 → EndoField E X,
      (∀ k, IsBorderedCurve (J' k) i u ∧ (∀ p, J' k (u p) = J (u p)) ∧
        ∀ w p, linearisedEquation (J' k) u w p = linearisedEquation J u w p -
          (R 0 p + (![r, -r] k) • R 1 p) (I p (I p (w p)))) →
      ∃ σ : ℤˣ, HasRotationSign (J' 0) i u I σ ∧ HasRotationSign (J' 1) i u I (-σ : ℤˣ) := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, F, L, hU, hT, hF, hcont, hd, -⟩ :=
    exists_bundleRealisation hu hπ
  obtain ⟨T1, hT1⟩ := exists_normalForms_eq (J := J) (I := I) hu.contMDiff
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms J u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  have hT1' (f) : f ∈ T1 ↔ f ∈ T0 ∧ ∀ᶠ p in 𝓝ˢ ((𝓡∂ 2).boundary S), f p = 0 :=
    (Set.ext_iff.1 hT1 f).trans (by rw [mem_normalForms_iff, hT'])
  let π (p : S) : E →L[ℝ] E := -(I p).comp (I p)
  -- the operators with multiples of the terms of order zero
  let D (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (q : ℝ × ℝ) (w : S → E) (p : S) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] E :=
    bundleOperator J u π (R 0) w p + q.1 • R 1 p (w p) + q.2 • A p (w p)
  have key {A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hA : A ∈ bundlePotentials J u π) :
      ∃ Λ : ℝ × ℝ → W →L[ℝ] V, Continuous Λ ∧ ∀ q, F.Realises (D A q) (Λ q) ∧
        IsFredholm (Λ q) ∧ (Λ q).toLinearMap.index = 0 := by
    have h1 (q : ℝ × ℝ) : (fun p => R 0 p + q.1 • R 1 p + q.2 • A p) ∈ bundlePotentials J u π :=
      fun w hw => (hT' _).1 (T0.add_mem (T0.add_mem ((hT' _).2 (hR 0 w hw))
        (T0.smul_mem q.1 ((hT' _).2 (hR 1 w hw)))) (T0.smul_mem q.2 ((hT' _).2 (hA w hw))))
    refine ⟨fun q => L ⟨_, h1 q⟩, hcont (fun q => ⟨_, h1 q⟩) fun w hw => ?_, fun q =>
      ⟨(hF ⟨_, h1 q⟩).1.congr fun w _ => funext fun p => ?_, (hF _).2,
        index_eq_zero hu hI.1 hΩ (h1 q) hU hT F (hF ⟨_, h1 q⟩).1 (hF _).2⟩⟩
    · exact continuous_field_add (continuous_field_add
        ((hR 0 w hw).1.continuous.comp continuous_snd)
        (continuous_field_smul (by fun_prop) ((hR 1 w hw).1.continuous.comp continuous_snd)))
        (continuous_field_smul (by fun_prop) ((hA w hw).1.continuous.comp continuous_snd))
    · simp only [D, bundleOperator, add_apply, smul_apply, add_assoc]
      rfl
  obtain ⟨Λ, hΛ, hΛ'⟩ := key (hR 1)
  have hcross := F.eventually_transportSign_neg (D := fun x => D (R 1) (x, 0))
    (L := fun x => Λ (x, 0)) (fun x => (hΛ' _).1) (fun x => (hΛ' _).2.1) (fun x => (hΛ' _).2.2)
    (hΛ.comp (by fun_prop)) (κ := κ) (Set.ext_iff.1 hU κ |>.2 hκ) hκ0
    (fun w hw h => (hκR w (hU ▸ hw)).1 ?_) (ψ := fun p => R 1 p (κ p)) (fun x => ?_)
    (fun w hw => ?_)
  · filter_upwards [hcross, self_mem_nhdsWithin] with r hr hr0 J' hJ'
    obtain ⟨hr1, hr2, hr3⟩ := hr
    -- the normal operators of the new structures
    have hst (k : Fin 2) (p : S) : structureAt (J' k) (u p) = structureAt J (u p) := (hJ' k).2.1 p
    have hI' (k : Fin 2) : IsBoundaryRotation (J' k) i u I :=
      ⟨⟨hI.1.1, fun p e => by rw [hst]; exact hI.1.2 p e⟩, hI.2⟩
    have hform (k : Fin 2) : normalForms (J' k) u I = normalForms J u I := by
      simp only [normalForms, hst]
    have hpot (k : Fin 2) : bundlePotentials (J' k) u π = bundlePotentials J u π := by
      simp only [bundlePotentials, bundleForms, hst]
    have hop (k : Fin 2) (A : S → E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E) (w : S → E)
        (hw : w ∈ normalSections u i I) (p : S) : bundleOperator (J' k) u π A w p =
          bundleOperator J u π (R 0) w p + (![r, -r] k) • R 1 p (w p) + A p (w p) := by
      have h (l : Fin 2) : (π p).comp (R l p (w p)) = R l p (w p) :=
        ContinuousLinearMap.ext fun v => ((hR l w hw.1).2 p v).1
      simp only [bundleOperator, (hJ' k).2.2, hw.2.1, map_neg, sub_neg_eq_add, add_apply,
        smul_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul, h]
      abel
    obtain ⟨-, -, A, hA, hA'⟩ := isSubbundle_normal (hJ' 0).1 (hI' 0).1
    rw [hpot] at hA
    have h0 (x : ℝ) : D A (x, 0) = D (R 1) (x, 0) := by
      funext w p
      simp only [D, zero_smul]
    have h1 (t : ℝ) (w : S → E) (hw : w ∈ (U0 : Set (S → E))) :
        normalOperator (J' 0) u I t w = D A (r, t) w := by
      rw [hA' t w (hU ▸ hw)]
      exact funext fun p => hop 0 _ w (hU ▸ hw) p
    let A₁ (p : S) : E →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] E := A p + (2 * r) • R 1 p
    have h2 (t : ℝ) (w : S → E) (hw : w ∈ (U0 : Set (S → E))) :
        bundleOperator (J' 1) u π (fun p => t • A₁ p) w = D A ((2 * t - 1) * r, t) w := by
      refine funext fun p => (hop 1 _ w (hU ▸ hw) p).trans ?_
      change _ + (-r) • _ + t • (A p (w p) + (2 * r) • R 1 p (w p)) = _
      simp only [D]
      module
    have h3 (w : S → E) (hw : w ∈ (U0 : Set (S → E))) :
        bundleOperator (J' 1) u π A₁ w = normalOperator (J' 0) u I 1 w := by
      refine funext fun p => (hop 1 _ w (hU ▸ hw) p).trans ?_
      rw [h1 1 w hw]
      change _ + (-r) • _ + (A p (w p) + (2 * r) • R 1 p (w p)) = _
      simp only [D]
      module
    -- the sign for the first structure
    obtain ⟨σ, c, hc, hs⟩ := exists_hasRotationSign (hJ' 0).1 (hI' 0) (by
      rw [← hU, hform, ← hT1]
      refine (isFraming_congr (h1 0) noBorder).2 ?_
      rw [h0]
      exact ⟨fun j => j.elim0, hr1.2.1, hr1.2.2.1, hr1.2.2.2.1, fun g hg =>
        hr1.2.2.2.2 g ((hT1' g).1 hg).1⟩)
    have hc' : c.IsFraming (normalOperator (J' 0) u I 1) U0 T1 (pointForms S E) := by
      obtain ⟨-, -, -, -, -, -, -, h4⟩ := id hc
      rwa [← hU, hform, ← hT1] at h4
    refine ⟨σ, ⟨c, hc, hs⟩, hasRotationSign_of_commute (hJ' 1).1 (hI' 1) (A := A₁) (c := c) ?_ ?_
      (fun w hw p => ?_) ?_⟩
    · rw [hpot]
      exact fun w hw => (hT' _).1 (T0.add_mem ((hT' _).2 (hA w hw))
        (T0.smul_mem _ ((hT' _).2 (hR 1 w hw))))
    · obtain ⟨k, l, ψ, Q, M, h4, h5, -⟩ := hc
      refine ⟨k, l, ψ, Q, M, h4, h5, ?_⟩
      rw [hform, ← hU, ← hT1]
      exact (isFraming_congr h3 c).2 hc'
    · rw [h3 w (hU ▸ hw), h3 _ (hU ▸ hI.2 w hw), normalOperator_one_rotate (hI' 0).1 hw.2.1]
    rw [hform, ← hU, ← hT1] at hs ⊢
    -- the triangle
    obtain ⟨Λ', hΛ₁, hΛ₂⟩ := key hA
    let γ (q : ℝ × ℝ) : ℝ × ℝ := (((1 - q.2) * (1 - 2 * q.1) + q.2) * r, q.2)
    have hγ : Continuous fun q => Λ' (γ q) := hΛ₁.comp (by fun_prop)
    have hγ0 (s : ℝ) : D A (γ (s, 0)) = D (R 1) ((1 - 2 * s) * r, 0) := by
      rw [← h0]
      simp [γ]
    have hγ1 (t : ℝ) : γ (0, t) = (r, t) := by simp [γ]
    have hγ2 (t : ℝ) : γ (1, t) = ((2 * t - 1) * r, t) := by
      simp only [γ, Prod.mk.injEq, and_true]
      ring
    have hγ3 (s : ℝ) : γ (s, 1) = (r, 1) := by simp [γ]
    have hle : T1 ≤ T0 := fun f hf => ((hT1' f).1 hf).1
    have hd' (y : V) (η : ℝ) (hη : 0 < η) : ∃ f : T0, f.1 ∈ T1 ∧ ‖F.tgt f - y‖ < η := by
      obtain ⟨f, hf, hfy⟩ := hd y η hη
      exact ⟨f, (hT1' f).2 ⟨f.2, hf⟩, hfy⟩
    have hsign (s : ℝ) {f : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}
        (hf : ∀ j, f.ψ j ∈ T1) := F.transportSign_iff_of_dense hle hd'
      (D := fun t => D A (γ (s, t))) (fun t _ => (hΛ₂ _).1) (fun t _ => (hΛ₂ _).2.1)
      (hγ.comp (Continuous.prodMk_right s)).continuousOn hf hc'.1
    obtain ⟨τ, hτ⟩ := F.exists_transportSign (Dt := fun t => D A (γ (1, t))) (fun t _ => (hΛ₂ _).1)
      (fun t _ => (hΛ₂ _).2.1) (hγ.comp (Continuous.prodMk_right 1)).continuousOn noBorder c
    have h4 := F.transportSign_eq_mul (D := fun q => D A (γ q)) (fun q _ => (hΛ₂ _).1)
      (fun q _ => (hΛ₂ _).2.1) hγ.continuousOn (f := noBorder) (g := noBorder) (h := c)
      (by rw [hγ0]; simpa using hr1) (by rw [hγ0, show (1 - 2 * 1) * r = -r by ring]; exact hr2)
      (fun s _ => ?_) (s := -1) (t := τ) (u := σ) ?_ hτ ?_
    · rw [neg_one_mul, eq_comm, neg_eq_iff_eq_neg] at h4
      rw [Units.val_neg, ← h4]
      exact transportSign_congr (fun t _ w hw => by rw [h2 t w hw, hγ2])
        (((hsign 1 fun j => j.elim0).2 τ).2 hτ)
    · rw [hγ3 s, ← hγ3 0]
      exact ((hsign 0 hc'.1).1 1 (right_mem_Icc.2 zero_le_one)).1 (by
        rw [hγ3]
        exact (isFraming_congr (h1 1) c).1 hc')
    · simpa only [hγ0] using hr3
    · exact ((hsign 0 fun j => j.elim0).2 σ).1
        (transportSign_congr (fun t _ w hw => by rw [h1 t w hw, hγ1]) hs)
  · refine Eq.trans (funext fun p => ?_) h
    simp only [D, zero_smul, add_zero]
    rfl
  · refine funext fun p => ?_
    have h := congrFun ((hκR κ hκ).2 ⟨1, (one_smul ℝ κ).symm⟩) p
    simp only [D, zero_smul, add_zero]
    rw [h]
    exact zero_add _
  · intro h
    refine hR1 w (hU ▸ hw) (Eq.trans (funext fun p => ?_) h)
    simp only [D, zero_smul, add_zero]
    rfl

variable {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}

/-- **The sign of a curve** changes where the kernel of the linearised equation passes a line. -/
theorem eventually_hasSignFor_neg (hcl : IsSpinTest closes) (hu : IsBorderedCurve J i u)
    (hI : IsNormalRotation J u I) (hΩ : IsRealVolume J i u Ω)
    (hR : ∀ k, R k ∈ bundlePotentials J u fun p => -(I p).comp (I p))
    (hκ : κ ∈ normalSections u i I) (hκ0 : κ ≠ 0) (hκR : ∀ w ∈ normalSections u i I,
      bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w = 0 ↔ ∃ c : ℝ, w = c • κ)
    (hR1 : ∀ w ∈ normalSections u i I, bundleOperator J u (fun p => -(I p).comp (I p)) (R 0) w ≠
      fun p => R 1 p (κ p)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ J' : Fin 2 → EndoField E X,
      (∀ k, IsBorderedCurve (J' k) i u ∧ (∀ p, J' k (u p) = J (u p)) ∧
        ∀ w p, linearisedEquation (J' k) u w p = linearisedEquation J u w p -
          (R 0 p + (![r, -r] k) • R 1 p) (I p (I p (w p)))) →
      ∃ s : ℤˣ, HasSignFor (J' 0) i closes u s ∧ HasSignFor (J' 1) i closes u (-s) := by
  obtain ⟨K₀, f, hK₀, hf, hf', hA₀⟩ := exists_isAdapted hu hcl
  obtain ⟨K, hK, hA, hKI, -⟩ := exists_isAdapted_of_planes hu.isAlmostComplexStructure hK₀ hA₀ hI
  have hF : IsFrameFor (E := E) i closes u f := ⟨hf, hf'⟩
  have hπ : (fun p => -(I p).comp (I p)) = fun p => -(K p).comp (K p) :=
    funext fun p => ContinuousLinearMap.ext fun e => congrArg Neg.neg (hKI p e).symm
  have hsec : normalSections u i I = normalSections u i K := by
    simp only [normalSections, hKI]
  simp only [hπ, hsec, ← hKI] at hR hκ hκR hR1 ⊢
  filter_upwards [eventually_hasRotationSign_neg hu (hF.isBoundaryRotation
    hu.isSmoothEmbedding.isEmbedding.injective hK hA) hΩ hR hκ hκ0 hκR hR1] with r h J' hJ'
  obtain ⟨σ, h0, h1⟩ := h J' hJ'
  have hst (k : Fin 2) (p : S) : structureAt (J' k) (u p) = structureAt J (u p) := (hJ' k).2.1 p
  have hK' (k : Fin 2) : IsNormalRotation (J' k) u K :=
    ⟨hK.1, fun p e => by rw [hst]; exact hK.2 p e⟩
  have hA' (k : Fin 2) : IsAdapted (J' k) u i K f := by
    simpa only [IsAdapted, hst] using hA
  exact ⟨σ, hasSignFor_iff.2 ⟨(hJ' 0).1.isHolomorphic, K, f, hK' 0, hF, hA' 0, h0⟩,
    hasSignFor_iff.2 ⟨(hJ' 1).1.isHolomorphic, K, f, hK' 1, hF, hA' 1, h1⟩⟩

end BareCurves
