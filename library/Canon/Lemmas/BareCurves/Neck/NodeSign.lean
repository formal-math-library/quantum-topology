/-
The signs of curves that acquire a node.
-/
import Canon.Lemmas.BareCurves.Linear.FormSigns
import Canon.Lemmas.BareCurves.Linear.Index
import Canon.Lemmas.BareCurves.Linear.PointRange
import Canon.Lemmas.BareCurves.Neck.NearOperators
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.ComplexBorders
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.PinchedTransport
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.SpanningFraming

/-!
# The signs of curves that acquire a node

The curves of a pinching have the sign of the limit curve, times the sign of the jump of the section
with a pole at the node.

## Main result

* `BareCurves.Pinching.eventually_hasRotationSign`: the signs.
-/

open Manifold Set SkeinCount SingularInstanton FloerAnalysis.Orientation Topology
open ContinuousLinearMap (IsFredholm)
open FarTopology.InstantonClosed.Cylinder (divNat_finProdFinEquiv)
open scoped ContDiff

noncomputable section

/-- Maps are near for fewer right-hand sides and functions. -/
private theorem isPinchedAt_mono {U T W E U' T' : Type*} [AddCommGroup U] [Module ℝ U]
    [AddCommGroup T] [Module ℝ T] [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} [AddCommGroup U']
    [Module ℝ U'] [AddCommGroup T'] [Module ℝ T'] {R : Realisation U0 T0 Q0 W E} {L : W →L[ℝ] E}
    {F F' : Finset T0} {G G' : Finset (U → ℝ)} {ε : ℝ} {χ : E} {m : W →L[ℝ] ℝ} {κ : ℝ}
    {D' : U' → T'} {U0' : Submodule ℝ U'} {Ψ : T → T'} {Θ : (U → ℝ) → U' → ℝ} {ℓ : U' → ℝ}
    (h : IsPinchedAt R L F' G' ε χ m κ D' U0' Ψ Θ ℓ) (hF : F ⊆ F') (hG : G ⊆ G') :
    IsPinchedAt R L F G ε χ m κ D' U0' Ψ Θ ℓ := by
  classical
  intro w hw c hc
  obtain ⟨u, x, h1⟩ := h w hw (fun f => if f ∈ F then c f else 0) (by
    simpa only [ite_smul, zero_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hF] using hc)
  simp only [ite_smul, zero_smul, apply_ite abs, abs_zero, Finset.sum_ite_mem,
    Finset.inter_eq_right.2 hF] at h1
  obtain ⟨h2, h3, h4, h5, h6⟩ := h1
  exact ⟨u, x, h2, h3, h4, fun q hq => h5 q (hG hq), fun hu hx hc => h6 hu hx fun f _ =>
    ite_eq_right_iff.2 (hc f)⟩

namespace BareCurves.Pinching

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] {J' : ℝ → EndoField E X}
  {u : S → X} {I : S → E →L[ℝ] E} {v : ℝ → BareMap (range i)} (P : Pinching J' i u I v)

section Limit

/-- The forms of a space that vanish on the large discs. -/
private def outerForms (T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)) :
    Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :=
  T0 ⊓ ⨅ p ∈ P.largeDisc, LinearMap.ker (LinearMap.proj p)

/-- The functions of the values of a section at points off the large discs. -/
private def outerFunctions : Set ((S → E) → ℝ) :=
  {q | ∃ p ∉ P.largeDisc, ∃ a : E →L[ℝ] ℝ, q = fun w => a (w p)}

variable {P} {T0 : Submodule ℝ (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)}

private theorem mem_outerForms {f : S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} :
    f ∈ P.outerForms T0 ↔ f ∈ T0 ∧ ∀ p ∈ P.largeDisc, f p = 0 := by
  simp [outerForms]

private theorem outerFunctions_subset : P.outerFunctions ⊆ pointForms S E := by
  rintro - ⟨p, -, a, rfl⟩
  exact ⟨p, a, rfl⟩

/-- The functions at points off the large discs separate the solutions over the large discs. -/
private theorem eq_zero_of_outer {s : ℝ} {w : S → E} (hw : w ∈ normalSections u i I)
    (h : normalOperator (J' 0) u I s w ∈ P.outerForms T0) (hq : ∀ q ∈ P.outerFunctions, q w = 0) :
    w = 0 := by
  refine P.eq_zero w hw (fun p hp => ?_) fun p hp =>
    SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun a => hq _ ⟨p, hp, a, rfl⟩
  have h1 := P.normalOperator_one w hw p hp
  have h2 := (mem_outerForms.1 h).2 p hp
  simp only [normalOperator, ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul] at h1 h2 ⊢
  linear_combination (norm := module) h2 - s • h1

variable [FiniteDimensional ℝ E] [CompactSpace S] (hu : IsBorderedCurve (J' 0) i u)
  {U0 : Submodule ℝ (S → E)} (hU : (U0 : Set _) = normalSections u i I)
  (hT : (T0 : Set _) = bundleForms (J' 0) u fun p => -(I p).comp (I p)) {W V : Type}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [CompleteSpace V] (R : Realisation U0 T0 (pointForms S E) W V) {s : ℝ}
  {L : W →L[ℝ] V}
include hu hU hT

/-- The normal operators are framed by forms and functions off the large discs. -/
private theorem exists_framing (hI : IsNormalRotation (J' 0) u I)
    (hR : R.Realises (normalOperator (J' 0) u I s) L) (hL : IsFredholm L) :
    ∃ b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      b.IsFraming (normalOperator (J' 0) u I s) U0 T0 (pointForms S E) ∧
        (∀ j, b.ψ j ∈ P.outerForms T0) ∧ ∀ i, (fun w => b.Q w i) ∈ P.outerFunctions := by
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms (J' 0) u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  refine R.exists_framing_of_span hR hL outerFunctions_subset (fun f hf => ?_) fun w hw h hq =>
    eq_zero_of_outer (T0 := T0) ((hU' w).1 hw) (h ▸ Submodule.zero_mem _) hq
  obtain ⟨hπ, hsec, A, hA, hA'⟩ := isSubbundle_normal hu hI
  obtain ⟨w, hw, h, hh, hO, hwh⟩ := exists_bundleOperator_add_eq hu hπ
    (A := fun p => s • A p) (fun w hw => (hT' _).1 (T0.smul_mem s ((hT' _).2 (hA w hw))))
    isClosed_closure.isOpen_compl P.nonempty_inter ((hT' f).1 hf)
  rw [← hsec] at hw
  have h1 : f - normalOperator (J' 0) u I s w = h := by
    rw [hA' s w hw, sub_eq_iff_eq_add']
    exact (funext hwh).symm
  refine ⟨w, (hU' w).2 hw, h1 ▸ mem_outerForms.2 ⟨(hT' h).2 hh, fun p hp => ?_⟩⟩
  by_contra hp'
  exact hO (subset_tsupport _ hp') (subset_closure hp)

/-- The last normal operator has a complex framing by forms and functions off the large discs. -/
private theorem exists_isComplexFraming (hI : IsBoundaryRotation (J' 0) i u I)
    (hR : R.Realises (normalOperator (J' 0) u I 1) L) (hL : IsFredholm L) :
    ∃ g : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E),
      g.IsComplexFraming (normalOperator (J' 0) u I 1) (fun w p => I p (w p))
        (fun h p => (I p).comp (h p)) U0 T0 (pointForms S E) ∧
        (∀ j, g.ψ j ∈ P.outerForms T0) ∧ ∀ i, (fun w => g.Q w i) ∈ P.outerFunctions := by
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms (J' 0) u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  obtain ⟨b, hb, hbT, hbQ⟩ := exists_framing (P := P) hu hU hT R hI.1 hR hL
  refine exists_isComplexFraming_of_separating hb hbT hbQ inf_le_left outerFunctions_subset
    hR.isLinearMap
    ⟨fun _ _ => funext fun _ => map_add _ _ _, fun _ _ => funext fun _ => map_smul _ _ _⟩
    (fun w hw => (hU' _).2 (hI.2 w ((hU' w).1 hw))) (fun w hw => funext ((hU' w).1 hw).2.1)
    ⟨fun _ _ => funext fun _ => ContinuousLinearMap.comp_add _ _ _,
      fun _ _ => funext fun _ => ContinuousLinearMap.comp_smul _ _ _⟩ (fun f hf => ?_)
    (fun f hf => ?_) (fun w hw => funext (normalOperator_one_rotate hI.1 ((hU' w).1 hw).2.1)) ?_
    (fun w hw => eq_zero_of_outer ((hU' w).1 hw)) ?_
  · obtain ⟨h1, h2⟩ := mem_outerForms.1 hf
    exact mem_outerForms.2 ⟨(hT' _).2 (comp_mem_bundleForms hu.contMDiff hI.1 (fun _ _ => rfl)
      ((hT' f).1 h1)), fun p hp => by rw [h2 p hp, ContinuousLinearMap.comp_zero]⟩
  · exact funext fun p => ContinuousLinearMap.ext fun v =>
      neg_eq_iff_eq_neg.1 (((hT' f).1 (mem_outerForms.1 hf).1).2 p v).1
  · rintro - ⟨p, -, a, rfl⟩
    exact ⟨fun _ _ => map_add _ _ _, fun _ _ => map_smul _ _ _⟩
  · rintro - ⟨p, hp, a, rfl⟩
    exact ⟨p, hp, -a.comp (I p), rfl⟩

end Limit

variable [FiniteDimensional ℝ E] {r : ℝ}

/-- For `s = 0` and for `t = 1` the operators of a pinching have linear families of terms of order
zero, and for `s = t = 1` they commute with the rotation. -/
private theorem exists_potential (hv : IsBorderedCurve (J' r) i (v r).toFun)
    (hI : IsBoundaryRotation (J' r) i (v r).toFun (P.turn r)) (hterm : P.term r ∈
      bundlePotentials (J' r) (v r).toFun fun p => -(P.turn r p).comp (P.turn r p)) :
    ∃ B ∈ bundlePotentials (J' r) (v r).toFun fun p => -(P.turn r p).comp (P.turn r p),
      (∀ t s : ℝ, s = 0 ∨ t = 1 → ∀ w ∈ normalSections (v r).toFun i (P.turn r),
        P.operator r t s w = bundleOperator (J' r) (v r).toFun
          (fun p => -(P.turn r p).comp (P.turn r p)) (fun p => t • P.term r p + s • B p) w) ∧
      ∀ w ∈ normalSections (v r).toFun i (P.turn r), ∀ p, P.operator r 1 1
        (fun q => P.turn r q (w q)) p = (P.turn r p).comp (P.operator r 1 1 w p) := by
  obtain ⟨A, hA, -, hA'⟩ := exists_normalPotential hv hI.1
  let B (p) := A p - (1 / 2 : ℝ) • (P.term r p + (ContinuousLinearMap.compL ℝ _ E E
    (P.turn r p)).comp ((P.term r p).comp (P.turn r p)))
  refine ⟨B, fun w hw => ?_, fun t s hts w hw => funext fun p => ?_, fun w hw p => ?_⟩
  · let T := formSpace hv fun p => -(P.turn r p).comp (P.turn r p)
    exact T.sub_mem (x := fun p => A p (w p)) (hA w hw) (T.smul_mem (1 / 2)
      (T.add_mem (x := fun p => P.term r p (w p)) (hterm w hw)
        (comp_mem_bundleForms hv.contMDiff hI.1 (fun _ _ => rfl) (hterm _ (hI.1.1 w hw)))))
  · have h1 := congrFun (hA' s w hw) p
    simp only [bundleOperator, add_apply, smul_apply] at h1 ⊢
    rw [operator, h1]
    simp only [B, sub_apply, smul_apply, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.compL_apply]
    rcases hts with rfl | rfl <;> module
  · ext a
    have h1 := ((hterm _ (hI.1.1 w hw.1)).2 p a).1
    have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] E => L a)
      (normalOperator_one_rotate hI.1 hw.2.1 p)
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at h1 h2
    simp only [operator, hw.2.1, add_apply, sub_apply, smul_apply, neg_apply, map_neg, h2, map_add,
      ContinuousLinearMap.comp_neg, ContinuousLinearMap.comp_apply, map_sub, map_smul]
    linear_combination (norm := module) (-1 / 2 : ℝ) • h1

variable [CompactSpace S] [IsManifold (𝓡 3) ∞ M]

/-- **The signs of the curves of a pinching**: the sign of the limit curve, times the sign of the
jump of the section with the image `pole`. -/
theorem eventually_hasRotationSign (hJ : IsSmoothFamily J' 0) (hu : IsBorderedCurve (J' 0) i u)
    (hI : IsBoundaryRotation (J' 0) i u I) {σ : ℤˣ} (hσ : HasRotationSign (J' 0) i u I σ)
    (hΩ : ∀ᶠ r in 𝓝[>] 0, ∃ Ω, IsRealVolume (J' r) i (v r).toFun Ω) {z : S → E}
    (hz : z ∈ normalSections u i I) (hp : ∀ p, normalOperator (J' 0) u I 0 z p = P.pole p) {τ : ℤˣ}
    (hτ : 0 < (τ : ℝ) * P.jump z) :
    ∀ᶠ r in 𝓝[>] 0, HasRotationSign (J' r) i (v r).toFun (P.turn r) (σ * τ : ℤˣ) := by
  obtain ⟨hπ, hsec, -⟩ := isSubbundle_normal hu hI.1
  obtain ⟨A₁, hA₁, -, hA₁'⟩ := exists_normalPotential hu hI.1
  obtain ⟨U0, T0, W, V, _, _, _, _, _, _, R, L, hU, hT, hR, hcont, -, htgt, hunif, hsmall⟩ :=
    exists_bundleRealisation hu hπ
  replace hU : (U0 : Set _) = normalSections u i I := hU.trans hsec.symm
  have hU' (w) : w ∈ U0 ↔ w ∈ normalSections u i I := Set.ext_iff.1 hU w
  have hT' (f) : f ∈ T0 ↔ f ∈ bundleForms (J' 0) u fun p => -(I p).comp (I p) := Set.ext_iff.1 hT f
  let A (s : ℝ) : bundlePotentials (J' 0) u fun p => -(I p).comp (I p) :=
    ⟨fun p => s • A₁ p, fun w hw => (hT' _).1 (T0.smul_mem s ((hT' _).2 (hA₁ w hw)))⟩
  have hRA (s : ℝ) : R.Realises (normalOperator (J' 0) u I s) (L (A s)) :=
    (hR (A s)).1.congr fun w hw => hA₁' s w ((hU' w).1 hw)
  have hLc : Continuous fun s => L (A s) := hcont A fun w hw =>
    continuous_field_smul (by fun_prop) ((hA₁ w hw).1.continuous.comp continuous_snd)
  obtain ⟨g, hg, hgT, hgQ⟩ := exists_isComplexFraming (P := P) hu hU hT R hI (hRA 1) (hR (A 1)).2
  -- the unknown and the equation at the node
  obtain ⟨l, hl, l', hl', hj⟩ := P.jump_eq
  obtain ⟨a, ha⟩ := R.exists_form l hl
  obtain ⟨a', ha'⟩ := R.exists_form l' hl'
  have hm (w : U0) : (a - a') (R.emb w) = P.jump w.1 := by simp [hj, ha, ha']
  let χ : T0 := ⟨P.pole, (hT' _).2 P.pole_mem.1⟩
  have hχ : L (A 0) (R.emb ⟨z, (hU' z).2 hz⟩) = R.tgt χ :=
    ((hRA 0).comm _).trans (congrArg R.tgt (Subtype.ext (funext hp)))
  have hsign : (SignType.sign ((a - a') (R.emb ⟨z, (hU' z).2 hz⟩)) : ℤ) = τ := by
    rw [hm]
    obtain rfl | rfl := Int.units_eq_one_or τ
    · simp [sign_pos (show 0 < P.jump z by simpa using hτ)]
    · simp [sign_neg (show P.jump z < 0 by simpa using hτ)]
  obtain ⟨z₀, hz₀, h0, hz₀'⟩ := P.exists_jump
  obtain ⟨F, G, ε, κ₀, hF, hG, hε, key⟩ := R.exists_forall_transportSign_pinched (fun s _ => hRA s)
    (fun s _ => (hR (A s)).2) hLc.continuousOn inf_le_left outerFunctions_subset
    (fun s _ => exists_framing (P := P) hu hU hT R hI.1 (hRA s) (hR (A s)).2) ⟨hgT, hgQ⟩ (σ := σ)
    (by rw [hU, hT] at hg ⊢; exact hσ.transportSign hu hI hg) (a - a')
    (z := R.emb ⟨z, (hU' z).2 hz⟩) (by rw [hm]; exact right_ne_zero_of_mul hτ.ne')
    (u₀ := ⟨z₀, (hU' z₀).2 hz₀⟩) (mem_outerForms.2 ⟨(hRA 0).mapsTo _, h0⟩) (by rwa [hm])
  rw [hχ, hsign] at key
  -- the vectors and functions of the complex framing
  obtain ⟨k, l, ψ, Q, M, rfl, hQ, -⟩ := hg
  have hψ (j : Fin k) : ψ j ∈ P.outerForms T0 := by
    simpa [Border.ofComplex, Border.ψ, divNat_finProdFinEquiv] using hgT (finProdFinEquiv (j, 0))
  have hψ0 (j : Fin k) : ψ j ∈ T0 := (mem_outerForms.1 (hψ j)).1
  have hre (i : Fin l) : (fun u => (Q u i).re) ∈ P.outerFunctions := by
    simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hgQ (finProdFinEquiv (i, 0))
  have him (i : Fin l) : (fun u => (Q u i).im) ∈ P.outerFunctions := by
    simpa [Border.ofComplex, Border.Q, divNat_finProdFinEquiv] using hgQ (finProdFinEquiv (i, 1))
  classical
  let F' : Finset T0 := F ∪ Finset.univ.image fun j => ⟨ψ j, hψ0 j⟩
  let G' := G ∪
    (Finset.univ.image (fun i u => (Q u i).re) ∪ Finset.univ.image fun i u => (Q u i).im)
  have hF' : ∀ f ∈ F', f.1 ∈ P.outerForms T0 := by
    simp only [F', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro f (hf | ⟨j, rfl⟩)
    exacts [hF f hf, hψ j]
  have hG' : ∀ q ∈ G', q ∈ P.outerFunctions := by
    simp only [G', Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
    rintro q (hq | ⟨i, rfl⟩ | ⟨i, rfl⟩)
    exacts [hG hq, hre i, him i]
  -- the operators of the curves
  filter_upwards [P.eventually_isPinchedAt hJ hu hI hU hT R (fun A => (hR A).1) htgt hunif hsmall
    (A := A) hA₁' hm (χ := χ) rfl (fun f hf => (mem_outerForms.1 (hF' f hf)).2) hG' hε, hΩ,
    P.isBorderedCurve, P.isBoundaryRotation, P.term_mem, P.residue_mem,
    P.tendsto_ratio.eventually_ge_atTop κ₀] with r ⟨Ψ, Θ, hΨ, hΘ, hnear⟩ ⟨Ω, hΩ⟩ hv hI' hterm hres
      hκ
  obtain ⟨B, hB, hop, hcomm⟩ := P.exists_potential hv hI' hterm
  obtain ⟨hπ', hsec', -⟩ := isSubbundle_normal hv hI'.1
  obtain ⟨U1, T1, W', V', _, _, _, _, _, _, R', L', hU1, hT1, hR', hcont', -⟩ :=
    exists_bundleRealisation hv hπ'
  replace hU1 : (U1 : Set _) = normalSections (v r).toFun i (P.turn r) := hU1.trans hsec'.symm
  have hT1' (f) : f ∈ T1 ↔ f ∈ bundleForms (J' r) (v r).toFun
    fun p => -(P.turn r p).comp (P.turn r p) := Set.ext_iff.1 hT1 f
  let C (q : ℝ × ℝ) : bundlePotentials (J' r) (v r).toFun
      fun p => -(P.turn r p).comp (P.turn r p) :=
    ⟨fun p => q.1 • P.term r p + q.2 • B p, fun w hw => (hT1' _).1 (T1.add_mem
      (T1.smul_mem q.1 ((hT1' _).2 (hterm w hw))) (T1.smul_mem q.2 ((hT1' _).2 (hB w hw))))⟩
  have hCc {Z : Type} [TopologicalSpace Z] {a : Z → ℝ × ℝ} (ha : Continuous a) (w)
      (hw : IsSmoothAlong (v r).toFun w) :
      Continuous fun q : Z × TangentBundle (𝓡∂ 2) (v r).carrier =>
        (⟨(v r).toFun q.2.1, (C (a q.1)).1 q.2.1 (w q.2.1) q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X) :=
    continuous_field_add
      (continuous_field_smul (by fun_prop) ((hterm w hw).1.continuous.comp continuous_snd))
      (continuous_field_smul (by fun_prop) ((hB w hw).1.continuous.comp continuous_snd))
  have h1 := key R' (D' := fun q => bundleOperator (J' r) (v r).toFun _ (C q).1)
    (L' := fun q => L' (C q)) (fun q _ => ⟨(hR' _).1, (hR' _).2,
      index_eq_zero hv hI'.1 hΩ (C q).2 hU1 hT1 R' (hR' _).1 (hR' _).2⟩)
    (hcont' C (hCc continuous_id)).continuousOn hκ
    (fun f hf => (hT1' _).2 (hΨ f (Finset.mem_union_left _ hf)).1)
    (fun q hq => (hΘ q (Finset.mem_union_left _ hq)).1) (P.residue r) hres fun q hq h w hw c hc =>
      isPinchedAt_mono (hnear U1 hU1 q.1 hq.1 q.2 hq.2 h) Finset.subset_union_left
        Finset.subset_union_left w hw c ((hop q.1 q.2 h w (hU1 ▸ hw)).trans hc)
  rw [hU1, hT1] at h1
  let a (s : ℝ) : ℝ × ℝ := (min 1 (2 * s), max 0 (2 * s - 1))
  have ha0 : (C (a 0)).1 = 0 := funext fun p => by
    rw [show a 0 = 0 by simp [a]]
    change (0 : ℝ) • P.term r p + (0 : ℝ) • B p = 0
    module
  have ha1 : a 1 = 1 := by norm_num [a]
  have h2 (w) (hw : w ∈ normalSections (v r).toFun i (P.turn r)) :
      P.operator r 1 1 w = bundleOperator (J' r) (v r).toFun
        (fun p => -(P.turn r p).comp (P.turn r p)) (C (a 1)).1 w := by
    rw [ha1]
    exact hop 1 1 (.inr rfl) w hw
  refine hasRotationSign_of_transportSign hv hI' (A := fun s => (C (a s)).1) (fun s => (C (a s)).2)
    (hCc (by fun_prop)) ha0 (fun w hw p => ?_) ⟨k, l, _, _, M,
      carryBorder_ofComplex fun j => ?_, fun w hw i => ?_, (h1.isFraming (σ * τ).ne_zero).2⟩ h1
  · rw [← h2 w hw, ← h2 _ (hI'.2 w hw), hcomm w hw]
  · exact (hΨ ⟨ψ j, hψ0 j⟩ (by simp [F'])).2
  · obtain ⟨⟨p, b, h4⟩, h5⟩ := hΘ (fun u => (Q u i).re) (by simp [G'])
    have h6 := h5 (fun u => (Q u i).im) (by simp [G']) fun z hz => by simp [hQ z ((hU' z).2 hz) i]
    have h7 := h6 _ (hI'.2 w hw)
    simp only [hw.2.1, h4, map_neg] at h7
    refine Complex.ext ?_ ?_
    · simpa using h6 w hw
    · simpa [h4] using (neg_injective h7).symm

end BareCurves.Pinching

end
