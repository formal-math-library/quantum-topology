/-
The sign of a curve is the sign of the nearby curves.
-/
import Canon.Lemmas.BareCurves.Linear.BorderSign
import Canon.Lemmas.BareCurves.Linear.NearEquations
import Canon.Lemmas.BareCurves.Linear.NearRotation
import Canon.Lemmas.BareCurves.Linear.TotallyRealPart
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.MovedBorders

/-!
# Signs of nearby curves

In a smooth family of holomorphic curves with boundary the sign is locally constant.  Transport
carries a rotation, frames and a border that define the sign to the nearby curves; the operators
there are near those of the curve, so they transport orientations with the same sign.

## Main results

* `BareCurves.IsTransport.eventually_exists_hasBorderSign`: nearby curves have the same sign with
  a border whose vectors are near the carried ones.
* `BareCurves.eventually_hasSignFor`: near a regular curve the curves have the same sign.
-/

open Filter FloerAnalysis.Orientation Manifold Set SkeinCount SingularInstanton Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [BorderedRiemannSurface S] [CompactSpace S] {M : Type}
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {i : M → X} {o : Manifold.Orientation (𝓡 3) M} {closes : C(Circle, OrientedFrameBundle o) → Prop}
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {J' : P → EndoField E X} {e₀ : P}
  {y : P → S → X} {Θ Θ' : P → S → E →L[ℝ] E} {I : S → E →L[ℝ] E}
  {f : C((𝓡∂ 2).boundary S, OrientedFrameBundle o)}
  {b : Border (S → E) (S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E)} {σ : ℤˣ}

/-- **Signs of nearby curves with a border.** -/
theorem IsTransport.eventually_exists_hasBorderSign (hΘ : IsTransport J' i e₀ y univ Θ Θ')
    (hc : IsSpinTest closes) (hJ : IsSmoothFamily J' e₀) (hu : IsBorderedCurve (J' e₀) i (y e₀))
    {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ} (hΩ : IsRealVolume (J' e₀) i (y e₀) Ω)
    (hh : ∀ᶠ e in 𝓝 e₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) ∧
      ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e)
    (hI : IsNormalRotation (J' e₀) (y e₀) I) (hf : IsFrameFor (E := E) i closes (y e₀) f)
    (hA : IsAdapted (J' e₀) (y e₀) i I f) (hb : HasBorderSign (J' e₀) i (y e₀) I b σ)
    {η : P → Fin b.m → S → EuclideanSpace ℝ (Fin 2) →L[ℝ] E} (hη : η e₀ = b.ψ) {O : Set P}
    (hO : O ∈ 𝓝 e₀) (hηO : ∀ j, (∀ e ∈ O, η e j ∈ bundleForms (J' e₀) (y e₀)
      fun p => -(I p).comp (I p)) ∧ ContinuousOn (fun q : P × TangentBundle (𝓡∂ 2) S =>
        (⟨y e₀ q.2.1, η q.1 j q.2.1 q.2.2⟩ : TangentBundle 𝓘(ℝ, E) X)) (O ×ˢ univ)) :
    ∀ᶠ e in 𝓝 e₀, ∀ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) →
      ∀ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e →
        ∃ (I' : v.carrier → E →L[ℝ] E) (f' : C((𝓡∂ 2).boundary v.carrier, OrientedFrameBundle o)),
          IsCommonPart (J' e₀) (J' e) i (y e₀) v.toFun univ φ φ.symm (Θ e) (Θ' e) I I' ∧
          IsNormalRotation (J' e) v.toFun I' ∧ IsFrameFor (E := E) i closes v.toFun f' ∧
          IsAdapted (J' e) v.toFun i I' f' ∧ HasBorderSign (J' e) i v.toFun I'
            ⟨b.m, b.n, fun j => carryForm (y e₀) v.toFun φ φ.symm (Θ e) (Θ' e) univ (η e j),
              fun w => b.Q fun p => Θ' e p (w (φ p)), b.M⟩ σ := by
  obtain ⟨c, ⟨k, l, ψ, Q, M', rfl, hQ, hcf⟩, hct⟩ := hb
  obtain ⟨U0, T0, T1, W, V, _, _, _, _, _, _, R, L, hU, hT, hT1, hT₁, hd, hR, hL, hform, hsmall⟩ :=
    exists_normalRealisation hu hI
  rw [← hU, ← hT1] at hcf
  rw [← hU, ← hT] at hct
  obtain ⟨hb0, hc1⟩ := hct.isFraming σ.ne_zero
  obtain ⟨F, G, δ, -, hG, hδ, key⟩ := Realisation.exists_forall_transportSign.{0, 0, 0, 0} R
    (fun r _ => (hR r).1) (fun r _ => (hR r).2.1) hL.continuousOn le_rfl subset_rfl (fun r _ =>
      let ⟨b, hb⟩ := R.exists_framing (hR r).1 (hR r).2.1
      ⟨b, hb, hb.1, hb.2.1⟩) ⟨hb0.1, hb0.2.1⟩ ⟨hc1.1, hc1.2.1⟩ hct
  obtain ⟨ε, hmoved, hε⟩ := ((R.eventually_relSign_moved.{0, 0, 0, 0} (hR 0).1 (hR 0).2.1 hb0).and
    self_mem_nhdsWithin).exists
  -- the vectors of the border move a little
  have hv : ∀ᶠ e in 𝓝 e₀, ∃ g : Fin b.m → T0, (fun j => (g j).1) = η e ∧
      ∀ j, ‖R.tgt (g j) - R.tgt ⟨b.ψ j, hb0.1 j⟩‖ ≤ ε := by
    let g (e : O) (j : Fin b.m) : T0 :=
      ⟨η e j, by rw [← SetLike.mem_coe, hT]; exact (hηO j).1 e e.2⟩
    have h1 (j) : Continuous fun e => R.tgt (g e j) := hform (fun e => g e j)
      ((hηO j).2.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        continuous_snd) fun q => ⟨q.1.2, trivial⟩)
    have h2 : ∀ᶠ e in 𝓝 (⟨e₀, mem_of_mem_nhds hO⟩ : O), ∀ j,
        ‖R.tgt (g e j) - R.tgt ⟨b.ψ j, hb0.1 j⟩‖ ≤ ε := by
      refine eventually_all.2 fun j => ?_
      have h3 : R.tgt ⟨b.ψ j, hb0.1 j⟩ = R.tgt (g ⟨e₀, mem_of_mem_nhds hO⟩ j) :=
        congrArg R.tgt (Subtype.ext (congrFun hη j).symm)
      rw [h3]
      exact ((h1 j).continuousAt.eventually (Metric.closedBall_mem_nhds _ hε)).mono fun e he =>
        (dist_eq_norm _ _).symm.trans_le he
    rw [← map_nhds_subtype_coe_eq_nhds (mem_of_mem_nhds hO) hO]
    exact eventually_map.2 (h2.mono fun e he => ⟨g e, rfl, he⟩)
  have hJO : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  filter_upwards [hΘ.eventually_exists_isAdapted hc hJ hu hh hI hf hA,
    hΘ.eventually_forall_isNear hJ hu hI hU hT R (fun s => (hR s).1) hsmall hδ,
    hΘ.eventually_forall_isNear hJ hu hI hU hT R (fun s => (hR s).1) hsmall hε,
    hΘ.eventually_forall_injective hu, hJO, hv] with e h1 h2 h2' h3 h4 ⟨g, hg, hgε⟩ v hv φ hvφ
  obtain ⟨I', f', h5, hI', hf', hA'⟩ := h1 v hv φ hvφ
  refine ⟨I', f', h5, hI', hf', hA', ?_⟩
  have hhol (p a) := hv.curveDeriv_turn (h4.comp_self (v.toFun p)) a
  -- the operators along the nearby curve
  obtain ⟨M₀, hv₀, hΩ₀, hsec⟩ := exists_isBorderedCurve_opens h4 hu.finrank_eq hu.isSmoothEmbedding
    hv.1 hhol (h3 φ hvφ) v.mapsTo_boundary fun q hq m hm a b => h5.isTotallyReal hu hq hm
  obtain ⟨U0', T0', T1', W', V', _, _, _, _, _, _, R', L', hU', hT', hT1', hT₁', hd', hR', hL',
    -⟩ := exists_normalRealisation hv₀ hI'
  rw [hsec] at hU'
  have hidx (r : ℝ) : (L' r).toLinearMap.index = (L r).toLinearMap.index :=
    ((hR' r).2.2 _ (hΩ₀ _ (h5.isRealVolume hu hΩ))).trans ((hR r).2.2 Ω hΩ).symm
  set Ψ := carryForm (y e₀) v.toFun φ φ.symm (Θ e) (Θ' e) univ
  have h6 (f) (hf : f ∈ T0) : Ψ f ∈ T0' := by
    rw [← SetLike.mem_coe, hT']
    exact h5.carryForm_mem hu.injective (fun p hp => (hp trivial).elim) hu.contMDiff hv.1 (h3 φ hvφ)
      hu.isHolomorphic hhol (by simp) (hT ▸ hf)
  have h7 (f) (hf : f ∈ T1) : Ψ f ∈ T1' := by
    have h8 : MapsTo φ.symm ((𝓡∂ 2).boundary v.carrier) ((𝓡∂ 2).boundary S) := fun q hq =>
      (BorderedRiemannSurface.apply_mem_boundary_iff φ.symm q).2 hq
    refine (hT₁' _).2 ⟨h6 f ((hT₁ f).1 hf).1, ?_⟩
    filter_upwards [(φ.symm.continuous.tendsto_nhdsSet h8).eventually ((hT₁ f).1 hf).2] with q hq
    simp [Ψ, carryForm, hq]
  have h8 (q) (hq : q ∈ pointForms S E) :
      (fun w : v.carrier → E => q fun p => Θ' e p (w (φ p))) ∈ pointForms v.carrier E := by
    obtain ⟨p, a, rfl⟩ := hq
    exact ⟨φ p, a.comp (Θ' e p), rfl⟩
  have h9 := key R' (fun r _ => (hR' r).1)
    (fun r _ => ⟨(hR' r).2.1, hidx r⟩) hL'.continuousOn
    (fun f _ => h6 f f.2) (fun q hq => h8 q (hG hq)) (h2 φ h5 hI' hv.1 hhol hvφ U0' hU' F G)
  obtain ⟨h10, h11⟩ := hmoved R' (hR' 0).1 (hR' 0).2.1 (hidx 0) h6 h8
    (fun F G => h2' φ h5 hI' hv.1 hhol hvφ U0' hU' F G 0 (left_mem_Icc.2 zero_le_one)) g hgε
  obtain ⟨h12, h13⟩ := h9.isFraming σ.ne_zero
  have h14 := transportSign_change_left (hR' 0).1.isLinearMap h10 h12 h9
  rw [h11, one_mul] at h14
  have h15 : carryBorder Ψ (fun q (w : v.carrier → E) => q fun p => Θ' e p (w (φ p)))
      (Border.ofComplex (fun h p => (I p).comp (h p)) k l ψ Q M') =
        Border.ofComplex (fun h p => (I' p).comp (h p)) k l (fun j => Ψ (ψ j))
          (fun w : v.carrier → E => Q fun p => Θ' e p (w (φ p))) M' := by
    refine congrArg (fun ψ => (⟨k * 2, l * 2, ψ, _, _⟩ : Border _ _)) (funext fun j => ?_)
    refine (apply_ite Ψ _ _ _).trans (if_congr Iff.rfl rfl ?_)
    exact h5.carryForm_comp (subset_univ _)
  have h16 := ((R'.transportSign_iff_of_dense (fun f hf => ((hT₁' f).1 hf).1) hd'
    (fun r _ => (hR' r).1) (fun r _ => (hR' r).2.1) hL'.continuousOn (g := noBorder)
    (f := carryBorder Ψ _ (Border.ofComplex _ k l ψ Q M')) (fun j => h7 _ (hcf.1 j))
    fun j => j.elim0).1 1 (right_mem_Icc.2 zero_le_one)).2 h13
  rw [h15, hU', hT1'] at h16
  rw [h15, hU', hT'] at h14
  refine ⟨_, ⟨k, l, _, _, M', rfl, fun w hw j => ?_, h16⟩, hg ▸ h14⟩
  have h17 := h5.smul_mem_normalSections hu hw (χ := fun _ => 1) contMDiff_const (subset_univ _)
  simp only [one_smul] at h17
  rw [← hQ _ h17]
  exact congrArg (fun z => Q z j) (funext fun p => h5.symm_turn trivial _)

/-- Along a smooth family of holomorphic curves there is a transport. -/
theorem exists_isTransport_univ (hJ : IsSmoothFamily J' e₀) (hu : IsBorderedCurve (J' e₀) i (y e₀))
    (hy : ∀ p, ∀ᶠ r in 𝓝 (e₀, p),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    (hh : ∀ᶠ e in 𝓝 e₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) ∧
      ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e) :
    ∃ Θ Θ', IsTransport J' i e₀ y univ Θ Θ' := by
  have hJO : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  have hcr : ∀ᶠ e in 𝓝 e₀, (∀ p a, ∃ b, structureAt (J' e) (y e p) (curveDeriv (y e) p a) =
      curveDeriv (E := E) (y e) p b) ∧ ∀ p ∈ (𝓡∂ 2).boundary S, y e p ∈ range i := by
    filter_upwards [hh, hJO] with e ⟨v, hv, φ, hvφ⟩ he
    refine hvφ ▸ ⟨fun p a => ?_, fun p hp =>
      v.mapsTo_boundary ((BorderedRiemannSurface.apply_mem_boundary_iff φ p).2 hp)⟩
    have h1 := range_curveDeriv_comp (E := E) (u := v.toFun) (e := φ) p
    obtain ⟨b, hb⟩ := h1.subset ⟨a, rfl⟩
    obtain ⟨b', hb'⟩ := h1.superset ⟨turn b, rfl⟩
    exact ⟨b', by rw [hb', ← hb]; exact (hv.curveDeriv_turn (he.comp_self _) b).symm⟩
  obtain ⟨Θ, Θ', hΘ, -⟩ := exists_isTransport hJ hu isClosed_univ (fun p _ => hy p)
    (fun p _ => (continuousAt_fst (p := (e₀, p))).eventually hcr |>.mono fun q hq => hq.1 q.2)
    (fun p _ => (continuousAt_fst (p := (e₀, p))).eventually hcr |>.mono fun q hq => hq.2 q.2)
    isClosed_empty (empty_subset _) (Θ₀ := 0) (Θ₀' := 0)
    ⟨fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim, fun _ h => h.elim,
      fun _ h => h.elim, fun _ h => h.elim⟩
  exact ⟨Θ, Θ', hΘ⟩

/-- **Signs of nearby curves.** In a smooth family of holomorphic curves those near a regular curve
have its sign. -/
theorem eventually_hasSignFor (hc : IsSpinTest closes) (hJ : IsSmoothFamily J' e₀)
    (hu : IsBorderedCurve (J' e₀) i (y e₀)) {Ω : S → E [⋀^Fin 3]→L[ℝ] ℂ}
    (hΩ : IsRealVolume (J' e₀) i (y e₀) Ω)
    (hy : ∀ p, ∀ᶠ r in 𝓝 (e₀, p),
      ContMDiffAt (𝓘(ℝ, P).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞ (fun q : P × S => y q.1 q.2) r)
    (hh : ∀ᶠ e in 𝓝 e₀, ∃ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) ∧
      ∃ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e) {ε : ℤˣ}
    (hε : HasSignFor (J' e₀) i closes (y e₀) ε) :
    ∀ᶠ e in 𝓝 e₀, ∀ v : BareMap (range i), v.IsHolomorphic (fun _ => J' e) →
      ∀ φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ v.carrier, v.toFun ∘ φ = y e →
        HasSignFor (J' e) i closes v.toFun ε := by
  obtain ⟨-, I, f, hI, hf, hA, hs⟩ := hasSignFor_iff.1 hε
  have hi := hu.isSmoothEmbedding.isEmbedding.injective
  have hJO : ∀ᶠ e in 𝓝 e₀, IsAlmostComplexStructure (J' e) := by
    obtain ⟨O, hO, hO', -⟩ := hJ
    exact mem_of_superset hO hO'
  obtain ⟨Θ, Θ', hΘ⟩ := exists_isTransport_univ hJ hu hy hh
  filter_upwards [hΘ.eventually_exists_hasBorderSign hc hJ hu hΩ hh hI hf hA
    ((hasRotationSign_iff hu (hf.isBoundaryRotation hi hI hA)).1 hs) (η := fun _ => Fin.elim0)
    (funext fun j => j.elim0) univ_mem fun j => j.elim0, hΘ.eventually_forall_injective hu, hJO]
    with e h1 h2 h3 v hv φ hvφ
  obtain ⟨I', f', h4, hI', hf', hA', h5⟩ := h1 v hv φ hvφ
  have hhol (p a) := hv.curveDeriv_turn (h3.comp_self (v.toFun p)) a
  obtain ⟨M₀, hv₀, -, hsec⟩ := exists_isBorderedCurve_opens h3 hu.finrank_eq hu.isSmoothEmbedding
    hv.1 hhol (h2 φ hvφ) v.mapsTo_boundary fun q hq m hm a b => h4.isTotallyReal hu hq hm
  have h6 := hf'.isBoundaryRotation hi hI' hA'
  have h7 := hasRotationSign_iff (σ := ε) hv₀ (I := I') (by rwa [IsBoundaryRotation, hsec])
  rw [HasRotationSign, HasBorderSign, hsec] at h7
  have h8 (ψ : Fin 0 → v.carrier → EuclideanSpace ℝ (Fin 2) →L[ℝ] E) :
      (⟨0, 0, ψ, fun _ => Fin.elim0, 0⟩ : Border (v.carrier → E) _) = noBorder :=
    congrArg (fun ψ => (⟨0, 0, ψ, _⟩ : Border _ _)) (Subsingleton.elim _ _)
  exact hasSignFor_iff.2 ⟨hhol, I', f', hI', hf', hA', h7.2 (h8 _ ▸ h5)⟩

end BareCurves

end
