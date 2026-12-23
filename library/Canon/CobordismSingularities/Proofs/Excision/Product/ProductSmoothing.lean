import Canon.CobordismSingularities.Proofs.Excision.ProperNhd
import Canon.CobordismSingularities.Proofs.Excision.Product.SymmetricEquation
import Canon.CobordismSingularities.Proofs.Excision.Product.Tube
import Canon.CobordismSingularities.Proofs.Excision.Product.ZoneSmoothing

/-!
# Smoothings which keep products and symmetries

A fibrewise submanifold over an open set of times and parameters, compact over its compact
subsets, with a normal defect, is smoothed by one operator in the parameter so finely that the
zero set keeps any finitely many zones where the family is a product, follows any finitely many
symmetries and is as near its feet as wished.

## Main results

* `CobordismSingularities.Product.exists_productSmoothing`
-/

open Set Filter HigherBord Canon.Bordism CobordismSingularities.Excision
open scoped ContDiff Topology unitInterval

noncomputable section

namespace CobordismSingularities.Product

variable {E V T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup T] [NormedSpace ℝ T]

/-- Maps smooth relative to a set of parameters by common combinations are so on smaller
domains. -/
theorem isCommonRelSmooth_mono {g : E × V → E} {W W' : Set (E × V)} {H : Set V}
    (h : IsCommonRelSmooth (ι := Unit) (fun _ ↦ g) (fun _ ↦ W) H) (hW : W' ⊆ W) :
    IsCommonRelSmooth (ι := Unit) (fun _ ↦ g) (fun _ ↦ W') H := fun s₀ hs₀ ↦
  let ⟨m, c, ψ, O, hO, hsO, hc, hψ, hex⟩ := h s₀ hs₀
  ⟨m, c, ψ, O, hO, hsO, hc,
    fun i ↦ ⟨(hψ i).1, (hψ i).2.1, fun j ↦ ((hψ i).2.2 j).mono fun _ hx ↦ hW hx⟩,
    fun s hs j e he ↦ hex s hs j e fun i ↦ hW (he i)⟩

/-- **Smoothing keeping products.** A family with a normal defect, zones and symmetries is
smoothed by a family whose points are as near their feet as wished and whose projections are
injective on the tangent spaces there, which keeps the zones and follows the symmetries. -/
theorem exists_productSmoothing [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ T] {n : ℕ} (τ : E →L[ℝ] T) {Bx : Set (T × V)} (hBx : IsOpen Bx)
    {S : Set (E × V)} (hS : IsFibrewiseSubmanifold n S)
    (hSB : S ⊆ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx)
    (hScpt : ∀ K ⊆ Bx, IsCompact K → IsCompact (S ∩ (fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' K))
    {β : E →L[ℝ] E →L[ℝ] ℝ} (hβ : ∀ v, v ≠ 0 → 0 < β v v) {g : E × V → E} {W : Set (E × V)}
    (h : IsNormalDefect β S g W) {H : Set V} (hH : IsClosed H)
    (hgH : IsCommonRelSmooth (ι := Unit) (fun _ ↦ g) (fun _ ↦ W) H)
    {κ : Type} [Finite κ] {F : κ → Bool → Type} [∀ k a, NormedAddCommGroup (F k a)]
    [∀ k a, NormedSpace ℝ (F k a)] [∀ k a, FiniteDimensional ℝ (F k a)] {Λ : κ → Type*}
    {i : ∀ k a, F k a →L[ℝ] E} {π : ∀ k a, E →L[ℝ] F k a} {φ : κ → E × V → ℝ}
    {lam : ∀ k, E × V → Λ k}
    (hzone : ∀ k, IsProductZone β τ S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) (i k) (π k) (φ k)
      (lam k))
    {ι : Type} [Finite ι] {L : ι → E ≃L[ℝ] E} (hL : ∀ j, IsSymmetry β τ S (L j))
    {G₀ : Set ((E × V) × E)} (hG₀ : IsOpen G₀) (hSG₀ : ∀ p ∈ S, (p, p.1) ∈ G₀)
    {R : Set ((E × V) × (E →L[ℝ] E))} (hR : IsOpen R)
    (hSR : ∀ q ∈ S, ∀ P : E →L[ℝ] E, IsIdempotentElem P → LinearMap.range P.toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) → (q, P) ∈ R) :
    ∃ Z P, IsFamilySmoothing n S ((fun q : E × V ↦ (τ q.1, q.2)) ⁻¹' Bx) H R Z P ∧
      IsNearSmoothing S g Z P W G₀ ∧
      (∀ k, IsZoneProduct S g Z P (i k) (π k) (φ k) (lam k)) ∧
      ∀ j, IsEquivariant g Z P (L j) := by
  have := FiniteDimensional.proper ℝ (E × V)
  let π₀ : E × V → T × V := fun q ↦ (τ q.1, q.2)
  have hπ₀ : Continuous π₀ := (τ.continuous.comp continuous_fst).prodMk continuous_snd
  let B : Set (E × V) := π₀ ⁻¹' Bx
  have hB : IsOpen B := hBx.preimage hπ₀
  let foot : E × V → E × V := fun q ↦ (q.1 - g q, q.2)
  have hfootc : ContinuousOn foot W := (continuous_fst.continuousOn.sub
    h.isSmoothAlongFibres.continuousOn).prodMk continuous_snd.continuousOn
  have hfootB : ∀ q ∈ W, foot q ∈ B := fun q hq ↦ hSB (h.foot_mem q hq)
  have hfootS : ∀ p ∈ S, foot p = p := fun p hp ↦ by simp [foot, h.eq_zero p hp]
  have hgS : ∀ q ∈ S, g q = 0 ∧ IsIdempotentElem (fibreDeriv g q) ∧
      LinearMap.ker (fibreDeriv g q).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S} q.1) :=
    fun q hq ↦ ⟨h.eq_zero q hq, h.fibreDeriv_spec hq⟩
  obtain ⟨O, Q, hQ⟩ := exists_isSpectralRetraction (E →L[ℝ] E)
  choose O' Q' hQ' using fun k a ↦ exists_isSpectralRetraction (F k a →L[ℝ] F k a)
  obtain ⟨W₁, hW₁, hSW₁, hW₁W, hreg⟩ := exists_regularNhd hQ.isOpen hQ.contDiffOn
    hQ.isIdempotentElem hQ.fix hS h.isOpen h.subset h.isSmoothAlongFibres hgS
  choose Wk hWk hSWk hWkW using fun k ↦ (hzone k).exists_adaptedNhd hβ hS h hB hSB
  -- adapted, regular and symmetric points, with the blocks of the jets in the domains
  let WL : ι → Set (E × V) := fun j ↦
    interior {q | q ∈ W ∧ (L j q.1, q.2) ∈ W ∧ g (L j q.1, q.2) = L j (g q)}
  let Wb : Set (E × V) := ((W₁ ∩ B) ∩ ⋂ k, Wk k) ∩ ⋂ j, WL j
  have hWb : IsOpen Wb := (((hW₁.inter hB).inter (isOpen_iInter_of_finite fun k ↦
    (hWk k).isOpen))).inter (isOpen_iInter_of_finite fun j ↦ isOpen_interior)
  have hWbW : Wb ⊆ W := fun q hq ↦ hW₁W hq.1.1.1
  let blk : ∀ k a, (E →L[ℝ] E) → F k a →L[ℝ] F k a := fun k a D ↦
    (π k a).comp (D.comp (i k a))
  have hblk : ∀ k a, Continuous (blk k a) := fun k a ↦
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  let Ω₀ : Set ((E × V) × (E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E))) :=
    (Prod.fst ⁻¹' Wb ∩ (fun x ↦ x.2.2.1) ⁻¹' O) ∩
      ⋂ k, (Prod.fst ⁻¹' (Wb ∩ (fun q ↦ φ k (foot q)) ⁻¹' Ioi (1 / 2))) ∪
        ⋂ a, (fun x ↦ blk k a x.2.2.1) ⁻¹' O' k a
  have hΩ₀ : IsOpen Ω₀ := by
    refine ((hWb.preimage continuous_fst).inter (hQ.isOpen.preimage continuous_snd.snd.fst)).inter
      (isOpen_iInter_of_finite fun k ↦ IsOpen.union (IsOpen.preimage continuous_fst ?_)
        (isOpen_iInter_of_finite fun a ↦ (hQ' k a).isOpen.preimage
          ((hblk k a).comp continuous_snd.snd.fst)))
    exact ((hzone k).continuousOn.comp (hfootc.mono hWbW)
      fun q hq ↦ hfootB q (hWbW hq)).isOpen_inter_preimage hWb isOpen_Ioi
  let W' : Set (E × V) := Wb ∩ (fun q ↦ (q, fibreJet g q)) ⁻¹' Ω₀
  have hW' : IsOpen W' := (continuousOn_id.prodMk ((continuousOn_fibreJet h.isOpen
    h.isSmoothAlongFibres).mono hWbW)).isOpen_inter_preimage hWb hΩ₀
  have hW'W : W' ⊆ W := fun q hq ↦ hWbW hq.1
  have hgΩ : ∀ q ∈ W', (q, fibreJet g q) ∈ Ω₀ := fun q hq ↦ hq.2
  have hSW' : S ⊆ W' := by
    intro p hp
    have hpb : p ∈ Wb := ⟨⟨⟨hSW₁ hp, hSB hp⟩, mem_iInter.2 fun k ↦ hSWk k hp⟩,
      mem_iInter.2 fun j ↦ mem_interior_iff_mem_nhds.2
        (by filter_upwards [h.isOpen.mem_nhds (h.subset hp), (hL j).eventually_comm hβ hS h hp]
            with q hq hq' using ⟨hq, hq'⟩)⟩
    refine ⟨hpb, ⟨hpb, (hQ.fix _ (hgS p hp).2.1).1⟩, mem_iInter.2 fun k ↦ ?_⟩
    by_cases hφ : φ k p < 3 / 4
    · refine Or.inr (mem_iInter.2 fun a ↦ ((hQ' k a).fix _ ?_).1)
      exact (hWk k).isIdempotentElem_block (hzone k) h hSB (hWkW k) (hSWk k hp)
        (show φ k (foot p) < 3 / 4 by rwa [hfootS p hp]) (hgS p hp).2.1 a
    · refine Or.inl ⟨hpb, show (1 : ℝ) / 2 < φ k (foot p) from ?_⟩
      rw [hfootS p hp]
      linarith [not_lt.1 hφ]
  have hblock : ∀ {q : E × V} {J : E × (E →L[ℝ] E) × (E →L[ℝ] E →L[ℝ] E)}, (q, J) ∈ Ω₀ →
      J.2.1 ∈ O ∧ ∀ k, φ k (foot q) < 1 / 2 → ∀ a, blk k a J.2.1 ∈ O' k a := fun {q J} hJ ↦
    ⟨hJ.1.2, fun k hφ a ↦ mem_iInter.1 ((mem_iInter.1 hJ.2 k).resolve_left fun h' ↦
      absurd h'.2 (not_lt.2 hφ.le)) a⟩
  obtain ⟨N₀, U, hN₀W, hN₀, hU, hSU, hUN⟩ := exists_nested_properNhds hπ₀ hBx hSB hScpt hW' hSW'
  let D : Set (E × V) := interior N₀ ∩ B
  have hD : IsOpen D := isOpen_interior.inter hB
  have hDW' : D ⊆ W' := fun q hq ↦ hN₀W (interior_subset hq.1)
  have hSD : S ⊆ D := fun q hq ↦ ⟨hUN q (subset_closure (hSU hq)) (hSB hq), hSB hq⟩
  have hlamf : ∀ k, ∀ p ∈ S, φ k p < 1 →
      ∀ᶠ x in 𝓝 p, x ∈ S → lam k x = lam k p := fun k p hp hφ ↦
    (hzone k).exchangeable.eventually_eq p ⟨hp, hSB hp, hφ⟩
  have hφc : ∀ k, ∀ p ∈ B, ∀ c, c < φ k p → ∀ᶠ x in 𝓝 p, c < φ k x := fun k p hp c hc ↦
    ((hzone k).continuousOn.continuousAt (hB.mem_nhds hp)).eventually (Ioi_mem_nhds hc)
  -- the pairs of a point of the family and a point near it
  let Gd : Set ((E × V) × E) := interior {x | x ∈ G₀ ∧ (x.2, x.1.2) ∈ D ∧
    (∀ j, (L j x.2, x.1.2) ∈ D) ∧ ∀ k, x.1 ∈ S → φ k x.1 < 1 / 4 →
      φ k (foot (x.2, x.1.2)) < 1 / 2 ∧ lam k (foot (x.2, x.1.2)) = lam k x.1}
  have hSGd : ∀ p ∈ S, (p, p.1) ∈ Gd := by
    intro p hp
    have ht : Tendsto (fun x : (E × V) × E ↦ (x.2, x.1.2)) (𝓝 (p, p.1)) (𝓝 p) :=
      (continuous_snd.prodMk continuous_fst.snd).tendsto' _ _ rfl
    have ht₁ : Tendsto (fun x : (E × V) × E ↦ x.1) (𝓝 (p, p.1)) (𝓝 p) := continuous_fst.tendsto _
    have hk : ∀ k, ∀ᶠ x : (E × V) × E in 𝓝 (p, p.1), x.1 ∈ S → φ k x.1 < 1 / 4 →
        φ k (foot (x.2, x.1.2)) < 1 / 2 ∧ lam k (foot (x.2, x.1.2)) = lam k x.1 := fun k ↦ by
      by_cases hφ : φ k p < 1 / 2
      · filter_upwards [ht.eventually ((hzone k).eventually_foot h hSB (h.subset hp)
          (c := 1 / 2) (by norm_num) (show φ k (foot p) < 1 / 2 by rwa [hfootS p hp])),
          ht₁.eventually (hlamf k p hp (hφ.trans (by norm_num)))] with x hx hx' hxS _
        refine ⟨hx.2.1, hx.2.2.trans ?_⟩
        show lam k (foot p) = _
        rw [hfootS p hp, hx' hxS]
      · exact (ht₁.eventually (hφc k p (hSB hp) (1 / 4) (by linarith [not_lt.1 hφ]))).mono
          fun x hx _ hx' ↦ absurd hx' (not_lt.2 hx.le)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [hG₀.mem_nhds (hSG₀ p hp), ht.eventually (hD.mem_nhds (hSD hp)),
      eventually_all.2 fun j ↦ (((L j).continuous.comp continuous_snd).prodMk
        continuous_fst.snd).continuousAt.eventually_mem (x := (p, p.1))
          (hD.mem_nhds (hSD (((hL j).mem_iff p.1 p.2).2 hp))),
      eventually_all.2 hk] with x h₁ h₂ h₃ h₄ using ⟨h₁, h₂, h₃, h₄⟩
  obtain ⟨ε, hεc, hεpos, hε⟩ := exists_tubeRadius τ hBx hScpt isOpen_interior hSGd
  -- the neighbourhood of the zeros
  let U₁ : Set (E × V) := U ∩ ((W ∩ B) ∩ (fun q ↦ (‖g q‖, ε (π₀ q))) ⁻¹' {x | x.1 < x.2})
  have hU₁ : IsOpen U₁ := hU.inter (((h.isSmoothAlongFibres.continuousOn.norm.mono
    inter_subset_left).prodMk (hεc.comp hπ₀.continuousOn fun q hq ↦ hq.2)).isOpen_inter_preimage
      (h.isOpen.inter hB) (isOpen_lt continuous_fst continuous_snd))
  have hSU₁ : S ⊆ U₁ := fun q hq ↦ ⟨hSU hq, ⟨h.subset hq, hSB hq⟩, show ‖g q‖ < _ by
    rw [h.eq_zero q hq, norm_zero]
    exact hεpos _ (hSB hq)⟩
  -- the fineness of the reparametrisations
  let Dg : Set ((E × V) × V) := interior {x | x.1 ∈ W ∧ ∀ k, φ k (foot x.1) < 1 / 2 →
    φ k (foot (x.1.1, x.2)) < 3 / 4 ∧ lam k (foot (x.1.1, x.2)) = lam k (foot x.1)}
  have hgDg : ∀ q ∈ W', (q, q.2) ∈ Dg := by
    intro q hq
    have ht : Tendsto (fun x : (E × V) × V ↦ (x.1.1, x.2)) (𝓝 (q, q.2)) (𝓝 q) :=
      (continuous_fst.fst.prodMk continuous_snd).tendsto' _ _ rfl
    have ht₁ : Tendsto (fun x : (E × V) × V ↦ x.1) (𝓝 (q, q.2)) (𝓝 q) := continuous_fst.tendsto _
    have hk : ∀ k, ∀ᶠ x : (E × V) × V in 𝓝 (q, q.2), φ k (foot x.1) < 1 / 2 →
        φ k (foot (x.1.1, x.2)) < 3 / 4 ∧ lam k (foot (x.1.1, x.2)) = lam k (foot x.1) := fun k ↦ by
      by_cases hφ : φ k (foot q) < 3 / 4
      · have hev := (hzone k).eventually_foot h hSB (hW'W hq) (c := 3 / 4) (by norm_num) hφ
        filter_upwards [ht.eventually hev, ht₁.eventually hev] with x hx hx' _
        exact ⟨hx.2.1, hx.2.2.trans hx'.2.2.symm⟩
      · refine (ht₁.eventually (((hfootc.continuousAt (h.isOpen.mem_nhds (hW'W hq))).eventually
          (hφc k _ (hfootB q (hW'W hq)) (1 / 2) (by linarith [not_lt.1 hφ]))))).mono
          fun x hx hx' ↦ absurd hx' (not_lt.2 hx.le)
    refine mem_interior_iff_mem_nhds.2 ?_
    filter_upwards [ht₁.eventually (h.isOpen.mem_nhds (hW'W hq)),
      eventually_all.2 hk] with x h₁ h₂ using ⟨h₁, h₂⟩
  obtain ⟨R₁, hR₁, hSR₁, hR₁inj⟩ := h.exists_isOpen_injOn_foot
  obtain ⟨A, hshift, hh, hjets, hzeros, hsm⟩ := exists_operatorSmoothing τ hBx hQ.isOpen
    hQ.contDiffOn hQ.isIdempotentElem hQ.fix hSB hW' (h.isSmoothAlongFibres.mono hW'W) hgS
    (fun q hq ↦ hreg q hq.1.1.1.1) hH (isCommonRelSmooth_mono hgH hW'W) hN₀W hN₀ hU₁ hSU₁
    (fun q hq ↦ hUN q (closure_mono inter_subset_left hq)) hΩ₀ hgΩ (Dg := Dg) isOpen_interior hgDg
    (hR.inter hR₁) fun q hq P hP hrange ↦ ⟨hSR q hq P hP hrange, hSR₁ q hq P hP hrange⟩
  set P : E × (V × I) → E →L[ℝ] E := fun z ↦ eqProj Q (fibreJet (A.segment τ g) z) with hP
  set Z : Set (E × (V × I)) := {z | ((z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx) ∧
    eqMap Q (fibreJet (A.segment τ g) z) = 0}
  have hZU : ∀ z ∈ Z, (z.1, z.2.1) ∈ U₁ ∧
      fibreJet (A.segment τ g) z ∈ regularJets n O Q := fun z hz ↦
    hzeros z hz.1.1 hz.1.2 hz.2
  have htube : ∀ z ∈ Z, ∀ p ∈ S, p.2 = z.2.1 → ∀ e e', τ e = τ z.1 →
      dist e p.1 ≤ ‖g (z.1, z.2.1)‖ → dist e' p.1 ≤ ‖g (z.1, z.2.1)‖ → (p, e') ∈ Gd := by
    intro z hz p hp hps e e' hτ hd hd'
    have hlt : ‖g (z.1, z.2.1)‖ < ε (τ e, p.2) := by
      rw [hτ, hps]
      exact (hZU z hz).1.2.2
    exact hε p hp e e' (by rw [hτ, hps]; exact hz.1.2) (hd.trans_lt hlt) (hd'.trans_lt hlt)
  have hnear : ∀ z ∈ Z, (footPoint g z, z.1) ∈ Gd := fun z hz ↦
    htube z hz (footPoint g z) (h.foot_mem _ (hW'W (hDW' hz.1))) rfl z.1 z.1 rfl
      (by simp [footPoint]) (by simp [footPoint])
  refine ⟨Z, P, ?_, ⟨fun z hz ↦ hW'W (hDW' hz.1), fun z hz ↦ (interior_subset (hnear z hz)).1,
    fun z hz ↦ (hR₁inj _ _ (hsm.mem z hz).2.2).2⟩, fun k ↦ ?_, fun j ↦ ?_⟩
  · exact { hsm with mem := fun z hz ↦ ⟨(hsm.mem z hz).1, (hsm.mem z hz).2.1⟩ }
  · have hA : IsAdaptedNhd g (i k) (π k) (φ k) (lam k) W' :=
      (hWk k).mono hW' fun q hq ↦ mem_iInter.1 hq.1.1.2 k
    have hK : KeepsZone A τ g (φ k) (lam k) D W' :=
      ⟨hD, hDW', fun q hq ↦ hq.2, fun q hq a b hab ↦ ⟨(hshift q hq.1 hq.2 a b hab).1,
        fun hφ ↦ (interior_subset (hshift q hq.1 hq.2 a b hab).2).2 k hφ⟩⟩
    refine hK.isZoneProduct (hzone k) h hSB hA hW'W hQ (hQ' k) hSW'
      (fun q hq ↦ (hreg q hq.1.1.1.1).2) (fun q hq ↦ ⟨(hblock (hgΩ q hq)).1,
        (hblock (hgΩ q hq)).2 k⟩) hh (fun z hz ↦ ⟨(hblock (hjets z hz.1 hz.2)).1,
          (hblock (hjets z hz.1 hz.2)).2 k⟩) (fun z ↦ Iff.rfl) (fun z hz ↦ (hZU z hz).2.2.1)
      fun z hz p hp hps e e' hτ hd hd' hφ ↦ ?_
    obtain ⟨-, h₂, -, h₄⟩ := interior_subset (htube z hz p hp hps e e' hτ hd hd')
    obtain ⟨h₅, h₆⟩ := h₄ k hp hφ
    dsimp only at h₂ h₅ h₆
    rw [hps] at h₂ h₅ h₆
    exact ⟨h₂, h₅, h₆⟩
  · obtain ⟨hτ, -, hn, hn', -⟩ := hL j
    have hcomm : ∀ q ∈ W', (L j q.1, q.2) ∈ W ∧ g (L j q.1, q.2) = L j (g q) := fun q hq ↦
      (interior_subset (mem_iInter.1 hq.1.2 j)).2
    have hLD : ∀ z ∈ Z, (L j z.1, z.2.1) ∈ D := fun z hz ↦
      (interior_subset (hnear z hz)).2.2.1 j
    have hU₂ : IsOpen {z : E × (V × I) | (z.1, z.2.1) ∈ interior N₀ ∧ (τ z.1, z.2.1) ∈ Bx} :=
      hD.preimage (continuous_fst.prodMk continuous_snd.fst)
    have hev : ∀ z ∈ Z, ∀ᶠ x in 𝓝 z.1,
        A.segment τ g (L j x, z.2) = L j (A.segment τ g (x, z.2)) := fun z hz ↦ by
      filter_upwards [(continuous_id.prodMk (continuous_const (y := z.2.1))).continuousAt
        |>.eventually_mem (hD.mem_nhds hz.1)] with x hx
      refine A.map_segment_congr (L := ContinuousLinearMap.id ℝ E) (L' := (L j : E →L[ℝ] E))
        (z := (L j x, z.2)) (z' := (x, z.2)) (hτ x) rfl (by rw [hτ]; exact hx.2)
        (hcomm _ (hDW' hx)).2 fun a b hab ↦ ?_
      simp only [hτ] at hab
      exact (hcomm _ (hshift _ hx.1 hx.2 a b hab).1).2
    refine ⟨fun z hz ↦ ⟨⟨(hLD z hz).1, (hLD z hz).2⟩, ?_⟩, fun z hz ↦ ?_, fun z hz v ↦ ?_⟩
    · show eqMap Q (fibreJet (A.segment τ g) (L j z.1, z.2)) = 0
      rw [eqMap_symmetry (e := z.1) (p := z.2) hn hn' hQ hU₂ hh hz.1
        (hblock (hjets z hz.1.1 hz.1.2)).1
        (hblock (hjets (L j z.1, z.2) (hLD z hz).1 (hLD z hz).2)).1 (hev z hz), hz.2, map_zero]
    · refine Prod.ext ?_ rfl
      show L j z.1 - g (L j z.1, z.2.1) = L j (z.1 - g (z.1, z.2.1))
      rw [(hcomm _ (hDW' hz.1)).2, map_sub]
    · exact eqProj_symmetry (e := z.1) (p := z.2) hn hn' hQ hU₂ hh hz.1
        (hblock (hjets z hz.1.1 hz.1.2)).1
        (hblock (hjets (L j z.1, z.2) (hLD z hz).1 (hLD z hz).2)).1 (hev z hz)
        (hZU z hz).2.2.1 v

end CobordismSingularities.Product
