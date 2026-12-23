/-
The models of the small times of collar layers, from cones along critical families.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarStretch
import Canon.InstantonFloer.Closed.Proofs.Casson.ConeNondegenerate
import Canon.InstantonFloer.Closed.Proofs.Casson.FiniteParity
import Canon.InstantonFloer.Closed.Proofs.Casson.RealiseMeeting
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FiniteData
import Canon.Lemmas.GaugeAnalysis.HomologySphereFrame.Proofs.Coframe

/-!
# Models of the layers of a collar

The small times of a word of layers are a small perturbation in a space in which these layers come
first.  Its irreducible classes are the irreducible meetings of the word; where these have signs a
critical family from the trivial connection, read in a space with more layers, carries cones of
cut complexes.  So each point is non-degenerate and the parity of its degree is read by the sign
of its meeting.  The cones along critical families are constructed separately, by cutting the
collar above the layers.

## Main definitions

* `FarTopology.InstantonClosed.Casson.CollarLayers.HasCriticalCones`: the cones along critical
  families.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_criticalPoint_of_meeting`: the point of
  one meeting.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_model`: the models.
* `FarTopology.InstantonClosed.exists_layerModel`: the same in the words of a stabilised pair.
-/

open Set Filter Topology InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

open Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {G N : ℕ}

namespace Casson.CollarLayers

variable (C : CollarLayers o G)

/-- Along every path of meetings to the trivial one there is a path of critical connections to the
trivial connection with these tuples on the first side, and in every space with the layers first
exact cones over it, continuous in the time, with the finite complexes of the meetings; at the
trivial connection the constants pair negatively. -/
def HasCriticalCones (e : OrientedFrame o') : Prop :=
  ∀ (L : ℕ) (T' : Fin L → TwistCurve G) (a b : ℝ → SUTwoTuple (Fin G))
    (w : ℝ → Fin L → ℝ), Continuous a → Continuous b → Continuous w →
    a 1 = 1 → b 1 = 1 → w 1 = 0 →
    (∀ t ∈ Icc (0 : ℝ) 1,
      layerWord T' (w t) (restriction C.leftWord (a t)) = restriction C.rightWord (b t)) →
    ∃ (B : ℝ → Form M) (hB : ∀ t, IsConnection (B t)),
      (∀ l, Continuous fun q : ℝ × M => B q.1 l q.2) ∧ B 1 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, C.IsLayerCritical e T' (C.signedTimes e T' (w t)) (B t) ∧
        C.IsLeftTuple e (B t) (a t)) ∧
      ∀ Q : PerturbationFamily e,
        (∀ k : Fin L, Q.data k = (C.isLayer_layerMap e (T' k) (layerHeight k)).datum) →
        ∃ c : ℝ → ConeData (functionFields e) (formFields e) (EuclideanSpace ℝ (Fin 3))
            (Slots G) (Slots G) (EuclideanSpace ℝ (Fin 3)),
          (∀ t ∈ Icc (0 : ℝ) 1,
            (∀ v, splitFields e
              (hessianEnd Q (firstTerms Q L (C.signedTimes e T' (w t))) (hB t) v) =
                (c t).hessian (splitFields e v)) ∧
            (c t).IsExact ∧
            (c t).D = Matrix.toEuclideanLin (pairDifferential
              (layerWord T' (w t) ∘ restriction C.leftWord) (restriction C.rightWord) (a t) (b t)) ∧
            (c t).J = Matrix.toEuclideanLin (pairOrbit (a t) (b t)) ∧
            (c t).R = Matrix.toEuclideanLin
              (relatorDifferential (restriction C.rightWord (b t)))) ∧
          ((∀ v, ContinuousOn (fun t => (c t).Φ₀ v) (Icc 0 1)) ∧
            (∀ v, ContinuousOn (fun t => (c t).Φ₁ v) (Icc 0 1)) ∧
            (∀ v, ContinuousOn (fun t => (c t).Φ₂ v) (Icc 0 1)) ∧
            ∀ v, ContinuousOn (fun t => (c t).Φ₃ v) (Icc 0 1)) ∧
          ∃ (κ : functionFields e →ₗ[ℝ] functionFields e) (p : ℝ), 0 < p ∧
            (∀ γ, (c 1).d (κ γ) = 0) ∧ (∀ γ, (c 1).d γ = 0 → κ γ = γ) ∧
            (∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫) ∧
            (c 1).Ψ₃ ∘ₗ κ ∘ₗ (c 1).Φ₀ = -(p • LinearMap.id)

variable {C} {e : OrientedFrame o'} (hcones : C.HasCriticalCones e)
  {T : Fin N → TwistCurve G}
  (hpath : ∀ (u : Fin N → ℝ) (x y : SUTwoTuple (Fin G)),
    layerWord T u (restriction C.leftWord x) = restriction C.rightWord y →
    ∃ (L : ℕ) (T₂ : Fin L → TwistCurve G) (a b : ℝ → SUTwoTuple (Fin G))
      (w : ℝ → Fin (N + L) → ℝ), Continuous a ∧ Continuous b ∧ Continuous w ∧
      a 0 = 1 ∧ b 0 = 1 ∧ w 0 = 0 ∧ a 1 = x ∧ b 1 = y ∧ w 1 = Fin.append u 0 ∧
      ∀ t, layerWord (Fin.append T T₂) (w t) (restriction C.leftWord (a t)) =
        restriction C.rightWord (b t))
include hcones hpath

/-- **The point of a meeting with a sign**: a non-degenerate critical connection of the times with
this tuple on the first side, the degree of whose class has the parity read by the sign. -/
theorem exists_criticalPoint_of_meeting [ConnectedSpace M]
    (hp : IsSplittingPair C.leftWord C.rightWord) {P : PerturbationFamily e}
    (hdata : ∀ k : Fin N, P.data k = (C.isLayer_layerMap e (T k) (layerHeight k)).datum)
    {u : Fin N → ℝ} (hπ : IsSmall P (firstTerms P N (C.signedTimes e T u)))
    {x y : SUTwoTuple (Fin G)} (hx : IsIrreducibleTuple x) {τ : ℤ}
    (hτ : HasLocalSign (layerWord T u ∘ restriction C.leftWord) (restriction C.rightWord) x y τ) :
    ∃ A : IrreducibleCriticalPoint P (firstTerms P N (C.signedTimes e T u)),
      C.IsLeftTuple e A.1 x ∧
      IsNondegenerate P (firstTerms P N (C.signedTimes e T u)) A.1 ∧
      ∀ i, HasDegree (IrreducibleCriticalClass.mk A) i →
        (-1) ^ (i.val + 1) = (-1) ^ G * (homologyMatrix C.leftWord C.rightWord).det.sign * τ := by
  obtain ⟨L, T₂, a, b, w, ha, hb, hw, ha0, hb0, hw0, ha1, hb1, hw1, he⟩ := hpath u x y hτ.1
  set T' := Fin.append T T₂
  have hrev : Continuous fun t : ℝ => 1 - t := continuous_const.sub continuous_id
  obtain ⟨B₀, hB₀, hB₀c, hB₀1, hB₀t, hQc⟩ := hcones (N + L) T' (fun t => a (1 - t))
    (fun t => b (1 - t)) (fun t => w (1 - t)) (ha.comp hrev) (hb.comp hrev) (hw.comp hrev)
    (by simp [ha0]) (by simp [hb0]) (by simp [hw0]) fun t _ => he _
  obtain ⟨Q, hQ⟩ := exists_perturbationSpace_data e
    fun k : Fin (N + L) => (C.isLayer_layerMap e (T' k) (layerHeight k)).datum
  obtain ⟨c₀, hc₀, ⟨h₀, h₁, h₂, h₃⟩, κ, p, hp0, hκd, hκ, hκs, hκp⟩ :=
    hQc Q.toPerturbationFamily hQ
  -- everything on the unit interval, from the trivial connection on
  let r : ℝ → ℝ := fun t => 1 - (projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
  have hr : Continuous r := hrev.comp (continuous_subtype_val.comp continuous_projIcc)
  have hrI : ∀ t, r t ∈ Icc (0 : ℝ) 1 := fun t =>
    have h := (projIcc (0 : ℝ) 1 zero_le_one t).2
    ⟨sub_nonneg.2 h.2, sub_le_self _ h.1⟩
  have hr0 : r 0 = 1 := by simp [r]
  have hr1 : r 1 = 0 := by simp [r]
  let p' : ℝ → Q.Element := fun t =>
    firstTerms Q.toPerturbationFamily (N + L) (C.signedTimes e T' (w (1 - r t)))
  let π' := firstTerms Q.toPerturbationFamily (N + L) (Fin.append (C.signedTimes e T u) 0)
  have hPQ : ∀ A : Form M, IsConnection A → Q.toPerturbationFamily.gradient π' A =
      P.gradient (firstTerms P N (C.signedTimes e T u)) A := fun A hA =>
    (C.gradient_firstTerms_append_zero e T T₂ (C.signedTimes e T u) hdata hQ hA).symm
  have hpc : Continuous p' := (continuous_firstTerms _ _).comp <|
    continuous_pi fun k => continuous_const.mul
      ((continuous_apply k).comp (hw.comp (hrev.comp hr)))
  have hp'1 : p' 1 = π' := by simp [p', π', hr1, hw1, T', C.signedTimes_append_zero]
  have hp'0 : p' 0 = 0 := by
    have h : C.signedTimes e T' (w 0) = 0 := funext fun k => by simp [signedTimes, hw0]
    simp [p', hr0, h]
  -- the point at the end
  have hcr := (hB₀t 0 ⟨le_rfl, zero_le_one⟩).1
  simp only [sub_zero, hw1] at hcr
  have hcrit : C.IsLayerCritical e T (C.signedTimes e T u) (B₀ 0) := by
    rw [C.signedTimes_append_zero] at hcr
    exact (C.isLayerCritical_append_zero_iff e T T₂ _).1 hcr
  have hleft : C.IsLeftTuple e (B₀ 0) x := by
    simpa [ha1] using (hB₀t 0 ⟨le_rfl, zero_le_one⟩).2
  have hirr : IsIrreducible e (B₀ 0) :=
    (hcrit.isIrreducible_iff_of_isLeftTuple C hp.closure_range_right hleft).2 hx
  have hmem := (mem_criticalSet_firstTerms_iff C T P hdata _ (B₀ 0)).2 hcrit
  let A : IrreducibleCriticalPoint P (firstTerms P N (C.signedTimes e T u)) :=
    ⟨B₀ 0, hmem, hirr⟩
  -- the cones
  have hcH : ∀ t v, splitFields e
      (hessianEnd Q.toPerturbationFamily (p' t) (hB₀ (r t)) v) =
        (c₀ (r t)).hessian (splitFields e v) := fun t => (hc₀ _ (hrI t)).1
  have hD : ∀ t, (c₀ (r t)).D = Matrix.toEuclideanLin (pairDifferential
      (layerWord T' (w (1 - r t)) ∘ restriction C.leftWord) (restriction C.rightWord)
        (a (1 - r t)) (b (1 - r t))) := fun t => (hc₀ _ (hrI t)).2.2.1
  have hJ : ∀ t, (c₀ (r t)).J = Matrix.toEuclideanLin (pairOrbit (a (1 - r t)) (b (1 - r t))) :=
    fun t => (hc₀ _ (hrI t)).2.2.2.1
  have hR : ∀ t, (c₀ (r t)).R = Matrix.toEuclideanLin
      (relatorDifferential (restriction C.rightWord (b (1 - r t)))) :=
    fun t => (hc₀ _ (hrI t)).2.2.2.2
  have hid : layerWord T' (w 1) = layerWord T u := funext fun z => by
    rw [hw1, layerWord_append, layerWord_zero]
  have hT : Function.Injective (c₀ (r 1)).corner := ConeData.injective_corner
    (f := layerWord T u ∘ restriction C.leftWord) (h := restriction C.rightWord) (a := x) (b := y)
    (by simpa [hr1, hid, ha1, hb1] using hD 1) (by simpa [hr1, ha1, hb1] using hJ 1)
    (by simpa [hr1, hb1] using hR 1) hτ
  have hnd' : IsNondegenerate Q.toPerturbationFamily (p' 1) (B₀ (r 1)) :=
    isNondegenerate_of_cone (hB₀ (r 1)) (c₀ (r 1)) (hcH 1) (hc₀ _ (hrI 1)).2.1 hT rfl
  have hnd : IsNondegenerate P (firstTerms P N (C.signedTimes e T u)) (B₀ 0) := by
    rw [← isNondegenerate_iff_of_gradient hPQ (hB₀ 0)]
    simpa [hp'1, hr1] using hnd'
  refine ⟨A, hleft, hnd, fun i hi => ?_⟩
  have hcont : ∀ {V : Type} [TopologicalSpace V] {F : ℝ → V},
      ContinuousOn F (Icc 0 1) → Continuous fun t => F (r t) :=
    fun h => h.comp_continuous hr hrI
  have hs : Continuous fun t => 1 - r t := hrev.comp hr
  refine degree_parity_of_finitePath hπ hPQ hpc (B := fun t => B₀ (r t))
    (fun t => hB₀ (r t))
    (fun l => (hB₀c l).comp ((hr.comp continuous_fst).prodMk continuous_snd)) hp'0 hp'1
    (by simp [hr0, hB₀1]) A (by simp [hr1, A]) (splitFields e)
    (fun v v' => (inner_splitFields v v').symm) (fun t => c₀ (r t)) hcH
    (fun t _ => (hc₀ _ (hrI t)).2.1) (fun v => hcont (h₀ v)) (fun v => hcont (h₁ v))
    (fun v => hcont (h₂ v)) (fun v => hcont (h₃ v)) T' (hw.comp hs) (ha.comp hs) (hb.comp hs)
    (by simp [hr0, hw0]) (by simp [hr0, ha0]) (by simp [hr0, hb0]) hJ hD hR hp.isUnit_det.ne_zero
    (κ := κ) (by rw [hr0]; exact hκd) (by rw [hr0]; exact hκ) hκs (neg_neg_iff_pos.2 hp0)
    (by rw [hr0]; simpa [neg_smul] using hκp) ?_ hi
    (by simpa [hr1, hid, ha1, hb1] using hτ)
  intro γ hγ
  have h : hessianEnd Q.toPerturbationFamily (p' 1) (hB₀ (r 1))
      ((splitFields e).symm (γ, 0)) = 0 := (splitFields e).injective <| by
    rw [hcH, LinearEquiv.apply_symm_apply, ConeData.hessian_apply, map_zero]
    simp [hγ]
  have h' := eq_zero_of_isNondegenerate _ _ (by simpa [hr1] using hirr) hnd'
    (isSmoothPair_toPair _) (by rw [← toPair_hessianEnd _ _ (hB₀ (r 1)), h, map_zero])
  rw [← map_zero (toPair (e := e)), toPair_injective.eq_iff, LinearEquiv.map_eq_zero_iff] at h'
  exact (Prod.ext_iff.1 h').1

/-- **The models of small times**: a space in which the layers come first, where for small times
whose irreducible meetings have signs every irreducible critical point is non-degenerate and the
classes are these meetings, with the parity of one more than the degree read by the signs. -/
theorem exists_model (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hp : IsSplittingPair C.leftWord C.rightWord) :
    ∃ (P : PerturbationSpace e) (K : ℝ), ∃ ρ > (0 : ℝ),
      ∀ u : Fin N → ℝ, ‖u‖ < ρ →
      (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
        layerWord T u (restriction C.leftWord x) = restriction C.rightWord y →
          ∃ t, HasLocalSign (layerWord T u ∘ restriction C.leftWord) (restriction C.rightWord)
            x y t) →
      ∃ π : P.Element, ‖π‖ ≤ K * ‖u‖ ∧
        (∀ A ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e A →
          IsNondegenerate P.toPerturbationFamily π A) ∧
        ∃ rep : IrreducibleCriticalClass P.toPerturbationFamily π →
            SUTwoTuple (Fin G) × SUTwoTuple (Fin G),
          (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
            layerWord T u (restriction C.leftWord (rep a).1) =
              restriction C.rightWord (rep a).2) ∧
          (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
            layerWord T u (restriction C.leftWord x) = restriction C.rightWord y →
              ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
          ∀ a i, HasDegree a i → ∀ x y k, conjugate k x = (rep a).1 →
            conjugate k y = (rep a).2 → ∀ t,
            HasLocalSign (layerWord T u ∘ restriction C.leftWord) (restriction C.rightWord) x y t →
              (-1) ^ (i.val + 1) =
                (-1) ^ G * (homologyMatrix C.leftWord C.rightWord).det.sign * t := by
  have : ConnectedSpace M := hM.2.2.2.2.1
  obtain ⟨P, hP⟩ := exists_perturbationSpace_data e
    fun k : Fin N => (C.isLayer_layerMap e (T k) (layerHeight k)).datum
  let Λ := LinearMap.toContinuousLinearMap (firstTerms P.toPerturbationFamily N ∘ₗ
    LinearMap.pi fun k =>
      C.bandSign e (T k) • LinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) k)
  obtain ⟨r₀, hr₀, hsmall⟩ := exists_pos_isSmall (P := P.toPerturbationFamily) hM
  refine ⟨P, ‖Λ‖, r₀ / (‖Λ‖ + 1), div_pos hr₀ (by positivity), fun u hu hsig => ?_⟩
  have hb : ‖firstTerms P.toPerturbationFamily N (C.signedTimes e T u)‖ ≤ ‖Λ‖ * ‖u‖ :=
    Λ.le_opNorm u
  have hπ : IsSmall P.toPerturbationFamily
      (firstTerms P.toPerturbationFamily N (C.signedTimes e T u)) := hsmall _ <| by
    refine hb.trans_lt ?_
    rw [lt_div_iff₀ (by positivity)] at hu
    nlinarith [norm_nonneg Λ, norm_nonneg u]
  have hfam : ∀ (L : ℕ) (T' : Fin L → TwistCurve G) (a b : ℝ → SUTwoTuple (Fin G))
      (w : ℝ → Fin L → ℝ), Continuous a → Continuous b → Continuous w →
      a 1 = 1 → b 1 = 1 → w 1 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        layerWord T' (w t) (restriction C.leftWord (a t)) = restriction C.rightWord (b t)) →
      ∃ B : ℝ → Form M, (∀ t, IsConnection (B t)) ∧
        (∀ l, Continuous fun q : ℝ × M => B q.1 l q.2) ∧ B 1 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, C.IsLayerCritical e T' (C.signedTimes e T' (w t)) (B t) ∧
          C.IsLeftTuple e (B t) (a t) := fun L T' a b w ha hb hw ha1 hb1 hw1 he => by
    obtain ⟨B, hB, hBc, hB1, hBt, -⟩ := hcones L T' a b w ha hb hw ha1 hb1 hw1 he
    exact ⟨B, hB, hBc, hB1, hBt⟩
  obtain ⟨rep, hmeet, honly, hread⟩ := C.exists_classRep_of_layers hp T P.toPerturbationFamily hP u
    (fun x y _ _ he => by
      obtain ⟨L, T₂, a, b, w, ha, hb, hw, ha0, hb0, hw0, ha1, -, hw1, he'⟩ := hpath u x y he
      exact C.exists_isLayerCritical_of_meeting hfam ⟨L, T₂, a, b, w, ha, hb, hw, ha0, hb0, hw0,
        ⟨1, by funext i; simp [conjugate, ha1]⟩, hw1, fun t _ => he' t⟩)
  have hinv : ∀ {k} {z z' : SUTwoTuple (Fin G)}, conjugate k z = z' → IsIrreducibleTuple z' →
      IsIrreducibleTuple z := fun {k z z'} h hz' => by
    have hz : conjugate k⁻¹ z' = z := by rw [← h]; funext i; simp [conjugate, mul_assoc]
    exact hz ▸ hz'.conj k⁻¹
  -- the class of the point of a meeting
  have hclass : ∀ a x y k t, conjugate k x = (rep a).1 → conjugate k y = (rep a).2 →
      HasLocalSign (layerWord T u ∘ restriction C.leftWord) (restriction C.rightWord) x y t →
      ∃ A, IrreducibleCriticalClass.mk A = a ∧
        IsNondegenerate P.toPerturbationFamily
          (firstTerms P.toPerturbationFamily N (C.signedTimes e T u)) A.1 ∧
        ∀ i, HasDegree (IrreducibleCriticalClass.mk A) i → (-1) ^ (i.val + 1) =
          (-1) ^ G * (homologyMatrix C.leftWord C.rightWord).det.sign * t := by
    intro a x y k t hkx hky ht
    have hx := hinv hkx (hmeet a).1
    have hy := hinv hky (hmeet a).2.1
    obtain ⟨A, hA, hnd, hdeg⟩ :=
      exists_criticalPoint_of_meeting hcones hpath hp hP hπ hx ht
    obtain ⟨l, hl⟩ := hread A x hA
    refine ⟨A, (honly x y hx hy ht.1).unique ⟨l, hl, restriction_injective
      hp.closure_range_right ?_⟩ ⟨k, hkx, hky⟩, hnd, hdeg⟩
    rw [← conjugate_restriction, ← ht.1, Function.comp_apply,
      show conjugate l (layerWord T u (restriction C.leftWord x)) =
        layerWord T u (conjugate l (restriction C.leftWord x)) from (layerWord_conj T u l _).symm,
      conjugate_restriction, hl]
    exact (hmeet _).2.2
  refine ⟨_, hb, fun A hA hirr => ?_, rep, hmeet, honly, fun a i hi x y k hkx hky t ht => ?_⟩
  · let A₀ : IrreducibleCriticalPoint P.toPerturbationFamily
        (firstTerms P.toPerturbationFamily N (C.signedTimes e T u)) := ⟨A, hA, hirr⟩
    obtain ⟨h1, h2, h3⟩ := hmeet (IrreducibleCriticalClass.mk A₀)
    obtain ⟨t, ht⟩ := hsig _ _ h1 h2 h3
    obtain ⟨A₁, hA₁, hnd, -⟩ := hclass (IrreducibleCriticalClass.mk A₀) _ _ 1 t
      (funext fun i => by simp [conjugate])
      (funext fun i => by simp [conjugate]) ht
    obtain ⟨h, hh, he⟩ := exists_gauge_of_mk_eq _ _ (B := A₀) (B' := A₁) hA₁.symm
    by_contra hn
    exact not_isNondegenerate_gaugeTransform _ _ hh hA hn (he ▸ hnd)
  · obtain ⟨A, rfl, -, hdeg⟩ := hclass a x y k t hkx hky ht
    exact hdeg i hi

end Casson.CollarLayers

/-- **The models of the layers of stabilised collars**, the hypothesis of the Euler characteristic
theorem, from the cones along critical families of collars with trivial cut maps about the line
over the base point. -/
theorem exists_layerModel (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M)
    (hcones : ∀ (G : ℕ) [NeZero G] (C : CollarLayers o G),
      IsSplittingPair C.leftWord C.rightWord →
      (∀ i (h : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1) →
      (∀ i (h : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1) →
      ∀ e : OrientedFrame (-o), C.HasCriticalCones e)
    (g : ℕ) (wU wV : Fin g × Fin 2 → FreeGroup (Fin g)) (_hg : 2 ≤ g) (hp : IsSplittingPair wU wV)
    (C : CollarLayers o (g + 1 + 1))
    (aU aV : FreeGroup (Fin (g + 1 + 1)) ≃* FreeGroup (Fin (g + 1 + 1)))
    (hU : ∀ j, C.leftWord j = aU (stabiliseLeft (stabiliseLeft wU) j))
    (hV : ∀ j, C.rightWord j = aV (stabiliseRight (stabiliseRight wV) j))
    (N : ℕ) (T : Fin N → TwistCurve g) :
    let L := layerWord fun i => (T i).stabilise.stabilise
    ∃ (e : OrientedFrame (-o)) (P : PerturbationSpace e) (K : ℝ), ∃ ρ > (0 : ℝ),
      ∀ u : Fin N → ℝ, ‖u‖ < ρ →
      (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
        L u (restriction C.leftWord x) = restriction C.rightWord y →
          ∃ t, HasLocalSign (L u ∘ restriction C.leftWord) (restriction C.rightWord) x y t) →
      ∃ π : P.Element, ‖π‖ ≤ K * ‖u‖ ∧
        (∀ A ∈ criticalSet P.toPerturbationFamily π, IsIrreducible e A →
          IsNondegenerate P.toPerturbationFamily π A) ∧
        ∃ rep : IrreducibleCriticalClass P.toPerturbationFamily π →
            SUTwoTuple (Fin (g + 1 + 1)) × SUTwoTuple (Fin (g + 1 + 1)),
          (∀ a, IsIrreducibleTuple (rep a).1 ∧ IsIrreducibleTuple (rep a).2 ∧
            L u (restriction C.leftWord (rep a).1) = restriction C.rightWord (rep a).2) ∧
          (∀ x y, IsIrreducibleTuple x → IsIrreducibleTuple y →
            L u (restriction C.leftWord x) = restriction C.rightWord y →
              ∃! a, ∃ k, conjugate k x = (rep a).1 ∧ conjugate k y = (rep a).2) ∧
          ∀ a i, HasDegree a i → ∀ x y k, conjugate k x = (rep a).1 →
            conjugate k y = (rep a).2 → ∀ t,
            HasLocalSign (L u ∘ restriction C.leftWord) (restriction C.rightWord) x y t →
              (-1) ^ (i.val + 1) =
                (-1) ^ (g + 1 + 1) * (homologyMatrix C.leftWord C.rightWord).det.sign * t := by
  intro L
  obtain ⟨e⟩ := GaugeAnalysis.HomologySphereFrame.nonempty_orientedFrame (-o) hM
  obtain ⟨C', -, -, hCU, hCV, hlU, hlV⟩ := C.exists_stretch
  rw [← hCU, ← hCV]
  have hp' : IsSplittingPair C'.leftWord C'.rightWord := by
    rw [hCU, hCV, funext hU, funext hV]
    exact isSplittingPair_map hp.stabilise.stabilise aU aV
  refine ⟨e, CollarLayers.exists_model (hcones _ C' hp' hlU hlV e) (fun u x y he => ?_) hM hp'⟩
  exact exists_collarPath hp aU aV (fun j => by rw [hCU, hU]) (fun j => by rw [hCV, hV]) T u he

end FarTopology.InstantonClosed

end
