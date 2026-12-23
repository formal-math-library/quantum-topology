/-
The critical families of paths of meetings carry cones, from cones of clamped families.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.LayerModel
import Canon.InstantonFloer.Closed.Proofs.Casson.PairSplit
import Canon.InstantonFloer.Closed.Proofs.Casson.SecondFamily

/-!
# Cones along the critical families of paths of meetings

The critical family of a path of meetings, with its time clamped to the unit interval and its
second side based at a point of the collar, is a continuous family of critical connections in
every space with the layers first.  So cones of such families are the cones along critical
families which the models of layers ask for.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.hasCriticalCones_of_familyCones`: the reduction.
-/

open Set Filter Topology InstantonFloer.Closed Canon.CassonHeegaard SU2Rep
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {g : ℕ} [NeZero g] (C : CollarLayers o g)
  {e : OrientedFrame o'}

/-- **Cones along critical families from cones of clamped families.** -/
theorem hasCriticalCones_of_familyCones
    (hlineU : ∀ i (h : ℝ), C.leftCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (hlineV : ∀ i (h : ℝ), C.rightCut i =ᶠ[𝓝 (C.collar (C.base, h))] fun _ => 1)
    (hcut : ∀ {L : ℕ} (T : Fin L → TwistCurve g)
      (A G : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ) → Form M)
      (O : Set (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ)))
      (θ : ℝ → ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ))
      (α α' : Fin g → ℝ → ℍ[ℝ])
      (β : ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ) → SUTwoTuple (Fin g))
      (x y : ℝ → SUTwoTuple (Fin g)) (u : ℝ → Fin L → ℝ)
      (B : ℝ → Form M) (hB : ∀ t, IsConnection (B t)),
      (Continuous x ∧ Continuous y ∧ Continuous u ∧ x 1 = 1 ∧ y 1 = 1 ∧ u 1 = 0 ∧
        ∀ t, layerWord T (u t) (restriction C.leftWord (x t)) = restriction C.rightWord (y t)) →
      ((∀ v, IsConnection (A v)) ∧
        (∀ c, ContMDiff (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ)).prod (𝓡 3))
          𝓘(ℝ, ℍ[ℝ]) ∞
          fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ)) × M => A p.1 c p.2) ∧
        (∀ v, ∃ ν : Fin L → Form M,
          (∀ k : Fin L, IsGradient e
            ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) (A v) (ν k)) ∧
          ∀ z ∈ C.below (2 * L + 4), ∀ c, starCurvature e (A v) c z +
            ∑ k, (C.bandSign e (T k) * v.2.2.2 k) • ν k c z = 0) ∧
        ∀ v h, ∀ᶠ z in 𝓝 (C.collar (C.base, h)), ∀ c, A v c z = 0) →
      (IsOpen O ∧ (∀ v ∈ O, IsConnection (G v)) ∧
        (∀ c, ContMDiffOn (𝓘(ℝ, ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ)).prod (𝓡 3))
          𝓘(ℝ, ℍ[ℝ]) ∞
          (fun p : (ℝ × (Fin g → ℍ[ℝ]) × (Fin g → ℍ[ℝ]) × (Fin L → ℝ)) × M => G p.1 c p.2)
          (O ×ˢ univ)) ∧
        (∀ v ∈ O, ∀ z ∈ C.heights (Ioi (-1)) ∪ C.V, ∀ c, starCurvature e (G v) c z = 0) ∧
        ∀ v ∈ O, ∀ a : ℝ, 0 ≤ a → ∀ τ : PathTransport (C.above a) (unitary ℍ[ℝ]),
          IsFlatTransport e (G v) Subtype.val τ → ∀ l : C(C.surface, ↥(C.above a)),
            (∀ p, (l p : M) = C.collar (p, 2 * L + 2)) →
              C.levelTuple (τ.comap l) = restriction C.rightWord (β v)) →
      ((∀ i t, ‖α i t‖ = 1 ∧ ‖α' i t‖ = 1) ∧
        (∀ v, ∀ τ : PathTransport C.U (unitary ℍ[ℝ]), IsFlatTransport e (A v) Subtype.val τ →
          ∀ i, (C.leftTuple τ i : Matrix (Fin 2) (Fin 2) ℂ) =
            Quaternion.toMatrix (α i v.1 * NormedSpace.exp (v.2.1 i).im)) ∧
        ∀ v i, (β v i : Matrix (Fin 2) (Fin 2) ℂ) =
          Quaternion.toMatrix (α' i v.1 * NormedSpace.exp (v.2.2.1 i).im)) →
      (Continuous θ ∧ ∀ t, θ t ∈ O ∧ (θ t).2.2.2 = u t ∧ (∀ i, ‖(θ t).2.1 i‖ < 1) ∧
        (∀ i, ‖(θ t).2.2.1 i‖ < 1) ∧ β (θ t) = y t ∧
        ∀ τ : PathTransport C.U (unitary ℍ[ℝ]),
          IsFlatTransport e (A (θ t)) Subtype.val τ → C.leftTuple τ = x t) →
      ((∀ c, Continuous fun q : ℝ × M => B q.1 c q.2) ∧
        (∀ c i, Continuous fun q : ℝ × M => e.deriv i (B q.1 c) q.2) ∧ B 1 = 0 ∧
        (∀ t, ∀ z ∈ C.below (2 * L + 5 / 2), ∀ c, B t c z = A (θ t) c z) ∧
        (∀ t, ∀ z ∈ C.above (2 * L + 3 / 2), ∀ c, B t c z = G (θ t) c z) ∧
        ∀ t, C.IsLayerCritical e T (C.signedTimes e T (u t)) (B t)) →
      ∀ Q : PerturbationFamily e,
        (∀ k : Fin L, Q.data k = (C.isLayer_layerMap e (T k) (layerHeight k)).datum) →
        ∃ c : ℝ → ConeData (functionFields e) (formFields e) (EuclideanSpace ℝ (Fin 3))
            (Slots g) (Slots g) (EuclideanSpace ℝ (Fin 3)),
          (∀ t, (c t).d = gaugeEnd (hB t) ∧ (c t).δ = gaugeAdjoint (hB t) ∧
            (c t).P = formHessian Q (firstTerms Q L (C.signedTimes e T (u t))) (hB t) ∧
            (c t).IsExact ∧
            (c t).D = Matrix.toEuclideanLin (pairDifferential
              (layerWord T (u t) ∘ restriction C.leftWord) (restriction C.rightWord) (x t) (y t)) ∧
            (c t).J = Matrix.toEuclideanLin (pairOrbit (x t) (y t)) ∧
            (c t).R = Matrix.toEuclideanLin
              (relatorDifferential (restriction C.rightWord (y t)))) ∧
          ((∀ v, Continuous fun t => (c t).Φ₀ v) ∧ (∀ v, Continuous fun t => (c t).Φ₁ v) ∧
            (∀ v, Continuous fun t => (c t).Φ₂ v) ∧ ∀ v, Continuous fun t => (c t).Φ₃ v) ∧
          ∃ (κ : functionFields e →ₗ[ℝ] functionFields e) (p : ℝ), 0 < p ∧
            (∀ γ, (c 1).d (κ γ) = 0) ∧ (∀ γ, (c 1).d γ = 0 → κ γ = γ) ∧
            (∀ γ γ', ⟪κ γ, γ'⟫ = ⟪γ, κ γ'⟫) ∧
            (c 1).Ψ₃ ∘ₗ κ ∘ₗ (c 1).Φ₀ = -(p • LinearMap.id)) :
    C.HasCriticalCones e := by
  intro L T a b u ha hb hu ha1 hb1 hu1 hmeet
  obtain ⟨A, B, O, f, w, P, ⟨hA, hAs⟩, hBs, hAeq, hBf, hline, ⟨hO, hf, hfn⟩, ⟨hw, hwO⟩, hwI,
    htup, ⟨α, α', -, hα, hval⟩, hP, hPc, hPd, hP1, hPA, hPB, hcrit⟩ :=
    C.exists_criticalFamily e hlineU hlineV T ha hb ha1 hb1 hu hu1 hmeet
  -- the based family of the second side
  obtain ⟨G, β, hG, hGs, hGf, hGB, hβ, -, hGl⟩ := C.exists_secondFamily e hBs hBf
    (fun v h => (hline v h).mono fun z hz c => (hz c).2)
    (q := fun i v => α' i v.1 * NormedSpace.exp (v.2.2.1 i).im) (fun v τ hτ => (hval v).2 τ hτ)
    hO hf hfn (r := 2 * L + 2) (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)])
  -- the time clamped to the unit interval
  let r : ℝ → ℝ := fun t => projIcc (0 : ℝ) 1 zero_le_one t
  have hr : Continuous r := continuous_subtype_val.comp continuous_projIcc
  have hrI : ∀ t, r t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hrid : ∀ t ∈ Icc (0 : ℝ) 1, r t = t := fun t ht => by simp [r, projIcc_of_mem _ ht]
  have hr1 : r 1 = 1 := hrid 1 ⟨zero_le_one, le_rfl⟩
  have hβy : ∀ t ∈ Icc (0 : ℝ) 1, β (w t) = b t := fun t ht => by
    have hnear : ∀ z : C.V, ∀ᶠ z' in 𝓝 (z : M), ∀ c, starCurvature e (B (w t)) c z' = 0 := by
      rintro ⟨z, hz⟩
      by_cases hU : z ∈ C.U
      · obtain ⟨⟨p, h⟩, ⟨-, rfl : h = 0⟩, rfl⟩ := C.inter_subset ⟨hU, hz⟩
        exact eventually_of_mem ((C.isOpen_heights isOpen_Ioi).mem_nhds (C.collar_mem_heights.2
          (show (0 : ℝ) ∈ Ioi (-1) by norm_num))) fun z' h' => hBf _ z' (Or.inl h')
      · exact eventually_of_mem (C.splitting.isClosed_left.isOpen_compl.mem_nhds hU) fun z' h' =>
          hBf _ z' (Or.inr ((C.splitting.union_eq_univ.ge (mem_univ z')).resolve_left h'))
    have : CompactSpace C.V :=
      isCompact_iff_compactSpace.1 C.splitting.isClosed_right.isCompact
    obtain ⟨τ, hτ⟩ := exists_isFlatTransport (X := ↥C.V) (hBs.1 (w t)) continuous_subtype_val hnear
    refine funext fun i => Subtype.ext ?_
    rw [hβ, ← (hval (w t)).2 τ hτ i, (htup t ht).2 τ hτ]
  have hcrit' : ∀ t, C.IsLayerCritical e T (C.signedTimes e T (u (r t))) (P (r t)) :=
    fun t => hcrit _ (hrI t)
  have hPl : ∀ t ∈ Icc (0 : ℝ) 1, C.IsLeftTuple e (P t) (a t) := fun t ht => by
    obtain ⟨-, τ, hτ, -⟩ := C.exists_isLeftTuple (hP t)
      fun y hy c => (hcrit t ht).starCurvature_eq_zero_below hy c
    have hmem : ∀ p : C.U, C.below (1 / 2) ∈ 𝓝 (p : M) := fun p =>
      (C.isOpen_below (by norm_num)).mem_nhds (Or.inl p.2)
    refine ⟨τ, hτ, (htup t ht).1 τ ((hτ.congr (hP t) continuous_subtype_val (fun p =>
      mem_of_superset (hmem p) fun y hy c => (hcrit t ht).starCurvature_eq_zero_below hy c)
      (hA _) fun p => mem_of_superset (hmem p) fun y hy c => (hPA t y ?_ c).symm))⟩
    exact Or.imp id (fun h => image_mono (prod_mono subset_rfl (Iio_subset_Iio
      (by linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]))) h) hy
  have hPc' : ∀ c, Continuous fun q : ℝ × M => P (r q.1) c q.2 := fun c =>
    (hPc c).comp ((hr.comp continuous_fst).prodMk continuous_snd)
  refine ⟨fun t => P (r t), fun t => hP _, hPc', by simp [hr1, hP1],
    fun t ht => by simp only [hrid t ht]; exact ⟨hcrit t ht, hPl t ht⟩, fun Q hQ => ?_⟩
  obtain ⟨c, hc, ⟨h₀, h₁, h₂, h₃⟩, hend⟩ := hcut T A G O (fun t => w (r t)) α α' β
    (fun t => a (r t)) (fun t => b (r t)) (fun t => u (r t)) (fun t => P (r t)) (fun t => hP _)
    ⟨ha.comp hr, hb.comp hr, hu.comp hr, by simp [hr1, ha1], by simp [hr1, hb1],
      by simp [hr1, hu1], fun t => hmeet _ (hrI t)⟩
    ⟨hA, hAs, hAeq, fun v h => (hline v h).mono fun z hz c => (hz c).1⟩
    ⟨hO, hG, hGs, hGf, hGl⟩ ⟨hα, fun v => (hval v).1, hβ⟩
    ⟨hw.comp hr, fun t => by
      obtain ⟨-, hu', hU, hV, -⟩ := hwI _ (hrI t)
      exact ⟨hwO _, hu', hU, hV, hβy _ (hrI t), (htup _ (hrI t)).1⟩⟩
    ⟨hPc', fun c i => (hPd c i).comp ((hr.comp continuous_fst).prodMk continuous_snd),
      by simp [hr1, hP1], fun t => hPA _, fun t z hz c => by
        rw [hPB _ z hz c, hGB _ (hwI _ (hrI t)).2.2.2.2], hcrit'⟩ Q hQ
  refine ⟨c, fun t ht => ?_, ⟨fun v => (h₀ v).continuousOn, fun v => (h₁ v).continuousOn,
    fun v => (h₂ v).continuousOn, fun v => (h₃ v).continuousOn⟩, hend⟩
  obtain ⟨hd, hδ, hP', hex, hD, hJ, hR⟩ := hc t
  simp only [hrid t ht] at hD hJ hR
  refine ⟨fun v => ?_, hex, hD, hJ, hR⟩
  rw [show u t = u (r t) by rw [hrid t ht], splitFields_hessianEnd]
  simp only [splitFields_apply, ConeData.hessian_apply, hd, hδ, hP']

end FarTopology.InstantonClosed.Casson.CollarLayers

end
