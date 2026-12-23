/-
A sum with `S² × S²` as a surgery on a small circle.
-/
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.StableInvariance.MeridianSwap
import Canon.Lemmas.Bordism.StableInvariance.Sum
import Canon.Lemmas.FactorizationHomology.PuncturedConnected
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.SphereProdBall

/-!
# `W # (S² × S²)` as a surgery on a circle in a ball

The disc theorem in `S² × S²` puts the ball of the sum at the missing point of the model surgery,
which then gives a diffeomorphism from `W` without a small circle onto the sum without a sphere,
exchanging the two tubes.

## Main results

* `BordismB.IsSumData.exists_surgeryMap_supported`: the same for given data of the sum, the map
  being the gluing map outside the ball.
* `BordismB.IsInteriorSum.exists_surgeryMap_placed`: the diffeomorphism and the tubes, the tube
  of the sphere lying in the summand.
* `BordismB.IsSphereProductSum.exists_surgeryMap`: the diffeomorphism and the tubes.
* `BordismB.IsSphereProductSum.connectedSpace`, `BordismB.IsStabilisation.connectedSpace`: sums
  of a connected bordism with copies of `S² × S²` are connected.
-/

open Set Function Filter Topology Metric Module Manifold.CircleSurgery
open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {A B : ClosedOrientedManifold 3}

/-- The two-sphere is connected. -/
theorem connectedSpace_sphereTwo : ConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  Subtype.connectedSpace (isConnected_sphere
    (one_lt_rank_of_one_lt_finrank (by rw [finrank_euclideanSpace_fin]; norm_num)) 0 zero_le_one)

/-- A sum of a connected bordism with `S² × S²` is connected. -/
theorem IsSphereProductSum.connectedSpace {W W' : BordismB A B} [ConnectedSpace W.carrier]
    (h : IsSphereProductSum W W') : ConnectedSpace W'.carrier := by
  obtain ⟨S, ψ, -, hs⟩ := h
  obtain ⟨i₁, i₂, j₁, j₂, hd⟩ := hs.exists_euclidean
  have := connectedSpace_sphereTwo
  have : ConnectedSpace S.carrier := ψ.toHomeomorph.symm.surjective.connectedSpace
    ψ.toHomeomorph.symm.continuous
  have hp : ∀ {C : ClosedOrientedManifold 3} {C' : ClosedOrientedManifold 3} {U : BordismB C C'}
      [ConnectedSpace U.carrier] (i : EuclideanSpace ℝ (Fin 4) → U.carrier),
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i → IsPreconnected ({i 0}ᶜ : Set
          U.carrier) := by
    intro C C' U _ i hi
    obtain ⟨O, hO, h0, -, hO'⟩ := Manifold.exists_isOpen_isPreconnected_diff_singleton
      (I := 𝓡∂ 4) rank_euclidean_four
      (((hi 0).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint) univ_mem
    rw [compl_eq_univ_sdiff]
    exact isPreconnected_univ.diff_singleton_of_isOpen hO (subset_univ _) h0 hO'
  have : Nonempty W'.carrier := ⟨j₁ (i₁ 0)⟩
  refine { toPreconnectedSpace := ⟨?_⟩, toNonempty := inferInstance }
  rw [← hd.cover]
  obtain ⟨e, he⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 4))
  refine IsPreconnected.union' ⟨j₁ (i₁ e), hd.inter.symm.subset ⟨_, ⟨e, he, rfl⟩, rfl⟩⟩
    ((hp i₁ hd.left).image j₁ fun x hx => ?_) ((hp i₂ hd.right).image j₂ fun x hx => ?_)
  · exact (hd.smooth₁ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  · exact (hd.smooth₂ ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt

/-- An iterated sum of a connected bordism with `S² × S²` is connected. -/
theorem IsStabilisation.connectedSpace :
    ∀ {n : ℕ} {W U : BordismB A B} [ConnectedSpace W.carrier],
      IsStabilisation n W U → ConnectedSpace U.carrier
  | 0, W, U, _, h => by
    obtain ⟨φ, -, -, -⟩ := exists_boundary_fix (show W.Equiv U from h)
    exact φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous
  | _ + 1, _, _, _, ⟨_, hX, hs⟩ =>
    have := IsStabilisation.connectedSpace hX
    hs.connectedSpace

/-- The disc theorem for two balls with the same orientation behaviour. -/
theorem exists_move_eqOn_of_reverses {X : BordismB A B} [ConnectedSpace X.carrier]
    {i i' : EuclideanSpace ℝ (Fin 4) → X.carrier}
    {o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4))))}
    (hi : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i) (hinj : Injective i)
    (ho : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses X.orientation i)
    (hi' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ i') (hinj' : Injective i')
    (ho' : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses X.orientation
        i') :
    ∃ g : X.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ X.carrier, X.IsMove g ∧
      ∀ v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, g (i v) = i' v := by
  have key : ∀ f : EuclideanSpace ℝ (Fin 4) → X.carrier,
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses X.orientation f →
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (-o)).Preserves X.orientation f
          := fun f hf v => by
    rw [← Manifold.Orientation.neg_ofModel]
    exact Manifold.Orientation.preservesAt_neg_left_iff.2 (hf v)
  rcases _root_.Orientation.eq_or_eq_neg (-o) stdOrientation (Fintype.card_fin _) with h | h
  · exact IsBall.exists_move_eqOn ⟨hi, hinj, by have := key i ho; rwa [h] at this⟩
      ⟨hi', hinj', by have := key i' ho'; rwa [h] at this⟩
  · let r : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
        (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
    let D : (EuclideanSpace ℝ (Fin 4)) ≃ₘ^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 4)), 𝓘(ℝ, EuclideanSpace ℝ
        (Fin 4))⟯ (EuclideanSpace ℝ (Fin 4)) := r.toContinuousLinearEquiv.toDiffeomorph
    have hr : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) stdOrientation).Preserves
        (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (-stdOrientation)) r := by
      intro v
      refine ⟨r.toLinearEquiv, fun u => ?_, ?_⟩
      · have hd : HasFDerivAt (r : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
            (r.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 4) →L[ℝ] (EuclideanSpace ℝ (Fin 4)))
            v :=
          r.toContinuousLinearEquiv.hasFDerivAt
        exact (DFunLike.congr_fun hd.hasMFDerivAt.mfderiv u).symm
      · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
        refine (congrArg (fun F : (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) =>
          _root_.Orientation.map _ F stdOrientation) ?_).trans
          (Manifold.Orientation.map_smul_reflection_eq_neg
            (x := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) (by simp) one_ne_zero
                one_pos stdOrientation)
        ext v : 1
        simp [r]
    have hball : ∀ {f : EuclideanSpace ℝ (Fin 4) → X.carrier}, IsLocalDiffeomorph
        𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ f →
        Injective f → (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) o).Reverses
            X.orientation f →
        X.IsBall (f ∘ r) := fun {f} hf hfi hfo =>
      ⟨fun v => IsLocalDiffeomorphAt.comp _ _ (D.isLocalDiffeomorph v) (hf _),
        hfi.comp r.injective, fun v => Manifold.Orientation.PreservesAt.comp
          (h ▸ key f hfo (r v)) (hr v) ((hf _).contMDiffAt.mdifferentiableAt (by simp))
          (D.contMDiff.mdifferentiableAt (by simp))⟩
    obtain ⟨g, hg, hgi⟩ := IsBall.exists_move_eqOn (hball hi hinj ho) (hball hi' hinj' ho')
    refine ⟨g, hg, fun v hv => ?_⟩
    have := hgi (r.symm v) (by rwa [mem_closedBall_zero_iff, r.symm.norm_map,
      ← mem_closedBall_zero_iff])
    simpa using this

/-- **The surgery map with support in the ball of the sum.**  For given data of a sum with
`S² × S²` there are tubes and a map as in a surgery on a circle, the circle in the closed unit
ball of the data and the map equal to the gluing map outside it. -/
theorem IsSumData.exists_surgeryMap_supported {W W₁ : BordismB A B}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) {b₁ : EuclideanSpace ℝ (Fin 4) → W.carrier}
    {b₂ : EuclideanSpace ℝ (Fin 4) → S.carrier} {c₁ : W.carrier → W₁.carrier}
    {c₂ : S.carrier → W₁.carrier} (hb : IsSumData stdOrientation S W W₁ b₁ b₂ c₁ c₂) :
    ∃ (FT : EuclideanSpace ℝ (Fin 3) × Circle → W.carrier) (FP : sphere (0 : EuclideanSpace ℝ
        (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → W₁.carrier) (h : W.carrier → W₁.carrier),
      (IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT ∧ Injective FT ∧
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
          W.orientation FT) ∧
      (IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP ∧ Injective FP ∧
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
          W₁.orientation FP) ∧
      (∀ w, w ∉ FT '' {p | p.1 = 0} → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h w ∧
        W.orientation.PreservesAt W₁.orientation h w) ∧
      InjOn h (FT '' {p | p.1 = 0})ᶜ ∧
      h '' (FT '' {p | p.1 = 0})ᶜ = (FP '' {q | q.2 = 0})ᶜ ∧
      (∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle, h (FT (a, θ)) =
        FP (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)) ∧
      (∀ x, h (W.inEnd x) = W₁.inEnd x) ∧ (∀ y, h (W.outEnd y) = W₁.outEnd y) ∧
      ∃ (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
        (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier) (i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier)
        (j₁ : W.carrier → W₁.carrier) (j₂ : S.carrier → W₁.carrier)
        (e : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsSumData o S W W₁ i₁ i₂ j₁ j₂ ∧ e (i₂ 0) = poleMap 0 ∧
          (∀ q, FP q = j₂ (e.symm (sphereChart q))) ∧ j₁ = c₁ ∧ i₁ 0 = b₁ 0 ∧
          (∀ w ∉ b₁ '' closedBall 0 1, h w = c₁ w) ∧
          ∀ θ, FT (0, θ) ∈ b₁ '' closedBall 0 1 := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ 3)
  have := connectedSpace_sphereTwo
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace S.carrier := ψ.toHomeomorph.symm.surjective.connectedSpace
    ψ.toHomeomorph.symm.continuous
  have hρ : ConnectedSpace (EuclideanSpace ℝ (Fin 3)) := inferInstance
  have hscale : ∀ c : ℝ, c ≠ 0 →
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞
          (fun x : (EuclideanSpace ℝ (Fin 4)) => c • x) := fun c hc =>
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := (EuclideanSpace ℝ (Fin 4)))
      (Units.mk0 c hc)).toDiffeomorph.isLocalDiffeomorph
  -- the orientation of space for which the small tube is positive
  let τ : EuclideanSpace ℝ (Fin 3) × Circle → EuclideanSpace ℝ (Fin 4) := fun p => (1 / 8 : ℝ) •
      torusChart p
  have hτd : IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ τ := fun p =>
    IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_torusChart p) (hscale _ (by norm_num) _)
  have hτi : Injective τ := fun p q e => injective_torusChart (smul_right_injective (EuclideanSpace
      ℝ (Fin 4))
    (by norm_num : (1 / 8 : ℝ) ≠ 0) e)
  let oT := (Manifold.Orientation.euclidean 3).prod Surface.circleOrientation
  let p₀ : EuclideanSpace ℝ (Fin 3) × Circle := (EuclideanSpace.single 0 1, 1)
  obtain ⟨oP, hoP⟩ : ∃ oP : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      oT.Preserves (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP) τ := by
    rcases Manifold.Orientation.preservesAt_or_neg oT
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) stdOrientation)
      ((hτd p₀).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · exact ⟨_, Manifold.Orientation.preserves_of_connected hτd h⟩
    · rw [Manifold.Orientation.neg_ofModel] at h
      exact ⟨_, Manifold.Orientation.preserves_of_connected hτd h⟩
  -- the disc at the missing point of the model
  obtain ⟨σ, -, hσd, hσi, -, hσr, -, -, -, -, -, -, -, -, hσid⟩ :=
    Manifold.exists_neckShrink (n := 3) (by norm_num)
  let φ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun v => (1 / 2 : ℝ) • σ
      ((1 / 4 : ℝ) • v)
  have hφd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ φ :=
      fun v =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _ (hscale _ (by norm_num) v)
      (hσd _)) (hscale _ (by norm_num) _)
  have hφi : Injective φ := fun v w e => smul_right_injective (EuclideanSpace ℝ (Fin 4))
      (by norm_num : (1 / 4 : ℝ) ≠ 0)
    (hσi (smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (1 / 2 : ℝ) ≠ 0) e))
  have hφn : ∀ v, axisCoord (φ v) ≠ 0 := fun v => by
    refine axisCoord_ne_zero (ne_of_lt ?_)
    have : ‖σ ((1 / 4 : ℝ) • v)‖ < 2 := mem_ball_zero_iff.1 (hσr.subset ⟨_, rfl⟩)
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith
  have hφid : ∀ v, ‖v‖ ≤ 1 → φ v = (1 / 8 : ℝ) • v := fun v hv => by
    show (1 / 2 : ℝ) • σ _ = _
    rw [hσid _ (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith), smul_smul]
    norm_num
  let oS := (Manifold.sphereOrientation 2).prod (Manifold.sphereOrientation 2)
  let ζ : EuclideanSpace ℝ (Fin 4) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere
      (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun v => poleMap (φ v)
  have hζd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ ζ := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hφd v) (isLocalDiffeomorphAt_poleMap (hφn v))
  have hζi : Injective ζ := fun v w e => hφi (injOn_poleMap (hφn v) (hφn w) e)
  -- transport `ψ`, so that the disc reverses orientation
  obtain ⟨ψ', hψ'⟩ : ∃ ψ' : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ (sphere (0 : EuclideanSpace ℝ
      (Fin 3)) 1) × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP).Reverses S.orientation
          (ψ'.symm ∘ ζ) := by
    have hνd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ (ψ.symm ∘ ζ) := fun v =>
      IsLocalDiffeomorphAt.comp _ _ (hζd v) (ψ.symm.isLocalDiffeomorph _)
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace
        ℝ (Fin 4)) oP)
      S.orientation ((hνd 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    · let v₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
      let R : (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (sphere (0 : EuclideanSpace ℝ
          (Fin 3)) 1) :=
        ⟨Manifold.sphereEquiv (ℝ ∙ v₁)ᗮ.reflection,
          (Manifold.contMDiff_sphereEquiv (n := 2) _).of_le le_top,
          (Manifold.contMDiff_sphereEquiv (n := 2) _).of_le le_top⟩
      have hR : (Manifold.sphereOrientation 2).Reverses (Manifold.sphereOrientation 2) R :=
        (Manifold.reverses_sphereEquiv_iff 2 _).2 (by
          rw [Manifold.det_reflection_orthogonal_span_singleton v₁ (by simp [v₁])]
          norm_num)
      let K := R.prodCongr (Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞)
      have hKo : ∀ o' : Manifold.Orientation ((𝓡 2).prod (𝓡 2)) (sphere (0 : EuclideanSpace ℝ
          (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), o' = oS ∨ o' = -oS →
          ∀ q, o'.PreservesAt (-o') K q := by
        have h1 : ∀ q, oS.PreservesAt (-oS) K q := fun q => by
          rw [← Manifold.Orientation.neg_prod]
          exact Manifold.Orientation.PreservesAt.prodMap (hR q.1)
            (Manifold.Orientation.preservesAt_id _ q.2) (R.contMDiff.mdifferentiableAt (by simp))
            mdifferentiableAt_id
        rintro o' (rfl | rfl) q
        · exact h1 q
        · exact (h1 q).neg
      obtain ⟨o', ho', hζo⟩ : ∃ o', (o' = oS ∨ o' = -oS) ∧
          (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP).PreservesAt o' ζ 0 :=
        (Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ
            (Fin 4)) oP) oS
          ((hζd 0).mfderivToContinuousLinearEquiv (by simp)).bijective).elim
          (fun h' => ⟨_, Or.inl rfl, h'⟩) fun h' => ⟨_, Or.inr rfl, h'⟩
      have hψo : o'.Preserves S.orientation ψ.symm :=
        Manifold.Orientation.preserves_of_connected ψ.symm.isLocalDiffeomorph (x₀ := ζ 0)
          (Manifold.Orientation.PreservesAt.of_comp_right (j := ζ) (w := (0 : EuclideanSpace ℝ
              (Fin 4))) hζo h
            (ψ.symm.contMDiff.mdifferentiableAt (by simp))
            ((hζd 0).contMDiffAt.mdifferentiableAt (by simp)))
      have h2 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP).PreservesAt (-o')
          (K ∘ ζ) 0 :=
        Manifold.Orientation.PreservesAt.comp (hKo o' ho' _) hζo
          (K.contMDiff.mdifferentiableAt (by simp))
          ((hζd 0).contMDiffAt.mdifferentiableAt (by simp))
      have hKζd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ((𝓡 2).prod (𝓡 2)) ∞ (K ∘ ζ) :=
          fun v =>
        IsLocalDiffeomorphAt.comp _ _ (hζd v) (K.isLocalDiffeomorph _)
      have h3 : (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP).PreservesAt
          (-S.orientation)
          (ψ.symm ∘ (K ∘ ζ)) 0 :=
        Manifold.Orientation.PreservesAt.comp (hψo _).neg h2
          (ψ.symm.contMDiff.mdifferentiableAt (by simp))
          ((hKζd 0).contMDiffAt.mdifferentiableAt (by simp))
      exact ⟨ψ.trans K.symm, Manifold.Orientation.preserves_of_connected (fun v =>
        IsLocalDiffeomorphAt.comp _ _ (hζd v) ((ψ.trans K.symm).symm.isLocalDiffeomorph _)) h3⟩
    · exact ⟨ψ, Manifold.Orientation.preserves_of_connected hνd h⟩
  have hνd : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ (ψ'.symm ∘ ζ) := fun v =>
    IsLocalDiffeomorphAt.comp _ _ (hζd v) (ψ'.symm.isLocalDiffeomorph _)
  obtain ⟨a₁, a₂, ha0, hball, hdata⟩ : ∃ a₁ a₂, a₁ 0 = b₁ 0 ∧
      a₁ '' closedBall 0 1 = b₁ '' closedBall 0 1 ∧ IsSumData oP S W W₁ a₁ a₂ c₁ c₂ := by
    rcases _root_.Orientation.eq_or_eq_neg oP stdOrientation (Fintype.card_fin _) with h | h
    · exact ⟨b₁, b₂, rfl, rfl, h ▸ hb⟩
    · let r : (EuclideanSpace ℝ (Fin 4)) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin 4)) :=
          (ℝ ∙ (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4)))ᗮ.reflection
      refine ⟨b₁ ∘ r, b₂ ∘ r, by simp, by rw [image_comp, r.image_closedBall, map_zero], ?_⟩
      have := hb.comp_isometry r
      rwa [show _root_.Orientation.map _ r.symm.toLinearEquiv stdOrientation = oP by
        rw [h, Submodule.reflection_symm]
        refine (congrArg (fun F : (EuclideanSpace ℝ (Fin 4)) ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4)) =>
          _root_.Orientation.map _ F stdOrientation) ?_).trans
          (Manifold.Orientation.map_smul_reflection_eq_neg
            (x := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 4))) (by simp) one_ne_zero
                one_pos stdOrientation)
        ext v : 1
        simp] at this
  obtain ⟨g, hg, hgi⟩ := exists_move_eqOn_of_reverses hdata.right hdata.right_inj hdata.reverses
    hνd (ψ'.symm.injective.comp hζi) hψ'
  obtain ⟨i₁, i₂, j₁, j₂, hj₁, hi₁, hball', hd, hi₂⟩ : ∃ i₁ i₂ j₁ j₂, j₁ = c₁ ∧ i₁ 0 = b₁ 0 ∧
      i₁ '' closedBall 0 1 = b₁ '' closedBall 0 1 ∧ IsSumData oP S W W₁ i₁ i₂ j₁ j₂ ∧
      ∀ v, ‖v‖ ≤ 1 → i₂ v = ψ'.symm (poleMap ((1 / 8 : ℝ) • v)) :=
    ⟨_, _, _, _, rfl, ha0, hball, hdata.map_summand g hg.1, fun v hv => by
      rw [← hφid v hv]
      exact hgi v (mem_closedBall_zero_iff.2 hv)⟩
  clear hgi hdata hψ'
  have hpole : i₂ 0 = ψ'.symm (poleMap 0) := by
    rw [hi₂ 0 (by simp), smul_zero]
  -- the maps
  let K : Set W.carrier := (i₁ ∘ τ) '' {p | p.1 = 0}
  let G : EuclideanSpace ℝ (Fin 4) → W₁.carrier := fun x => j₂ (ψ'.symm (modelMap ((8 : ℝ) • x)))
  let h : W.carrier → W₁.carrier := Function.extend i₁ G j₁
  let FP : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → W₁.carrier := fun q
      => j₂ (ψ'.symm (sphereChart q))
  have hhi : ∀ x, h (i₁ x) = G x := fun x => hd.left_inj.extend_apply _ _ x
  have hK : ∀ x, i₁ x ∈ K ↔ axisCoord ((8 : ℝ) • x) = 0 := fun x => by
    constructor
    · rintro ⟨p, hp, e⟩
      rw [← hd.left_inj e]
      show axisCoord ((8 : ℝ) • ((1 / 8 : ℝ) • torusChart p)) = 0
      rw [smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul]
      exact axisCoord_torusChart_eq_zero_iff.2 hp
    · intro hx
      obtain ⟨p, hp⟩ := mem_range_of_axisCoord_eq_zero hx
      refine ⟨p, axisCoord_torusChart_eq_zero_iff.1 (hp ▸ hx), congrArg i₁ ?_⟩
      show (1 / 8 : ℝ) • torusChart p = x
      rw [hp, smul_smul]
      norm_num
  have hKr : K ⊆ range i₁ := image_subset_iff.2 fun p _ => ⟨τ p, rfl⟩
  have hne₂ : ∀ {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × (sphere (0 : EuclideanSpace ℝ
      (Fin 3)) 1)}, q ≠ poleMap 0 → ψ'.symm q ≠ i₂ 0 := fun hq e =>
    hq (ψ'.symm.injective (e.trans hpole))
  have hGne : ∀ {x}, axisCoord ((8 : ℝ) • x) ≠ 0 → ψ'.symm (modelMap ((8 : ℝ) • x)) ≠ i₂ 0 :=
    fun hx => hne₂ (mem_modelTarget_iff.1 (modelMap_mem hx)).2
  have hFne : ∀ q, ψ'.symm (sphereChart q) ≠ i₂ 0 := fun q => by
    refine hne₂ fun e => ?_
    have h2 : ((poleMap 0).2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
      have h0 := toSphere_toPlane (v := (poleMap 0).2)
        (modelMap_mem (z := 0) (axisCoord_ne_zero (by simp))).1
      rw [poleMap_zero.2] at h0
      rw [← h0, coe_toSphere]
      simp
    exact (range_sphereChart.subset ⟨q, rfl⟩ : sphereChart q ∈ _) (e ▸ h2)
  have hGd : ∀ {x}, axisCoord ((8 : ℝ) • x) ≠ 0 →
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) (𝓡∂ 4) ∞ G x := fun {x} hx =>
    IsLocalDiffeomorphAt.comp _ _
      (IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
        (hscale 8 (by norm_num) x) (isLocalDiffeomorphAt_modelMap hx))
        (ψ'.symm.isLocalDiffeomorph _))
      (hd.smooth₂ ⟨_, hGne hx⟩)
  have hne1 : ∀ {x : EuclideanSpace ℝ (Fin 4)}, 1 < ‖x‖ → axisCoord ((8 : ℝ) • x) ≠ 0 := fun hx =>
    axisCoord_ne_zero (ne_of_gt (by rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith))
  have hGj : ∀ x : EuclideanSpace ℝ (Fin 4), 1 < ‖x‖ → G x = j₁ (i₁ x) := fun x hx => by
    have hx0 : x ≠ 0 := fun e => by simp [e] at hx; linarith
    have hn : ‖EuclideanGeometry.inversion 0 1 x‖ ≤ 1 := by
      rw [inversion_fin_four, norm_smul, norm_inv, norm_pow, norm_norm]
      field_simp
      exact hx.le
    have hy : (1 / 8 : ℝ) • EuclideanGeometry.inversion 0 1 x ≠ 0 :=
      smul_ne_zero (by norm_num) fun e =>
        hx0 ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 e)
    rw [hd.glue x hx0, hi₂ _ hn, ← modelMap_inversion hy
      (axisCoord_ne_zero (ne_of_lt (by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith)))]
    show j₂ (ψ'.symm (modelMap ((8 : ℝ) • x))) = _
    congr 3
    rw [inversion_fin_four, inversion_fin_four, norm_smul, norm_smul, norm_inv, norm_pow,
      norm_norm, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8), smul_smul, smul_smul]
    congr 1
    have := norm_ne_zero_iff.2 hx0
    field_simp
  have hout : ∀ w, w ∉ range i₁ → h w = j₁ w ∧ h =ᶠ[𝓝 w] j₁ ∧ w ≠ i₁ 0 := fun w hw => by
    refine ⟨Function.extend_apply' _ _ _ hw, ?_, fun e => hw ⟨0, e.symm⟩⟩
    filter_upwards [((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1).image
      hd.left.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
      (fun h' => hw (image_subset_range _ _ h') : w ∉ i₁ '' closedBall 0 1)] with z hz
    by_cases hz' : z ∈ range i₁
    · obtain ⟨x, rfl⟩ := hz'
      rw [hhi, hGj x]
      by_contra hx
      exact hz ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hx), rfl⟩
    · exact Function.extend_apply' _ _ _ hz'
  have hUpre : IsPreconnected {x : (EuclideanSpace ℝ (Fin 4)) | axisCoord ((8 : ℝ) • x) ≠ 0} := by
    have : {x : (EuclideanSpace ℝ (Fin 4)) | axisCoord ((8 : ℝ) • x) ≠ 0} =
        (fun z : (EuclideanSpace ℝ (Fin 4)) => (1 / 8 : ℝ) • z) '' {z | axisCoord z ≠ 0} := by
      ext x
      refine ⟨fun hx => ⟨(8 : ℝ) • x, hx, by norm_num [smul_smul]⟩, ?_⟩
      rintro ⟨z, hz, rfl⟩
      simpa [smul_smul] using hz
    rw [this]
    exact isPreconnected_axisCoord_ne.image _ (continuous_const_smul _).continuousOn
  have hGo : ∀ {x}, axisCoord ((8 : ℝ) • x) ≠ 0 →
      (Manifold.Orientation.ofModel 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) oP).PreservesAt W₁.orientation G
          x := by
    intro x hx
    let x₁ : EuclideanSpace ℝ (Fin 4) := EuclideanSpace.single 0 2
    have hn : 1 < ‖x₁‖ := by simp [x₁]
    refine Manifold.Orientation.preservesAt_iff_carriesOrientation.2
      (Manifold.Orientation.carriesOrientation_mfderiv_of_isPreconnected
        (isOpen_axisCoord_ne.preimage (continuous_const_smul _)) hUpre
        (fun y hy => ((hGd hy).contMDiffAt.of_le (by simp)).contMDiffWithinAt)
        (fun y hy => ((hGd hy).mfderivToContinuousLinearEquiv (by simp)).bijective)
        (x₀ := x₁) (hne1 hn) (Manifold.Orientation.preservesAt_iff_carriesOrientation.1 ?_) hx)
    have hi0 : i₁ x₁ ≠ i₁ 0 := fun e => by
      rw [hd.left_inj e, norm_zero] at hn
      linarith
    refine (Manifold.Orientation.PreservesAt.comp (hd.preserves₁ _ hi0) (hd.preserves x₁)
      ((hd.smooth₁ ⟨_, hi0⟩).contMDiffAt.mdifferentiableAt (by simp))
      ((hd.left _).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_norm.continuousAt.eventually (Ioi_mem_nhds hn)] with z hz
    exact (hGj z hz).symm
  have hloc : ∀ w, w ∉ K → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h w ∧
      W.orientation.PreservesAt W₁.orientation h w := by
    intro w hw
    by_cases hw' : w ∈ range i₁
    · obtain ⟨x, rfl⟩ := hw'
      have hx : axisCoord ((8 : ℝ) • x) ≠ 0 := fun e => hw ((hK x).2 e)
      have hd' := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hd.left x) (hGd hx)
        (Eventually.of_forall hhi)
      refine ⟨hd', Manifold.Orientation.PreservesAt.of_comp_right (hd.preserves x)
        ((hGo hx).congr_of_eventuallyEq (Eventually.of_forall fun z => (hhi z).symm))
        (hd'.contMDiffAt.mdifferentiableAt (by simp))
        ((hd.left x).contMDiffAt.mdifferentiableAt (by simp))⟩
    · obtain ⟨-, he, h0⟩ := hout w hw'
      exact ⟨Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hd.smooth₁ ⟨w, h0⟩) he.symm,
        (hd.preserves₁ w h0).congr_of_eventuallyEq he.symm⟩
  have hFPd : IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP := fun q =>
    IsLocalDiffeomorphAt.comp _ _ (IsLocalDiffeomorphAt.comp _ _
      (isLocalDiffeomorph_sphereChart q) (ψ'.symm.isLocalDiffeomorph _))
      (hd.smooth₂ ⟨_, hFne q⟩)
  have hswap : ∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle, h (i₁ (τ (a, θ))) =
      FP (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ) := fun a ha θ => by
    rw [hhi]
    show j₂ (ψ'.symm (modelMap ((8 : ℝ) • ((1 / 8 : ℝ) • torusChart (a, θ))))) = _
    rw [smul_smul, show (8 : ℝ) * (1 / 8) = 1 by norm_num, one_smul, modelMap_torusChart ha]
  have hcore : ∀ q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × sphere (0 : EuclideanSpace ℝ (Fin 3))
      1, (q.2 : EuclideanSpace ℝ (Fin 3)) 2 = -1 ↔ ∃ p, p.2 = 0 ∧ sphereChart p = q := by
    intro q
    constructor
    · intro hq
      obtain ⟨p, hp⟩ := range_sphereChart.symm.subset (show (q.2 : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1
          by rw [hq]; norm_num)
      refine ⟨p, ?_, hp⟩
      have h1 : (toSphere p.2 : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
        rw [← hp] at hq
        simpa [sphereChart, coe_flipSphere, negCoord_apply, neg_eq_iff_eq_neg] using hq
      have h2 := toSphere_third p.2
      rw [h1, eq_div_iff (by positivity)] at h2
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith : ‖p.2‖ ^ 2 = 0))
    · rintro ⟨p, hp, rfl⟩
      rw [sphereChart, hp, coe_flipSphere, negCoord_apply, coe_toSphere]
      simp
  refine ⟨i₁ ∘ τ, FP, h, ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hτd p) (hd.left _),
    hd.left_inj.comp hτi, fun p => Manifold.Orientation.PreservesAt.comp (hd.preserves _) (hoP p)
      ((hd.left _).contMDiffAt.mdifferentiableAt (by simp))
      ((hτd p).contMDiffAt.mdifferentiableAt (by simp))⟩,
    ⟨hFPd, fun p q e => injective_sphereChart (ψ'.symm.injective
      (hd.injOn₂ (hFne p) (hFne q) e)), ?_⟩, hloc, ?_, ?_, hswap, fun x => ?_, fun y => ?_,
    oP, i₁, i₂, j₁, j₂, ψ', hd, by rw [hpole, ψ'.apply_symm_apply], fun _ => rfl, hj₁, hi₁,
    fun w hw => ?_, fun θ => ?_⟩
  · -- `FP` is positive, since the exchange of meridians is
    let p : EuclideanSpace ℝ (Fin 3) × Circle := (EuclideanSpace.single 0 1, 1)
    have hp : p.1 ≠ 0 := by simp [p]
    let lam : EuclideanSpace ℝ (Fin 3) × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
        EuclideanSpace ℝ (Fin 2) := fun p =>
      (Schoenflies.sphereRetraction 2 p.1, ‖p.1‖ • circleVector p.2)
    have hlamd : MDifferentiableAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) lam p := by
      refine ContMDiffAt.mdifferentiableAt (n := ∞) ?_ (by simp)
      exact ((Manifold.contMDiffAt_sphereRetraction hp).comp p contMDiffAt_fst).prodMk
        ((((contDiffAt_norm ℝ hp).contMDiffAt).comp p contMDiffAt_fst).smul
          (contMDiff_circleVector.contMDiffAt.comp p contMDiffAt_snd))
    refine Manifold.Orientation.preserves_of_connected hFPd (x₀ := lam p) ?_
    have hw : i₁ (τ p) ∉ K := fun e => hp (by
      obtain ⟨q, hq, hqp⟩ := e
      rwa [← hτi (hd.left_inj hqp)])
    obtain ⟨hdw, how⟩ := hloc _ hw
    refine Manifold.Orientation.PreservesAt.of_comp_right (Manifold.preservesAt_meridianSwap hp)
      ?_ ((hFPd _).contMDiffAt.mdifferentiableAt (by simp)) hlamd
    have hFo : ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).PreservesAt
        W.orientation (i₁ ∘ τ) p :=
      Manifold.Orientation.PreservesAt.comp (hd.preserves (τ p)) (hoP p)
        ((hd.left _).contMDiffAt.mdifferentiableAt (by simp))
        ((hτd p).contMDiffAt.mdifferentiableAt (by simp))
    refine (Manifold.Orientation.PreservesAt.comp (f := i₁ ∘ τ) how hFo
      (hdw.contMDiffAt.mdifferentiableAt (by simp))
      ((IsLocalDiffeomorphAt.comp _ _ (hτd p) (hd.left _)).contMDiffAt.mdifferentiableAt
        (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_ne.preimage continuous_fst).mem_nhds hp] with z hz
    exact hswap z.1 hz z.2
  · intro v hv w hw e
    by_cases hv' : v ∈ range i₁ <;> by_cases hw' : w ∈ range i₁
    · obtain ⟨x, rfl⟩ := hv'
      obtain ⟨y, rfl⟩ := hw'
      rw [hhi, hhi] at e
      have hx : axisCoord ((8 : ℝ) • x) ≠ 0 := fun e' => hv ((hK x).2 e')
      have hy : axisCoord ((8 : ℝ) • y) ≠ 0 := fun e' => hw ((hK y).2 e')
      exact congrArg i₁ (smul_right_injective (EuclideanSpace ℝ (Fin 4)) (by norm_num : (8 : ℝ) ≠ 0)
        (injOn_modelMap hx hy (ψ'.symm.injective (hd.injOn₂ (hGne hx) (hGne hy) e))))
    · obtain ⟨x, rfl⟩ := hv'
      rw [hhi, (hout w hw').1] at e
      obtain ⟨u, -, hu, -⟩ := hd.exists_of_eq (hout w hw').2.2
        (hGne fun e' => hv ((hK x).2 e')) e.symm
      exact absurd ⟨u, hu.symm⟩ hw'
    · obtain ⟨y, rfl⟩ := hw'
      rw [hhi, (hout v hv').1] at e
      obtain ⟨u, -, hu, -⟩ := hd.exists_of_eq (hout v hv').2.2
        (hGne fun e' => hw ((hK y).2 e')) e
      exact absurd ⟨u, hu.symm⟩ hv'
    · rw [(hout v hv').1, (hout w hw').1] at e
      exact hd.inj_left (hout v hv').2.2 (hout w hw').2.2 e
  · refine subset_antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩ ⟨q, hq, hqw⟩
      by_cases hw' : w ∈ range i₁
      · obtain ⟨x, rfl⟩ := hw'
        have hx : axisCoord ((8 : ℝ) • x) ≠ 0 := fun e' => hw ((hK x).2 e')
        rw [hhi] at hqw
        have := ψ'.symm.injective (hd.injOn₂ (hFne q) (hGne hx) hqw)
        exact (modelMap_mem hx).1 ((hcore _).2 ⟨q, hq, this⟩)
      · rw [(hout w hw').1] at hqw
        obtain ⟨u, -, hu, -⟩ := hd.exists_of_eq (hout w hw').2.2 (hFne q) hqw.symm
        exact hw' ⟨u, hu.symm⟩
    · have hmain : ∀ y, y ≠ i₂ 0 → j₂ y = z → z ∈ h '' Kᶜ := by
        intro y hy hyz
        have hq : ψ' y ∈ modelTarget := by
          refine mem_modelTarget_iff.2 ⟨fun e => hz ?_, fun e => hy ?_⟩
          · obtain ⟨p, hp, hp'⟩ := (hcore _).1 e
            exact ⟨p, hp, by show j₂ (ψ'.symm (sphereChart p)) = z
                             rw [hp', ψ'.symm_apply_apply, hyz]⟩
          · rw [hpole, ← e, ψ'.symm_apply_apply]
        have hx : (8 : ℝ) • ((1 / 8 : ℝ) • modelInv (ψ' y)) = modelInv (ψ' y) := by
          rw [smul_smul]; norm_num
        refine ⟨i₁ ((1 / 8 : ℝ) • modelInv (ψ' y)), fun e => ?_, ?_⟩
        · have := (hK _).1 e
          rw [hx] at this
          exact axisCoord_modelInv hq this
        · rw [hhi]
          show j₂ (ψ'.symm (modelMap _)) = z
          rw [hx, modelMap_modelInv hq, ψ'.symm_apply_apply, hyz]
      rcases hd.cover.symm.subset (mem_univ z) with ⟨w, hw, hwz⟩ | ⟨y, hy, hyz⟩
      · by_cases hw' : w ∈ range i₁
        · obtain ⟨x, rfl⟩ := hw'
          have hx : x ≠ 0 := fun e => hw (congrArg i₁ e)
          refine hmain _ (fun e => hx ?_) ((hd.glue x hx).symm.trans hwz)
          exact (EuclideanGeometry.inversion_eq_center one_ne_zero).1 (hd.right_inj e)
        · exact ⟨w, fun e => hw' (hKr e), (hout w hw').1.trans hwz⟩
      · exact hmain y hy hyz
  · rw [(hout _ ?_).1, hd.map_inEnd]
    rintro ⟨v, hv⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hd.left v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
      (hv ▸ inEnd_mem_boundary W x)
  · rw [(hout _ ?_).1, hd.map_outEnd]
    rintro ⟨v, hv⟩
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((hd.left v).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint)
      (hv ▸ outEnd_mem_boundary W y)
  · rw [← hball'] at hw
    rw [← hj₁]
    by_cases hw' : w ∈ range i₁
    · obtain ⟨x, rfl⟩ := hw'
      rw [hhi, hGj x]
      by_contra hx
      exact hw ⟨x, mem_closedBall_zero_iff.2 (not_lt.1 hx), rfl⟩
    · exact Function.extend_apply' _ _ _ hw'
  · rw [← hball']
    refine ⟨τ (0, θ), mem_closedBall_zero_iff.2 (not_lt.1 fun hlt => hne1 hlt ?_), rfl⟩
    exact (hK _).1 ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, rfl⟩

/-- **A sum with `S² × S²` is a surgery on a circle.**  There are tubes of a circle in `W` and of a
sphere in the sum and a diffeomorphism of the complements of their cores which is the identity on
the ends and exchanges the meridians; the tube of the sphere is a standard tube of the summand,
which misses the centre of the sum. -/
theorem IsInteriorSum.exists_surgeryMap_placed {W W₁ : BordismB A B}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (hsum : IsInteriorSum S W W₁) :
    ∃ (FT : EuclideanSpace ℝ (Fin 3) × Circle → W.carrier) (FP : sphere (0 : EuclideanSpace ℝ
        (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → W₁.carrier) (h : W.carrier → W₁.carrier),
      (IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT ∧ Injective FT ∧
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
          W.orientation FT) ∧
      (IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP ∧ Injective FP ∧
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
          W₁.orientation FP) ∧
      (∀ w, w ∉ FT '' {p | p.1 = 0} → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h w ∧
        W.orientation.PreservesAt W₁.orientation h w) ∧
      InjOn h (FT '' {p | p.1 = 0})ᶜ ∧
      h '' (FT '' {p | p.1 = 0})ᶜ = (FP '' {q | q.2 = 0})ᶜ ∧
      (∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle, h (FT (a, θ)) =
        FP (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)) ∧
      (∀ x, h (W.inEnd x) = W₁.inEnd x) ∧ (∀ y, h (W.outEnd y) = W₁.outEnd y) ∧
      ∃ (o : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
          (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))))
        (i₁ : EuclideanSpace ℝ (Fin 4) → W.carrier) (i₂ : EuclideanSpace ℝ (Fin 4) → S.carrier)
        (j₁ : W.carrier → W₁.carrier) (j₂ : S.carrier → W₁.carrier)
        (e : S.carrier ≃ₘ^∞⟮𝓡∂ 4, (𝓡 2).prod (𝓡 2)⟯ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×
          sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
        IsSumData o S W W₁ i₁ i₂ j₁ j₂ ∧ e (i₂ 0) = poleMap 0 ∧
          ∀ q, FP q = j₂ (e.symm (sphereChart q)) := by
  obtain ⟨b₁, b₂, c₁, c₂, hb⟩ := hsum.exists_euclidean
  obtain ⟨FT, FP, h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, o, i₁, i₂, j₁, j₂, e, hd, hpole, hFP, -⟩ :=
    hb.exists_surgeryMap_supported ψ
  exact ⟨FT, FP, h, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, o, i₁, i₂, j₁, j₂, e, hd, hpole, hFP⟩

/-- **A sum with `S² × S²` is a surgery on a circle.**  There are tubes of a circle in `W` and of a
sphere in the sum and a diffeomorphism of the complements of their cores which is the identity on
the ends and exchanges the meridians. -/
theorem IsSphereProductSum.exists_surgeryMap {W W₁ : BordismB A B}
    (hs : IsSphereProductSum W W₁) :
    ∃ (FT : EuclideanSpace ℝ (Fin 3) × Circle → W.carrier) (FP : sphere (0 : EuclideanSpace ℝ
        (Fin 3)) 1 × EuclideanSpace ℝ (Fin 2) → W₁.carrier) (h : W.carrier → W₁.carrier),
      (IsLocalDiffeomorph ((𝓡 3).prod (𝓡 1)) (𝓡∂ 4) ∞ FT ∧ Injective FT ∧
        ((Manifold.Orientation.euclidean 3).prod Surface.circleOrientation).Preserves
          W.orientation FT) ∧
      (IsLocalDiffeomorph ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ FP ∧ Injective FP ∧
        ((Manifold.sphereOrientation 2).prod (Manifold.Orientation.euclidean 2)).Preserves
          W₁.orientation FP) ∧
      (∀ w, w ∉ FT '' {p | p.1 = 0} → IsLocalDiffeomorphAt (𝓡∂ 4) (𝓡∂ 4) ∞ h w ∧
        W.orientation.PreservesAt W₁.orientation h w) ∧
      InjOn h (FT '' {p | p.1 = 0})ᶜ ∧
      h '' (FT '' {p | p.1 = 0})ᶜ = (FP '' {q | q.2 = 0})ᶜ ∧
      (∀ a : EuclideanSpace ℝ (Fin 3), a ≠ 0 → ∀ θ : Circle, h (FT (a, θ)) =
        FP (Schoenflies.sphereRetraction 2 a, ‖a‖ • circleVector θ)) ∧
      (∀ x, h (W.inEnd x) = W₁.inEnd x) ∧ ∀ y, h (W.outEnd y) = W₁.outEnd y := by
  obtain ⟨S, ψ, -, hsum⟩ := hs
  obtain ⟨FT, FP, h, hT, hF, hloc, hinj, himg, hswap, hin, hout, -⟩ :=
    hsum.exists_surgeryMap_placed ψ
  exact ⟨FT, FP, h, hT, hF, hloc, hinj, himg, hswap, hin, hout⟩

end BordismB
