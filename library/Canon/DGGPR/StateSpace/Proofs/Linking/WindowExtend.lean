/-
Identifications of a bordism with itself which move its outgoing collar.
-/
import Canon.DGGPR.StateSpace.Proofs.Linking.Capped
import Canon.DGGPR.StateSpace.Proofs.Presentation.SitePair

/-!
# Moves of the outgoing collar

A change of height of the outgoing collar, and a diffeomorphism of space with compact support at
positive heights acting through the window of a site, are identifications of a bordism with
itself relative to its ends.  With the first, every morphism of cobordisms is represented by a
graph straight up to `longTop`.

## Main results

* `FieldTheoryResults.DGGPR.exists_collarEquiv`, `FieldTheoryResults.DGGPR.exists_windowExtend`: the moves.
* `FieldTheoryResults.DGGPR.exists_homMk_straight`: morphisms straight up to `longTop`.
-/

open scoped Manifold ContDiff Topology
open BordismB CategoryTheory MonoidalCategory RibbonGraphB Set Filter Manifold DGGPR DGGPR.Finger

noncomputable section

universe v u

namespace FieldTheoryResults.DGGPR

/-- **A change of height of the outgoing collar** which fixes small and large heights is an
identification of the bordism with itself. -/
theorem exists_collarEquiv {F G : ClosedOrientedManifold 2} (W : BordismB F G)
    (φ : ℝ ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ ℝ) (hm : StrictMono φ) {a b : ℝ} (ha : 0 < a)
    (hlo : ∀ t ≤ a, φ t = t) (hhi : ∀ t, b ≤ t → φ t = t) :
    ∃ γ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier, CGP.IsBordismEquiv W W γ ∧
      (∀ q, γ (W.outCollar q) = W.outCollar (halfLineMap φ q.1, q.2)) ∧
      ∀ w ∉ range W.outCollar, γ w = w := by
  refine ⟨collarTwistOfDiffeomorph W.isLocalDiffeomorph_outCollar W.injective_outCollar φ hm
    (hlo 0 ha.le) hhi, ⟨W.orientation.preserves_collarTwistOfDiffeomorph
      W.isLocalDiffeomorph_outCollar W.injective_outCollar φ hm (hlo 0 ha.le) hhi,
      ⟨1, one_pos, fun p _ => ?_⟩, ⟨a, ha, fun p hp => ?_⟩⟩, fun q => ?_, fun w hw => ?_⟩
  · exact collarTwist_of_notMem_range (fun h => disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ h) _
  · exact collarTwist_apply_of_eq W.injective_outCollar
      (hlo _ (show halfLineCoord p.1 < a from hp).le)
  · exact collarTwist_apply W.injective_outCollar _ q
  · exact collarTwist_of_notMem_range hw _

variable {C : Type u} {R S : DecoratedSurface C}

/-- **A move of space in a window.**  A diffeomorphism of space with compact support at positive
heights acts through the window of a site as an identification of the bordism with itself. -/
theorem exists_windowExtend (σ : Site S) (W : BordismB R.surface S.surface)
    (T : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3) {K : Set E3} (hK : IsCompact K) (hK0 : ∀ p ∈ K, 0 < p 2)
    (hT : ∀ p ∉ K, T p = p) :
    ∃ g : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier, CGP.IsBordismEquiv W W g ∧
      (∀ p : E3, 0 ≤ p 2 → g (σ.outWindow W p) = σ.outWindow W (T p)) ∧
      ∀ w ∉ σ.outWindow W '' K, g w = w := by
  have hT' : ∀ p ∉ K, T.symm p = p := fun p hp => by
    conv_lhs => rw [← hT p hp, T.symm_apply_apply]
  obtain ⟨Ψ, Z, -, hZ, hΨ, hΨid, -, hΨd⟩ :=
    σ.exists_windowShift W T hK hT (det_fderiv_pos_of_compactSupport hK hT)
  obtain ⟨Ψ', Z', -, hZ', hΨ', hΨid', -, hΨd'⟩ :=
    σ.exists_windowShift W T.symm hK hT' (det_fderiv_pos_of_compactSupport hK hT')
  have hin : ∀ (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p ∉ K, A p = p) → ∀ p ∈ K, 0 < A p 2 :=
    fun A hA p hp => by
      by_cases h : A p ∈ K
      · exact hK0 _ h
      · rw [show A p = p from A.injective (hA _ h)]
        exact hK0 p hp
  have hempty : ∀ (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p ∉ K, A p = p) →
      σ.outWindow W '' (K ∩ {p | 0 ≤ p 2} ∩ {p | p 2 ≤ 0 ∨ A p 2 ≤ 0}) = ∅ := fun A hA =>
    image_eq_empty.2 (eq_empty_iff_forall_notMem.2 fun p ⟨⟨hp, _⟩, h⟩ => by
      rcases h with h | h
      · exact (hK0 p hp).not_ge h
      · exact (hin A hA p hp).not_ge h)
  rw [hempty T hT] at hZ
  rw [hempty T.symm hT'] at hZ'
  subst hZ hZ'
  have hK2 : σ.outWindow W '' (K ∩ {p | 0 ≤ p 2}) = σ.outWindow W '' K :=
    congrArg _ (inter_eq_left.2 fun p hp => (hK0 p hp).le)
  rw [hK2] at hΨid hΨid'
  have hinv : ∀ (A : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3), (∀ p ∉ K, A p = p) →
      ∀ (f f' : W.carrier → W.carrier),
      (∀ p : E3, 0 ≤ p 2 → f (σ.outWindow W p) = σ.outWindow W (A p)) →
      (∀ w ∉ σ.outWindow W '' K, f =ᶠ[𝓝 w] id) →
      (∀ p : E3, 0 ≤ p 2 → f' (σ.outWindow W p) = σ.outWindow W (A.symm p)) →
      (∀ w ∉ σ.outWindow W '' K, f' =ᶠ[𝓝 w] id) → ∀ w, f' (f w) = w :=
    fun A hA f f' hf hfid hf' hfid' w => by
      by_cases hw : w ∈ σ.outWindow W '' K
      · obtain ⟨p, hp, rfl⟩ := hw
        rw [hf p (hK0 p hp).le, hf' _ (hin A hA p hp).le, A.symm_apply_apply]
      · rw [show f w = w from (hfid w hw).self_of_nhds]
        exact (hfid' w hw).self_of_nhds
  let g : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier :=
    { toFun := Ψ
      invFun := Ψ'
      left_inv := hinv T hT Ψ Ψ' hΨ hΨid hΨ' hΨid'
      right_inv := hinv T.symm hT' Ψ' Ψ hΨ' hΨid' (fun p hp => hΨ p hp) hΨid
      contMDiff_toFun := fun w => (hΨd w (notMem_empty w)).1
      contMDiff_invFun := fun w => (hΨd' w (notMem_empty w)).1 }
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ > (0 : ℝ), ∀ p ∈ K, δ ≤ p 2 := by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun p hp => hp.elim⟩
    · obtain ⟨q, hq, hmin⟩ := hK.exists_isMinOn hne
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.continuousOn
      exact ⟨q 2, hK0 q hq, fun p hp => hmin hp⟩
  refine ⟨g, ⟨fun w => (hΨd w (notMem_empty w)).2, ⟨1, one_pos, fun p _ => ?_⟩,
    ⟨δ, hδ, fun p hp => ?_⟩⟩, hΨ, fun w hw => (hΨid w hw).self_of_nhds⟩
  · refine (hΨid _ ?_).self_of_nhds
    rintro ⟨q, -, e⟩
    exact disjoint_left.1 W.disjoint_range ⟨p, rfl⟩ ⟨_, e⟩
  · refine (hΨid _ ?_).self_of_nhds
    rintro ⟨q, hq, e⟩
    obtain rfl := W.injective_outCollar e
    have hp' : halfLineCoord (halfLineMk (q 2)) < δ := hp
    rw [halfLineCoord_mk_of_nonneg (hK0 q hq).le] at hp'
    exact (hδK q hq).not_gt hp'

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : CobordismLaws C}

/-- **Every morphism is represented by a graph straight up to `longTop`.** -/
theorem exists_homMk_straight (f : (⟨R⟩ : Cob L) ⟶ ⟨S⟩) :
    ∃ (W : BordismB R.surface S.surface) (G : CobordismGraph (S := R) (S' := S) W) (n : ℤ)
      (h : (DecoratedCobordism.mk (S := R) (S' := S) W G n).IsAdmissible),
      MatchesBelow W G.figure longTop (straightRibbons W S.marks longTop) ∧
        Cob.homMk (S := (⟨R⟩ : Cob L)) (T := ⟨S⟩) _ h = f := by
  obtain ⟨⟨W, G, n⟩, hM, rfl⟩ := Cob.exists_homMk f
  obtain ⟨ε, hε, hG⟩ := G.exists_isStraightBelow_outCollar
  have hc : min ε 1 < longTop := lt_of_le_of_lt (min_le_right _ _) (by
    linarith [five_le_shortTop, shortTop_lt_moveTop, moveTop_lt_longTop])
  have he : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨f, hf, hfd, hfix, hfc⟩ := exists_lineSqueeze (a := min ε 1 / 2) (d := min ε 1)
    (c := longTop) (b := longTop + 1) (half_lt_self he) hc (lt_add_one _)
  obtain ⟨φ, rfl⟩ := exists_lineDiffeomorph hf hfd hfix
  have hm : StrictMono φ := strictMono_of_deriv_pos hfd
  have hs : ∀ t, t ≤ min ε 1 / 2 ∨ longTop + 1 ≤ t → φ.symm t = t := fun t ht => by
    conv_lhs => rw [← hfix t ht, φ.symm_apply_apply]
  have hsm : StrictMono φ.symm := fun x y h => hm.lt_iff_lt.1 (by simpa using h)
  obtain ⟨γ, hγ, hγc, -⟩ := exists_collarEquiv W φ.symm hsm (half_pos he)
    (fun t ht => hs t (Or.inl ht)) fun t ht => hs t (Or.inr ht)
  have hlong : longTop ≤ φ.symm (min ε 1) := hm.le_iff_le.1 (by
    rw [φ.apply_symm_apply]
    exact hfc _ le_rfl)
  have hM' : (DecoratedCobordism.mk (S := R) (S' := S) W (G.map γ hγ) n).IsAdmissible :=
    hM.of_isDiffeomorphic (DecoratedCobordism.isDiffeomorphic_map ⟨W, G, n⟩ γ hγ)
  refine ⟨W, G.map γ hγ, n, hM', ?_, (Cob.homMk_congr _ _
    (DecoratedCobordism.isDiffeomorphic_map ⟨W, G, n⟩ γ hγ)).symm⟩
  refine (matchesBelow_of_isStraightBelow (((hG.mono (min_le_left _ _)).map he
    W.isLocalDiffeomorph_outCollar W.injective_outCollar γ hγ hsm (fun t => ?_)
    (hs 0 (Or.inl (half_pos he).le)) fun u hu x => ?_))).straight_mono hlong
  · exact ⟨_, deriv_symm_pos hfd t,
      (φ.symm.contMDiff.contDiff.differentiable (by simp) t).hasDerivAt⟩
  · rw [hγc, halfLineMap_mk _ hu]

end FieldTheoryResults.DGGPR

end
