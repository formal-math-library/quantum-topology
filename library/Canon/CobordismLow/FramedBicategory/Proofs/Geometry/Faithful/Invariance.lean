import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.BandGeneration
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.HandleTurns
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.PlanarParams
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Faithful.Reframing
import Canon.Lemmas.CobordismLow.PlanarMoves

/-!
# The parameters of a coframing up to moves are invariant

A class of diffeomorphisms is formed by those which change the parameters of no coframing of a
handle system by more than moves. It is closed under composition and inversion and holds the
isotopies, the twists about the cores and their duals, and the maps supported off the cores. So it
holds every orientation-preserving diffeomorphism with compact support: equivalent reframings of
a framed surface have equivalent parameters.

## Main definitions

* `CobordismLow.HandleSystem.KeepsParams`: the class.

## Main results

* `CobordismLow.HandleSystem.equiv_params_of_diffeomorph`
* `CobordismLow.FramedTwoBordism.equiv_params_of_isEquivalent_reframe`
-/

noncomputable section

open Set Function Filter Topology Bundle
open scoped Manifold ContDiff

namespace CobordismLow

open Canon Canon.AxisPunctures

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {ι : Type} {g n : ℕ} {C : EndCapping F ι}
  {Θ₀ Θ Θ' : TangentBundle (𝓡 2) F → ℂ}

/-- The pull-back of a reframing along a diffeomorphism with compact support which keeps positive
pairs positive is a reframing. -/
theorem IsReframingOf.comp_tangentMap (h : IsReframingOf Θ Θ₀) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F}
    (hφ : HasCompactSupportIn univ φ)
    (hpos : ∀ (p : F) (v w : TangentSpace (𝓡 2) p), IsPositiveFor Θ₀ ⟨p, v⟩ ⟨p, w⟩ →
      IsPositiveFor Θ₀ (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, v⟩) (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, w⟩)) :
    IsReframingOf (Θ ∘ tangentMap (𝓡 2) (𝓡 2) φ) Θ₀ where
  isCoframing := h.isCoframing.comp_tangentMap φ.contMDiff
    (injective_mfderiv_of_leftInverse φ.contMDiff φ.symm.contMDiff φ.symm_apply_apply)
  exists_isCompact := by
    obtain ⟨K, hK, hKΘ⟩ := h.exists_isCompact
    obtain ⟨L, hL, -, hLφ⟩ := hφ
    refine ⟨K ∪ L, hK.union hL, fun w hw ↦ ?_⟩
    rw [mem_union, not_or] at hw
    rw [comp_apply, tangentMap_eq_self
      (eventually_of_mem (hL.isClosed.isOpen_compl.mem_nhds hw.2) hLφ)]
    exact hKΘ w hw.1
  isPositiveFor p v w hvw := h.isPositiveFor (φ p) _ _ (hpos p v w hvw)

namespace HandleSystem

variable (H : HandleSystem C g n Θ₀) [DecidableEq ι] (o : ManifoldOrientation (𝓡 2) F) (q : ι → ℤ)

/-- The orientation-preserving diffeomorphisms with compact support which change the parameters of
no reframing by more than moves. -/
def KeepsParams (φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) : Prop :=
  IsOrientationPreserving o o φ ∧ HasCompactSupportIn univ φ ∧
    ∀ Θ, IsReframingOf Θ Θ₀ →
      HandleMoves.Equiv q (H.params (Θ ∘ tangentMap (𝓡 2) (𝓡 2) φ)) (H.params Θ)

variable {H o q}

/-- A twist about a core or a dual band changes the parameters by a move. -/
theorem keepsParams_bandTwist {e : ℝ × ℝ → F} (he : IsAnnularBand (𝓡 2) e)
    (h : ∀ Θ, IsCoframing Θ →
      HandleMoves.Equiv q (H.params (Θ ∘ tangentMap (𝓡 2) (𝓡 2) (Band.twist e 1))) (H.params Θ)) :
    H.KeepsParams o q (bandTwist he 1) :=
  ⟨Band.isOrientationPreserving_twist o he 1,
    ⟨_, (isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous, subset_univ _,
      fun _ hx ↦ twist_eq_self_of_notMem he 1 hx⟩, fun Θ hΘ ↦ h Θ hΘ.isCoframing⟩

variable (H o q)

/-- Every orientation-preserving diffeomorphism with compact support changes the parameters by
moves only, if positive pairs stay positive under such maps and `q` is the degree of the legs. -/
theorem keepsParams [Fintype ι]
    (hop : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ → ∀ (p : F)
      (v w : TangentSpace (𝓡 2) p), IsPositiveFor Θ₀ ⟨p, v⟩ ⟨p, w⟩ →
      IsPositiveFor Θ₀ (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, v⟩) (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, w⟩))
    (hΘ₀ : IsCoframing Θ₀) (hq : ∀ l, H.chart.HasDegree Θ₀ (.inr l) (q l))
    {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsOrientationPreserving o o φ)
    (hφc : HasCompactSupportIn univ φ) : H.KeepsParams o q φ := by
  have := H.connectedSpace
  have hmf : ∀ ψ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, MDifferentiable (𝓡 2) (𝓡 2) ψ := fun ψ ↦
    ψ.mdifferentiable (by simp)
  refine mem_of_band_twists (G := H.KeepsParams o q) o H.isSystemIn_coreCurve
    (b := H.dualCurve) H.isTransverse_coreCurve H.ncard_coreCurve_inter_dualCurve
    (fun i j hji ↦ H.disjoint_coreCurve_dualCurve hji) ?_ ?_ ?_ ?_ H.isAnnularBand_core
    H.isAnnularBand_dual (fun _ ↦ rfl) (fun _ ↦ rfl) (fun i ↦ ?_) (fun i ↦ ?_) hφ hφc
  · rintro α β ⟨hα, ⟨K, hK, -, hKα⟩, hαe⟩ ⟨hβ, hβc, hβe⟩
    obtain ⟨L, hL, -, hLβ⟩ := id hβc
    refine ⟨hβ.comp hα (hmf β) (hmf α), ⟨K ∪ L, hK.union hL, subset_univ _, fun x hx ↦ ?_⟩,
      fun Θ hΘ ↦ ?_⟩
    · rw [mem_union, not_or] at hx
      change β (α x) = x
      rw [hKα x hx.1, hLβ x hx.2]
    · rw [show Θ ∘ tangentMap (𝓡 2) (𝓡 2) (α.trans β) =
          (Θ ∘ tangentMap (𝓡 2) (𝓡 2) β) ∘ tangentMap (𝓡 2) (𝓡 2) α from
        congrArg (Θ ∘ ·) (tangentMap_comp (hmf β) (hmf α))]
      exact (hαe _ (hΘ.comp_tangentMap hβc (hop β hβ))).trans _ _ _ (hβe Θ hΘ)
  · rintro α ⟨hα, ⟨K, hK, -, hKα⟩, hαe⟩
    have hc : HasCompactSupportIn univ α.symm := ⟨K, hK, subset_univ _, fun x hx ↦ by
      conv_lhs => rw [← hKα x hx]
      exact α.symm_apply_apply x⟩
    have : IsManifold (𝓡 2) 1 F := IsManifold.of_le (n := ∞) (by simp)
    refine ⟨hα.symm_diffeomorph, hc, fun Θ hΘ ↦ ?_⟩
    have h := hαe _ (hΘ.comp_tangentMap hc (hop _ hα.symm_diffeomorph))
    rw [comp_assoc, ← tangentMap_comp (hmf α.symm) (hmf α),
      show α.symm ∘ α = id from funext α.symm_apply_apply, tangentMap_id, comp_id] at h
    exact h.symm _ _
  · intro α hα
    obtain ⟨Φ, hΦ, hΦ', h0, h1, K, hK, hfix⟩ := id hα
    refine ⟨hα.isOrientationPreserving, ⟨K, hK, subset_univ _, fun x hx ↦ h1 ▸ hfix 1 x hx⟩,
      fun Θ hΘ ↦ ?_⟩
    rw [← h1, H.params_eq_of_homotopic (coframesHomotopic_comp_tangentMap hΘ.isCoframing
      (Φ := fun t ↦ ⇑(Φ t)) (Ψ := fun t ↦ ⇑(Φ t).symm) hΦ hΦ'
      (fun t ↦ (Φ t).symm_apply_apply) h0 hK hK.isClosed hfix)]
    exact .refl _
  · intro α hα hαc
    obtain ⟨K, hK, hKU, hKα⟩ := id hαc
    exact ⟨hα, ⟨K, hK, subset_univ _, hKα⟩, fun Θ hΘ ↦
      H.equiv_params_planar hΘ₀ hΘ hq α hK
        (hKU.trans H.compl_iUnion_coreCurve.subset) hKα⟩
  · refine keepsParams_bandTwist (H.isAnnularBand_core i) fun Θ hΘ ↦ ?_
    rw [H.params_comp_twist_core hΘ i]
    refine Relation.EqvGen.symm _ _ ?_
    have h := HandleMoves.equiv_twist_snd (q := q) (H.handleTurns Θ) (H.legTurns Θ) i 1
    rw [one_mul] at h
    exact h
  · refine keepsParams_bandTwist (H.isAnnularBand_dual i) fun Θ hΘ ↦ ?_
    rw [H.params_comp_twist_dual hΘ i]
    refine Relation.EqvGen.symm _ _ ?_
    have h := HandleMoves.equiv_twist_fst (q := q) (H.handleTurns Θ) (H.legTurns Θ) i (-1)
    rw [neg_one_mul, ← sub_eq_add_neg] at h
    exact h

/-- Reframings of which the first is homotopic to the pull-back of the second along an
orientation-preserving diffeomorphism with compact support have equivalent parameters. -/
theorem equiv_params_of_diffeomorph [Fintype ι]
    (hop : ∀ φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F, IsOrientationPreserving o o φ → ∀ (p : F)
      (v w : TangentSpace (𝓡 2) p), IsPositiveFor Θ₀ ⟨p, v⟩ ⟨p, w⟩ →
      IsPositiveFor Θ₀ (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, v⟩) (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, w⟩))
    (hΘ₀ : IsCoframing Θ₀) (hq : ∀ l, H.chart.HasDegree Θ₀ (.inr l) (q l))
    (hΘ' : IsReframingOf Θ' Θ₀) {φ : F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F} (hφ : IsOrientationPreserving o o φ)
    (hφc : HasCompactSupportIn univ φ)
    (h : CoframesHomotopic Θ (Θ' ∘ tangentMap (𝓡 2) (𝓡 2) φ)) :
    HandleMoves.Equiv q (H.params Θ) (H.params Θ') := by
  rw [← H.params_eq_of_homotopic h]
  exact (H.keepsParams o q hop hΘ₀ hq hφ hφc).2.2 Θ' hΘ'

end HandleSystem

/-- An orientation-preserving map of the space of a framed surface carries pairs positive for its
coframing to positive pairs. -/
theorem FramedSurface.isPositiveFor_tangentMap (S : FramedSurface)
    {φ : S.orientation.Space → S.orientation.Space}
    (hφ : IsOrientationPreserving S.orientation.orientation S.orientation.orientation φ)
    (p : S.orientation.Space) (v w : TangentSpace (𝓡 2) p)
    (h : IsPositiveFor S.coframe ⟨p, v⟩ ⟨p, w⟩) :
    IsPositiveFor S.coframe (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, v⟩)
      (tangentMap (𝓡 2) (𝓡 2) φ ⟨p, w⟩) := by
  set A := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.constr ℝ
    (![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 2))
  have hA : ∀ i, A (EuclideanSpace.basisFun (Fin 2) ℝ i) =
      (![v, w] : Fin 2 → EuclideanSpace ℝ (Fin 2)) i := fun i ↦ by
    rw [← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]
  have h' := (S.preservesOrientation_iff_isPositiveFor (φ p)
    ((differential (𝓡 2) (𝓡 2) φ p).toLinearMap ∘ₗ A)).1
      (((S.preservesOrientation_iff_isPositiveFor p A).2 (by rwa [hA, hA])).comp (hφ p))
  rwa [LinearMap.comp_apply, LinearMap.comp_apply, hA, hA] at h'

/-- Equivalent reframings of a framed 2-bordism have equivalent parameters in any handle system
in which `q` is the degree of the legs. -/
theorem FramedTwoBordism.equiv_params_of_isEquivalent_reframe
    {M N : FramedBordism FramedPoints.empty FramedPoints.empty} (S : FramedTwoBordism M N)
    {κ : Type} [Fintype κ] [DecidableEq κ] {D : EndCapping S.toSurface.orientation.Space κ}
    (H : HandleSystem D g n S.toSurface.coframe) {q : κ → ℤ}
    (hq : ∀ l, H.chart.HasDegree S.toSurface.coframe (.inr l) (q l))
    {h h' : S.toSurface.orientation.Space → ℂ} (hh : IsCircleMap h) (hh' : IsCircleMap h')
    (he : (S.reframe h hh).IsEquivalent (S.reframe h' hh')) :
    HandleMoves.Equiv q (H.params fun w ↦ h w.proj * S.toSurface.coframe w)
      (H.params fun w ↦ h' w.proj * S.toSurface.coframe w) := by
  obtain ⟨φ, ho, hc, hhom⟩ := S.exists_diffeomorph_of_isEquivalent_reframe hh hh' he
  exact H.equiv_params_of_diffeomorph _ q (fun _ hψ ↦ S.toSurface.isPositiveFor_tangentMap hψ)
    (S.toSurface.isCoframing_coframe) hq (hh'.isReframingOf S.toSurface.isCoframing_coframe)
    ho hc hhom

end CobordismLow
