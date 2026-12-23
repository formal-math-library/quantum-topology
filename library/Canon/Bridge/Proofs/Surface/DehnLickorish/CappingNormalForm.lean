/-
Maps keeping a curve are isotopic to maps that are the identity near it.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.Capping
import Canon.Other.Proofs.Lemmas.Manifold.Surface.MappingClassFamily
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandNormalForm
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Height
import Canon.Other.Proofs.Lemmas.Skein.CurveIsotopy
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting

/-!
# Maps that keep a curve and its direction

An orientation-preserving diffeomorphism that carries a curve to itself keeping its direction has
the mapping class of one that is the identity near the curve.

* `Canon.SimpleClosedCurve.exists_strictMono_or_strictAnti`: the change of parameter on the curve.
* `Canon.SimpleClosedCurve.exists_mk_eq_and_apply_band`: the normal form in a band.
* `Canon.SimpleClosedCurve.exists_mem_germStabilizer_mk_eq`: if the direction is kept.
-/

noncomputable section

open Set Filter Function
open scoped Topology ContDiff Manifold

namespace Canon.SimpleClosedCurve

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}

/-- A map carrying a curve into itself changes its parameter monotonically and covers it. -/
theorem exists_strictMono_or_strictAnti
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) ∈ γ.range) :
    ∃ u : ℝ → ℝ, Continuous u ∧ (StrictMono u ∨ StrictAnti u) ∧
      (∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) ∧
      Set.range (fun t => (f : S.carrier ≃ₜ S.carrier) (γ t)) = γ.range := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  have he := c.isAnnularBand_band.comp_diffeomorphism f.2.1
  have hd : ∀ t, (he.parallel 0) t = (f : S.carrier ≃ₜ S.carrier) (γ t) := fun t =>
    congrArg (f : S.carrier ≃ₜ S.carrier) (c.band_core t)
  have hsub : (he.parallel 0).range ⊆ γ.range := by
    rintro _ ⟨t, rfl⟩
    exact (hd t).symm ▸ hf t
  obtain ⟨u, hu, huγ⟩ := exists_eq_reparam hsub
  have hu' : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t) := fun t =>
    (hd t).symm.trans (congrFun huγ t).symm
  refine ⟨u, hu.contDiff.continuous, hu.contDiff.continuous.strictMono_of_inj hu.injective, hu',
    ?_⟩
  rw [← range_reparam γ hu]
  exact congrArg Set.range (funext hu')

/-- The last member of an isotopy keeping a band to itself keeps the number of turns of the core.
-/
private theorem sub_eq_sign {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e)
    {Φ : ℝ → (S.carrier ≃ₘ⟮𝓡 2, 𝓡 2⟯ S.carrier)}
    (hΦ : Continuous fun p : ℝ × S.carrier => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hV : ∀ s q, Φ s (e q) ∈ Set.range e) {u : ℝ → ℝ} (huc : Continuous u)
    (hup : ∀ t, e (u (t + 1), 0) = e (u t, 0)) {σ : ℝ}
    (h1 : ∀ t, Φ 1 (e (u t, 0)) = e (σ * t, 0)) : u 1 - u 0 = σ := by
  set C : S.carrier → AddCircle (1 : ℝ) :=
    extend e (fun q => ((q.1 : ℝ) : AddCircle (1 : ℝ))) (fun _ => 0)
  have hC : ∀ q, C (e q) = ((q.1 : ℝ) : AddCircle (1 : ℝ)) := fun q =>
    FactorsThrough.extend_apply (he.factorsThrough (g := fun q => ((q.1 : ℝ) : AddCircle (1 : ℝ)))
      fun x s m => QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-m, by simp⟩)) _ q
  have hCc : ∀ z ∈ Set.range e, ContinuousAt C z := by
    rintro - ⟨q, rfl⟩
    have hmap : map e (𝓝 q) = 𝓝 (e q) :=
      le_antisymm he.contMDiff.continuous.continuousAt
        (he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.nhds_le q)
    rw [ContinuousAt, ← hmap, tendsto_map'_iff, show C ∘ e = _ from funext hC, hC]
    exact ((AddCircle.continuous_mk' 1).comp continuous_fst).continuousAt
  have hH : Continuous fun p : ℝ × ℝ => Φ p.1 (e (u p.2, 0)) :=
    hΦ.comp (continuous_fst.prodMk (he.contMDiff.continuous.comp
      ((huc.comp continuous_snd).prodMk continuous_const)))
  have hG : Continuous fun p : ℝ × ℝ => C (Φ p.1 (e (u p.2, 0))) :=
    continuous_iff_continuousAt.2 fun p =>
      (hCc _ (hV p.1 (u p.2, 0))).comp (f := fun p : ℝ × ℝ => Φ p.1 (e (u p.2, 0)))
        hH.continuousAt
  obtain ⟨L, ⟨hL0, hL⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts ⟨_, hG⟩ (0, 0) (u 0)
      (by rw [ContinuousMap.coe_mk, h0, hC])
  have hL' : ∀ p, ((L p : ℝ) : AddCircle (1 : ℝ)) = C (Φ p.1 (e (u p.2, 0))) := congrFun hL
  have hconst : ∀ g : ℝ × ℝ → ℝ, Continuous g → (∀ p, ∃ m : ℤ, g p = m) → ∀ p q, g p = g q :=
    fun g hg hm p q => isPreconnected_univ.constant_of_mapsTo
      Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range hg.continuousOn
      (fun p _ => (hm p).imp fun m h => h.symm) (mem_univ p) (mem_univ q)
  have hint : ∀ {a b : ℝ}, ((a : ℝ) : AddCircle (1 : ℝ)) = (b : AddCircle (1 : ℝ)) →
      ∃ m : ℤ, a - b = m := fun {a b} h => by
    obtain ⟨m, hm⟩ := QuotientAddGroup.eq.1 h
    exact ⟨-m, by simp at hm; push_cast; linarith⟩
  have hk := hconst (fun p => L (p.1, p.2 + 1) - L p) (by fun_prop) fun p =>
    hint (by rw [hL', hL', hup])
  have hz : ∀ t, ∃ m : ℤ, L (0, t) - u t = m := fun t => hint (by rw [hL', h0, hC])
  have ho : ∀ t, ∃ m : ℤ, L (1, t) - σ * t = m := fun t => hint (by rw [hL', h1, hC])
  have hcz := hconst (fun p => L (0, p.2) - u p.2) (by fun_prop) (fun p => hz p.2)
    ((0 : ℝ), (1 : ℝ)) (0, 0)
  have hco := hconst (fun p => L (1, p.2) - σ * p.2) (by fun_prop) (fun p => ho p.2)
    ((0 : ℝ), (1 : ℝ)) (0, 0)
  have hk' := hk (0, 0) (1, 0)
  simp only [zero_add, mul_zero, mul_one, sub_zero] at hk' hcz hco
  linarith

/-- A diffeomorphism carrying a curve to itself has the class of one that near the curve is, in a
given band, the identity or the half turn, according as the direction of the curve is kept or
reversed. -/
theorem exists_mk_eq_and_apply_band
    (f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier))
    {u : ℝ → ℝ} (huc : Continuous u) (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t))
    {e : ℝ × ℝ → S.carrier} (he : IsAnnularBand (𝓡 2) e) (hec : ∀ t, e (t, 0) = γ t) :
    ∃ (f' : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) (σ : ℝ),
      (σ = 1 ∨ σ = -1) ∧ u 1 - u 0 = σ ∧
      MappingClassGroup.mk S.orientation ∅ f' = MappingClassGroup.mk S.orientation ∅ f ∧
      ∃ ε > 0, ∀ q : ℝ × ℝ, |q.2| < ε →
        (f' : S.carrier ≃ₜ S.carrier) (e q) = e (σ * q.1, σ * q.2) := by
  have hb := he.comp_diffeomorphism f.2.1
  obtain ⟨-, -, -, -, hrange⟩ := exists_strictMono_or_strictAnti (γ := γ) (f := f)
    fun t => ⟨u t, (hfu t).symm⟩
  have hcore : Set.range (fun x : ℝ => ((f : S.carrier ≃ₜ S.carrier) ∘ e) (x, 0)) =
      Set.range fun x : ℝ => e (x, 0) := by
    simp only [comp_apply, hec]
    exact hrange
  have hopen : IsOpen (Set.range e) :=
    he.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.isOpen_range
  obtain ⟨σ, τ, hσ, hτ, g, hg, ε, hε, hlin⟩ :=
    hb.exists_isIsotopicToIdIn_linear he hcore hopen fun x => ⟨_, rfl⟩
  obtain ⟨Φ, hΦs, hΦi, hΦ0, hΦ1, K, -, hKV, hΦK⟩ := hg
  have hΦc : Continuous fun p : ℝ × S.carrier => Φ p.1 p.2 := hΦs.continuous
  have hV : ∀ s q, Φ s (e q) ∈ Set.range e := fun s q => by
    by_contra h
    have h' : Φ s (Φ s (e q)) = Φ s (e q) := hΦK s _ fun hk => h (hKV hk)
    exact h ⟨q, ((Φ s).injective h').symm⟩
  have hup : ∀ t, e (u (t + 1), 0) = e (u t, 0) := fun t => by
    rw [hec, hec, ← hfu, ← hfu]
    exact congrArg _ (γ.periodic t)
  have hsign : u 1 - u 0 = σ := sub_eq_sign he hΦc hΦ0 hV huc hup fun t => by
    have h := hlin (t, 0) (by simpa using hε)
    simp only [comp_apply, mul_zero] at h
    rw [hΦ1, hec (u t), ← hfu, ← hec t]
    exact h
  -- the representative
  let gH : S.carrier ≃ₜ S.carrier := (Φ 1).toHomeomorph
  have hiso : IsSmoothlyIsotopicToId (𝓡 2) (∅ : Set S.carrier) g :=
    ⟨fun p => Φ p.1 p.2, fun p => (Φ p.1).symm p.2, hΦs, hΦi,
      fun t x => (Φ t).symm_apply_apply x, fun t x => (Φ t).apply_symm_apply x,
      fun _ _ h => h.elim, hΦ0, congrFun hΦ1⟩
  let gm : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier) :=
    ⟨gH, ⟨(Φ 1).contMDiff, (Φ 1).symm.contMDiff⟩,
      (show ⇑gH = g from hΦ1) ▸ hiso.isOrientationPreserving S.orientation, image_empty _⟩
  have hgm : ∀ x, (gm : S.carrier ≃ₜ S.carrier) x = g x := congrFun hΦ1
  -- the sides are kept
  have hev : ∀ q : ℝ × ℝ, |q.2| < ε →
      ((gm * f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) :
        S.carrier ≃ₜ S.carrier) (e q) = e (σ * q.1, τ * q.2) := fun q hq => by
    show (gm : S.carrier ≃ₜ S.carrier) ((f : S.carrier ≃ₜ S.carrier) (e q)) = _
    rw [hgm]
    simpa using hlin q hq
  obtain rfl : τ = σ := by
    by_contra hne
    have hmul : σ * τ = -1 := by
      rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl <;>
        first | exact absurd rfl hne | norm_num
    set h := ((gm * f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) :
      S.carrier ≃ₜ S.carrier)
    set P := Skein.Torus.planeOrientation
    set oP := ManifoldOrientation.ofVectorSpace P
    let G : ℝ × ℝ → ℝ × ℝ := fun q => (σ * q.1, τ * q.2)
    have hG : ContDiff ℝ ∞ G :=
      (contDiff_const.mul contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
    have hed := he.contMDiff.mdifferentiable (n := ∞) (by simp)
    have hnear : e ∘ G =ᶠ[𝓝 (0 : ℝ × ℝ)] h ∘ e := by
      filter_upwards [continuous_snd.abs.continuousAt.eventually
        (gt_mem_nhds (show |(0 : ℝ × ℝ).2| < ε by simpa using hε))] with q hq
      simp only [comp_apply, G, hev q hq]
    -- an orientation of the plane read by the band
    have key : ∀ p : Orientation ℝ (ℝ × ℝ) (Fin (Module.finrank ℝ (ℝ × ℝ))),
        PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) S.orientation e 0 → False := by
      intro p hp
      have hall : ∀ q, PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p)
          S.orientation e q := fun q => hp.of_isPreconnected isPreconnected_univ
        (fun y _ => he.contMDiff.contMDiffAt.of_le (by simp))
        (fun y _ => he.bijective_mfderiv y) (mem_univ _) (mem_univ q)
      have hh : PreservesOrientationAt (ManifoldOrientation.ofVectorSpace p) S.orientation
          (h ∘ e) 0 :=
        PreservesOrientationAt.comp ((gm * f).2.2.1 _) hp
          ((gm * f).2.1.1.mdifferentiableAt (by simp)) (hed 0)
      have hGp := (hall (G 0)).of_comp_left (hh.congr hnear) (hed _)
        (hG.differentiable (by simp) 0).mdifferentiableAt
      have hdet : 0 < LinearMap.det (fderiv ℝ G 0).toLinearMap := by
        have h' : PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) G 0).toLinearMap
            p p := hGp
        rw [preservesOrientation_self_iff_det_pos] at h'
        unfold differential at h'
        rwa [mfderiv_eq_fderiv] at h'
      have hd : HasFDerivAt G ((σ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (τ • ContinuousLinearMap.snd ℝ ℝ ℝ)) 0 :=
        (hasFDerivAt_fst.const_mul σ).prodMk (hasFDerivAt_snd.const_mul τ)
      rw [hd.fderiv, det_of_apply_fst (a := σ) (by simp)] at hdet
      simp at hdet
      linarith
    rcases preservesOrientationAt_or_neg (o := oP) (o' := S.orientation) (f := e) (x := 0)
      (he.bijective_mfderiv 0) with h' | h'
    · exact key P h'
    · exact key (-P) (preservesOrientationAt_neg_left_iff.2 h')
  refine ⟨gm * f, τ, hσ, hsign, ?_, ε, hε, hev⟩
  rw [map_mul, (MappingClassGroup.mk_eq_one_iff (f := gm)).2 (by
    rwa [show ⇑(gm : S.carrier ≃ₜ S.carrier) = g from hΦ1]), one_mul]

/-- An orientation-preserving diffeomorphism that keeps a curve and its direction has the class
of one that is the identity near the curve. -/
theorem exists_mem_germStabilizer_mk_eq
    (f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) {u : ℝ → ℝ}
    (hu : StrictMono u) (huc : Continuous u)
    (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    ∃ f' ∈ γ.germStabilizer, MappingClassGroup.mk S.orientation ∅ f' =
      MappingClassGroup.mk S.orientation ∅ f := by
  obtain ⟨c⟩ := γ.nonempty_cutAndCap
  obtain ⟨f', σ, hσ, hu1, hmk, ε, hε, hev⟩ :=
    exists_mk_eq_and_apply_band f huc hfu c.isAnnularBand_band c.band_core
  obtain rfl : σ = 1 := hσ.resolve_right fun h => by linarith [hu zero_lt_one]
  refine ⟨f', fun x hx => ?_, hmk⟩
  obtain ⟨t, rfl⟩ := hx
  rw [← c.band_core t]
  have hmap : map c.band (𝓝 (t, (0 : ℝ))) = 𝓝 (c.band (t, 0)) :=
    le_antisymm c.isAnnularBand_band.contMDiff.continuous.continuousAt
      (c.isAnnularBand_band.isLocalDiffeomorph.isLocalHomeomorph.isOpenMap.nhds_le _)
  rw [← hmap, eventually_map]
  filter_upwards [continuous_snd.abs.continuousAt.eventually
    (gt_mem_nhds (show |((t, (0 : ℝ)) : ℝ × ℝ).2| < ε by simpa using hε))] with q hq
  rw [hev q hq, one_mul, one_mul]

end Canon.SimpleClosedCurve

end
