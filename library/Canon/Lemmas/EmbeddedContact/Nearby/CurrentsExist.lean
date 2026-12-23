/-
Flat structures near a regular one have rigid currents.
-/
import Canon.Lemmas.EmbeddedContact.Flat.AxisStructure
import Canon.Lemmas.EmbeddedContact.Flat.Chain
import Canon.Lemmas.EmbeddedContact.Nearby.CurrentList
import Canon.Lemmas.EmbeddedContact.Nearby.GraphCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.RigidGraphs
import Canon.Lemmas.EmbeddedContact.Nearby.ThinCurrents
import Canon.Lemmas.EmbeddedContact.Nearby.ThinFrames
import Canon.Lemmas.EmbeddedContact.Nearby.TranslationSign
import Canon.Lemmas.FloerApplications.Taubes.Regularity.LocalAddition
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebForm

/-!
# Flat structures near a regular one

A regular structure for a non-degenerate contact form can be changed near the short closed orbits so
that it becomes flat there, and its currents of index one change little.

## Main result

* `EmbeddedContact.IsRegularStructure.exists_rigidCurrents`
-/

open Complex EmbeddedContact.Ends EmbeddedContact.Flat Filter Function Manifold3 Set
open FarFloer.Taubes MeasureTheory SeibergWitten.VortexLine SeibergWitten.VortexSurface Topology
open SeibergWitten (imQ imVec)
open Manifold (IsLocalAddition)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace EmbeddedContact

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}

set_option maxHeartbeats 2000000 in
/-- **The currents of index one of flat structures.** -/
theorem IsRegularStructure.exists_rigidCurrents
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : M → Fin 3 → ℝ}
    (hn : IsNondegenerateReeb α) (hJ : IsRegularStructure α J) (h : IsReebFrame o he α v)
    (hX : leftMul he v = complexStructure α J) (d : OrientationData α J)
    (Γ : ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (L : ℝ) :
    ∃ (n : ℕ) (T ρ : Fin n → ℝ) (Ψ : Fin n → ℝ × ℂ → M) (H : Fin n → ℝ × ℂ → ℝ)
      (B : Fin n → ℝ × ℝ → ℂ →L[ℝ] ℂ) (r C : ℝ) (K : ℝ × M → ℍ[ℝ])
      (G : Fin n → ℝ × ℂ → ℝ × ℝ × ℂ), 0 < r ∧
      (∀ i, HasNormalDiscs (tubeStructure (leftMul he v) (Ψ i)) (T i) r C (G i)) ∧
      (∀ i, IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L ∧
        IsContactTube α (T i) (ρ i) (Ψ i) (H i) ∧ ContDiff ℝ ∞ (B i) ∧
        (∀ t, B i (0, t) = hessian (H i) t) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t)) ∧
      (Pairwise fun i j => Disjoint (Ψ i '' {p | ‖p.2‖ < ρ i}) (Ψ j '' {p | ‖p.2‖ < ρ j})) ∧
      (∀ γ T', IsReebOrbit α γ T' → T' < L → ∃ i, range γ = range fun t => Ψ i (t, 0)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ K ∧ (∀ p, ‖K p‖ = 1) ∧ (∀ x, K (0, x) = 1) ∧
      (∀ i t, turnedFrame (fun x => K (1, x)) e 0 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (1, 0) ∧
        turnedFrame (fun x => K (1, x)) e 1 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, 1) ∧
        turnedFrame (fun x => K (1, x)) e 2 (Ψ i (t, 0)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Ψ i) (t, 0) (0, I)) ∧
      ∃ C', ∀ᶠ δ in 𝓝[>] (0 : ℝ),
        ∃ (e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x)
          (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
          (α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (v' : M → Fin 3 → ℝ)
          (S : Fin n → LinearTube e'), IsReebFrame o he' α' v' ∧ IsFlatBelow v' L S ∧
          (∀ i, (S i).toFun = Ψ i ∧ (S i).period = T i ∧
            ∀ t z, B i (1, t) z = (S i).rotation t * z - I * (S i).shear t * star z) ∧
          Nonempty (RigidCurrents d Γ L α' (leftMul he' v') S) ∧
          IsTubeChange Ψ C C δ (leftMul he v) (leftMul he' v') ∧
          IsFrameChange Ψ C' δ (turnedFrame (fun x => K (1, x)) e) e' α α'
            (fun x => imVec (star (K (1, x)) * imQ (v x) * K (1, x))) v' ∧
          (∀ i, ∃ G', HasNormalDiscs (tubeStructure (leftMul he' v') (Ψ i)) (T i) r C G' ∧
            ∀ p, ‖G' p - G i p‖ ≤ δ) ∧
          ∀ γ T', T' < L → (IsReebOrbit α' γ T' ↔ IsReebOrbit α γ T') := by
  have hα := h.isContactForm
  have hJ' := hJ.isCompatibleStructure
  obtain ⟨n, T, ρ, Ψ, H, B, r, C, K, G, hr, hG, hΨ, hd, hL, hK, hK1, hK0, hframe, h9⟩ :=
    Flat.exists_isFlatBelow_of_forall_eventually hn hJ' h hX L
  refine ⟨n, T, ρ, Ψ, H, B, r, C, K, G, hr, hG, hΨ, hd, hL, hK, hK1, hK0, hframe, ?_⟩
  obtain ⟨het, ht, hXt⟩ := isReebFrame_turnedFrame h (g := fun x => K (1, x))
    (hK.comp (contMDiff_const.prodMk contMDiff_id)) fun x => hK1 _
  -- the official curves
  obtain ⟨N, p, m, u, q, ε, hu, hsum, hall, huniq⟩ := hJ.exists_curves hα hn he d Γ L
  choose A hA z₀ θ hθ hθ' using fun k => hJ.exists_regularCurve hα hn (hu k).1 (hu k).2.1
    (hu k).2.2.1 (hu k).2.2.2.1
  obtain rfl : (fun k => (A k).curve) = u := funext hA
  clear hA
  have h0 k := (hu k).2.1
  have hI k := (hu k).2.2.2.2.1
  obtain ⟨E, hE⟩ := FarFloer.Taubes.exists_isLocalAddition (M := M)
  choose P₀ N₀ hPN using fun k => Parametrisation.exists_hasEnds (α := α) (u := (A k).curve)
    (A k).isFramedCurve.isCurve.2.2.2.2.2.2.1
  have hq k := (hI k).eq_add hα hn he hJ.one_le (A k).isFramedCurve.isCurve (h0 k) (hPN k)
  have hends k := (A k).exists_forall_isEnd hα hJ' hL (h0 k) (hPN k) (by
    have h1 := (p k).2
    rw [(hq k).2.2.2.1, action_add] at h1
    exact (le_add_of_nonneg_right action_nonneg).trans_lt h1) (by
    have h1 := (m k).2
    rw [(hq k).2.2.2.2, action_add] at h1
    exact (le_add_of_nonneg_right action_nonneg).trans_lt h1)
  choose i μ hi using hends
  -- one surface near each of them, for all structures of the chain
  obtain ⟨φ, w, hφ, η₀, hη₀, hbound, η, hη, hP⟩ := exists_forall_isRigidGraph hα hn hJ' hE
    (fun i => (hΨ i).1.1) (fun i => (hΨ i).2.2.1)
    (fun i t w => (hΨ i).2.2.1.apply_mfderiv ht (hXt.trans hX) (hframe i t) w) hd
    (fun i => (hΨ i).2.2.2.1) (fun i => (hΨ i).2.2.2.2.1) (fun i s => (hΨ i).2.2.2.2.2 s) A h0 hi
  obtain ⟨C', hC'⟩ := h9 η hη
  refine ⟨C', ?_⟩
  obtain ⟨C₁, hC₁, δ₁, hδ₁, hthin⟩ := exists_forall_isThinChange (L := L) (B := B) (G := G) ht
    (hXt.trans hX) (fun i => (hΨ i).1.1) (fun i => (hΨ i).2.2.1) r C C'
  have hG₁ (i) : HasNormalDiscs (tubeStructure (complexStructure α J) (Ψ i)) (T i) r C₁ (G i) :=
    { hX ▸ hG i with norm_le := fun p hp => ((hG i).norm_le p hp).trans hC₁ }
  have hΨγ i : IsReebOrbit α (fun t => Ψ i (t, 0)) (T i) ∧ T i < L := ⟨(hΨ i).1, (hΨ i).2.1⟩
  have hB i : ContDiff ℝ ∞ (B i) ∧ ∀ τ, IsNondegenerateLoop (T i) fun t => B i (τ, t) :=
    ⟨(hΨ i).2.2.2.1, (hΨ i).2.2.2.2.2⟩
  obtain ⟨r₁, hr₁, δ₂, hδ₂, h43⟩ := exists_forall_hasTamedIndex hα hJ' (fun i => (hΨ i).2.2.1)
    hΨγ hL hd hB (fun i => (hΨ i).2.2.2.2.1) hr hG₁ hn he hJ.one_le hE
    fun k => ⟨(A k).isFramedCurve, h0 k⟩
  have hone := eventually_one_le hα hn hJ' he hJ.one_le (fun i => (hΨ i).2.2.1) hΨγ hd hB
    (fun i => (hΨ i).2.2.2.2.1) hr hG₁
  have := finite_generatorBelow (Γ := Γ) (L := L) hα hn
  have h37 := eventually_all.2 fun x : GeneratorBelow α Γ L × GeneratorBelow α Γ L =>
    exists_forall_exists_eq_translate (κ := {k // p k = x.1 ∧ m k = x.2}) hα hn hJ' he hJ.one_le
      (fun i => (hΨ i).2.2.1) hΨγ hL hd hB (fun i => (hΨ i).2.2.2.2.1) hr hG₁ hE (fun k => A k)
      (fun k => h0 k) (fun k => hθ k) (fun k => hθ' k) x.1.1.2.1 x.2.1.2.1 x.1.2 (fun k => by
        have h1 := hI k
        rwa [k.2.1, k.2.2] at h1) fun 𝒟 h𝒟 => by
          obtain ⟨k, c, hk, hk', h1⟩ := hall x.1 x.2 𝒟 h𝒟
          exact ⟨⟨k, hk, hk'⟩, c, h1⟩
  have hbox := eventually_all.2 fun k => (A k).eventually_exists_isNormalBox hα hn hJ' hE
  have hiff := eventually_all.2 fun k =>
    exists_forall_isTermSolution_iff hα hn hJ' hE (A k).isFramedCurve
  have hdist := eventually_all.2 fun k => eventually_all.2 fun l =>
    (A k).exists_forall_image_eq_shift hα hn hJ' hE (A l) (h0 k)
  choose r₂ hr₂ hpos using fun k => (A k).exists_forall_translation_pos hα hn hJ' hE (h0 k)
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 r₁ ∧ ∀ k, s ∈ Ioo 0 (r₂ k) :=
    eventually_and.2 ⟨Ioo_mem_nhdsGT hr₁, eventually_all.2 fun k => Ioo_mem_nhdsGT (hr₂ k)⟩
  obtain ⟨s, ⟨hs, hsr⟩, ⟨P, hP0, hP1, hP2⟩, h37, hbox, hiff, hdist⟩ := (hsmall.and
    ((hP C).and (h37.and (hbox.and (hiff.and hdist))))).exists
  filter_upwards [hC', Ioc_mem_nhdsGT hδ₁, Ioc_mem_nhdsGT hδ₂, hone, eventually_all.2 h37] with δ
    hC' hδ₁ hδ₂ hone h37
  obtain ⟨e', he', α', v', S, h1, h2, h3, ⟨l, hl⟩, h5, h6, h7, h8⟩ := hC' (fun X => ∃ l, P l X)
    ⟨[], hX ▸ hP0⟩ fun X hXi ⟨l, hl⟩ τ hτ hXτ => (hP2 l X hXi hl τ hτ hXτ).mono
      fun δ' hδ' X' hX' hXX' => ⟨τ :: l, hδ' X' hX' hXX'⟩
  refine ⟨e', he', α', v', S, h1, h2, h3, ?_, h5, h6, h7, h8⟩
  have hthin' := hthin δ hδ₁ e' he' α' v' S h1 h2 h3 (hXt ▸ h5) h6 h7 h8
  choose f hf using hP1 l _ hl
  have hfs (k) (z) (hz : z ∈ (A k).curve.interior) : ‖fieldJet (A k).field (f k) z‖ ≤ s := by
    obtain ⟨s', hs', h1⟩ := (hf k).exists_lt
    exact (h1 z hz).trans hs'.le
  choose V χ hV using fun k => h43 δ hδ₂ α' (leftMul he' v') hthin' k (f k) (hf k).contMDiffOn
    (fun z hz => (hfs k z hz).trans hs.2.le) (hf k).tendsto
    ((hiff k _ (f k) (fun x w => hthin'.isTamedStructure.apply_apply x w) (hf k).contMDiffOn
      (hfs k)).1.2 (hf k).toIsTermSolution) (p k).1.1 (m k).1.1 (q k) (p k).2 (hI k)
  have hS (i) : (S i).orbit = range fun t => Ψ i (t, 0) := by
    rw [← (h3 i).1]
    refine Subset.antisymm ?_ (range_subset_iff.2 fun t => ⟨(t, 0), rfl, rfl⟩)
    rintro _ ⟨⟨t, z⟩, rfl, rfl⟩
    exact ⟨t, rfl⟩
  have hT (i) : T i = (S i).period := (h3 i).2.1.symm
  simp only [hT] at hφ hbound hf
  let current (k : Fin N) : RigidCurrent d α' (leftMul he' v') E S B η₀ l (p k).1.1 (m k).1.1 :=
    { toRegularCurve := A k
      rest := q k
      sign := ε k
      orbit := i k
      cover := μ k
      phase := φ k
      twist := w k
      radius := s
      function := f k
      graphCurve := V k
      chart := χ k
      hasECHIndex := hI k
      hasCurrentSign := (hu k).2.2.2.2.2
      isEnd z hz := (hS _).symm ▸ hi k z hz
      twist_spec z hz := (hφ k z hz).1
      isTubeEnd z hz := by
        rw [(h3 _).1]
        exact (hφ k z hz).2.1
      limit_eq z hz := (hφ k z hz).2.2
      hasCylinderBound z s hz hs := hbound k z hz s hs
      isRigidGraph := hf k
      translation_pos := hpos k (f k) (hf k).contMDiffOn fun z hz =>
        (hfs k z hz).trans (hsr k).2.le
      bijOn := (hV k).2.1
      isCarried := (hV k).2.2.1
      isTamedCurve := (hV k).1
      injective_curveDeriv := (hV k).2.2.2.1
      injOn := (hV k).2.2.2.2.1
      disjoint := (hV k).2.2.2.2.2.1
      hasTamedIndex := (hV k).2.2.2.2.2.2.1
      exists_isNormalBox := hbox k
      hasTurningSheets i σ := hS i ▸ (hV k).2.2.2.2.2.2.2.2 i σ
      hasTurningEnds i hi := (hV k).2.2.2.2.2.2.2.1 _ (Finsupp.mem_support_iff.2 hi) }
  have himage (k) : (V k).image = ((A k).graph E (f k)).image := (hV k).2.2.1.image_eq (hV k).2.1
  have hcurrent (k) : (current k).toCurrent = .single (V k).image 1 + cylinderCurrent (q k) := rfl
  exact ⟨{
    addition := E
    flow := B
    width := η₀
    steps := l
    card := N
    upper := p
    lower := m
    current := current
    isLocalAddition := hE
    width_pos := hη₀
    contDiff_flow i := (hB i).1
    isNondegenerateLoop i s := hT i ▸ (hB i).2 s
    structure_eq i t := by
      rw [(h3 i).1, h5.eq_zero, hX]
    exists_flow_zero i := ⟨ρ i, H i, (h3 i).1.symm ▸ hT i ▸ (hΨ i).2.2.1, (hΨ i).2.2.2.2.1⟩
    flow_one i t z := (h3 i).2.2 t z
    sum_sign := hsum
    eq_of_toCurrent_eq k l c hk hk' h := by
      rw [hcurrent, hcurrent, translate_single_add_cylinderCurrent] at h
      have h9 : (V k).image = ((V l).shift c).image := by
        by_contra hne
        have h9 := DFunLike.congr_fun h (V k).image
        rw [Finsupp.add_apply, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne hne, zero_add] at h9
        classical
        obtain ⟨D, hD, hDV⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support
          (Finsupp.mem_support_iff.2 (show cylinderCurrent (q l) (V k).image ≠ 0 by omega)))
        refine HasTamedIndex.ne_one (p := (p k).1.1) (m := (m k).1.1) (q := .single D 1 + q k) hα hn
          hJ' he hJ.one_le hthin'.isContactForm hthin'.isTamedStructure h8 (fun D' hD' => ?_) ?_ rfl
        · have h10 (k) : action α (q k) < L := by
            have h1 := (p k).2
            rw [(hq k).2.2.2.1, action_add] at h1
            exact (le_add_of_nonneg_left action_nonneg).trans_lt h1
          rcases Finset.mem_union.1 (Finsupp.support_add hD') with hD' | hD'
          · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hD')]
            exact exists_isReebOrbit_lt hα (hq l).2.1 (h10 l) hD
          · exact exists_isReebOrbit_lt hα (hq k).2.1 (h10 k) hD'
        · rw [cylinderCurrent, Finsupp.mapDomain_add, Finsupp.mapDomain_single, hDV]
          exact (current k).hasTamedIndex
      rw [h9] at h
      obtain ⟨s', hs'⟩ := hdist k l (f k) (f l) c (hf k).contMDiffOn (hfs k) (hf l).contMDiffOn
        (hfs l) (by rw [← himage, h9, image_shift, image_shift, himage])
      exact huniq k l s' hk hk' (by
        rw [translate_single_add_cylinderCurrent, hs', add_left_cancel h])
    one_le hpL h := hone α' _ hthin' _ _ _ _ hpL h
    exists_eq {p' m' 𝒞} h := by
      obtain ⟨k, c, hk⟩ := h37 (p', m') α' _ hthin' (fun k => f k)
        (fun k => (hf k).toIsOnlySolution) 𝒞 h
      exact ⟨k, c, k.2.1, k.2.2, by rw [hk, hcurrent, himage]⟩ }⟩

end EmbeddedContact
