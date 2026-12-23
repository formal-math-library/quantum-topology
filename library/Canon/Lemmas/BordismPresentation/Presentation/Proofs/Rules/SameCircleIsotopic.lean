/-
Embedded circles of a closed surface which are the same are isotopic.
-/
import Canon.Bridge.Proofs.Manifold.ClosedOriented
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.NonseparatingClass
import Canon.Lemmas.Surface.EndIsotopy
import Canon.Lemmas.Surface.LoopHomotopicCircle
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscRetreat
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscPositions
import Canon.Other.Proofs.Lemmas.Manifold.Surface.NullhomotopicCurve
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SmoothDisc

/-!
# Circles which are the same are isotopic

Two embedded circles of a closed oriented surface which are freely homotopic up to reversal are
carried onto each other by an isotopy.  If they are not null-homotopic this is the theorem of
Baer; if they are, each is the rim of a plane chart of the component in which both lie, and the
disc theorem carries the one chart onto the other.

## Main results

* `BordismPresentation.Surgery.isotopic_of_nullhomotopic`: null-homotopic circles of a connected
  surface are isotopic.
* `BordismPresentation.Surgery.isotopic_of_sameCircle`: the theorem.
-/

noncomputable section

open Set Function Metric Topology Surface
open scoped Manifold ContDiff unitInterval
open BordismPresentation.Nonseparating

namespace BordismPresentation.Surgery

section Disc

variable {X : Canon.ClosedOrientedManifold 2}

/-- A null-homotopic embedded circle of a connected surface is isotopic to the rim of the unit
disc of a positive plane chart. -/
theorem exists_plane_rim [ConnectedSpace X.carrier] {γ : C(Circle, X.carrier)} (hγ : IsEmbedding γ)
    (hn : γ.Nullhomotopic) :
    ∃ j : EuclideanSpace ℝ (Fin 2) → X.carrier, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ j ∧
      Injective j ∧ Canon.PreservesOrientationAt (Canon.standardOrientation 2) X.orientation j 0 ∧
      IsotopicWithCompactSupport (range γ) (j '' sphere 0 1) := by
  obtain ⟨x, F, hF, h0, -, h1⟩ :=
    exists_isotopy_image_eq_smooth isClosed_empty (isSimpleClosedCurve_range hγ) (disjoint_empty _)
  let e : C(Circle, (univ : Set X.carrier)) :=
    ⟨fun z => ⟨γ z, mem_univ _⟩, γ.continuous.subtype_mk _⟩
  obtain ⟨c, hc⟩ := hn
  obtain ⟨f, hf, -, hfz⟩ := Canon.Chartwise.exists_disc_of_nullhomotopic e
    ⟨⟨c, mem_univ _⟩, (ContinuousMap.Homotopic.refl
      (⟨fun y => ⟨y, mem_univ y⟩, continuous_id.subtype_mk _⟩ :
        C(X.carrier, (univ : Set X.carrier)))).comp hc⟩
  have hfs : ∀ z ∈ sphere (0 : ℂ) 1, ∃ u : Circle, (u : ℂ) = z := fun z hz =>
    ⟨⟨z, mem_sphere_zero_iff_norm.2 (mem_sphere_zero_iff_norm.1 hz)⟩, rfl⟩
  have hX : Canon.HasPlaneCharts X.carrier := fun y =>
    ⟨(chartAt (EuclideanSpace ℝ (Fin 2)) y).trans
      Complex.orthonormalBasisOneI.repr.symm.toHomeomorph.toOpenPartialHomeomorph, by simp⟩
  have hfr : F 1 ∘ f '' sphere 0 1 = x.range := by
    rw [image_comp, ← h1]
    congr 1
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨u, rfl⟩ := hfs z hz
      exact ⟨u, (hfz u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), hfz u⟩
  obtain ⟨G, hG, hGs⟩ := Canon.exists_isDiscMap_of_injOn_sphere hX (F := F 1 ∘ f)
    ((F 1).continuous.comp_continuousOn hf) fun a ha b hb hab => by
      obtain ⟨u, rfl⟩ := hfs a ha
      obtain ⟨v, rfl⟩ := hfs b hb
      rw [comp_apply, comp_apply, hfz, hfz] at hab
      exact congrArg Subtype.val (hγ.injective ((F 1).injective hab))
  obtain ⟨g, hg, hgs, hgd, -, hgS⟩ := x.exists_planeChart_of_isDiscMap hG (hGs.trans hfr)
  set L := Complex.orthonormalBasisOneI.repr with hL
  have hj : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (g ∘ L.symm) := fun v => by
    have hL' : IsLocalDiffeomorphAt (𝓡 2) 𝓘(ℝ, ℂ) ∞ L.symm v :=
      L.symm.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph v
    exact hL'.comp (g := g) (hg := (Canon.isLocalDiffeomorph_of_bijective_mfderiv hgs
      fun z => Canon.bijective_mfderiv_of_injective (hgd z)) _)
  have hrim : ∀ j : EuclideanSpace ℝ (Fin 2) → X.carrier, j '' sphere 0 1 = x.range →
      IsotopicWithCompactSupport (range γ) (j '' sphere 0 1) := fun j hj =>
    ⟨F, hF, h0, ⟨univ, isCompact_univ, fun t y hy => absurd (mem_univ y) hy⟩, h1.trans hj.symm⟩
  have hjS : g ∘ L.symm '' sphere 0 1 = x.range := by
    rw [image_comp, L.symm.image_sphere, map_zero]
    exact hgS
  by_cases ho : Canon.PreservesOrientationAt (Canon.standardOrientation 2) X.orientation
      (g ∘ L.symm) 0
  · exact ⟨_, hj, hg.injective.comp L.symm.injective, ho, hrim _ hjS⟩
  · refine ⟨_, fun v => ?_, (hg.injective.comp L.symm.injective).comp
      Canon.Cone.reflectPlane.injective, Canon.preservesOrientationAt_comp_reflectPlane (hj 0) ho,
      hrim _ ?_⟩
    · exact (Canon.Cone.reflectPlane.toDiffeomorph.isLocalDiffeomorph v).comp (g := g ∘ L.symm)
        (hg := hj _)
    · rw [image_comp, ← hjS]
      congr 1
      ext v
      have hn : ∀ w, ‖Canon.Cone.reflectPlane w‖ = ‖w‖ := fun w =>
        LinearIsometryEquiv.norm_map _ w
      simp only [mem_image, mem_sphere_zero_iff_norm]
      exact ⟨fun ⟨w, hw, e⟩ => e ▸ (hn w).trans hw, fun hv => ⟨Canon.Cone.reflectPlane.symm v,
        by rw [← hn, ContinuousLinearEquiv.apply_symm_apply, hv],
        ContinuousLinearEquiv.apply_symm_apply _ _⟩⟩

/-- Null-homotopic embedded circles of a connected surface are isotopic. -/
theorem isotopic_of_nullhomotopic [ConnectedSpace X.carrier] {γ δ : C(Circle, X.carrier)}
    (hγ : IsEmbedding γ) (hδ : IsEmbedding δ) (hγn : γ.Nullhomotopic) (hδn : δ.Nullhomotopic) :
    IsotopicWithCompactSupport (range γ) (range δ) := by
  obtain ⟨j, hj, hji, hjo, hγj⟩ := exists_plane_rim hγ hγn
  obtain ⟨k, hk, hki, hko, hδk⟩ := exists_plane_rim hδ hδn
  obtain ⟨h, hh, hgerm⟩ := Canon.exists_isCompactlyIsotopicToId_germs (n := 2) (F := X.carrier)
    (o := X.orientation) (p := Canon.euclideanOrientation 2) le_rfl (ι := Unit)
    (j := fun _ => j) (j' := fun _ => k) (fun _ => hj 0) (fun _ => hk 0) (fun _ => hjo)
    (fun _ => hko) (injective_of_subsingleton _) (injective_of_subsingleton _)
  obtain ⟨ε, hε, hεg⟩ := Metric.eventually_nhds_iff_ball.1 (hgerm ())
  have hd : ∀ a : EuclideanSpace ℝ (Fin 2) → X.carrier,
      Pairwise (Disjoint on fun _ : Unit => range a) :=
    fun a i i' hne => absurd (Subsingleton.elim i i') hne
  obtain ⟨H, hH, hHe⟩ := Canon.exists_isIsotopicToIdIn_shrink (fun _ : Unit => hj) (fun _ => hji)
    (hd j) (half_pos hε) 1
  obtain ⟨H', hH', hHe'⟩ := Canon.exists_isIsotopicToIdIn_shrink (fun _ : Unit => hk) (fun _ => hki)
    (hd k) (half_pos hε) 1
  obtain ⟨P, hP, hPl, -⟩ := hH'.exists_inverse
  have hall := (hP.comp (hh.isIsotopicToIdIn_univ.comp hH)).isCompactlyIsotopicToId
  obtain ⟨Φ, hΦ, -, hΦ0, hΦ1, K, hK, hfix⟩ := hall
  refine hγj.trans (.trans ?_ hδk.symm)
  refine ⟨fun t => (Φ t).toHomeomorph,
    hΦ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    Homeomorph.ext fun y => by simpa using hΦ0 y, ⟨K, hK, fun t => hfix t⟩, ?_⟩
  have key : ∀ v ∈ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, (Φ (1 : ℝ)) (j v) = k v := by
    intro v hv
    have hv' : v ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := sphere_subset_closedBall hv
    rw [hΦ1, comp_apply, comp_apply, hHe () v hv', ← hPl (k v), hHe' () v hv']
    refine congrArg P (hεg _ ?_)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (half_pos hε).le,
      mem_sphere_zero_iff_norm.1 hv]
    linarith
  show (Φ (1 : ℝ)) '' (j '' sphere 0 1) = _
  rw [image_image]
  exact image_congr key

end Disc

variable {X : BordismB.ClosedOrientedManifold 2}

/-- **Embedded circles which are the same are isotopic.** -/
theorem isotopic_of_sameCircle {γ δ : C(Circle, X.carrier)} (hγ : IsEmbedding γ)
    (hδ : IsEmbedding δ) (h : SameCircle γ δ) :
    IsotopicWithCompactSupport (range γ) (range δ) := by
  by_cases hn : γ.Nullhomotopic
  · -- both lie in one component
    have : LocallyConnectedSpace X.carrier :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) X.carrier
    let U : TopologicalSpace.Opens X.toOther.carrier :=
      ⟨connectedComponent (γ 1), isOpen_connectedComponent⟩
    have hUc : IsClosed (U : Set X.toOther.carrier) := isClosed_connectedComponent
    have : ConnectedSpace (X.toOther.part U hUc).carrier :=
      Subtype.connectedSpace isConnected_connectedComponent
    obtain ⟨c, hc⟩ := hn
    have hδn : δ.Homotopic (ContinuousMap.const Circle c) := by
      rcases h with h | h
      · exact h.symm.trans hc
      · rw [← comp_inv_comp_inv δ]
        exact (h.symm.trans hc).comp
          (ContinuousMap.Homotopic.refl (Homeomorph.inv Circle : C(Circle, Circle)))
    -- a map homotopic to a constant stays in the component of the constant
    have hmem : ∀ {τ : C(Circle, X.carrier)}, τ.Homotopic (ContinuousMap.const Circle c) →
        ∀ u, τ u ∈ connectedComponent c := fun {τ} ⟨H⟩ u =>
      (isPreconnected_range (H.continuous.comp (continuous_id.prodMk continuous_const) :
        Continuous fun t : I => H (t, u))).subset_connectedComponent ⟨1, by simp⟩ ⟨0, by simp⟩
    have hcU : connectedComponent c = connectedComponent (γ 1) :=
      connectedComponent_eq (hmem hc 1)
    have key : ∀ {τ : C(Circle, X.carrier)}, IsEmbedding τ →
        τ.Homotopic (ContinuousMap.const Circle c) →
        ∃ τ' : C(Circle, (X.toOther.part U hUc).carrier), IsEmbedding τ' ∧ τ'.Nullhomotopic ∧
          Subtype.val '' range τ' = range τ := by
      intro τ hτ hτc
      have hin : ∀ u, τ u ∈ U := fun u => hcU.le (hmem hτc u)
      refine ⟨⟨fun u => ⟨τ u, hin u⟩, τ.continuous.subtype_mk _⟩,
        hτ.codRestrict _ hin, ?_, by rw [← range_comp]; rfl⟩
      obtain ⟨H⟩ := hτc
      have hH : ∀ p, H p ∈ U := fun p => hcU.le
        ((isPreconnected_range (H.continuous.comp (continuous_id.prodMk continuous_const) :
          Continuous fun t : I => H (t, p.2))).subset_connectedComponent ⟨1, by simp⟩ ⟨p.1, rfl⟩)
      exact ⟨⟨c, hcU.le mem_connectedComponent⟩, ⟨{
        toFun := fun p => ⟨H p, hH p⟩
        continuous_toFun := H.continuous.subtype_mk _
        map_zero_left := fun u => Subtype.ext (H.apply_zero u)
        map_one_left := fun u => Subtype.ext (H.apply_one u) }⟩⟩
    obtain ⟨γ', hγ', hγn, hγr⟩ := key hγ hc
    obtain ⟨δ', hδ', hδn', hδr⟩ := key hδ hδn
    rw [← hγr, ← hδr]
    exact (isotopic_of_nullhomotopic hγ' hδ' hγn hδn').image_of_isOpenEmbedding
      U.isOpen.isOpenEmbedding_subtypeVal
  · obtain ⟨x, -, hx, -, hγx⟩ := exists_smooth_homotopic hγ
    obtain ⟨y, -, hy, -, hδy⟩ := exists_smooth_homotopic hδ
    have hγδ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        LoopHomotopic (fun t => γ (Circle.exp (2 * Real.pi * t)))
          fun t => δ (Circle.exp (2 * Real.pi * (ε * t))) := by
      rcases h with h | h
      · exact ⟨1, .inl rfl, LoopHomotopic.of_homotopic h (fun _ => rfl) fun t => by simp⟩
      · refine ⟨-1, .inr rfl, LoopHomotopic.of_homotopic h (fun _ => rfl) fun t => ?_⟩
        simp [Circle.exp_neg]
    have hxn : ∀ z, ¬ LoopHomotopic x.toFun fun _ => z := fun z hz => by
      obtain ⟨ε, hε, hh⟩ := hγx
      exact hn ⟨z, (hh.trans (hz.comp_mul hε)).homotopic (fun _ => rfl) fun _ => rfl⟩
    obtain ⟨f, hf, him⟩ :=
      Canon.exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
      X.orientation.toOther (x := fun _ : Fin 1 => x) (y := fun _ => y)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hxn)
      (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ =>
        exists_sign_loopHomotopic_trans (exists_sign_loopHomotopic_symm hγx)
          (exists_sign_loopHomotopic_trans hγδ hδy)
    have e := Canon.SimpleClosedCurve.curveClass_eq_of_image hf
      (by simpa [iUnion_const] using him)
    rw [← hx, ← hy] at e
    exact CurveClass.mk_eq_mk_iff.1 e

end BordismPresentation.Surgery
