/-
Singular discs crossing a surface, pushed to one side by filling innermost circles.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Regular.PairArcs
import Canon.Other.Proofs.Lemmas.Manifold.Surface.PlanarCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Curves.FlatZero
import Canon.Other.Proofs.Lemmas.Analysis.MorseSard
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# Filling innermost circles of a singular disc

A disc is mapped to a space with two parts `A` and `B` and a wall `S` in both, so that finitely
many circles of the disc go to the wall and between them the sides alternate.  If every loop near
those circles that bounds a singular disc in one part bounds one in the wall, the circles are
filled in from the innermost ones, and the rim bounds a singular disc in the part it lies in.

For a continuous function on the disc, positive on the rim, a nearby regular level of a smooth
approximation provides such circles.

## Main results

* `WaldhausenSphere.isFlatZero_of_fderiv_ne_zero`
* `WaldhausenSphere.exists_disc_of_fillable`
-/

open Set Metric Filter Topology Function Canon
open scoped ContDiff

noncomputable section

namespace WaldhausenSphere

variable {X : Type*} [TopologicalSpace X]

/-- Loops in `W` bounding singular discs in `A` bound singular discs in `S`. -/
def Fillable (A S W : Set X) : Prop :=
  ∀ F : ℂ → X, ContinuousOn F (closedBall 0 1) → MapsTo F (closedBall 0 1) A →
    MapsTo F (sphere 0 1) W →
      ∃ F', ContinuousOn F' (closedBall 0 1) ∧ MapsTo F' (closedBall 0 1) S ∧
        EqOn F' F (sphere 0 1)

/-- The loops of a smaller set are fillable if those of a larger one are. -/
theorem Fillable.anti {A S W W' : Set X} (h : Fillable A S W) (hW : W' ⊆ W) : Fillable A S W' :=
  fun F hF hFA hFW => h F hF hFA (hFW.mono_right hW)

/-- A smooth function of the plane has flat zeros if its derivative vanishes at none of them. -/
theorem isFlatZero_of_fderiv_ne_zero {q : ℂ → ℝ} (hq : ContDiff ℝ ∞ q)
    (hd : ∀ z, q z = 0 → fderiv ℝ q z ≠ 0) : IsFlatZero q := fun z hz => by
  obtain ⟨L, hL⟩ : ∃ L : ℂ →L[ℝ] ℝ, ∀ v, L v = 0 → fderiv ℝ q z v = 0 → v = 0 := by
    have hexp : ∀ v : ℂ, fderiv ℝ q z v =
        v.re * fderiv ℝ q z 1 + v.im * fderiv ℝ q z Complex.I := fun v => by
      conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by simp]
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    by_cases h1 : fderiv ℝ q z 1 = 0
    · have h2 : fderiv ℝ q z Complex.I ≠ 0 := fun h2 =>
        hd z hz (ContinuousLinearMap.ext fun v => by simp [hexp v, h1, h2])
      refine ⟨Complex.reCLM, fun v hv hv' => Complex.ext (by simpa using hv) ?_⟩
      rw [hexp, h1, mul_zero, zero_add, mul_eq_zero, or_iff_left h2] at hv'
      simpa using hv'
    · refine ⟨Complex.imCLM, fun v hv hv' => Complex.ext ?_ (by simpa using hv)⟩
      simp only [Complex.imCLM_apply] at hv
      rw [hexp, hv, zero_mul, add_zero, mul_eq_zero, or_iff_left h1] at hv'
      simpa using hv'
  set Φ : ℂ → ℂ := fun w => Complex.equivRealProdCLM.symm (L w, q w)
  set B : ℂ →L[ℝ] ℂ :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).comp (L.prod (fderiv ℝ q z))
  have hB : Injective B := (injective_iff_map_eq_zero _).2 fun v hv => by
    have hv' : (L v, fderiv ℝ q z v) = (0 : ℝ × ℝ) :=
      Complex.equivRealProdCLM.symm.injective (by simpa [B] using hv)
    exact hL v (congrArg Prod.fst hv') (congrArg Prod.snd hv')
  let e : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofInjectiveEndo B.toLinearMap hB).toContinuousLinearEquiv
  have hs : HasStrictFDerivAt Φ (e : ℂ →L[ℝ] ℂ) z := by
    have he : (e : ℂ →L[ℝ] ℂ) = B := by
      ext v
      rfl
    rw [he]
    exact Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasStrictFDerivAt.comp z
      (L.hasStrictFDerivAt.prodMk (hq.contDiffAt.hasStrictFDerivAt (by simp)))
  refine ⟨hs.toOpenPartialHomeomorph Φ, hs.mem_toOpenPartialHomeomorph_source, fun y _ => ?_⟩
  simp [Φ]

/-- A loop of the plane as a map defined on the whole plane. -/
private def circleExtend (γ : C(Circle, ℂ)) (z : ℂ) : ℂ :=
  if hz : ‖z‖ = 1 then γ ⟨z, mem_sphere_zero_iff_norm.2 hz⟩ else γ 1

/-- The extension of a loop agrees with it on the circle. -/
private theorem circleExtend_coe (γ : C(Circle, ℂ)) (u : Circle) :
    circleExtend γ u = γ u := by
  rw [circleExtend, dif_pos (Circle.norm_coe u)]
  rfl

/-- The extension maps the unit circle onto the range of the loop. -/
private theorem image_circleExtend (γ : C(Circle, ℂ)) :
    circleExtend γ '' sphere 0 1 = range γ := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [circleExtend, dif_pos (mem_sphere_zero_iff_norm.1 hz)]
    exact mem_range_self _
  · rintro ⟨u, rfl⟩
    exact ⟨u, mem_sphere_zero_iff_norm.2 (Circle.norm_coe u), circleExtend_coe γ u⟩

/-- The extension of a loop is continuous on the unit circle. -/
private theorem continuousOn_circleExtend (γ : C(Circle, ℂ)) :
    ContinuousOn (circleExtend γ) (sphere 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let ι : sphere (0 : ℂ) 1 → Circle := fun z => ⟨z, z.2⟩
  refine (γ.continuous.comp (show Continuous ι from
    continuous_subtype_val.subtype_mk fun z => z.2)).congr fun z => ?_
  rw [domRestrict_apply, circleExtend, dif_pos (mem_sphere_zero_iff_norm.1 z.2)]
  rfl

/-- The extension of an injective loop is injective on the unit circle. -/
private theorem injOn_circleExtend {γ : C(Circle, ℂ)} (hγ : Injective γ) :
    InjOn (circleExtend γ) (sphere 0 1) := fun a ha b hb h => by
  rw [circleExtend, dif_pos (mem_sphere_zero_iff_norm.1 ha), circleExtend,
    dif_pos (mem_sphere_zero_iff_norm.1 hb)] at h
  exact congrArg (fun u : Circle => (u : ℂ)) (hγ h)

/-- A disc map sends the open disc onto the image of the closed one less that of the rim. -/
private theorem image_closedBall_diff {p : ℂ → ℂ} (hp : IsDiscMap p) :
    p '' closedBall 0 1 \ p '' sphere 0 1 = p '' ball 0 1 := by
  rw [← hp.injOn.image_sdiff_subset sphere_subset_closedBall, closedBall_sdiff_sphere]

/-- A connected set that avoids the rim of a disc map and meets its inside lies inside. -/
private theorem subset_ball_or_compl {p : ℂ → ℂ} (hp : IsDiscMap p) {K : Set ℂ}
    (hK : IsPreconnected K) (hKp : Disjoint K (p '' sphere 0 1))
    (hne : (K ∩ p '' ball 0 1).Nonempty) : K ⊆ p '' ball 0 1 :=
  hK.subset_left_of_subset_union (hp.isOpen_image_ball hasPlaneCharts_plane)
    hp.isCompact_image.isClosed.isOpen_compl
    (disjoint_left.2 fun _ hy hy' => hy' (image_mono ball_subset_closedBall hy))
    (fun y hy => (em (y ∈ p '' closedBall 0 1)).imp
      (fun h => (image_closedBall_diff hp).subset ⟨h, disjoint_left.1 hKp hy⟩) id) hne

/-- Among finitely many disjoint circles in the open disc one bounds a disc there free of all. -/
private theorem exists_innermost {F : Set (Set ℂ)} (hfin : F.Finite) (hne : F.Nonempty)
    (hcirc : ∀ Q ∈ F, ∃ γ : C(Circle, ℂ), Injective γ ∧ range γ = Q)
    (hball : ∀ Q ∈ F, Q ⊆ ball 0 1) (hd : F.PairwiseDisjoint id) :
    ∃ Q ∈ F, ∃ p : ℂ → ℂ, IsDiscMap p ∧ p '' sphere 0 1 = Q ∧
      p '' closedBall 0 1 ⊆ ball 0 1 ∧ ∀ Q' ∈ F, Disjoint Q' (p '' ball 0 1) := by
  classical
  let met : (ℂ → ℂ) → Set (Set ℂ) := fun p => {Q | Q ∈ F ∧ ¬ Disjoint Q (p '' ball 0 1)}
  let P : ℕ → Prop := fun n => ∃ Q ∈ F, ∃ p : ℂ → ℂ, IsDiscMap p ∧ p '' sphere 0 1 = Q ∧
    p '' closedBall 0 1 ⊆ ball 0 1 ∧ (met p).ncard = n
  have hex : ∃ n, P n := by
    obtain ⟨Q, hQ⟩ := hne
    obtain ⟨γ, hγ, rfl⟩ := hcirc Q hQ
    have hid : IsDiscMap (fun z : ℂ => z) := ⟨continuousOn_id, injOn_id _⟩
    obtain ⟨p, hp, hps, hpb⟩ := hid.exists_isDiscMap_of_mapsTo_ball
      (continuousOn_circleExtend γ) (injOn_circleExtend hγ) fun z hz => by
        rw [image_id']
        exact hball _ hQ (image_circleExtend γ ▸ mem_image_of_mem _ hz)
    exact ⟨_, _, hQ, p, hp, hps.trans (image_circleExtend γ), by rwa [image_id'] at hpb, rfl⟩
  obtain ⟨Q, hQ, p, hp, hps, hpb, hn⟩ := Nat.find_spec hex
  refine ⟨Q, hQ, p, hp, hps, hpb, fun Q' hQ' => by_contra fun hmeet => ?_⟩
  have hne' : Q' ≠ Q := by
    rintro rfl
    refine hmeet (disjoint_left.2 fun y hy hy' => ?_)
    rw [← hps] at hy
    exact ((image_closedBall_diff hp).symm.subset hy').2 hy
  have hdisj : Disjoint Q' (p '' sphere 0 1) := hps ▸ hd hQ' hQ hne'
  obtain ⟨γ, hγ, rfl⟩ := hcirc Q' hQ'
  have hsub : range γ ⊆ p '' ball 0 1 := subset_ball_or_compl hp
    (isPreconnected_range γ.continuous) hdisj (not_disjoint_iff_nonempty_inter.1 hmeet)
  obtain ⟨p', hp', hps', hpb'⟩ := hp.exists_isDiscMap_of_mapsTo_ball
    (continuousOn_circleExtend γ) (injOn_circleExtend hγ) fun z hz =>
      hsub (image_circleExtend γ ▸ mem_image_of_mem _ hz)
  have hlt : (met p').ncard < (met p).ncard := by
    refine ncard_lt_ncard (ssubset_iff_of_subset ?_ |>.2 ⟨range γ, ⟨hQ', hmeet⟩, fun h => ?_⟩)
      (hfin.subset fun _ h => h.1)
    · exact fun R hR => ⟨hR.1, fun h => hR.2 (h.mono_right
        ((image_mono ball_subset_closedBall).trans hpb'))⟩
    · refine h.2 (disjoint_left.2 fun y hy hy' => ?_)
      rw [← image_circleExtend γ, ← hps'] at hy
      exact ((image_closedBall_diff hp').symm.subset hy').2 hy
  exact Nat.find_min hex (hn ▸ hlt) ⟨_, hQ', p', hp', hps'.trans (image_circleExtend γ),
    hpb'.trans ((image_mono ball_subset_closedBall).trans hpb), rfl⟩

variable {A B S W : Set X}

/-- A locally constant membership is constant on a connected set. -/
private theorem mem_iff_of_eventually {K P : Set ℂ} (hK : IsPreconnected K)
    (h : ∀ x ∈ K, ∀ᶠ y in 𝓝[K] x, (y ∈ P ↔ x ∈ P)) {x y : ℂ} (hx : x ∈ K) (hy : y ∈ K) :
    x ∈ P ↔ y ∈ P := by
  classical
  have hf : ContinuousOn (fun w => decide (w ∈ P)) K := fun w hw =>
    tendsto_const_nhds.congr' ((h w hw).mono fun v hv => (decide_eq_decide.2 hv).symm)
  exact decide_eq_decide.1 (hK.constant hf hx hy)

/-- The induction: circles `F` with alternating sides `P` and its complement are filled in. -/
private theorem exists_disc_of_pattern (hSA : S ⊆ A) (hSB : S ⊆ B) (hWS : W ⊆ S)
    (hA : Fillable A S W) (hB : Fillable B S W) (n : ℕ) :
    ∀ (g : ℂ → X) (F : Set (Set ℂ)) (P : Set ℂ), F.Finite → F.ncard = n →
      ContinuousOn g (closedBall 0 1) →
      (∀ Q ∈ F, ∃ γ : C(Circle, ℂ), Injective γ ∧ range γ = Q) →
      (∀ Q ∈ F, Q ⊆ ball 0 1) → F.PairwiseDisjoint id →
      (∀ x ∈ closedBall 0 1 \ ⋃₀ F, ∀ᶠ y in 𝓝[closedBall 0 1] x, (y ∈ P ↔ x ∈ P)) →
      (∀ x ∈ ⋃₀ F, ∀ V ∈ 𝓝 x, ∃ V', IsOpen V' ∧ x ∈ V' ∧ V' ⊆ V ∧
        IsPreconnected (V' ∩ (P \ ⋃₀ F)) ∧ IsPreconnected (V' ∩ (Pᶜ \ ⋃₀ F))) →
      sphere 0 1 ⊆ P → MapsTo g (closedBall 0 1 ∩ P) A → MapsTo g (closedBall 0 1 \ P) B →
      MapsTo g (⋃₀ F) W →
      ∃ G, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) A ∧
        EqOn G g (sphere 0 1) := by
  induction n with
  | zero =>
    intro g F P hfin hn hg _ _ _ hside _ hsph hgA _ _
    obtain rfl : F = ∅ := (ncard_eq_zero hfin).1 hn
    have hone : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
    exact ⟨g, hg, fun x hx => hgA ⟨hx, (mem_iff_of_eventually
      (convex_closedBall 0 1).isPreconnected (fun w hw => hside w ⟨hw, by simp⟩) hx
      (sphere_subset_closedBall hone)).2 (hsph hone)⟩, eqOn_refl _ _⟩
  | succ n ih =>
    intro g F P hfin hn hg hcirc hball hd hside htwo hsph hgA hgB hgW
    classical
    obtain ⟨Q, hQ, p, hp, rfl, hpb, hfree⟩ :=
      exists_innermost hfin (nonempty_of_ncard_ne_zero (by omega)) hcirc hball hd
    set Δ := p '' closedBall 0 1
    set O := p '' ball 0 1
    have hΔD : Δ ⊆ closedBall 0 1 := hpb.trans ball_subset_closedBall
    have hOo : IsOpen O := hp.isOpen_image_ball hasPlaneCharts_plane
    have hOC : ∀ y ∈ O, y ∉ ⋃₀ F := fun y hy ⟨R, hR, hyR⟩ =>
      disjoint_left.1 (hfree R hR) hyR hy
    have hΔO : ∀ y ∈ Δ, y ∈ O ∨ y ∈ p '' sphere 0 1 := fun y hy =>
      (em' (y ∈ p '' sphere 0 1)).imp (fun h => (image_closedBall_diff hp).subset ⟨hy, h⟩) id
    have hQΔ : p '' sphere 0 1 ⊆ Δ := image_mono sphere_subset_closedBall
    have hconst : ∀ y ∈ O, (y ∈ P ↔ p 0 ∈ P) := fun y hy =>
      mem_iff_of_eventually ((convex_ball (0 : ℂ) 1).isPreconnected.image p
          (hp.continuousOn.mono ball_subset_closedBall))
        (fun w hw => (hside w ⟨hΔD (image_mono ball_subset_closedBall hw), hOC w hw⟩).filter_mono
          (nhdsWithin_mono _ ((image_mono ball_subset_closedBall).trans hΔD)))
        hy (mem_image_of_mem p (mem_ball_self one_pos))
    -- the disc of the innermost circle lies in one part
    have hgp : ContinuousOn (g ∘ p) (closedBall 0 1) :=
      hg.comp hp.continuousOn fun z hz => hΔD (mem_image_of_mem p hz)
    have hgpW : MapsTo (g ∘ p) (sphere 0 1) W := fun z hz =>
      hgW ⟨_, hQ, mem_image_of_mem p hz⟩
    obtain ⟨F', hF', hF'S, hF'g⟩ : ∃ F', ContinuousOn F' (closedBall 0 1) ∧
        MapsTo F' (closedBall 0 1) S ∧ EqOn F' (g ∘ p) (sphere 0 1) := by
      have hcase : ∀ z ∈ closedBall (0 : ℂ) 1, z ∈ sphere (0 : ℂ) 1 ∨ z ∈ ball (0 : ℂ) 1 :=
        fun z hz => by
          rw [← mem_union, sphere_union_ball]
          exact hz
      by_cases hb : p 0 ∈ P
      · exact hA _ hgp (fun z hz => (hcase z hz).elim (fun h => hSA (hWS (hgpW h)))
          fun h => hgA ⟨hΔD (mem_image_of_mem p hz), (hconst _ (mem_image_of_mem p h)).2 hb⟩) hgpW
      · exact hB _ hgp (fun z hz => (hcase z hz).elim (fun h => hSB (hWS (hgpW h)))
          fun h => hgB ⟨hΔD (mem_image_of_mem p hz),
            fun h' => hb ((hconst _ (mem_image_of_mem p h)).1 h')⟩) hgpW
    let g' : ℂ → X := fun y => if y ∈ Δ then F' (invFunOn p (closedBall 0 1) y) else g y
    let P' : Set ℂ := {y | if y ∈ Δ then p 0 ∉ P else y ∈ P}
    have hinv : ∀ z ∈ closedBall (0 : ℂ) 1, invFunOn p (closedBall 0 1) (p z) = z :=
      fun z hz => hp.injOn.leftInvOn_invFunOn hz
    have hg'g : ∀ y ∉ O, g' y = g y := fun y hy => by
      by_cases hyΔ : y ∈ Δ
      · obtain ⟨z, hz, rfl⟩ := (hΔO y hyΔ).resolve_left hy
        simp only [g', if_pos hyΔ, hinv z (sphere_subset_closedBall hz)]
        exact hF'g hz
      · simp only [g', if_neg hyΔ]
    have hg' : ContinuousOn g' (closedBall 0 1) := by
      refine ((ContinuousOn.union_of_isClosed (f := g') (s := Δ) (t := closedBall 0 1 \ O)
        ?_ ?_ hp.isCompact_image.isClosed (isClosed_closedBall.sdiff hOo)).mono fun y hy => ?_)
      · refine (hF'.comp (continuousOn_invFunOn (isCompact_closedBall _ _) hp.continuousOn
          hp.injOn) fun y hy => invFunOn_mem hy).congr fun y hy => ?_
        exact if_pos hy
      · exact (hg.mono sdiff_subset).congr fun y hy => hg'g y hy.2
      · exact (em (y ∈ O)).imp (fun h => image_mono ball_subset_closedBall h) (fun h => ⟨hy, h⟩)
    set F₁ := F \ {p '' sphere 0 1}
    have hF₁ : ∀ y, y ∈ ⋃₀ F₁ → y ∈ ⋃₀ F ∧ y ∉ Δ := by
      rintro y ⟨R, ⟨hR, hRne⟩, hy⟩
      refine ⟨⟨R, hR, hy⟩, fun hyΔ => ?_⟩
      rcases hΔO y hyΔ with h | h
      exacts [hOC y h ⟨R, hR, hy⟩, disjoint_left.1 (hd hR hQ hRne) hy h]
    have hC : ∀ y, y ∈ ⋃₀ F → y ∉ Δ → y ∈ ⋃₀ F₁ := fun y ⟨R, hR, hy⟩ hyΔ =>
      ⟨R, ⟨hR, fun h => hyΔ (hQΔ ((mem_singleton_iff.1 h) ▸ hy))⟩, hy⟩
    have hΔc : IsClosed Δ := hp.isCompact_image.isClosed
    have hC₁ : IsClosed (⋃₀ F₁) := by
      rw [sUnion_eq_biUnion]
      refine (hfin.subset sdiff_subset).isClosed_biUnion fun R hR => ?_
      obtain ⟨γ, -, rfl⟩ := hcirc R hR.1
      exact (isCompact_range γ.continuous).isClosed
    -- just outside the filled disc lies the other side
    have hout : ∀ x ∈ p '' sphere 0 1,
        ∀ᶠ y in 𝓝 x, y ∈ Δ ∨ (y ∈ P ↔ p 0 ∉ P) := by
      intro x hx
      have hx₁ : x ∉ ⋃₀ F₁ := fun h => (hF₁ x h).2 (hQΔ hx)
      obtain ⟨V, hV, hxV, hVsub, hVP, hVN⟩ :=
        htwo x ⟨_, hQ, hx⟩ _ (hC₁.isOpen_compl.mem_nhds hx₁)
      obtain ⟨y₀, hy₀V, hy₀⟩ : (V ∩ O).Nonempty := by
        obtain ⟨z, hz, rfl⟩ := hx
        exact mem_closure_iff_nhds.1 (hp.mem_closure_image_ball
          (mem_sphere_zero_iff_norm.1 hz).le) V (hV.mem_nhds hxV)
      filter_upwards [hV.mem_nhds hxV] with y hy
      refine or_iff_not_imp_left.2 fun hyΔ => ?_
      have hyC : y ∉ ⋃₀ F := fun h => hVsub hy (hC y h hyΔ)
      have hnot : ∀ P₀ : Set ℂ, IsPreconnected (V ∩ (P₀ \ ⋃₀ F)) → y₀ ∈ P₀ → y ∉ P₀ :=
        fun P₀ hP₀ h₀ h => hyΔ (image_mono ball_subset_closedBall (subset_ball_or_compl hp hP₀
          (disjoint_left.2 fun w hw hw' => hw.2.2 ⟨_, hQ, hw'⟩)
          ⟨y₀, ⟨hy₀V, h₀, hOC _ hy₀⟩, hy₀⟩ ⟨hy, h, hyC⟩))
      by_cases hb : p 0 ∈ P
      · simp only [hb, not_true_eq_false, iff_false]
        exact hnot P hVP ((hconst y₀ hy₀).2 hb)
      · simp only [hb, not_false_eq_true, iff_true]
        by_contra h
        exact hnot Pᶜ hVN (fun h' => hb ((hconst y₀ hy₀).1 h')) h
    refine (ih g' F₁ P' (hfin.subset sdiff_subset)
      (by rw [ncard_sdiff_singleton_of_mem hQ]; omega) hg' (fun R hR => hcirc R hR.1)
      (fun R hR => hball R hR.1) (hd.subset sdiff_subset) ?_ ?_ ?_ ?_ ?_ ?_).imp
      fun G hG => ⟨hG.1, hG.2.1, fun z hz => (hG.2.2 hz).trans (hg'g z fun h =>
        (mem_ball_zero_iff.1 (hpb (image_mono ball_subset_closedBall h))).ne
          (mem_sphere_zero_iff_norm.1 hz))⟩
    · rintro x ⟨hxD, hxC⟩
      by_cases hxΔ : x ∈ Δ
      · rcases hΔO x hxΔ with hxO | hxQ
        · filter_upwards [nhdsWithin_le_nhds (hOo.mem_nhds hxO)] with y hy
          have hyΔ : y ∈ Δ := image_mono ball_subset_closedBall hy
          simp [P', hxΔ, hyΔ]
        · filter_upwards [nhdsWithin_le_nhds (hout x hxQ)] with y hy
          by_cases hyΔ : y ∈ Δ
          · simp [P', hxΔ, hyΔ]
          · simp [P', hxΔ, hyΔ, hy.resolve_left hyΔ]
      · filter_upwards [hside x ⟨hxD, fun h => hxC (hC x h hxΔ)⟩,
          nhdsWithin_le_nhds (hΔc.isOpen_compl.mem_nhds hxΔ)] with y hy (hyΔ : y ∉ Δ)
        simp [P', hxΔ, hyΔ, hy]
    · intro x hx V hV
      obtain ⟨hxC, hxΔ⟩ := hF₁ x hx
      obtain ⟨V', hV', hxV', hsub, hP, hN⟩ :=
        htwo x hxC (V ∩ Δᶜ) (inter_mem hV (hΔc.isOpen_compl.mem_nhds hxΔ))
      have hiff : ∀ y ∈ V', (y ∈ P' ↔ y ∈ P) ∧ (y ∈ ⋃₀ F₁ ↔ y ∈ ⋃₀ F) := fun y hy => by
        have hyΔ : y ∉ Δ := (hsub hy).2
        exact ⟨by simp [P', hyΔ], fun h => (hF₁ y h).1, fun h => hC y h hyΔ⟩
      refine ⟨V', hV', hxV', fun y hy => (hsub hy).1, ?_, ?_⟩
      · convert hP using 1
        ext y
        exact and_congr_right fun hy => and_congr (hiff y hy).1 (not_congr (hiff y hy).2)
      · convert hN using 1
        ext y
        exact and_congr_right fun hy =>
          and_congr (not_congr (hiff y hy).1) (not_congr (hiff y hy).2)
    · intro z hz
      have hzΔ : z ∉ Δ := fun h => (mem_ball_zero_iff.1 (hpb h)).ne (mem_sphere_zero_iff_norm.1 hz)
      simpa [P', hzΔ] using hsph hz
    · rintro y ⟨hy, hyP⟩
      by_cases hyΔ : y ∈ Δ
      · simp only [g', if_pos hyΔ]
        exact hSA (hF'S (invFunOn_mem hyΔ))
      · simp only [g', if_neg hyΔ]
        exact hgA ⟨hy, by simpa [P', hyΔ] using hyP⟩
    · rintro y ⟨hy, hyP⟩
      by_cases hyΔ : y ∈ Δ
      · simp only [g', if_pos hyΔ]
        exact hSB (hF'S (invFunOn_mem hyΔ))
      · simp only [g', if_neg hyΔ]
        exact hgB ⟨hy, by simpa [P', hyΔ] using hyP⟩
    · intro y hy
      simp only [g', if_neg (hF₁ y hy).2]
      exact hgW (hF₁ y hy).1

/-- A singular disc whose function `f` is positive on the rim and which goes to `A` where `f` is
at least `-η`, to `B` where it is at most `η` and to `W` where both, has a rim that bounds in `A`
when the loops of `W` bounding in either part bound in the wall. -/
theorem exists_disc_of_fillable (hSA : S ⊆ A) (hSB : S ⊆ B) (hWS : W ⊆ S)
    (hA : Fillable A S W) (hB : Fillable B S W) {g : ℂ → X}
    (hg : ContinuousOn g (closedBall 0 1)) {f : ℂ → ℝ} (hf : ContinuousOn f (closedBall 0 1))
    {η : ℝ} (hη : 0 < η) (hrim : ∀ z ∈ sphere 0 1, η ≤ f z)
    (hgA : ∀ z ∈ closedBall 0 1, -η ≤ f z → g z ∈ A)
    (hgB : ∀ z ∈ closedBall 0 1, f z ≤ η → g z ∈ B)
    (hgW : ∀ z ∈ closedBall 0 1, |f z| ≤ η → g z ∈ W) :
    ∃ G, ContinuousOn G (closedBall 0 1) ∧ MapsTo G (closedBall 0 1) A ∧
      EqOn G g (sphere 0 1) := by
  -- the function on the whole plane, constant along rays outside the disc
  set π₀ : ℂ → ℂ := fun z => (max 1 ‖z‖)⁻¹ • z
  have hπ₀c : Continuous π₀ := ((continuous_const.max continuous_norm).inv₀
    fun z => (lt_max_of_lt_left one_pos).ne').smul continuous_id
  have hπ₀ : ∀ z, π₀ z ∈ closedBall (0 : ℂ) 1 := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      inv_mul_le_one₀ (by positivity)]
    exact le_max_right _ _
  have hπ₀id : ∀ z ∈ closedBall (0 : ℂ) 1, π₀ z = z := fun z hz => by
    simp [π₀, max_eq_left (mem_closedBall_zero_iff.1 hz)]
  have hπ₀out : ∀ z, 1 ≤ ‖z‖ → π₀ z ∈ sphere (0 : ℂ) 1 := fun z hz => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity),
      max_eq_right hz, inv_mul_cancel₀ (by linarith)]
  obtain ⟨f₁, hf₁, hclose, -⟩ := (hf.comp_continuous hπ₀c hπ₀).exists_contDiff_approx ⊤
    (ε := fun _ => η / 2) continuous_const fun _ => half_pos hη
  have hclose' : ∀ z, |f₁ z - f (π₀ z)| < η / 2 := fun z => hclose z
  obtain ⟨c, hc, hcreg⟩ : ∃ c ∈ Ioo (-(η / 2)) (η / 2),
      c ∉ f₁ '' {z | z ∈ (univ : Set ℂ) ∧ fderiv ℝ f₁ z = 0} := by
    by_contra! h
    have := MeasureTheory.measure_mono_null h
      (volume_image_critical_eq_zero isOpen_univ hf₁.contDiffOn)
    simp [Real.volume_Ioo] at this
    linarith
  set q : ℂ → ℝ := fun z => f₁ z - c
  have hqflat : IsFlatZero q := isFlatZero_of_fderiv_ne_zero (hf₁.sub contDiff_const)
    fun z hz hd => hcreg ⟨z, ⟨mem_univ _, by rwa [fderiv_sub_const] at hd⟩, sub_eq_zero.1 hz⟩
  have hqc : Continuous q := hf₁.continuous.sub continuous_const
  have hqout : ∀ z, 1 ≤ ‖z‖ → 0 < q z := fun z hz => by
    have := abs_lt.1 (hclose' z)
    have := hrim _ (hπ₀out z hz)
    show 0 < f₁ z - c
    linarith [hc.2]
  have hZball : q ⁻¹' {0} ⊆ ball 0 1 := fun z (hz : q z = 0) =>
    mem_ball_zero_iff.2 (not_le.1 fun h => (hqout z h).ne' hz)
  set Z := q ⁻¹' {0}
  have hZ : IsCompact Z := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
    (isClosed_singleton.preimage hqc) (hZball.trans ball_subset_closedBall)
  set F := connectedComponentIn Z '' Z
  have hFU : ⋃₀ F = Z := Subset.antisymm
    (sUnion_subset (by rintro _ ⟨x, -, rfl⟩; exact connectedComponentIn_subset Z x))
    fun x hx => ⟨_, ⟨x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have hnear : ∀ z ∈ closedBall (0 : ℂ) 1,
      f z < q z + η ∧ q z - η < f z := fun z hz => by
    have h1 := hclose' z
    rw [hπ₀id z hz, abs_lt] at h1
    show f z < f₁ z - c + η ∧ f₁ z - c - η < f z
    constructor <;> linarith [hc.1, hc.2]
  refine exists_disc_of_pattern hSA hSB hWS hA hB F.ncard g F {z | 0 < q z}
    (finite_image_connectedComponentIn hZ hqflat.hasArcs) rfl hg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact exists_circle_range_eq hZ hqflat.hasArcs hx
  · rintro _ ⟨x, -, rfl⟩
    exact (connectedComponentIn_subset Z x).trans hZball
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩ hne
    refine disjoint_left.2 fun w hwx hwy => hne ?_
    exact (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwy).symm
  · rw [hFU]
    rintro x ⟨-, hx⟩
    rcases lt_or_gt_of_ne (show q x ≠ 0 from hx) with h | h
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt hqc continuous_const).mem_nhds h)] with y (hy
      : q y < 0)
      exact iff_of_false (not_lt.2 hy.le) (not_lt.2 h.le)
    · filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const hqc).mem_nhds h)] with y (hy
      : 0 < q y)
      exact iff_of_true hy h
  · rw [hFU]
    intro x hx V hV
    obtain ⟨W', hW', hxW', hsub, hneg, hpos, -, -⟩ := hqflat.exists_sides hx hV
    refine ⟨W', hW', hxW', hsub, ?_, ?_⟩
    · convert hpos using 1
      ext y
      exact and_congr_right fun _ => ⟨fun h => h.1, fun h => ⟨h, fun h' => h.ne' h'⟩⟩
    · convert hneg using 1
      ext y
      exact and_congr_right fun _ =>
        ⟨fun h => lt_of_le_of_ne (not_lt.1 (show ¬ 0 < q y from h.1)) h.2,
          fun (h : q y < 0) => ⟨show ¬ 0 < q y from h.not_gt, fun h' => h.ne h'⟩⟩
  · exact fun z hz => hqout z (mem_sphere_zero_iff_norm.1 hz).ge
  · rintro z ⟨hz, (hq : 0 < q z)⟩
    exact hgA z hz (by linarith [(hnear z hz).2])
  · rintro z ⟨hz, hq⟩
    exact hgB z hz (by linarith [(hnear z hz).1, not_lt.1 (show ¬ 0 < q z from hq)])
  · rw [hFU]
    intro z (hz : q z = 0)
    have hzD := ball_subset_closedBall (hZball hz)
    exact hgW z hzD (abs_le.2 ⟨by linarith [(hnear z hzD).2], by linarith [(hnear z hzD).1]⟩)

end WaldhausenSphere
