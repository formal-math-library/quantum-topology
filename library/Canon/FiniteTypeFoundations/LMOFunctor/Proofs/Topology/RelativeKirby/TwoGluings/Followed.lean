/-
Tangles beside a surgery link whose exterior map is the identity near the outside of the box.
-/
import Canon.FiniteTypeFoundations.LMOFunctor.Proofs.Topology.RelativeKirby.MainLemma
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs

/-!
# A tangle beside a surgery of the sphere on itself

Let a surgery of the sphere onto itself be the identity near the outside of the box and let `u`
carry a tangle off the link where the exterior map takes it back. Pushing a point of the box to
infinity off the link makes this a configuration, so the image of the tangle and the link form a
tangle related to the given one by the moves.

## Main results

* `FiniteTypeFoundations.RelativeKirby.exists_normalForm_eqvGen`
-/

open Set Filter Topology Function
open Canon (SphereThree SpatialFramedLink toSphereThree ofSphereThree IsOrientationPreserving
  ManifoldOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace FiniteTypeFoundations.RelativeKirby

/-- Three-space. -/
private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {a m : ℕ}

/-- Read through the identity of the sphere space is the coordinates. -/
theorem readBox_refl :
    readBox (Diffeomorph.refl (𝓡 3) SphereThree ∞) = ⇑spaceEquiv.symm :=
  funext fun x => congrArg spaceEquiv.symm (Canon.ofSphereThree_toSphereThree x)

/-- A smooth map that is injective with invertible differentials on an open set carries a
diffeomorphism fixed outside a compact part of the set to a diffeomorphism. -/
theorem exists_conjugate {F : SphereThree → SphereThree} {Z : Set SphereThree} (hZ : IsClosed Z)
    (hF : ∀ q ∉ Z, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F q) (hi : InjOn F Zᶜ)
    (A : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree) {K : Set SphereThree} (hK : IsCompact K)
    (hKZ : Disjoint K Z) (hfix : ∀ q ∉ K, A q = q) :
    ∃ H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree, ∀ q ∉ Z, A q ∉ Z ∧ F (A q) = H (F q) := by
  classical
  have : Nonempty SphereThree := ⟨SphereThree.northPole⟩
  have hfix' : ∀ q ∉ K, A.symm q = q := fun q hq =>
    (congrArg A.symm (hfix q hq)).symm.trans (A.symm_apply_apply q)
  let ext (B : SphereThree → SphereThree) (y : SphereThree) : SphereThree :=
    if y ∈ F '' Zᶜ then F (B (invFunOn F Zᶜ y)) else y
  have hval : ∀ B, ∀ q ∉ Z, ext B (F q) = F (B q) := fun B q hq => by
    simp only [ext, if_pos (mem_image_of_mem F (show q ∈ Zᶜ from hq)),
      hi.leftInvOn_invFunOn (show q ∈ Zᶜ from hq)]
  have hkeep : ∀ B : SphereThree → SphereThree, Injective B → (∀ q ∉ K, B q = q) →
      ∀ q ∉ Z, B q ∉ Z := fun B hB hBf q hq hm => by
    have e : B (B q) = B q := hBf _ fun hc => disjoint_left.1 hKZ hc hm
    exact hq (hB e ▸ hm)
  have hinv : ∀ B C : SphereThree → SphereThree, (∀ q, C (B q) = q) → Injective B →
      (∀ q ∉ K, B q = q) → ∀ y, ext C (ext B y) = y := fun B C e hB hBf y => by
    by_cases hy : y ∈ F '' Zᶜ
    · obtain ⟨q, hq, rfl⟩ := hy
      rw [hval B q hq, hval C _ (hkeep B hB hBf q hq), e]
    · simp only [ext, if_neg hy]
  have hopen : IsOpen Zᶜ := hZ.isOpen_compl
  have hsmF : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F Zᶜ := fun q hq =>
    (hF q hq).contMDiffAt.contMDiffWithinAt
  have hloc : ∀ q ∉ Z, map F (𝓝 q) = 𝓝 (F q) ∧
      ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFunOn F Zᶜ) (F q) := fun q hq => by
    have hb := Canon.bijective_differential (hF q hq) (by simp)
    exact Canon.map_nhds_and_contMDiffAt_invFunOn (I := 𝓡 3) (J := 𝓡 3) hopen hsmF hi hq hb
  have hsm : ∀ B : SphereThree → SphereThree, ContMDiff (𝓡 3) (𝓡 3) ∞ B → Injective B →
      (∀ q ∉ K, B q = q) → ContMDiff (𝓡 3) (𝓡 3) ∞ (ext B) := fun B hB hBi hBf y => by
    by_cases hy : y ∈ F '' Zᶜ
    · obtain ⟨q, hq, rfl⟩ := hy
      obtain ⟨h1, h2⟩ := hloc q hq
      have h3 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun y => F (B (invFunOn F Zᶜ y))) (F q) := by
        refine ContMDiffAt.comp (F q) ?_ (hB.contMDiffAt.comp _ h2)
        simp only [hi.leftInvOn_invFunOn (show q ∈ Zᶜ from hq)]
        exact (hF _ (hkeep B hBi hBf q hq)).contMDiffAt
      refine h3.congr_of_eventuallyEq ?_
      filter_upwards [h1 ▸ image_mem_map (hopen.mem_nhds hq)] with z hz
      exact if_pos hz
    · have hKF : IsClosed (F '' K) := (hK.image_of_continuousOn
        (hsmF.continuousOn.mono fun q hq => disjoint_left.1 hKZ hq)).isClosed
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [hKF.isOpen_compl.mem_nhds fun ⟨q, hq, e⟩ =>
        hy ⟨q, disjoint_left.1 hKZ hq, e⟩] with z hz
      by_cases hzF : z ∈ F '' Zᶜ
      · obtain ⟨q, hq, rfl⟩ := hzF
        rw [id, hval B q hq, hBf q fun hc => hz (mem_image_of_mem F hc)]
      · exact if_neg hzF
  let H : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree :=
    { toFun := ext A
      invFun := ext A.symm
      left_inv := hinv A A.symm A.symm_apply_apply A.injective hfix
      right_inv := hinv A.symm A A.apply_symm_apply A.symm.injective hfix'
      contMDiff_toFun := hsm A A.contMDiff A.injective hfix
      contMDiff_invFun := hsm A.symm A.symm.contMDiff A.symm.injective hfix' }
  exact ⟨H, fun q hq => ⟨hkeep A A.injective hfix q hq, (hval A q hq).symm⟩⟩

/-- A vertical line through the top face of a box, not in the plane of the ends. -/
private def column (w z : ℝ) : ℝ × ℝ × ℝ := (w / 2, 1 / 2, z)

/-- The column runs to infinity. -/
private theorem tendsto_column (w : ℝ) :
    Tendsto (fun z => boxSphere (column w z)) atTop (𝓝 SphereThree.northPole) := by
  refine Canon.tendsto_toSphereThree_cocompact.comp (tendsto_cocompact_of_tendsto_dist_comp_atTop
    (spaceEquiv (column w 0)) ?_)
  refine tendsto_atTop_mono' _ (eventually_ge_atTop 0 |>.mono fun z hz => ?_) tendsto_id
  have h := PiLp.norm_apply_le (spaceEquiv (column w z) - spaceEquiv (column w 0)) (2 : Fin 3)
  show z ≤ dist _ _
  rw [dist_eq_norm]
  refine le_trans ?_ h
  simp [spaceEquiv_apply, column, TangleB.toSpace, abs_of_nonneg hz]

/-- **Beside a surgery of the sphere on itself that is the identity near the outside of the box,
a tangle carried off the link and the link form a tangle related to it by the moves.** -/
theorem exists_normalForm_eqvGen {P : FramedTangleB a m} {L : SpatialFramedLink}
    {ψ : SphereThree → SphereThree} {u : ℝ × ℝ × ℝ → E}
    (g : L.IsGluedBy (ManifoldOrientation.sphere 3) ψ)
    (hext : ∀ᶠ q in 𝓝ˢ (boxExterior P.width P.height), q ∉ L.toLink.sphereImage ∧ ψ q = q)
    (hu : ∀ᶠ p in 𝓝ˢ P.carrier, ContDiffAt ℝ ∞ u p ∧ u p ∉ L.toLink.image ∧
      ψ (toSphereThree (u p)) = boxSphere p) :
    ∃ S : FramedTangleB a (m + L.numComponents),
      IsNormalForm P L (Diffeomorph.refl (𝓡 3) SphereThree ∞) u S ∧
      Relation.EqvGen TangleMove ⟨_, S⟩ ⟨m, P⟩ := by
  obtain ⟨_, _, -, gl⟩ := id g
  set w := P.width
  set h := P.height
  -- a point of the box below the top face, off the tangle and below none of the link
  set Y : Set E := u '' P.carrier ∪ L.toLink.image
  have hYc : IsCompact Y := ((TangleB.isCompact_carrier P.toTangleB).image_of_continuousOn
    fun p hp => (hu.self_of_nhdsSet p hp).1.continuousAt.continuousWithinAt).union
      L.toLink.isCompact_image
  have hbox : ∀ p : ℝ × ℝ × ℝ, p ∉ TangleB.openBox w h → boxSphere p ∈ boxExterior w h :=
    fun p hp ⟨q, hq, e⟩ => hp ((boxSphere_spec q).1 e ▸ hq)
  have hLbox : ∀ z, h ≤ z → spaceEquiv (column w z) ∉ L.toLink.image := fun z hz hm =>
    (hext.self_of_nhdsSet _ (hbox _ fun hb => (hb.2.2.2.2.2.trans_le hz).false)).1
      (mem_image_of_mem _ hm)
  have htop : spaceEquiv (column w h) ∉ Y := by
    rintro (⟨p, hp, e⟩ | hm)
    · obtain ⟨-, -, h1⟩ := hu.self_of_nhdsSet p hp
      have h2 : boxSphere (column w h) = boxSphere p := by
        rw [← h1, e]
        exact (hext.self_of_nhdsSet _ (hbox _ fun hb => hb.2.2.2.2.2.false)).2.symm
      obtain rfl := (boxSphere_spec p).1 h2
      rcases hp with hp | hp
      · obtain ⟨i, t, ht, he⟩ := mem_iUnion.1 hp
        rcases ht.1.eq_or_lt with rfl | ht0
        · have := (P.arc_zero_mem i).2.2.1
          rw [he] at this
          norm_num [column] at this
        · rcases ht.2.eq_or_lt with rfl | ht1
          · have := (P.arc_one_mem i).2.2.1
            rw [he] at this
            norm_num [column] at this
          · have := (P.arc_mem_openBox i t ⟨ht0, ht1⟩).2.2.2.2.2
            rw [he] at this
            exact this.false
      · obtain ⟨j, t, he⟩ := mem_iUnion.1 hp
        have := (P.circle_mem_openBox j t).2.2.2.2.2
        rw [he] at this
        exact this.false
    · exact hLbox h le_rfl hm
  have hcol : Continuous fun z => spaceEquiv (column w z) :=
    spaceEquiv.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hcol.continuousAt.eventually_mem (hYc.isClosed.isOpen_compl.mem_nhds htop) (x := h))
  obtain ⟨z₀, hz₀, hz₀h, hz₀δ⟩ : ∃ z₀, 0 < z₀ ∧ z₀ < h ∧ h - δ < z₀ :=
    ⟨max (h / 2) (h - δ / 2), lt_max_of_lt_left (half_pos P.height_pos),
      max_lt (half_lt_self P.height_pos) (by linarith),
      (show h - δ < h - δ / 2 by linarith).trans_le (le_max_right _ _)⟩
  set b := column w z₀
  have hb : b ∈ TangleB.openBox w h :=
    ⟨half_pos P.width_pos, half_lt_self P.width_pos, by norm_num [b, column],
      by norm_num [b, column], hz₀, hz₀h⟩
  have hoff : ∀ z, z₀ ≤ z → spaceEquiv (column w z) ∉ L.toLink.image := fun z hz hm => by
    rcases lt_or_ge z h with hzh | hzh
    · exact hball (show dist z h < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        (.inr hm)
    · exact hLbox z hzh hm
  have hbY : spaceEquiv b ∉ Y :=
    hball (show dist z₀ h < δ by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  -- push that point to infinity off the link
  have hopen : IsOpen L.toLink.sphereImageᶜ := L.toLink.isClosed_sphereImage.isOpen_compl
  have : LocallyConnectedSpace SphereThree :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  set W := connectedComponentIn L.toLink.sphereImageᶜ SphereThree.northPole
  have hNW : SphereThree.northPole ∈ L.toLink.sphereImageᶜ := northPole_notMem_sphereImage
  have hWL : ∀ q ∈ W, q ∉ L.toLink.sphereImage := fun q hq => connectedComponentIn_subset _ _ hq
  have hbW : boxSphere b ∈ W := by
    set R := (fun z => boxSphere (column w z)) '' Ici z₀
    have hR : IsPreconnected (insert SphereThree.northPole R) :=
      (isPreconnected_Ici.image _
        ((boxSphere_spec 0).2.2.1.comp (spaceEquiv.symm.continuous.comp hcol |>.congr fun z => by
          simp)).continuousOn).subset_closure (subset_insert _ _)
        (insert_subset (mem_closure_of_tendsto (tendsto_column w)
          (eventually_ge_atTop z₀ |>.mono fun z hz => mem_image_of_mem _ hz)) subset_closure)
    exact hR.subset_connectedComponentIn (mem_insert _ _)
      (insert_subset hNW (image_subset_iff.2 fun z hz hm =>
        hoff z hz (toSphereThree_mem_sphereImage.1 hm)))
      (mem_insert_of_mem _ ⟨z₀, self_mem_Ici, rfl⟩)
  obtain ⟨f, hf, hfb⟩ := Canon.exists_isIsotopicToIdIn_apply_eq (n := 3) hopen.connectedComponentIn
    isPreconnected_connectedComponentIn hbW (mem_connectedComponentIn hNW)
  have hfo : IsOrientationPreserving (ManifoldOrientation.sphere 3)
      (ManifoldOrientation.sphere 3) f := hf.isCompactlyIsotopicToId.isOrientationPreserving
  have hfev : ∀ q ∈ L.toLink.sphereImage, ∀ᶠ y in 𝓝 q, f y = y := fun q hq =>
    hf.eventually_eq_self fun hW => hWL q hW hq
  obtain ⟨Φ, -, -, -, hΦ, K, hK, hKW, hΦK⟩ := hf
  set A := Φ 1
  obtain rfl : ⇑A = f := hΦ
  obtain ⟨H, hH⟩ := exists_conjugate L.toLink.isClosed_sphereImage gl.exterior_localDiffeomorph
    gl.exterior_injective A hK (disjoint_left.2 fun q hq => hWL q (hKW hq)) (hΦK 1)
  have hub : ∀ p ∈ P.carrier, A (toSphereThree (u p)) ≠ SphereThree.northPole := fun p hp e => by
    rw [← hfb] at e
    exact hbY (.inl ⟨p, hp, Canon.toSphereThree_injective (A.injective e)⟩)
  set u' : ℝ × ℝ × ℝ → E := fun p => ofSphereThree (A (toSphereThree (u p)))
  have hu' : ∀ᶠ p in 𝓝ˢ P.carrier, toSphereThree (u' p) = A (toSphereThree (u p)) ∧
      ContDiffAt ℝ ∞ u' p := by
    refine eventually_nhdsSet_iff_forall.2 fun p hp => ?_
    have h1 := eventually_nhdsSet_iff_forall.1 hu p hp
    filter_upwards [h1, ((A.contMDiff.continuous.comp Canon.continuous_toSphereThree).continuousAt
      |>.comp h1.self_of_nhds.1.continuousAt).eventually_mem
        (isOpen_compl_singleton.mem_nhds (hub p hp))] with q hq hqN
    refine ⟨Canon.toSphereThree_ofSphereThree hqN, contMDiffAt_iff_contDiffAt.1 ?_⟩
    exact (Canon.isLocalDiffeomorphAt_ofSphereThree hqN).1.contMDiffAt.comp q
      ((A.contMDiff.comp Canon.contMDiff_toSphereThree).contMDiffAt.comp q hq.1.contMDiffAt)
  have hc : IsConfiguration P L ψ H A u' := by
    refine ⟨hfo, fun q hq e => ?_, ?_, ?_⟩
    · rw [← hfb] at e
      exact hq ⟨b, hb, (A.injective e).symm⟩
    · filter_upwards [hext] with q hq
      exact ⟨(hH q hq.1).1, ((hH q hq.1).2).trans (by rw [hq.2])⟩
    · filter_upwards [hu, hu'] with p hp hp'
      have hpL : toSphereThree (u p) ∉ L.toLink.sphereImage := fun hm =>
        hp.2.1 (toSphereThree_mem_sphereImage.1 hm)
      refine ⟨hp'.2, fun hm => (hH _ hpL).1 ?_, ?_⟩
      · rw [← hp'.1]
        exact toSphereThree_mem_sphereImage.2 hm
      · rw [hp'.1, (hH _ hpL).2, hp.2.2]
  obtain ⟨S, hS⟩ := hc.exists_isNormalForm g
  refine ⟨S, ?_, hc.eqvGen_tangleMove g hS⟩
  obtain ⟨hw, hh, harc, hcirc, hlink⟩ := hS
  have hP : ∀ p ∈ P.carrier,
      readBox A ∘ u' =ᶠ[𝓝 p] readBox (Diffeomorph.refl (𝓡 3) SphereThree ∞) ∘ u := fun p hp => by
    filter_upwards [eventually_nhdsSet_iff_forall.1 hu' p hp] with q hq
    simp only [comp_apply, readBox_refl]
    refine readBox_of_eq ?_
    rw [hq.1, boxSphere, ContinuousLinearEquiv.apply_symm_apply]
  have hLr : ∀ x ∈ L.toLink.image,
      readBox A =ᶠ[𝓝 x] readBox (Diffeomorph.refl (𝓡 3) SphereThree ∞) := fun x hx => by
    filter_upwards [Canon.continuous_toSphereThree.continuousAt.eventually
      (hfev _ (mem_image_of_mem _ hx))] with y hy
    rw [readBox_refl]
    refine readBox_of_eq ?_
    rw [boxSphere, ContinuousLinearEquiv.apply_symm_apply, hy]
  refine ⟨hw, hh, fun i t ht => ?_, fun j t => ?_, fun j t => ?_⟩
  · have e := hP (P.arc i t) (.inl (mem_iUnion.2 ⟨i, t, ht, rfl⟩))
    exact ⟨(harc i t ht).1.trans e.self_of_nhds, (harc i t ht).2.trans (by rw [e.fderiv_eq])⟩
  · have e := hP (P.circle j t) (.inr (mem_iUnion.2 ⟨j, t, rfl⟩))
    exact ⟨(hcirc j t).1.trans e.self_of_nhds, (hcirc j t).2.trans (by rw [e.fderiv_eq])⟩
  · have e := hLr (L.curve j t) (mem_iUnion.2 ⟨j, t, rfl⟩)
    exact ⟨(hlink j t).1.trans e.self_of_nhds, (hlink j t).2.trans (by rw [e.fderiv_eq])⟩

end FiniteTypeFoundations.RelativeKirby

end
