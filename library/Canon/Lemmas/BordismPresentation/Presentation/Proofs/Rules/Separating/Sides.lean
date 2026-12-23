/-
The two sides of a separating curve, neither of which is a disc.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.TwistAction
import Canon.Bridge.Proofs.Surface.DiscOfLoop
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Component
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Lemmas.Surface.LoopHomotopicCircle
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.Classification
import Canon.Other.Proofs.Lemmas.TQFT.StandardSurface.HomTwoCard
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain

/-!
# The sides of a separating curve

The side of the curve below a new point is open and connected, the two sides fill the complement,
and if both capped sides have positive genus the curve is not null-homotopic: it would bound an
embedded disc, whose inside would be one of the sides, and that side capped would be simply
connected.

## Main definitions

* `BordismPresentation.Separating.sideSet C p`: the part of the surface below the component of `p`.

## Main results

* `BordismPresentation.Separating.fromPath_bandEdge_ne_one`,
  `BordismPresentation.Separating.not_loopHomotopic_const`: the curve is essential.
-/

noncomputable section

open Set Function Filter Metric Canon
open scoped Topology ContDiff Manifold unitInterval
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (fromPath)
open Surface (LoopHomotopic)

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier}
  (C : γ.CutAndCap) (p : C.surface.carrier)

/-- The part of the surface less the curve below the component of a point. -/
def sideSet : Set S.carrier :=
  γ.rangeᶜ ∩ C.toFun ⁻¹' connectedComponent p

variable {C p}

/-- A part below a component is open. -/
theorem isOpen_sideSet : IsOpen (sideSet C p) :=
  C.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage γ.isCompact_range.isClosed.isOpen_compl
    (component C p).isOpen

/-- The parts below the components of two separated points are disjoint. -/
theorem disjoint_sideSet {q : C.surface.carrier} (h : q ∉ connectedComponent p) :
    Disjoint (sideSet C p) (sideSet C q) :=
  Set.disjoint_left.2 fun x hx hx' => h (by
    rw [connectedComponent_eq hx.2, ← connectedComponent_eq hx'.2]
    exact mem_connectedComponent)

/-- The two parts fill the complement of the curve. -/
theorem sideSet_union [ConnectedSpace S.carrier] :
    sideSet C (C.disc₁ 0) ∪ sideSet C (C.disc₂ 0) = γ.rangeᶜ :=
  subset_antisymm (union_subset inter_subset_left inter_subset_left) fun x hx =>
    (mem_connectedComponent_centre (C.toFun x)).imp (fun h => ⟨hx, h⟩) fun h => ⟨hx, h⟩

/-- The positive side of the band is below the first new point. -/
theorem band_mem_sideSet_pos {q : ℝ × ℝ} (hq : 0 < q.2) :
    C.band q ∈ sideSet C (C.disc₁ 0) := by
  refine ⟨C.isAnnularBand_band.image_prod_subset_compl C.band_core (S := Ioi 0) (by simp)
    ⟨q, ⟨trivial, hq⟩, rfl⟩, ?_⟩
  rw [mem_preimage, C.toFun_band_pos q hq]
  exact (isPreconnected_range C.isLocalDiffeomorph_disc₁.contMDiff.continuous
    ).subset_connectedComponent ⟨0, rfl⟩ ⟨_, rfl⟩

/-- The negative side of the band is below the second new point. -/
theorem band_mem_sideSet_neg {q : ℝ × ℝ} (hq : q.2 < 0) :
    C.band q ∈ sideSet C (C.disc₂ 0) := by
  refine ⟨C.isAnnularBand_band.image_prod_subset_compl C.band_core (S := Iio 0) (by simp)
    ⟨q, ⟨trivial, hq⟩, rfl⟩, ?_⟩
  rw [mem_preimage, C.toFun_band_neg q hq]
  exact (isPreconnected_range C.isLocalDiffeomorph_disc₂.contMDiff.continuous
    ).subset_connectedComponent ⟨0, rfl⟩ ⟨_, rfl⟩

/-- The only new point in the component is not met by the old surface. -/
theorem toFun_ne {x : S.carrier} (hx : x ∉ γ.range) (hpc : p ∈ C.centres) : C.toFun x ≠ p :=
  fun h => C.mapsTo_toFun hx (h ▸ hpc)

/-- A point of the component other than the new point comes from the old surface. -/
theorem incl_notMem_centres (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {z : (side C p).carrier} (hz : z ≠ sidePoint C p) : incl C p z ∉ C.centres :=
  fun h => hz (injective_incl (hp _ h z.2))

/-- Coming back from a component less its point. -/
theorem invFun_incl_mem_sideSet (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {z : (side C p).carrier} (hz : z ≠ sidePoint C p) :
    C.invFun (incl C p z) ∈ sideSet C p := by
  have h := incl_notMem_centres hp hz
  refine ⟨C.mapsTo_invFun h, ?_⟩
  rw [mem_preimage, C.rightInvOn h]
  exact z.2

/-- The side without its point is connected, hence so is the part below it. -/
theorem isConnected_sideSet (hpc : p ∈ C.centres)
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p) : IsConnected (sideSet C p) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have : PathConnectedSpace (side C p).carrier := pathConnectedSpace_iff_connectedSpace.2
    inferInstance
  have hc := (isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := (side C p).carrier)))
    (finite_singleton (sidePoint C p))
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)).1.isConnected
  convert hc.image (C.invFun ∘ incl C p) (C.contMDiffOn_invFun.continuousOn.comp
    (incl C p).continuous.continuousOn fun z hz => incl_notMem_centres hp hz) using 1
  refine subset_antisymm (fun x hx => ⟨⟨C.toFun x, hx.2⟩,
    fun h => toFun_ne hx.1 hpc (congrArg Subtype.val (mem_singleton_iff.1 h)),
    C.leftInvOn hx.1⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact invFun_incl_mem_sideSet hp hz

/-- A part below a component which is the inside of an embedded disc gives a capped side without
homomorphisms to `ℤ/2` but one. -/
theorem homTwoCard_side_eq_one (hpc : p ∈ C.centres)
    (hp : ∀ z ∈ C.centres, z ∈ connectedComponent p → z = p)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : Topology.IsEmbedding f)
    (hA : sideSet C p ⊆ f '' {z | ‖(z : ℂ)‖ < 1})
    (hA' : f '' {z | ‖(z : ℂ)‖ < 1} ⊆ sideSet C p) :
    homTwoCard (side C p).carrier = 1 := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) (side C p).carrier
  have : PathConnectedSpace (side C p).carrier := pathConnectedSpace_iff_connectedSpace.2
    inferInstance
  obtain ⟨hpath, hsurj⟩ := isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := (side C p).carrier)))
    (finite_singleton (sidePoint C p))
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)
  obtain ⟨x, hx⟩ := hpath.nonempty
  let X : Set (side C p).carrier := {sidePoint C p}ᶜ
  have : Subsingleton (FundamentalGroup X ⟨x, hx⟩) := by
    -- the side less its point is a copy of the open disc
    let D : Set ℂ := ball 0 1
    let h : C(D, X) := ⟨fun z => ⟨⟨C.toFun (f ⟨z, ball_subset_closedBall z.2⟩),
        (hA' ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩).2⟩, fun hc =>
          toFun_ne (hA' ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩).1 hpc (congrArg Subtype.val hc)⟩, by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact C.contMDiffOn_toFun.continuousOn.comp_continuous
        (hf.continuous.comp (continuous_subtype_val.subtype_mk _))
        fun z => (hA' ⟨_, mem_ball_zero_iff.1 z.2, rfl⟩).1⟩
    have hback : ∀ z : X, C.invFun (incl C p z) ∈ sideSet C p := fun z =>
      invFun_incl_mem_sideSet hp z.2
    choose w hw hfw using fun z => hA (hback z)
    have hwc : Continuous w := by
      rw [hf.continuous_iff, show f ∘ w = fun z : X => C.invFun (incl C p z) from funext hfw]
      exact C.contMDiffOn_invFun.continuousOn.comp_continuous
        ((incl C p).continuous.comp continuous_subtype_val) fun z => incl_notMem_centres hp z.2
    let k : C(X, D) := ⟨fun z => ⟨w z, mem_ball_zero_iff.2 (hw z)⟩,
      (continuous_subtype_val.comp hwc).subtype_mk _⟩
    have hhk : ∀ z, h (k z) = z := fun z => Subtype.ext <| Subtype.ext <| by
      show C.toFun (f (w z)) = _
      rw [hfw z]
      exact C.rightInvOn (incl_notMem_centres hp z.2)
    have hD : SimplyConnectedSpace D :=
      have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
      SimplyConnectedSpace.ofContractible D
    refine ⟨fun u v => ?_⟩
    induction u using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction v using Path.Homotopic.Quotient.ind with | mk b => ?_
    refine Path.Homotopic.Quotient.eq.2 ?_
    have h' := (SimplyConnectedSpace.paths_homotopic (a.map k.continuous)
      (b.map k.continuous)).map h
    exact Path.Homotopic.of_forall_eq (fun t => (hhk (a t)).symm) (fun t => (hhk (b t)).symm) h'
  have : Subsingleton (FundamentalGroup (side C p).carrier x) :=
    (hsurj ⟨x, hx⟩).subsingleton
  rw [homTwoCard_eq x]
  exact Nat.card_eq_one_iff_unique.2 ⟨⟨fun u v => MonoidHom.ext fun c => by
    rw [Subsingleton.elim c 1, map_one, map_one]⟩, ⟨1⟩⟩

/-- An injective continuous map of an open set of the plane to a surface has open image. -/
theorem isOpen_image_of_injOn {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {U : Set ℂ} (hU : IsOpen U) {g : ℂ → M}
    (hg : ContinuousOn g U) (hinj : InjOn g U) : IsOpen (g '' U) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨z, hz, rfl⟩
  let c := chartAt (EuclideanSpace ℝ (Fin 2)) (g z)
  let e := (Complex.orthonormalBasisOneI.repr : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
  let W : Set ℂ := U ∩ g ⁻¹' c.source
  have hW : IsOpen W := hg.isOpen_inter_preimage hU c.open_source
  have hWc : ContinuousOn (c ∘ g ∘ e.symm) (e '' W) := by
    refine c.continuousOn.comp (hg.comp e.symm.continuous.continuousOn ?_) ?_
    · rintro _ ⟨w, hw, rfl⟩
      simpa using hw.1
    · rintro _ ⟨w, hw, rfl⟩
      simpa using hw.2
  have hWi : InjOn (c ∘ g ∘ e.symm) (e '' W) := by
    rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ h
    simp only [comp_apply, LinearIsometryEquiv.symm_apply_apply] at h
    exact congrArg e (hinj hw.1 hw'.1 (c.injOn hw.2 hw'.2 h))
  have himg := isOpen_image_of_continuousOn_injOn (e.toHomeomorph.isOpenMap _ hW) hWc hWi
  rw [← image_comp, show (c ∘ g ∘ e.symm) ∘ ⇑e.toHomeomorph = c ∘ g from funext fun w => by simp]
    at himg
  have hsub : g '' W ⊆ c.source := image_subset_iff.2 inter_subset_right
  have : IsOpen (g '' W) := (c.isOpen_image_iff_of_subset_source hsub).1 (by rwa [← image_comp])
  exact mem_of_superset (this.mem_nhds ⟨z, ⟨hz, mem_chart_source _ _⟩, rfl⟩)
    (image_mono inter_subset_left)

/-- A curve with two capped sides of positive genus, read on the circle, is not null-homotopic. -/
theorem not_nullhomotopic [ConnectedSpace S.carrier]
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (h₁ : homTwoCard (side C (C.disc₁ 0)).carrier ≠ 1)
    (h₂ : homTwoCard (side C (C.disc₂ 0)).carrier ≠ 1) {R : C(Circle, S.carrier)}
    (hR : ∀ t : ℝ, R (Circle.exp (2 * Real.pi * t)) = γ t) : ¬ R.Nullhomotopic := by
  intro hnull
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) S.carrier
  have hRi : Injective R := by
    intro u v huv
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq u
    obtain ⟨t', rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq v
    rw [hR, hR] at huv
    obtain ⟨n, hn⟩ := γ.injective_mod _ _ huv
    exact Circle.exp_eq_exp.2 ⟨-n, by rw [hn]; push_cast; ring⟩
  obtain ⟨f, hf, hrim⟩ := Manifold3.boundsDisk_range_of_nullhomotopic
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := S.carrier))) hRi hnull
  have hrange : range R = γ.range := by
    refine subset_antisymm ?_ fun _ ⟨t, ht⟩ => ⟨_, (hR t).trans ht⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨t, rfl⟩ := FundamentalGroup.exists_unitInterval_exp_eq u
    exact ⟨t, (hR t).symm⟩
  rw [hrange] at hrim
  set O := f '' {z | ‖(z : ℂ)‖ < 1}
  have hOc : O ⊆ γ.rangeᶜ := by
    rintro _ ⟨z, hz, rfl⟩ h
    rw [← hrim] at h
    obtain ⟨z', hz', he⟩ := h
    obtain rfl := hf.injective he
    exact (hz : ‖(z' : ℂ)‖ < 1).ne hz'
  classical
  let g : ℂ → S.carrier := fun z => if h : z ∈ closedBall (0 : ℂ) 1 then f ⟨z, h⟩ else f
    ⟨0, by simp⟩
  have hgf : ∀ z : closedBall (0 : ℂ) 1, g z = f z := fun z => dif_pos z.2
  have hO : O = g '' ball 0 1 := subset_antisymm
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨z, mem_ball_zero_iff.2 hz, hgf z⟩)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨⟨z, ball_subset_closedBall hz⟩, mem_ball_zero_iff.1 hz,
      (hgf ⟨z, ball_subset_closedBall hz⟩).symm⟩)
  have hgc : ContinuousOn g (ball 0 1) := by
    refine ContinuousOn.mono ?_ (ball_subset_closedBall (x := (0 : ℂ)) (ε := 1))
    rw [continuousOn_iff_continuous_domRestrict]
    exact hf.continuous.congr fun z => (hgf z).symm
  have hOo : IsOpen O := hO ▸ isOpen_image_of_injOn isOpen_ball hgc fun z hz w hw h => by
    rw [hgf ⟨z, ball_subset_closedBall hz⟩, hgf ⟨w, ball_subset_closedBall hw⟩] at h
    exact congrArg Subtype.val (hf.injective h)
  have hOp : IsPreconnected O := hO ▸ isPreconnected_ball.image g hgc
  have hcl : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
  have hrf : range f ∩ γ.rangeᶜ = O := by
    refine subset_antisymm ?_ fun y hy => ⟨image_subset_range _ _ hy, hOc hy⟩
    rintro _ ⟨⟨z, rfl⟩, hz⟩
    refine ⟨z, lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) fun h => hz ?_, rfl⟩
    rw [← hrim]
    exact ⟨z, h, rfl⟩
  have hp₁ : ∀ z ∈ C.centres, z ∈ connectedComponent (C.disc₁ 0) → z = C.disc₁ 0 := by
    rintro z (rfl | rfl) hz
    exacts [rfl, absurd hz hsep]
  have hp₂ : ∀ z ∈ C.centres, z ∈ connectedComponent (C.disc₂ 0) → z = C.disc₂ 0 := by
    rintro z (rfl | rfl) hz
    · exact absurd ((connectedComponent_eq hz).symm ▸ mem_connectedComponent) hsep
    · rfl
  -- the side which the inside meets is the inside
  have key : ∀ {P Q : Set S.carrier}, IsOpen P → IsOpen Q → Disjoint P Q → P ∪ Q = γ.rangeᶜ →
      IsConnected P → (O ∩ P).Nonempty → P = O := by
    intro P Q hP hQ hPQ hcov hPc hne
    have hOP : O ⊆ P := hOp.subset_left_of_subset_union hP hQ hPQ (hcov.symm ▸ hOc) hne
    refine subset_antisymm ?_ hOP
    obtain ⟨y, hy⟩ := hne
    refine hPc.isPreconnected.subset_left_of_subset_union hOo hcl.isOpen_compl
      (disjoint_compl_right.mono_left (hrf ▸ inter_subset_left)) (fun w hw => ?_) ⟨y, hy.2, hy.1⟩
    by_cases h : w ∈ range f
    · exact .inl (hrf ▸ ⟨h, (hcov ▸ .inl hw : w ∈ γ.rangeᶜ)⟩)
    · exact .inr h
  have hO₀ : f ⟨0, by simp⟩ ∈ O := ⟨_, by simp, rfl⟩
  have hd := disjoint_sideSet hsep
  rcases (sideSet_union (C := C)).symm ▸ hOc hO₀ with h | h
  · have hPO := key isOpen_sideSet isOpen_sideSet hd sideSet_union
      (isConnected_sideSet (.inl rfl) hp₁) ⟨_, hO₀, h⟩
    exact h₁ (homTwoCard_side_eq_one (.inl rfl) hp₁ hf hPO.subset hPO.symm.subset)
  · have hPO := key isOpen_sideSet isOpen_sideSet hd.symm
      ((union_comm _ _).trans sideSet_union) (isConnected_sideSet (.inr rfl) hp₂) ⟨_, hO₀, h⟩
    exact h₂ (homTwoCard_side_eq_one (.inr rfl) hp₂ hf hPO.subset hPO.symm.subset)


/-- The curve read on the circle. -/
theorem exists_circleMap :
    ∃ R : C(Circle, S.carrier), ∀ t : ℝ, R (Circle.exp (2 * Real.pi * t)) = γ t := by
  let R : C(Circle, S.carrier) :=
    ⟨γ.periodic.lift ∘ (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm,
      (continuous_coinduced_dom.2 γ.contMDiff_toFun.continuous :
        Continuous (γ.periodic.lift : AddCircle (1 : ℝ) → S.carrier)).comp
          (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm.continuous⟩
  refine ⟨R, fun t => ?_⟩
  have h : AddCircle.homeomorphCircle (one_ne_zero (α := ℝ)) (t : AddCircle (1 : ℝ)) =
      Circle.exp (2 * Real.pi * t) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  show γ.periodic.lift ((AddCircle.homeomorphCircle _).symm _) = γ t
  rw [← h, Homeomorph.symm_apply_apply]
  rfl

/-- A curve with two capped sides of positive genus gives a nontrivial loop. -/
theorem fromPath_bandEdge_ne_one [ConnectedSpace S.carrier]
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (h₁ : homTwoCard (side C (C.disc₁ 0)).carrier ≠ 1)
    (h₂ : homTwoCard (side C (C.disc₂ 0)).carrier ≠ 1) {b : ℝ × ℝ → S.carrier}
    (hb : IsAnnularBand (𝓡 2) b) (hcore : ∀ t, b (t, 0) = γ t) :
    fromPath (qmk (bandEdge hb 0)) ≠ 1 := by
  intro hone
  obtain ⟨R, hR⟩ := exists_circleMap (γ := γ)
  refine not_nullhomotopic hsep h₁ h₂ hR ?_
  rw [← FundamentalGroup.circleLoop_homotopic_refl_iff]
  have hh : (bandEdge hb 0).Homotopic (Path.refl _) :=
    Path.Homotopic.Quotient.eq.1 (hone.trans (Path.Homotopic.Quotient.mk_refl _).symm)
  exact Path.Homotopic.of_forall_eq
    (fun t => (hR t).trans (hcore t).symm) (fun _ => by
      show R 1 = b (0, 0)
      rw [hcore, ← hR 0, mul_zero, Circle.exp_zero]) hh

/-- A curve with two capped sides of positive genus is not freely homotopic to a constant. -/
theorem not_loopHomotopic_const [ConnectedSpace S.carrier]
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (h₁ : homTwoCard (side C (C.disc₁ 0)).carrier ≠ 1)
    (h₂ : homTwoCard (side C (C.disc₂ 0)).carrier ≠ 1) (z : S.carrier) :
    ¬ LoopHomotopic γ.toFun fun _ => z := fun h => by
  obtain ⟨R, hR⟩ := exists_circleMap (γ := γ)
  exact not_nullhomotopic hsep h₁ h₂ hR
    ⟨z, h.homotopic (c' := ContinuousMap.const Circle z) hR fun _ => rfl⟩

end BordismPresentation.Separating
