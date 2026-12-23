/-
A pair of pants bounded by smooth circles can be chosen smooth.
-/
import Canon.Lemmas.FloerAnalysis.INV.LeftInverse
import Canon.Lemmas.FloerAnalysis.MOV.PantsImage
import Canon.Lemmas.FloerAnalysis.MOV.PlanePantsOuter
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Surface.TypeGenus

/-!
# Smooth pairs of pants from topological ones

On a compact Riemann surface let an embedded disc with two holes have smoothly embedded circles
as boundary.  Cut along them and capped by discs, the surface has a sphere as the component of
the pants, with exactly one side of each circle on it.  A plane model of this sphere with the
three sides at `0`, `1` and infinity gives a smooth pair of pants with the same image of each
circle and inside the given one.

## Main results

* `FloerAnalysis.MOV.exists_smoothPants`.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerAnalysis.MOV

/-- A closed surface which is a sphere with punctures off a finite set is a sphere. -/
theorem isSurfaceOfType_zero_of_compl_finite {Y : Canon.ClosedOrientedManifold 2}
    {Z : Set Y.carrier} (hZ : Z.Finite) {p : ℕ} (h : Surface.IsOfType ↥Zᶜ 0 0 p) :
    Canon.IsSurfaceOfType 0 0 Y.carrier := by
  obtain ⟨D, P, hD, hdisj, hDP, -, ⟨e⟩⟩ := h
  have := isCompact_iff_compactSpace.1 (Surface.StandardModel.isCompact_carrier 0)
  obtain ⟨E⟩ := Surface.nonempty_homeomorph_of_homeomorph_compl_discs_of_homeomorph
    (M := Y.carrier) (S := ↥Zᶜ)
    (fun y => ⟨chartAt (EuclideanSpace ℝ (Fin 2)) y, mem_chart_source _ y⟩)
    (Surface.StandardModel.exists_chart 0) (fun j : Fin 0 => j.elim0) Z D
    (P : Set (Surface.standard 0)) (fun j => j.elim0) hD (fun i => i.elim0) hdisj hZ
    P.finite_toSet (fun j => j.elim0) hDP (Homeomorph.setCongr (by simp)) e
  have E' : Y.carrier ≃ₜ Surface.standard 0 := E
  refine Surface.IsOfType.isSurfaceOfType_other (T := Y) ⟨fun j => j.elim0, ∅, fun j => j.elim0,
    fun i => i.elim0, fun j => j.elim0, rfl, ⟨E'.trans ?_⟩⟩
  exact (Homeomorph.Set.univ _).symm.trans (Homeomorph.setCongr (by simp))

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace ℂ X]
  [IsManifold 𝓘(ℂ) ω X]

/-- **Smooth pants.**  An embedded disc with two holes whose circles go onto smoothly embedded
circles may be replaced by a smooth pair of pants, inside it and with the same circles. -/
theorem exists_smoothPants {g : ℕ} (hX : Surface.IsOfType X g 0 0)
    {P : C(Manifold3.discWithHoles 2, X)} (hP : IsEmbedding P) {c : Fin 3 → Circle → X}
    (hc : ∀ l, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c l))
    (h3 : P '' {z | ‖(z : ℂ)‖ = 3} = range (c 0))
    (h0 : P '' {z | ‖(z : ℂ)‖ = 1 / 4} = range (c 1))
    (h1 : P '' {z | ‖(z : ℂ) - 1‖ = 1 / 4} = range (c 2)) :
    ∃ (U : Set ℂ) (Q : ℂ → X), IsOpen U ∧ Manifold3.discWithHoles 2 ⊆ U ∧ InjOn Q U ∧
      ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ Q U ∧
      (∀ ζ ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Q ζ)) ∧
      Q '' sphere 0 3 = range (c 0) ∧ Q '' sphere 0 (1 / 4) = range (c 1) ∧
      Q '' sphere 1 (1 / 4) = range (c 2) ∧ Q '' Manifold3.discWithHoles 2 ⊆ range P := by
  classical
  -- the circles are disjoint
  have hdis : Pairwise fun i l => Disjoint (range (c i)) (range (c l)) := by
    have key : ∀ {A B : Set (Manifold3.discWithHoles 2)}, (∀ z ∈ A, z ∉ B) →
        Disjoint (P '' A) (P '' B) := fun h =>
      disjoint_image_of_injective hP.injective (disjoint_left.2 h)
    have h30 := h3 ▸ h0 ▸ key (A := {z | ‖(z : ℂ)‖ = 3}) (B := {z | ‖(z : ℂ)‖ = 1 / 4})
      fun z hz hz' => by simp only [mem_ofPred_eq] at hz hz'; linarith
    have h31 := h3 ▸ h1 ▸ key (A := {z | ‖(z : ℂ)‖ = 3}) (B := {z | ‖(z : ℂ) - 1‖ = 1 / 4})
      fun z hz hz' => by
        simp only [mem_ofPred_eq] at hz hz'
        linarith [norm_le_norm_add_norm_sub' (z : ℂ) 1, norm_one (α := ℂ)]
    have h01 := h0 ▸ h1 ▸ key (A := {z | ‖(z : ℂ)‖ = 1 / 4}) (B := {z | ‖(z : ℂ) - 1‖ = 1 / 4})
      fun z hz hz' => by
        simp only [mem_ofPred_eq] at hz hz'
        linarith [one_sub_norm_sub_one_le (z : ℂ)]
    intro i l hil
    fin_cases i <;> fin_cases l
    exacts [absurd rfl hil, h30, h31, h30.symm, absurd rfl hil, h01, h31.symm, h01.symm,
      absurd rfl hil]
  obtain ⟨T, D, -, -⟩ := exists_closedSurface_diffeomorph X hX
  obtain ⟨b, hb, hbd, hcore, hcompl⟩ := exists_bands D hc hdis
  obtain ⟨C⟩ := Canon.nonempty_bandCapping b hb hbd
  set Γ : Set X := ⋃ l, range (c l)
  set P₀ : Set X := interior (range P)
  obtain ⟨x₀, hx₀⟩ : P₀.Nonempty := by
    refine ⟨P ⟨2, mem_discWithHoles_two.2 (by norm_num)⟩, (image_interior_pants hP).subset
      (mem_image_of_mem _ ?_)⟩
    rw [mem_ofPred_eq, Manifold3.interior_discWithHoles]
    refine ⟨by norm_num, fun k hk => ?_⟩
    interval_cases k <;> norm_num
  have hfront : frontier (range P) = Γ := frontier_range_pants hP h3 h0 h1
  have hP₀Γ : P₀ ⊆ Γᶜ := fun y hy hy' => (hfront.symm.subset hy').2 hy
  have hΓP : Γ ⊆ range P := hfront ▸ isClosed_range_pants.frontier_subset
  have hcomp := connectedComponentIn_pants hP h3 h0 h1 hx₀
  have hmemW : ∀ {x : X}, x ∈ Γᶜ → D x ∈ Canon.coreCompl b := fun hx =>
    hcompl ▸ mem_image_of_mem D hx
  set fromX : X → C.surface.carrier := C.toFun ∘ D with hfromX
  set toX : C.surface.carrier → X := D.symm ∘ C.invFun with htoX
  set Z : Set C.surface.carrier := range fun k => C.disc k 0
  have hZ : Z.Finite := finite_range _
  have hfrom : ∀ x ∈ Γᶜ, toX (fromX x) = x := fun x hx => by
    simp [toX, fromX, C.leftInvOn (hmemW hx)]
  have hto : ∀ y ∈ Zᶜ, fromX (toX y) = y := fun y hy => by
    simp [toX, fromX, C.rightInvOn hy]
  have htoΓ : ∀ y ∈ Zᶜ, toX y ∈ Γᶜ := fun y hy => by
    have h := C.mapsTo_invFun hy
    rw [hcompl] at h
    obtain ⟨x, hx, e⟩ := h
    simpa [toX, ← e] using hx
  have hfromZ : ∀ x ∈ Γᶜ, fromX x ∈ Zᶜ := fun x hx => C.mapsTo_toFun (hmemW hx)
  have hfromc : ContinuousOn fromX Γᶜ := C.contMDiffOn_toFun.continuousOn.comp
    D.continuous.continuousOn fun x hx => hmemW hx
  have htoc : ContMDiffOn (𝓡 2) 𝓘(ℝ, ℂ) ∞ toX Zᶜ :=
    D.symm.contMDiff.comp_contMDiffOn C.contMDiffOn_invFun
  -- the component of the pants
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  let U : TopologicalSpace.Opens C.surface.carrier :=
    ⟨connectedComponent (fromX x₀), isOpen_connectedComponent⟩
  have : CompactSpace U := isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  let Y : Canon.ClosedOrientedManifold 2 :=
    { carrier := U, orientation := C.surface.orientation.restrict U }
  have : ConnectedSpace Y.carrier := Subtype.connectedSpace isConnected_connectedComponent
  have hmaps : MapsTo fromX P₀ (U : Set C.surface.carrier) := fun x hx =>
    ((isPreconnected_interior_pants hP).image fromX (hfromc.mono hP₀Γ)).subset_connectedComponent
      ⟨x₀, hx₀, rfl⟩ ⟨x, hx, rfl⟩
  have hback : toX '' ((U : Set C.surface.carrier) \ Z) ⊆ P₀ := by
    have hUc : IsPreconnected ((U : Set C.surface.carrier) \ Z) :=
      Manifold.isPreconnected_diff_finite (I := 𝓡 2)
        (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) U.2
        isPreconnected_connectedComponent (fun _ _ => BoundarylessManifold.isInteriorPoint) hZ
    have hsub : toX '' ((U : Set C.surface.carrier) \ Z) ⊆ Γᶜ := by
      rintro _ ⟨y, hy, rfl⟩
      exact htoΓ y hy.2
    refine ((hUc.image toX (htoc.continuousOn.mono fun y hy => hy.2)).subset_connectedComponentIn
      ⟨_, ⟨mem_connectedComponent, hfromZ _ (hP₀Γ hx₀)⟩, hfrom _ (hP₀Γ hx₀)⟩ hsub).trans
      hcomp.subset
  set ZY : Set Y.carrier := {y : Y.carrier | (y : C.surface.carrier) ∈ Z}
  have hY₀ : Canon.IsSurfaceOfType 0 0 Y.carrier := by
    let e : P₀ ≃ₜ ↥ZYᶜ :=
      { toFun := fun x => ⟨⟨fromX x, hmaps x.2⟩, hfromZ _ (hP₀Γ x.2)⟩
        invFun := fun y => ⟨toX (y.1 : Y.carrier), hback ⟨_, ⟨y.1.2, y.2⟩, rfl⟩⟩
        left_inv := fun x => Subtype.ext (hfrom _ (hP₀Γ x.2))
        right_inv := fun y => Subtype.ext (Subtype.ext (hto _ y.2))
        continuous_toFun := ((hfromc.comp_continuous continuous_subtype_val
          fun x => hP₀Γ x.2).subtype_mk _).subtype_mk _
        continuous_invFun := (htoc.continuousOn.comp_continuous
          (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2).subtype_mk _ }
    exact isSurfaceOfType_zero_of_compl_finite (hZ.preimage Subtype.val_injective.injOn)
      ((isOfType_interior_pants hP).of_homeomorph e)
  obtain ⟨ψ₀, dI, hψ₀, hψ₀i, hdI, hψ₀r, hψd⟩ := hY₀.exists_planeChart_inversion
  -- one side of each circle is on this sphere
  have hsideU : ∀ (l : Fin 3) (q : ℝ × ℝ) (a : Bool), 0 < Canon.coreSide a * q.2 →
      ((C.disc (l, a) 0 : C.surface.carrier) ∈ U ↔ D.symm (b l q) ∈ P₀) := fun l q a h => by
    have hq0 : q.2 ≠ 0 := right_ne_zero_of_mul h.ne'
    have hmem := Canon.apply_mem_coreCompl hb hbd l (q := q) hq0
    have hΓ : D.symm (b l q) ∈ Γᶜ := by
      rw [hcompl] at hmem
      obtain ⟨x, hx, e⟩ := hmem
      rwa [← e, D.symm_apply_apply]
    have hfx : fromX (D.symm (b l q)) = C.disc (l, a) (Canon.turnPolar (q.1, Canon.coreSide a * q.2)) := by
      simp only [hfromX, comp_apply, D.apply_symm_apply]
      exact C.toFun_band l a q h
    have hcon : C.disc (l, a) 0 ∈ connectedComponent (fromX (D.symm (b l q))) := by
      rw [hfx]
      exact (isPreconnected_range (C.isLocalDiffeomorph_disc (l, a)).contMDiff.continuous
        ).subset_connectedComponent ⟨_, rfl⟩ ⟨0, rfl⟩
    constructor
    · intro hU
      have hxU : fromX (D.symm (b l q)) ∈ connectedComponent (fromX x₀) := by
        rw [connectedComponent_eq hU, ← connectedComponent_eq hcon]
        exact mem_connectedComponent
      rw [← hfrom _ hΓ]
      exact hback ⟨_, ⟨hxU, hfromZ _ hΓ⟩, rfl⟩
    · intro hx
      show C.disc (l, a) 0 ∈ connectedComponent (fromX x₀)
      rw [connectedComponent_eq (hmaps hx)]
      exact hcon
  have hopen : ∀ l, IsOpenMap fun q => D.symm (b l q) := fun l =>
    D.toHomeomorph.symm.isOpenMap.comp (Manifold.isOpenMap_of_bijective_mfderiv
      ((hb l).contMDiff.of_le (by simp)) (hb l).bijective_mfderiv)
  have hside : ∀ l, ∃! a : Bool, C.disc (l, a) 0 ∈ U := by
    intro l
    have hex : ∃ a : Bool, C.disc (l, a) 0 ∈ U := by
      have ht : D.symm (b l (0, 0)) ∈ Γ := mem_iUnion.2 ⟨l, (hcore l).subset ⟨0, rfl⟩⟩
      obtain ⟨_, ⟨q, -, rfl⟩, hq⟩ := mem_closure_iff.1
        (range_pants_subset_closure_interior hP (hΓP ht)) _
        (hopen l univ isOpen_univ) ⟨(0, 0), mem_univ _, rfl⟩
      have hq0 : q.2 ≠ 0 := fun h0' => hP₀Γ hq (mem_iUnion.2
        ⟨l, (hcore l).subset ⟨q.1, congrArg (fun r => D.symm (b l (q.1, r))) h0'.symm⟩⟩)
      rcases hq0.lt_or_gt with h | h
      · exact ⟨false, (hsideU l q false (by simpa [Canon.coreSide] using h)).2 hq⟩
      · exact ⟨true, (hsideU l q true (by simpa [Canon.coreSide] using h)).2 hq⟩
    obtain ⟨a, ha⟩ := hex
    refine ⟨a, ha, fun a' ha' => by_contra fun hne => ?_⟩
    have hall : ∀ a : Bool, C.disc (l, a) 0 ∈ U := fun x => by
      cases a <;> cases a' <;> cases x <;> simp_all
    have hsub : range (fun q => D.symm (b l q)) ⊆ range P := by
      rintro _ ⟨q, rfl⟩
      rcases lt_trichotomy q.2 0 with h | h | h
      · exact interior_subset ((hsideU l q false (by simpa [Canon.coreSide] using h)).1 (hall _))
      · exact hΓP (mem_iUnion.2 ⟨l, (hcore l).subset
          ⟨q.1, congrArg (fun r => D.symm (b l (q.1, r))) h.symm⟩⟩)
      · exact interior_subset ((hsideU l q true (by simpa [Canon.coreSide] using h)).1 (hall _))
    have ho : IsOpen (range fun q => D.symm (b l q)) := by
      simpa using hopen l univ isOpen_univ
    exact hP₀Γ (interior_maximal hsub ho (mem_range_self ((0 : ℝ), (0 : ℝ))))
      (mem_iUnion.2 ⟨l, (hcore l).subset ⟨0, rfl⟩⟩)
  choose s hs hs' using hside
  -- germs at zero, one and infinity
  set L := Complex.orthonormalBasisOneI.repr with hL
  let pt : Fin 2 → ℂ := ![0, 1]
  let E : Option (Fin 2) ≃ Fin 3 := (finSuccEquiv 2).symm
  let S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (4 / 3 : ℝ) (by norm_num))
  let cm : Option (Fin 2) → EuclideanSpace ℝ (Fin 2) → Y.carrier := fun l =>
    match l with
    | some j => fun v => ψ₀ (L (pt j) + v)
    | none => fun v => dI (S v)
  have hcl : ∀ l, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (cm l) 0 := fun l => by
    cases l with
    | none => exact (S.toDiffeomorph.isLocalDiffeomorph 0).comp (g := dI) (hg := hdI _)
    | some j =>
      let A : EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
        { toEquiv := Equiv.addLeft (L (pt j))
          contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
          contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
      exact (A.isLocalDiffeomorph 0).comp (g := ψ₀) (hg := hψ₀ _)
  have hne : ∀ a, ψ₀ a ≠ dI 0 := fun a => hψ₀r.le (mem_range_self a)
  have hcinj : Injective fun l => cm l 0 := fun l l' h => by
    cases l <;> cases l' <;> simp [cm] at h ⊢
    · exact hne _ h.symm
    · exact hne _ h
    · rename_i j j'
      fin_cases j <;> fin_cases j' <;> first | rfl | simpa [pt] using L.injective (hψ₀i h)
  have hlift : ∀ l : Option (Fin 2), ∃ h : EuclideanSpace ℝ (Fin 2) → Y.carrier,
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 ∧
      Subtype.val ∘ h =ᶠ[𝓝 0] C.disc (E l, s (E l)) := fun l => by
    obtain ⟨h, ha, -, hb'⟩ := U.exists_isLocalDiffeomorphAt_lift
      (u := ⟨C.disc (E l, s (E l)) 0, hs (E l)⟩) (C.isLocalDiffeomorph_disc (E l, s (E l)) 0) rfl
    exact ⟨h, ha, hb'⟩
  choose cd hcd hcd' using hlift
  have hcd0 : ∀ l, ((cd l 0 : Y.carrier) : C.surface.carrier) = C.disc (E l, s (E l)) 0 :=
    fun l => (hcd' l).eq_of_nhds
  have hcdinj : Injective fun l => cd l 0 := fun l l' h => by_contra fun hne' => by
    have h' := congrArg (fun y : Y.carrier => (y : C.surface.carrier)) h
    simp only [hcd0] at h'
    refine disjoint_left.1 (C.disjoint_disc (i := (E l, s (E l))) (j := (E l', s (E l')))
      fun he => hne' (E.injective (congrArg Prod.fst he))) ⟨0, h'⟩ ⟨0, rfl⟩
  let R : Bool → EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := fun a =>
    bif a then Canon.polarReflection else LinearIsometryEquiv.refl ℝ _
  let sg : Bool → ℤˣ := fun a => bif a then -1 else 1
  have hR : ∀ a t r, R a (Canon.turnPolar (t, r)) =
      Canon.turnPolar (((sg a : ℤ) : ℝ) * t, r) := fun a t r => by
    cases a <;> simp [R, sg, Canon.polarReflection_turnPolar]
  have hT : ∀ (T : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2))
      {h : EuclideanSpace ℝ (Fin 2) → Y.carrier}, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 →
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (h ∘ T) 0 := fun T h hh =>
    (T.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph 0).comp (g := h)
      (hg := (map_zero T).symm ▸ hh)
  let p := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hor : ∀ (h : EuclideanSpace ℝ (Fin 2) → Y.carrier),
      IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ h 0 → ∃ a, Canon.PreservesOrientationAt
        (Canon.ManifoldOrientation.ofVectorSpace p) Y.orientation (h ∘ R a) 0 := fun h hh =>
    (Canon.preservesOrientationAt_or_comp Y.orientation hh p Canon.polarReflection
      Canon.det_polarReflection).elim (fun h' => ⟨false, by simpa [R] using h'⟩)
        fun h' => ⟨true, by simpa [R] using h'⟩
  choose a ha using fun l => hor _ (hcl l)
  choose a' ha' using fun l => hor _ (hcd l)
  obtain ⟨γG, hγG, hgerm⟩ := Canon.exists_isCompactlyIsotopicToId_germs le_rfl
    (fun l => hT (R (a l)) (hcl l)) (fun l => hT (R (a' l)) (hcd l)) ha ha'
    (fun l l' h => hcinj (by simpa using h)) (fun l l' h => hcdinj (by simpa using h))
  obtain ⟨G, hG⟩ := hγG.isIsotopicToIdIn_univ.exists_diffeomorph
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)),
      (∀ l, G (cm l (R (a l) v)) = cd l (R (a' l) v)) ∧
      ∀ l, ((cd l (R (a' l) v) : Y.carrier) : C.surface.carrier) =
        C.disc (E l, s (E l)) (R (a' l) v) := by
    refine ((eventually_all.2 hgerm).mono fun v hv l => ?_).and (eventually_all.2 fun l => ?_)
    · exact (congrFun hG _).trans (hv l)
    · exact ((R (a' l)).continuous.tendsto' 0 0 (map_zero _)).eventually (hcd' l)
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have h00 := hball 0 (mem_ball_self hρ₀)
  -- the plane model
  let φ : ℂ → Y.carrier := fun z => G (ψ₀ (L z))
  have hφ : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ := fun z =>
    ((L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph z).comp (g := ψ₀)
      (hg := hψ₀ _)).comp (g := G) (hg := G.isLocalDiffeomorph _)
  have hφi : Injective φ := G.injective.comp (hψ₀i.comp L.injective)
  have hat : ∀ l, ((G (cm l 0) : Y.carrier) : C.surface.carrier) =
      C.disc (E l, s (E l)) 0 := fun l => by
    have e1 := h00.1 l
    simp only [map_zero] at e1
    rw [e1, hcd0]
  have hpt : ∀ j, φ (pt j) = G (cm (some j) 0) := fun j => by simp [φ, cm]
  have hφZ : ∀ z ∈ ({0, 1}ᶜ : Set ℂ), (φ z : C.surface.carrier) ∉ Z := by
    rintro z hz ⟨⟨l, b'⟩, hk⟩
    have hU : C.disc (l, b') 0 ∈ U := by
      show C.disc (l, b') 0 ∈ U
      rw [show C.disc (l, b') 0 = (φ z : C.surface.carrier) from hk]
      exact (φ z).2
    obtain rfl := hs' l b' hU
    have hGe : φ z = G (cm (E.symm l) 0) := Subtype.ext (by
      rw [hat, E.apply_symm_apply]
      exact hk.symm)
    rcases hl : E.symm l with _ | j <;> rw [hl] at hGe
    · exact hne _ ((G.injective hGe).trans (by simp [cm]))
    · rw [← hpt] at hGe
      refine hz ?_
      rw [hφi hGe]
      fin_cases j <;> simp [pt]
  have hPo : IsOpen ({0, 1}ᶜ : Set ℂ) := (toFinite _).isClosed.isOpen_compl
  set f : ℂ → X := fun z => toX (φ z) with hf
  have hfd : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f {0, 1}ᶜ :=
    htoc.comp (fun z _ => ((hφ z).comp (g := (Subtype.val : U → C.surface.carrier))
      (hg := U.isLocalDiffeomorph_val _)).contMDiffAt.contMDiffWithinAt) fun z hz => hφZ z hz
  have hfd' : ∀ z ∈ ({0, 1}ᶜ : Set ℂ), Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) := fun z hz => by
    have hd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) fromX (f z) :=
      ((C.contMDiffOn_toFun.contMDiffAt ((Canon.isOpen_coreCompl hb).mem_nhds
        (hmemW (htoΓ _ (hφZ z hz))))).comp _ D.contMDiff.contMDiffAt).mdifferentiableAt (by simp)
    refine INV.injective_mfderiv_of_comp_isLocalDiffeomorphAt
      ((hfd.contMDiffAt (hPo.mem_nhds hz)).mdifferentiableAt (by simp)) hd
      ((hφ z).comp (g := (Subtype.val : U → C.surface.carrier))
        (hg := U.isLocalDiffeomorph_val _)) ?_
    filter_upwards [hPo.mem_nhds hz] with z' hz'
    exact hto _ (hφZ z' hz')
  have hfi : InjOn f {0, 1}ᶜ := fun z hz z' hz' h => hφi <| Subtype.ext <| by
    rw [← hto _ (hφZ z hz), ← hto _ (hφZ z' hz')]
    exact congrArg fromX h
  have hfP : f '' {0, 1}ᶜ ⊆ P₀ := by
    rintro _ ⟨z, hz, rfl⟩
    exact hback ⟨_, ⟨(φ z).2, hφZ z hz⟩, rfl⟩
  -- the ends
  have hend : ∀ (l : Option (Fin 2)) (h : ℂ → X) (q : ℂ),
      (∀ u ≠ 0, h (q + u) = toX (G (cm l (L u)) : Y.carrier)) →
      ∃ A ε, IsSmoothEnd 𝓘(ℝ, ℂ) h q 0 A ε ∧ A '' sphere 0 1 = range (c (E l)) := by
    intro l h q hh
    set k : Fin 3 × Bool := (E l, s (E l)) with hk
    set a₁ := a l
    set a₂ := a' l
    set σ : ℤ := ((sg (xor a₁ a₂) : ℤˣ) : ℤ)
    have hσ : σ * σ = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
    have hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (D.symm ∘ b k.1) q) := fun q => by
      rw [mfderiv_comp q (D.symm.mdifferentiable (by simp) _)
        ((hb k.1).contMDiff.mdifferentiableAt (by simp))]
      exact ((D.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
        ((hb k.1).bijective_mfderiv q).1
    obtain ⟨A, hA, hAr⟩ := exists_isSmoothEnd_of_band (f := h) (p := q)
      (e := D.symm ∘ b k.1) (D.symm.contMDiff.comp (hb k.1).contMDiff) hinj
      (fun t s => congrArg D.symm ((hb k.1).periodic t s))
      (fun t t' h => ((hb k.1).injective_mod _ _ (D.symm.injective h)).2) hσ
      (Canon.coreSide_mul_self k.2) (lt_min hρ₀ one_pos) (min_le_right _ _) fun r t hr hrρ => by
        have hv : Canon.turnPolar (((sg a₂ : ℤ) : ℝ) * t, r) ∈ ball 0 ρ₀ := by
          rw [mem_ball_zero_iff, Canon.norm_turnPolar, abs_of_pos hr]
          exact hrρ.trans_le (min_le_left _ _)
        obtain ⟨e1', e2'⟩ := hball _ hv
        have h1' := e1' l
        have h2' := e2' l
        rw [hR, hR] at h1'
        rw [hR] at h2'
        have e1 : ((sg a₁ : ℤ) : ℝ) * (((sg a₂ : ℤ) : ℝ) * t) = (σ : ℝ) * t := by
          simp only [σ]; cases a₁ <;> cases a₂ <;> simp [sg]
        have e2 : ((sg a₂ : ℤ) : ℝ) * (((sg a₂ : ℤ) : ℝ) * t) = t := by
          cases a₂ <;> simp [sg]
        rw [e1, e2] at h1'
        rw [e2] at h2'
        have hq : (0 : ℝ) < Canon.coreSide k.2 * (Canon.coreSide k.2 * r) := by
          rwa [← mul_assoc, Canon.coreSide_mul_self, one_mul]
        have e3 : C.toFun (b k.1 (t, Canon.coreSide k.2 * r)) =
            C.disc k (Canon.turnPolar (t, r)) := by
          rw [C.toFun_band k.1 k.2 _ hq, ← mul_assoc, Canon.coreSide_mul_self, one_mul]
        rw [hh _ (mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Complex.exp_ne_zero _))]
        refine (congrArg (fun y : Y.carrier => toX (y : C.surface.carrier)) h1').trans ?_
        show toX _ = D.symm (b k.1 (t, Canon.coreSide k.2 * r))
        rw [h2', ← hk, ← e3]
        simp only [toX, comp_apply]
        exact congrArg D.symm (C.leftInvOn (Canon.apply_mem_coreCompl hb hbd k.1
          (mul_ne_zero (Canon.coreSide_ne_zero _) hr.ne')))
    exact ⟨A, _, hA, hAr.trans (hcore k.1)⟩
  obtain ⟨A, ε, hA, hAc⟩ := hend none (f ∘ outerInversion) 0 fun u hu => by
    rw [zero_add]
    show toX (φ (outerInversion u)) = _
    have hn : ‖S (L u)‖ = 4 / 3 * ‖u‖ := by
      show ‖(4 / 3 : ℝ) • L u‖ = _
      rw [norm_smul, L.norm_map]; norm_num
    simp only [φ, cm]
    rw [← hψd (S (L u)) (by rw [← norm_pos_iff, hn]; positivity), hn]
    congr 4
    show L (outerInversion u) = _ • ((4 / 3 : ℝ) • L u)
    rw [outerInversion, radialMap, map_smul, smul_smul]
    congr 1
    field_simp
  obtain ⟨A₀, ε₀, hA₀, hA₀c⟩ := hend (some 0) f 0 fun u _ => by
    simp [f, φ, cm, pt]
  obtain ⟨A₁, ε₁, hA₁, hA₁c⟩ := hend (some 1) f 1 fun u _ => by
    simp [f, φ, cm, pt, map_add]
  have hE0 : E none = 0 := rfl
  have hE1 : E (some 0) = 1 := rfl
  have hE2 : E (some 1) = 2 := rfl
  rw [hE0] at hAc
  rw [hE1] at hA₀c
  rw [hE2] at hA₁c
  have hoff : ∀ l, Disjoint (range (c l)) (f '' {0, 1}ᶜ) := fun l =>
    (disjoint_compl_right.mono (subset_iUnion (fun l => range (c l)) l) (hfP.trans hP₀Γ))
  obtain ⟨V, Q, hV, hsub, hQi, hQ, hQ', hq3, hq0, hq1, himage⟩ :=
    exists_planePants_of_ends hfd hfd' hfi hA₀ hA₁ hA (by rw [hAc]; exact hoff 0)
      (by rw [hA₀c]; exact hoff 1) (by rw [hA₁c]; exact hoff 2)
      (by rw [hAc, hA₀c]; exact hdis (by decide)) (by rw [hAc, hA₁c]; exact hdis (by decide))
      (by rw [hA₀c, hA₁c]; exact hdis (by decide))
  refine ⟨V, Q, hV, hsub, hQi, hQ, hQ', hq3.trans hAc, hq0.trans hA₀c, hq1.trans hA₁c,
    himage.trans ?_⟩
  rw [hAc, hA₀c, hA₁c]
  exact union_subset (hfP.trans interior_subset) (union_subset
    ((subset_iUnion (fun l => range (c l)) 0).trans hΓP) (union_subset
      ((subset_iUnion (fun l => range (c l)) 1).trans hΓP)
      ((subset_iUnion (fun l => range (c l)) 2).trans hΓP)))

end FloerAnalysis.MOV
