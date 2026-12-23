/-
A homeomorphism preserves orientation exactly when its lifts are symmetries of the Farey set.
-/
import Canon.Lemmas.FareySet.LiftEquivariance
import Canon.Lemmas.FareySet.OrientationDichotomy
import Canon.Lemmas.Surface.FatGraph.LiftOrientation
import Canon.Lemmas.Topology.DrawingSign

/-!
# Orientation and the cyclic order of the cusps

The universal cover of a surface with an ideal triangulation, drawn in the disc, has the cusps on
the circle in their cyclic order.  In a second drawing the cusps have this order or the reversed
one, and which of the two is decided by the local signs of the drawings.  Hence a homeomorphism of
the surface preserves orientation exactly when its lifts to the universal cover act on the cusps by
symmetries of the Farey set.

* `FareySet.IdealTriangulation.sbtw_angle_or_of_drawing`: the order of the cusps in a second
  drawing.
* `FareySet.IdealTriangulation.homeomorphPreserves_of_isSymmetryOver`: a homeomorphism preserves
  orientation if a lift acts by a symmetry of the Farey set.
* `FareySet.IdealTriangulation.mem_orderNormalizer_of_isSymmetryOver`: the converse.
-/

noncomputable section

open scoped Manifold Topology ComplexConjugate
open Filter Set Manifold

namespace FareySet

section Drawing

variable {S E : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) 1 S] [TopologicalSpace E] {o : Manifold.Orientation (𝓡 2) S} {p : E → S}
  {d : E → ℂ}

/-- **A homeomorphism preserves orientation when a lift keeps the local signs** of the
parametrisations of the cover in the drawing. -/
theorem homeomorphPreserves_of_localSign_lift [PreconnectedSpace E] (hd : Continuous d)
    (hi : Function.Injective d) (hp : IsLocalHomeomorph p) (hs : Function.Surjective p)
    {φ : S ≃ₜ S} {Ψ : E ≃ₜ E} (hΨ : ∀ e, p (Ψ e) = φ (p e))
    (hsign : ∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
      Complex.localSign (fun z => d (Ψ (g z))) w = Complex.localSign (fun z => d (g z)) w) :
    o.HomeomorphPreserves o φ := by
  choose P hP using hp
  have hpc : Continuous p := IsLocalHomeomorph.continuous fun e => ⟨P e, hP e⟩
  let ω := (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))).orientation
  have hmem : ∀ x : S, x ∈ (planarChart (𝓡 2) x).source := fun x =>
    mem_planarChart_source.2 ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  refine Orientation.homeomorphPreserves_of_localSign_eq ω fun x => ?_
  obtain ⟨e, rfl⟩ := hs x
  set Φ := planarChart (𝓡 2) (p e)
  set Ψ' := planarChart (𝓡 2) (φ (p e))
  set Q := Φ.symm.trans (P e).symm
  have hQm : Φ (p e) ∈ Q.source := by
    refine ⟨Φ.map_source (hmem _), ?_⟩
    show Φ.symm (Φ (p e)) ∈ (P e).target
    rw [Φ.left_inv (hmem _), (hP e).2]
    exact (P e).map_source (hP e).1
  have hQe : Q (Φ (p e)) = e := by
    show (P e).symm (Φ.symm (Φ (p e))) = e
    rw [Φ.left_inv (hmem _), (hP e).2, (P e).left_inv (hP e).1]
  have h₂ := localSign_comp_sheet hd hi hpc (hP (Ψ e)).2 (φ (p e)) Q.open_source
    (g := fun z => Ψ (Q z)) (Ψ.continuous.comp_continuousOn Q.continuousOn)
    (fun a ha b hb h => Q.injOn ha hb (Ψ.injective h)) hQm (by rw [hQe]; exact (hP (Ψ e)).1)
    (by rw [hΨ, hQe]; exact hmem _)
  rw [hsign Q Q.source Q.open_source Q.continuousOn Q.injOn _ hQm, hΨ, hQe] at h₂
  have hev : (fun z => Ψ' (p (Ψ (Q z)))) =ᶠ[𝓝 (Φ (p e))] Ψ' ∘ φ ∘ Φ.symm := by
    filter_upwards [Q.open_source.mem_nhds hQm] with z hz
    show Ψ' (p (Ψ ((P e).symm (Φ.symm z)))) = Ψ' (φ (Φ.symm z))
    rw [hΨ, (hP e).2, (P e).right_inv (show Φ.symm z ∈ (P e).target from hz.2)]
  rw [Complex.localSign_congr hev] at h₂
  have h₃ := sign_mul_localSign_sheet_eq (o := o) hd hi hpc ω hP (Ψ e) e
  rw [hΨ] at h₃
  set X := Complex.localSign (Ψ' ∘ φ ∘ Φ.symm) (Φ (p e))
  set K := Complex.localSign (fun z => d (((planarChart (𝓡 2) (φ (p e))).symm.trans
    (P (Ψ e)).symm) z)) (planarChart (𝓡 2) (φ (p e)) (φ (p e))) with hK
  have hKK : K * K = 1 := mul_self_eq_one_iff.2 (Complex.localSign_eq_one_or _ _)
  have hoo := mul_self_eq_one_iff.2 (o.sign_eq_one_or ω (p e))
  rw [show (fun z => d (((planarChart (𝓡 2) (p e)).symm.trans (P e).symm) z)) =
    fun z => d (Q z) from rfl, show planarChart (𝓡 2) (p e) (p e) = Φ (p e) from rfl, h₂] at h₃
  linear_combination (o.sign ω (p e) * o.sign ω (φ (p e)) - X) * hKK -
    (o.sign ω (p e) * K) * h₃ - (X * K ^ 2) * hoo

end Drawing

namespace IdealTriangulation

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G C ι : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E] {p : E → S}
  {cusp : C → Filter E}

/-- **A second drawing of the universal cover has the cyclic order of the cusps or the reversed
one.**  If `h` and `h'` draw the universal cover of a surface without boundary in the disc, with
the cusps at the angles `θ` and `θ'`, and `θ` is in the cyclic order of the cusps, then so is `θ'`
and both drawings read every parametrisation with one local sign, or `θ'` is in the reversed order
and they read every parametrisation with opposite signs. -/
theorem sbtw_angle_or_of_drawing (T : IdealTriangulation G p cusp ι)
    (hE : ∀ e : E, ∃ Q : OpenPartialHomeomorph ℂ E, e ∈ Q.target) {h h' : E → ℂ}
    {θ θ' : C → Real.Angle} (hc : Continuous h) (hi : Function.Injective h) (hlt : ∀ e, ‖h e‖ < 1)
    (hlim : ∀ c, Tendsto h (cusp c) (𝓝 ((θ c).toCircle : ℂ)))
    (hθ : ∀ a b c, sbtw a b c ↔ sbtw (θ a) (θ b) (θ c)) (hc' : Continuous h')
    (hi' : Function.Injective h') (hlt' : ∀ e, ‖h' e‖ < 1)
    (hlim' : ∀ c, Tendsto h' (cusp c) (𝓝 ((θ' c).toCircle : ℂ))) (hθ' : Function.Injective θ') :
    ((∀ (g : ℂ → E) (U : Set ℂ), IsOpen U → ContinuousOn g U → InjOn g U → ∀ w ∈ U,
        Complex.localSign (fun z => h' (g z)) w = Complex.localSign (fun z => h (g z)) w) ∧
      ∀ a b c, sbtw (θ' a) (θ' b) (θ' c) ↔ sbtw a b c) ∨
      ∀ a b c, sbtw (θ' a) (θ' b) (θ' c) ↔ sbtw c b a := by
  rcases Complex.localSign_eq_or_eq_neg hE hc hi hc' hi' with h1 | h1
  · exact Or.inl ⟨h1, fun a b c => T.sbtw_angle_iff_of_localSign hc hi hlt hlim hθ hc' hi' hlt'
      hlim' hθ' h1 a b c⟩
  · refine Or.inr fun a b c => ?_
    rw [← sbtw_neg_angle]
    refine T.sbtw_angle_iff_of_localSign hc hi hlt hlim hθ (h' := fun e => conj (h' e))
      (θ' := fun c => -θ' c) (Complex.continuous_conj.comp hc')
      (fun a b hab => hi' ((starRingEnd ℂ).injective hab))
      (fun e => (RCLike.norm_conj _).trans_lt (hlt' e)) (fun c => ?_)
      (fun a b hab => hθ' (neg_injective hab)) (fun g U hU hg hgi w hw => ?_) c b a
    · rw [Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
      exact (Complex.continuous_conj.tendsto _).comp (hlim' _)
    · rw [Complex.localSign_conj_comp (g := fun z => h' (g z)) hU (hc'.comp_continuousOn hg)
        (fun a ha b hb hab => hgi ha hb (hi' hab)) hw, h1 g U hU hg hgi w hw, neg_neg]

variable [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S}

/-- A homeomorphism of the surface preserves orientation if a lift of it preserves the cyclic order
of the cusps. -/
theorem homeomorphPreserves_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    {Φ : orderNormalizer G C} (h : IsSymmetryOver p cusp φ Φ) : o.HomeomorphPreserves o φ := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  obtain ⟨d, θ, hc, hi, hlt, hlim, hθ⟩ := T.exists_disc
  have hp := T.isQuotientCoveringMap
  have hloc := hp.isCoveringMap.isLocalHomeomorph
  have hθi := angle_injective_of_sbtw_iff hθ T.exists_three
  have hE : ∀ e : E, ∃ Q : OpenPartialHomeomorph ℂ E, e ∈ Q.target := fun e => by
    obtain ⟨P, hP, hPp⟩ := hloc e
    refine ⟨(P.trans (Manifold.planarChart (𝓡 2) (p e))).symm, ?_⟩
    rw [OpenPartialHomeomorph.symm_target, OpenPartialHomeomorph.trans_source]
    refine ⟨hP, ?_⟩
    show P e ∈ (Manifold.planarChart (𝓡 2) (p e)).source
    rw [← hPp]
    exact Manifold.mem_planarChart_source.2
      ⟨mem_chart_source _ _, BoundarylessManifold.isInteriorPoint⟩
  rcases T.sbtw_angle_or_of_drawing hE hc hi hlt hlim hθ (h' := fun e => d (Ψ e))
    (θ' := fun c => θ ((Φ : Equiv.Perm C) c)) (hc.comp Ψ.continuous) (hi.comp Ψ.injective)
    (fun e => hlt _) (fun c => (hlim _).comp (hΦ c ▸ tendsto_map))
    (hθi.comp (Φ : Equiv.Perm C).injective) with h1 | h1
  · exact homeomorphPreserves_of_localSign_lift hc hi hloc hp.surjective hΨ h1.1
  · exfalso
    have h2 : ∀ a b c : C, sbtw a b c → sbtw c b a := fun a b c habc => by
      rw [← h1, ← hθ, orderNormalizer.sbtw_apply_iff]
      exact habc
    obtain ⟨a, b, c, hab, hbc, hac⟩ := T.exists_three
    rcases sbtw_or_sbtw hab hac hbc with h3 | h3
    · exact sbtw_asymm h3 (h2 _ _ _ h3)
    · exact sbtw_asymm h3 (h2 _ _ _ h3)

/-- A lift of a homeomorphism that preserves orientation acts on the cusps by a symmetry of the
Farey set. -/
theorem mem_orderNormalizer_of_isSymmetryOver (T : IdealTriangulation G p cusp ι) {φ : S ≃ₜ S}
    (hφ : o.HomeomorphPreserves o φ) {Φ : Equiv.Perm C} (h : IsSymmetryOver p cusp φ Φ) :
    Φ ∈ orderNormalizer G C := by
  obtain ⟨Ψ, hΨ, hΦ⟩ := h
  obtain ⟨α, -, hα⟩ := T.exists_mulEquiv_of_lift hΨ hΦ
  refine ⟨fun a b c => ?_, fun g => ⟨α g, hα g⟩, fun g => ⟨α.symm g, fun c => ?_⟩⟩
  · rw [btw_iff_not_sbtw, btw_iff_not_sbtw, T.sbtw_map_iff_of_homeomorphPreserves hφ hΨ hΦ]
  · rw [hα, α.apply_symm_apply]

end IdealTriangulation

end FareySet
