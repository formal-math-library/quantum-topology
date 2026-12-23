/-
The classes fixing the first curve of a system with its direction.
-/
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappedGroup
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingKernel
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingNormalForm
import Canon.Bridge.Proofs.Surface.DehnLickorish.CappingSurface
import Canon.Bridge.Proofs.Surface.DehnLickorish.Pushing
import Canon.Bridge.Proofs.Surface.DehnLickorish.ReversingClass
import Canon.Bridge.Proofs.Surface.DehnLickorish.SubSystem
import Canon.Lemmas.Topology.IsotopyClassesConj
import Canon.Other.Proofs.Lemmas.Manifold.SurfaceComplexity.Puncture
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# The stabiliser of the first curve

Let a subgroup contain the twists of a system of genus at least two, suppose systems of one genus
less generate, and suppose the loops at one of the two new points, off the other, are pushes of
the capped group. A class fixing the first curve with its direction is then, up to a member of
the subgroup, capped to a map isotopic to the identity; a reversing member exchanges the new
points, so point pushing and the kernel of capping put it in the subgroup.

## Main results

* `Surface.DehnLickorish.mk_mem_of_apply_eq_strictMono`.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff unitInterval
open Homeomorph (fixing IsotopicThrough)
open FundamentalGroup (fromPath)

namespace Surface.DehnLickorish

variable {S : ClosedOrientedManifold 2}

/-- A strictly increasing and a strictly decreasing reparametrisation do not differ by integers. -/
theorem false_of_strictMono_strictAnti {u v : ℝ → ℝ} (hu : StrictMono u) (hv : StrictAnti v)
    (h : ∀ t, ∃ m : ℤ, u t = v t + m) : False := by
  choose m hm using h
  have hmono : StrictMono m := fun s t hst => by
    have h1 := hu hst
    have h2 := hv hst
    rw [hm s, hm t] at h1
    exact_mod_cast (show (m s : ℝ) < m t by linarith)
  exact (Icc_infinite zero_lt_one).not_finite (Set.Finite.of_injOn
    (fun t ht => (⟨hmono.monotone ht.1, hmono.monotone ht.2⟩ : m t ∈ Icc (m 0) (m (1 : ℝ))))
    hmono.injective.injOn (finite_Icc _ _))

/-- A map keeping a curve with its direction does so by a continuous increasing parameter. -/
theorem exists_continuous_strictMono {γ : SimpleClosedCurve (𝓡 2) S.carrier}
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {u : ℝ → ℝ}
    (hu : StrictMono u) (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictMono v ∧
      ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t) := by
  obtain ⟨v, hvc, hv, hfv, -⟩ :=
    SimpleClosedCurve.exists_strictMono_or_strictAnti fun t => ⟨u t, (hfu t).symm⟩
  refine ⟨v, hvc, hv.resolve_right fun hv' => false_of_strictMono_strictAnti hu hv' fun t => ?_,
    hfv⟩
  exact γ.injective_mod _ _ ((hfv t).symm.trans (hfu t))

/-- A map reversing a curve does so by a continuous decreasing parameter. -/
theorem exists_continuous_strictAnti {γ : SimpleClosedCurve (𝓡 2) S.carrier}
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {u : ℝ → ℝ}
    (hu : StrictAnti u) (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    ∃ v : ℝ → ℝ, Continuous v ∧ StrictAnti v ∧
      ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t) := by
  obtain ⟨v, hvc, hv, hfv, -⟩ :=
    SimpleClosedCurve.exists_strictMono_or_strictAnti fun t => ⟨u t, (hfu t).symm⟩
  refine ⟨v, hvc, hv.resolve_left fun hv' => false_of_strictMono_strictAnti hv' hu fun t => ?_,
    hfv⟩
  exact γ.injective_mod _ _ ((hfu t).symm.trans (hfv t))

variable {γ : SimpleClosedCurve (𝓡 2) S.carrier} {C : γ.CutAndCap}
  {H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier))}

/-- A class of the subgroup reversing the curve gives a homeomorphism which exchanges the new
points and normalises the capped group. -/
theorem exists_normalising_exchange
    {r : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hr : MappingClassGroup.mk S.orientation ∅ r ∈ H) {v : ℝ → ℝ} (hv : StrictAnti v)
    (hrv : ∀ t, (r : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t)) :
    ∃ R : C.surface.carrier ≃ₜ C.surface.carrier,
      R (C.disc₁ 0) = C.disc₂ 0 ∧ R (C.disc₂ 0) = C.disc₁ 0 ∧
        ∀ k ∈ C.cappedGroup H, R * k * R⁻¹ ∈ C.cappedGroup H := by
  obtain ⟨w, hwc, hw, hrw⟩ := exists_continuous_strictAnti hv hrv
  obtain ⟨f', R, hmk, hf'γ, hnorm, hR₁, hR₂, hR⟩ :=
    SimpleClosedCurve.CutAndCap.exists_exchange (c := C) r hw hwc hrw
  refine ⟨R, hR₁, hR₂, fun k ⟨h, hh, hk⟩ => ?_⟩
  have hRc : ∀ z ∈ C.centres, R z ∈ C.centres := by
    rintro z (rfl | rfl)
    · exact .inr hR₁
    · exact .inl hR₂
  have hRc' : ∀ z ∈ C.centres, R.symm z ∈ C.centres := by
    rintro z (rfl | rfl)
    · exact .inr ((Homeomorph.symm_apply_eq _).2 hR₂.symm)
    · exact .inl ((Homeomorph.symm_apply_eq _).2 hR₁.symm)
  refine ⟨⟨f' * h.1 * f'⁻¹, hnorm h.1 h.2⟩, ?_, ?_⟩
  · rw [map_mul, map_mul, map_inv, hmk]
    exact H.mul_mem (H.mul_mem hr hh) (H.inv_mem hr)
  · have hfix : ∀ a ∈ fixing C.centres, R * a * R⁻¹ ∈ fixing C.centres := fun a ha z hz => by
      show R (a (R.symm z)) = z
      rw [ha _ (hRc' z hz), R.apply_symm_apply]
    convert hk.conj_of_forall R hfix using 1
    ext y
    show (C.capHom _ : C.surface.carrier ≃ₜ C.surface.carrier) y =
      R ((C.capHom h : C.surface.carrier ≃ₜ C.surface.carrier) (R.symm y))
    obtain ⟨z, rfl⟩ := R.surjective y
    rw [R.symm_apply_apply]
    by_cases hz : z ∈ C.centres
    · rw [SimpleClosedCurve.CutAndCap.capHom_apply_of_mem _ (hRc z hz),
        SimpleClosedCurve.CutAndCap.capHom_apply_of_mem _ hz]
    · obtain ⟨x, hx, rfl⟩ : ∃ x ∉ γ.range, C.toFun x = z :=
        ⟨C.invFun z, C.mapsTo_invFun hz, C.rightInvOn hz⟩
      rw [hR x hx, SimpleClosedCurve.CutAndCap.capHom_apply_toFun _ (hf'γ x hx),
        SimpleClosedCurve.CutAndCap.capHom_apply_toFun h hx,
        hR _ (SimpleClosedCurve.apply_notMem_range h.2 hx)]
      refine congrArg C.toFun ?_
      show (f' : S.carrier ≃ₜ S.carrier) ((h.1 : S.carrier ≃ₜ S.carrier)
        ((f' : S.carrier ≃ₜ S.carrier).symm ((f' : S.carrier ≃ₜ S.carrier) x))) = _
      rw [Homeomorph.symm_apply_apply]

/-- If the pushes at one new point off the other are everything, so are the pushes at each new
point of the capped surface. -/
theorem pushes_eq_top_of_exchange {Γ : Subgroup (C.surface.carrier ≃ₜ C.surface.carrier)}
    [ConnectedSpace C.surface.carrier] {q : C.surface.carrier} {y : puncturedAt q}
    (hy : pushes (punctureGroup q Γ) y = ⊤) (R : C.surface.carrier ≃ₜ C.surface.carrier)
    (hR : R (y : C.surface.carrier) = q) (hΓ : ∀ k ∈ Γ, R * k * R⁻¹ ∈ Γ) :
    pushes Γ q = ⊤ := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have : PathConnectedSpace C.surface.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hsurj := (isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := C.surface.carrier))) (finite_singleton q)
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)).2 ⟨y, y.2⟩
  have hp : pushes Γ (y : C.surface.carrier) = ⊤ := eq_top_iff.2 fun δ _ => by
    obtain ⟨δ', rfl⟩ := hsurj δ
    exact map_mem_pushes (p := q) (y := y) (hy ▸ Subgroup.mem_top δ')
  refine eq_top_iff.2 fun δ _ => ?_
  induction δ using Path.Homotopic.Quotient.ind with | mk a => ?_
  have hy' : R.symm q = y := (Homeomorph.symm_apply_eq _).2 hR.symm
  let b : Path (y : C.surface.carrier) (y : C.surface.carrier) :=
    (a.map R.symm.continuous).cast hy'.symm hy'.symm
  have := mapOfEq_mem_pushes (Γ' := Γ) R hΓ hR
    (γ := fromPath (Path.Homotopic.Quotient.mk b)) (hp ▸ Subgroup.mem_top _)
  convert this using 1
  rw [FundamentalGroup.mapOfEq_apply]
  refine congrArg (fun p : Path q q => fromPath (Path.Homotopic.Quotient.mk p))
    (a₂ := (b.map R.continuous).cast hR.symm hR.symm) (Path.ext (funext fun t => ?_))
  exact (R.apply_symm_apply (a t)).symm

variable {g : ℕ}

/-- A class fixing the curve with its direction lies in the subgroup, if some member reverses the
curve, every class of the capped surface comes from a member, and the loops at one new point off
the other are pushes of the capped group. -/
theorem mk_mem_of_apply_eq_strictMono (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hγ : IsConnected γ.rangeᶜ)
    (hγH : ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      Set.range (fun x : ℝ => e (x, 0)) = γ.range → Band.twistClass S.orientation he 1 ∈ H)
    {r : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hr : MappingClassGroup.mk S.orientation ∅ r ∈ H) {v : ℝ → ℝ} (hv : StrictAnti v)
    (hrv : ∀ t, (r : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t))
    (hsur : ∀ x, ∃ h : γ.germStabilizer, MappingClassGroup.mk S.orientation ∅ h.1 ∈ H ∧
      MappingClassGroup.mk C.surface.orientation ∅ (C.capHom h) = x)
    {q : C.surface.carrier} {y : puncturedAt q} (hqy : ({q, (y : C.surface.carrier)} : Set _) =
      C.centres) (hy : pushes (punctureGroup q (C.cappedGroup H)) y = ⊤)
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {u : ℝ → ℝ}
    (hu : StrictMono u) (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    MappingClassGroup.mk S.orientation ∅ f ∈ H := by
  have := hS.connectedSpace
  have := SimpleClosedCurve.CutAndCap.connectedSpace_surface (c := C) hγ
  obtain ⟨w, hwc, hw, hfw⟩ := exists_continuous_strictMono hu hfu
  obtain ⟨f', hf', hmk⟩ := SimpleClosedCurve.exists_mem_germStabilizer_mk_eq f hw hwc hfw
  rw [← hmk]
  obtain ⟨h, hh, hhx⟩ :=
    hsur (MappingClassGroup.mk C.surface.orientation ∅ (C.capHom ⟨f', hf'⟩))
  set k : γ.germStabilizer := h⁻¹ * ⟨f', hf'⟩ with hk
  suffices hkH : MappingClassGroup.mk S.orientation ∅ k.1 ∈ H by
    have := H.mul_mem hh hkH
    rwa [← map_mul, hk, show h.1 * (h⁻¹ * ⟨f', hf'⟩ : γ.germStabilizer).1 = f' from
      mul_inv_cancel_left _ _] at this
  -- the capped map is isotopic to the identity
  have hk1 : MappingClassGroup.mk C.surface.orientation ∅ (C.capHom k) = 1 := by
    rw [hk, map_mul, map_inv, map_mul, map_inv, hhx, inv_mul_cancel]
  have hiso : IsotopicThrough ⊤ (C.capHom k : C.surface.carrier ≃ₜ C.surface.carrier) 1 := by
    obtain ⟨F, G, hF, hG, hGF, hFG, -, hF0, hF1⟩ := MappingClassGroup.mk_eq_one_iff.1 hk1
    refine Homeomorph.isotopicThrough_iff.2 ⟨⟨fun p => F (1 - (p.1 : ℝ), p.2),
      hF.continuous.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)⟩, fun x => by simpa using hF1 x, fun x => by simpa using hF0 x,
      fun t => ⟨⟨⟨fun x => F (1 - (t : ℝ), x), fun x => G (1 - (t : ℝ), x), fun x => hGF _ x,
          fun x => hFG _ x⟩,
        hF.continuous.comp (continuous_const.prodMk continuous_id),
        hG.continuous.comp (continuous_const.prodMk continuous_id)⟩, Subgroup.mem_top _,
        fun x => rfl⟩⟩
  -- both pushes are everything
  obtain ⟨R, hR₁, hR₂, hnorm⟩ := exists_normalising_exchange (C := C) hr hv hrv
  have hRy : R (y : C.surface.carrier) = q := by
    have hq : q ∈ C.centres := hqy ▸ mem_insert _ _
    have hy' : (y : C.surface.carrier) ∈ C.centres := hqy ▸ mem_insert_of_mem _ rfl
    have hne : (y : C.surface.carrier) ≠ q := y.2
    rcases hy' with h1 | h1 <;> rcases hq with h2 | h2 <;>
      first
        | (rw [h1, h2] at hne; exact absurd rfl hne)
        | (rw [h1, h2]; assumption)
  have hq := pushes_eq_top_of_exchange hy R hRy hnorm
  have hkfix := C.capHom_mem_fixing k
  rw [← hqy] at hkfix
  have := ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  obtain ⟨g', ⟨h₂, hh₂, hg'⟩, hgk⟩ := exists_mem_isotopicThrough_fixing_pair (p := q) (y := y)
    (Manifold.Orientation.ofOther C.surface.orientation)
    (Γ := C.cappedGroup H) (hqy ▸ SimpleClosedCurve.CutAndCap.cappedGroup_le_fixing) hq hy hkfix
    hiso
  rw [hqy] at hgk
  have hid : IsotopicThrough (fixing C.centres)
      (C.capHom (h₂⁻¹ * k) : C.surface.carrier ≃ₜ C.surface.carrier) 1 := by
    have := (IsotopicThrough.refl (inv_mem (C.capHom_mem_fixing h₂))).mul (hgk.trans hg')
    simpa using this
  obtain ⟨K, hK0, hK1⟩ := exists_homotopic_mapsTo_compl hid.symm
  obtain ⟨n, hn⟩ :=
    SimpleClosedCurve.CutAndCap.mk_mem_zpowers_twistClass_of_capHom C hg hS hγ (h₂⁻¹ * k) K
    (fun z => Subtype.ext (hK0 z)) hK1
  have hband := hγH C.band C.isAnnularBand_band (congrArg Set.range (funext C.band_core))
  have hh₂k : MappingClassGroup.mk S.orientation ∅ (h₂⁻¹ * k : γ.germStabilizer).1 ∈ H :=
    hn ▸ H.zpow_mem hband n
  have := H.mul_mem hh₂ hh₂k
  rwa [← map_mul, show h₂.1 * (h₂⁻¹ * k : γ.germStabilizer).1 = k.1 from
    mul_inv_cancel_left _ _] at this

end Surface.DehnLickorish
