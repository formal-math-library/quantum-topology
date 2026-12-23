/-
The classes keeping a separating curve up to free homotopy.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Lemmas.BordismPresentation.Presentation.Proofs.Rules.Separating.Stabiliser

/-!
# The classes keeping a separating curve

A diffeomorphism carrying a separating curve with sides of positive genus to a curve freely
homotopic to it, in either direction, is isotopic to one keeping it as a set. Such a map either
keeps the direction or exchanges the sides, which then have one genus.

## Main results

* `BordismPresentation.Separating.disc₂_notMem_connectedComponent`: a disconnected complement
  separates the new points;
* `BordismPresentation.Separating.genus_eq_of_strictAnti`: reversal needs equal genera;
* `BordismPresentation.Separating.exists_mk_eq_image_eq`: a representative keeping the curve;
* `BordismPresentation.Separating.mk_mem_of_loopHomotopic`: the criterion.
-/

noncomputable section

open Set Function Canon
open scoped Manifold ContDiff
open Surface (LoopHomotopic)
open Surface.DehnLickorish (exists_continuous_strictAnti)

namespace BordismPresentation.Separating

variable {S : ClosedOrientedManifold 2} {γ : SimpleClosedCurve (𝓡 2) S.carrier} {C : γ.CutAndCap}
  {H : Subgroup (MappingClassGroup S.orientation (∅ : Set S.carrier))}

/-- If the complement of the curve is disconnected, the new points are in two components. -/
theorem disc₂_notMem_connectedComponent [ConnectedSpace S.carrier]
    (h : ¬ IsConnected γ.rangeᶜ) : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0) := by
  intro hmem
  have : ConnectedSpace C.surface.carrier := connectedSpace_iff_connectedComponent.2
    ⟨C.disc₁ 0, eq_univ_of_forall fun y => (mem_connectedComponent_centre y).elim id fun hy =>
      connectedComponent_eq hmem ▸ hy⟩
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) C.surface.carrier
  have : PathConnectedSpace C.surface.carrier := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hc := (isPathConnected_compl_finite_and_surjective
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ
      (manifoldInterior_eq_univ_of_chartedSpace (M := C.surface.carrier)))
    ((finite_singleton (C.disc₂ 0)).insert (C.disc₁ 0))
    (by rw [manifoldInterior_eq_univ_of_chartedSpace]; exact subset_univ _)).1.isConnected
  refine h ?_
  have him : C.invFun '' C.centresᶜ = γ.rangeᶜ :=
    subset_antisymm (image_subset_iff.2 C.mapsTo_invFun) fun x hx =>
      ⟨C.toFun x, C.mapsTo_toFun hx, C.leftInvOn hx⟩
  exact him ▸ hc.image _ C.contMDiffOn_invFun.continuousOn

/-- A map reversing the curve exchanges the capped sides, which so have one genus. -/
theorem genus_eq_of_strictAnti [ConnectedSpace S.carrier]
    (D₁ : SideTwists C H (C.disc₁ 0)) (D₂ : SideTwists C H (C.disc₂ 0))
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {u : ℝ → ℝ}
    (hu : StrictAnti u) (hfu : ∀ t, (f : S.carrier ≃ₜ S.carrier) (γ t) = γ (u t)) :
    D₁.genus = D₂.genus := by
  obtain ⟨w, hwc, hw, hfw⟩ := exists_continuous_strictAnti hu hfu
  obtain ⟨-, R, -, -, -, hR, -, -⟩ :=
    SimpleClosedCurve.CutAndCap.exists_exchange (c := C) f hw hwc hfw
  have him : ∀ y, y ∈ connectedComponent (C.disc₁ 0) ↔ R y ∈ connectedComponent (C.disc₂ 0) := by
    intro y
    refine ⟨fun hy => hR ▸ R.continuous.image_connectedComponent_subset _ (mem_image_of_mem R hy),
      fun hy => ?_⟩
    have h := R.symm.continuous.image_connectedComponent_subset _ (mem_image_of_mem R.symm hy)
    rwa [R.symm_apply_apply, ← hR, R.symm_apply_apply] at h
  have hR' : (side C (C.disc₁ 0)).carrier ≃ₜ (side C (C.disc₂ 0)).carrier := R.subtype him
  have h := (homTwoCard_congr hR').symm.trans D₁.homTwoCard_side
  rw [D₂.homTwoCard_side] at h
  have := Nat.pow_right_injective le_rfl h
  omega

/-- A subgroup with the twists of both sides, the curve and, if some map reverses the curve, one
reversal holds every class of a map keeping the curve as a set. -/
theorem mk_mem_of_image_eq {g : ℕ} (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (hγH : ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      range (fun x : ℝ => e (x, 0)) = γ.range → Band.twistClass S.orientation he 1 ∈ H)
    (D₁ : SideTwists C H (C.disc₁ 0)) (D₂ : SideTwists C H (C.disc₂ 0))
    (hswap : D₁.genus = D₂.genus →
      ∃ (r : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) (v : ℝ → ℝ),
        MappingClassGroup.mk S.orientation ∅ r ∈ H ∧ StrictAnti v ∧
          ∀ t, (r : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t))
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)}
    (hf : (f : S.carrier ≃ₜ S.carrier) '' γ.range = γ.range) :
    MappingClassGroup.mk S.orientation ∅ f ∈ H := by
  have := hS.connectedSpace
  obtain ⟨u, -, hu, hfu, -⟩ := SimpleClosedCurve.exists_strictMono_or_strictAnti (γ := γ) (f := f)
    fun t => hf ▸ mem_image_of_mem _ ⟨t, rfl⟩
  rcases hu with hu | hu
  · exact mk_mem_of_apply_eq_strictMono hg hS hsep hγH D₁ D₂ hu hfu
  · obtain ⟨r, v, hr, hv, hrv⟩ := hswap (genus_eq_of_strictAnti D₁ D₂ hu hfu)
    have hrf := mk_mem_of_apply_eq_strictMono (f := r * f) hg hS hsep hγH D₁ D₂ (hv.comp hu)
      fun t => by
        show (r : S.carrier ≃ₜ S.carrier) ((f : S.carrier ≃ₜ S.carrier) (γ t)) = γ (v (u t))
        rw [hfu, hrv]
    rw [map_mul] at hrf
    simpa using mul_mem (inv_mem hr) hrf

/-- A map carrying the curve to one freely homotopic to it in either direction has a mapping
class with a representative keeping the curve as a set. -/
theorem exists_mk_eq_image_eq [ConnectedSpace S.carrier]
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (D₁ : SideTwists C H (C.disc₁ 0)) (D₂ : SideTwists C H (C.disc₂ 0))
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hf : LoopHomotopic (fun t => (f : S.carrier ≃ₜ S.carrier) (γ t)) fun t => γ (ε * t)) :
    ∃ f' : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier),
      MappingClassGroup.mk S.orientation ∅ f' = MappingClassGroup.mk S.orientation ∅ f ∧
        (f' : S.carrier ≃ₜ S.carrier) '' γ.range = γ.range := by
  set F := Surface.Transitivity.toDiffeomorph f
  set x := γ.mapDiffeomorph F
  have hne : ∀ z, ¬ LoopHomotopic x.toFun fun _ => z := fun z hz =>
    not_loopHomotopic_const hsep D₁.homTwoCard_ne_one D₂.homTwoCard_ne_one _ <| by
      simpa [x, F, comp_def] using hz.comp F.symm.continuous
  obtain ⟨k, hk, him⟩ := exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
    S.orientation (x := fun _ : Fin 1 => x) (y := fun _ => γ)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => hne)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) fun _ => ⟨ε, hε, hf⟩
  rw [iUnion_const, iUnion_const, γ.range_mapDiffeomorph, image_image] at him
  obtain ⟨K, hK, hK1⟩ := Surface.Transitivity.exists_mk_eq_one_of_isIsotopicToIdIn S.orientation
    hk.isIsotopicToIdIn_univ
  refine ⟨K * f, by rw [map_mul, hK1, one_mul], Eq.trans ?_ him⟩
  rw [← hK]
  rfl

/-- **The stabiliser of a separating curve up to homotopy.** The same for a map carrying the
curve to one freely homotopic to it in either direction. -/
theorem mk_mem_of_loopHomotopic {g : ℕ} (hg : 2 ≤ g) (hS : IsSurfaceOfType g 0 S.carrier)
    (hsep : C.disc₂ 0 ∉ connectedComponent (C.disc₁ 0))
    (hγH : ∀ (e : ℝ × ℝ → S.carrier) (he : IsAnnularBand (𝓡 2) e),
      range (fun x : ℝ => e (x, 0)) = γ.range → Band.twistClass S.orientation he 1 ∈ H)
    (D₁ : SideTwists C H (C.disc₁ 0)) (D₂ : SideTwists C H (C.disc₂ 0))
    (hswap : D₁.genus = D₂.genus →
      ∃ (r : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)) (v : ℝ → ℝ),
        MappingClassGroup.mk S.orientation ∅ r ∈ H ∧ StrictAnti v ∧
          ∀ t, (r : S.carrier ≃ₜ S.carrier) (γ t) = γ (v t))
    {f : markedDiffeomorphismGroup S.orientation (∅ : Set S.carrier)} {ε : ℝ}
    (hε : ε = 1 ∨ ε = -1)
    (hf : LoopHomotopic (fun t => (f : S.carrier ≃ₜ S.carrier) (γ t)) fun t => γ (ε * t)) :
    MappingClassGroup.mk S.orientation ∅ f ∈ H := by
  have := hS.connectedSpace
  obtain ⟨f', hf', him⟩ := exists_mk_eq_image_eq hsep D₁ D₂ hε hf
  exact hf' ▸ mk_mem_of_image_eq hg hS hsep hγH D₁ D₂ hswap him

end BordismPresentation.Separating
