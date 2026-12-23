/-
The number of branch points of a double covering of the sphere by a closed surface.
-/
import Canon.Bridge.Proofs.Algebra.IndexTwoFree
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FundamentalGroup.MapOfEqHomotopy
import Canon.Lemmas.Surface.KernelCovering
import Canon.Lemmas.Surface.PuncturedBasis.Basic
import Canon.Lemmas.Surface.PuncturedType

/-!
# Branch points of double coverings of the sphere

A closed surface of genus `g` without `m + 1` points has a free fundamental group on `2 g + m`
generators. If the surface covers the sphere twice, branched at these points, the group is a
subgroup of index two of a free group on `m` generators, so `2 g + m = 2 m - 1`.

## Main results

* `Checks.SurfaceInvolution.nonempty_mulEquiv_freeGroup_compl`
* `Checks.SurfaceInvolution.ncard_eq_of_double_cover`
-/

open Set Function Topology Metric

namespace Checks.SurfaceInvolution

/-- A closed surface without finitely many points is a punctured surface. -/
theorem isPuncturedSurface_val {S : Type*} [TopologicalSpace S] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) {U : Set S} (hU : Uᶜ.Finite) :
    Surface.IsPuncturedSurface (Subtype.val : U → S) g Uᶜ.ncard := by
  have := hS.t2Space
  exact ⟨hS, (compl_compl U ▸ hU.isClosed.isOpen_compl).isOpenEmbedding_subtypeVal,
    by rwa [Subtype.range_coe], by rw [Subtype.range_coe]⟩

/-- The group of a closed surface of genus `g` without `m + 1` points is free on `2 g + m`
generators. -/
theorem nonempty_mulEquiv_freeGroup_compl {S : Type*} [TopologicalSpace S] {g m : ℕ}
    (hS : Surface.IsOfType S g 0 0) {U : Set S} (hU : Uᶜ.ncard = m + 1) (x : U) :
    Nonempty (FundamentalGroup U x ≃* FreeGroup (Fin (2 * g + m))) := by
  have := hS.t2Space
  have hp := hU ▸ isPuncturedSurface_val hS (finite_of_ncard_ne_zero (by omega : Uᶜ.ncard ≠ 0))
  obtain ⟨D, hD, hdisj, hr⟩ := hp.exists_centred_discs
  obtain ⟨ψ, -⟩ := Surface.exists_mulEquiv_freeGroup_punctured hS hp.2.1.isEmbedding hD
    (fun i j hij => (hdisj hij).mono (image_subset_range _ _) (image_subset_range _ _)) hr x
  exact ⟨ψ.trans (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq (by simp; omega)))⟩

/-- **Branch points of a double covering of the sphere.** If a map of a closed surface of genus `g`
onto a sphere is a covering with two sheets off the images of the points of a finite non-empty set,
over each of which there is one point, then the set has `2 g + 2` points. -/
theorem ncard_eq_of_double_cover {S Q : Type*} [TopologicalSpace S] [TopologicalSpace Q] {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hQ : Surface.IsOfType Q 0 0 0) {π : S → Q} {F : Set S}
    (hfin : F.Finite) (hne : F.Nonempty) (hinj : InjOn π F) (hpre : π ⁻¹' (π '' F) = F)
    (hcov : IsCoveringMapOn π (π '' F)ᶜ) (h2 : ∀ x ∉ F, (π ⁻¹' {π x}).ncard = 2) :
    F.ncard = 2 * g + 2 := by
  obtain ⟨m, hm⟩ : ∃ m, F.ncard = m + 1 :=
    ⟨F.ncard - 1, by have := (ncard_pos hfin).2 hne; omega⟩
  set U : Set Q := (π '' F)ᶜ
  have hq : IsCoveringMap (U.restrictPreimage π) := hcov.isCoveringMap_restrictPreimage
  have hUF : (π ⁻¹' U)ᶜ = F := by rw [preimage_compl, compl_compl, hpre]
  have hUm : Uᶜ.ncard = m + 1 := by rw [compl_compl, hinj.ncard_image, hm]
  have hEm : (π ⁻¹' U)ᶜ.ncard = m + 1 := by rw [hUF, hm]
  have : PathConnectedSpace (π ⁻¹' U) :=
    (isPuncturedSurface_val hS (hUF ▸ hfin)).isOfType.pathConnectedSpace
  obtain ⟨x⟩ : Nonempty (π ⁻¹' U) := inferInstance
  have hcard : Nat.card (U.restrictPreimage π ⁻¹' {U.restrictPreimage π x}) = 2 := by
    rw [← h2 x.1 fun hx => hUF.symm.subset hx x.2, ← Nat.card_coe_set_eq]
    exact Nat.card_congr
      { toFun := fun z => ⟨z.1.1, congrArg Subtype.val z.2⟩
        invFun := fun w => ⟨⟨w.1, (show π w.1 ∈ U from
          (show π w.1 = π x.1 from w.2).symm ▸ (show π x.1 ∈ U from x.2))⟩, Subtype.ext w.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨χ, hχ, hker⟩ := hq.exists_monoidHom_zmod_two hcard ⟨x, rfl⟩
  obtain ⟨e⟩ := nonempty_mulEquiv_freeGroup_compl hS hEm x
  obtain ⟨e'⟩ := nonempty_mulEquiv_freeGroup_compl hQ hUm (U.restrictPreimage π x)
  obtain ⟨k⟩ := FreeGroup.nonempty_ker_mulEquiv e' χ hχ
  let θ := FundamentalGroup.map ⟨U.restrictPreimage π, hq.continuous⟩ x
  have hθ : Injective θ := fun _ _ h => hq.injective_path_homotopic_map _ _ h
  have hr : θ.range = χ.ker := by
    ext γ
    rw [MonoidHom.mem_ker, ← hker γ, ← hq.mem_range_mapOfEq_iff ⟨x, rfl⟩ γ]
    exact exists_congr fun δ => Eq.congr_left (FundamentalGroup.mapOfEq_rfl_apply _ δ).symm
  have hfree := Fintype.card_congr (Equiv.ofFreeGroupEquiv
    ((e.symm.trans (MonoidHom.ofInjective hθ)).trans ((MulEquiv.subgroupCongr hr).trans k)))
  rw [Fintype.card_fin, Fintype.card_fin] at hfree
  have hm0 : m ≠ 0 := by
    rintro rfl
    have : IsEmpty (Fin (2 * 0 + 0)) := inferInstanceAs (IsEmpty (Fin 0))
    have := e'.injective.subsingleton
    exact hχ (MonoidHom.ext fun γ => by rw [Subsingleton.elim γ 1, map_one, map_one])
  omega

end Checks.SurfaceInvolution
