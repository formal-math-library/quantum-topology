/-
The kernel of the degree when both sides of the surface carry the group of its complement.
-/
import Canon.Bridge.Proofs.Manifold3.CutHNN
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.BandPreimage
import Canon.Bridge.Proofs.Manifold3.CyclicSurgery.BoundarySlope.Longitude.StableLetter.Split
import Canon.Bridge.Proofs.Manifold3.TopSurface.Class
import Canon.Lemmas.GroupTheory.StableLetterKernel

/-!
# The kernel of a fibred class

When both sides of a surface that does not separate carry the group of its complement, the
manifold has the group of a bundle over the circle, so a map to the circle that avoids `1` off
the surface and has degree one on some loop has a finitely generated kernel.  The levels carry
the group of the complement when, pulled back along a map homotopic to the identity with a
section, they carry that of the pulled back outside of the band.

## Main results

* `CyclicSurgery.fg_ker_windingHom_of_surjective_sides`
* `CyclicSurgery.surjective_map_sideMap_of_preimage`
-/

open Set Function Topology
open scoped unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

noncomputable section

namespace CyclicSurgery

variable {M : Type} [TopologicalSpace M] [T2Space M] (C : Canon.TwoSidedCut M)

/-- The outside of the band carries the group of the complement of the surface. -/
theorem surjective_map_compl_band {B : Set M} (hB : B = (collarBand C (Ioo (-1) 1))ᶜ)
    (hBC : B ⊆ C.surfaceᶜ) (x : B) :
    Surjective (FundamentalGroup.map (⟨inclusion hBC, continuous_inclusion hBC⟩ :
      C(B, ↥C.surfaceᶜ)) x) := by
  subst hB
  obtain ⟨H, h0, h1, hfix⟩ := exists_push_compl_collarBand C
  intro g
  induction g using Path.Homotopic.Quotient.ind with | mk p => ?_
  have hx : ∀ t, (H (t, inclusion hBC x) : M) = x := fun t => by
    rw [hfix t _ x.2]
  let w : Path x x :=
    { toFun := fun t => ⟨H (1, p t), h1 _⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext (by rw [p.source]; exact hx 1)
      target' := Subtype.ext (by rw [p.target]; exact hx 1) }
  refine ⟨FundamentalGroup.fromPath (qmk w), (Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun v => H (v.1, p v.2)
    map_zero_left := fun t => h0 _
    map_one_left := fun t => Subtype.ext rfl
    prop' := fun s t ht => ?_ }⟩).symm⟩
  have hp : p t = inclusion hBC x := by
    rcases ht with rfl | rfl
    exacts [p.source, p.target]
  show H (s, p t) = p t
  rw [hp, hfix s _ x.2]

/-- **A side from a pulled back level.**  A path connected set over the level `a` that carries the
group of the pulled back outside of the band makes the side at `a` carry the group of the
complement. -/
theorem surjective_map_sideMap_of_preimage {R e : C(M, M)}
    (hR : R.Homotopic (ContinuousMap.id M)) (he : ∀ y, R (e y) = y)
    (hS : IsPathConnected C.surface) {Q F : Set M} (hQ : Q = R ⁻¹' (collarBand C (Ioo (-1) 1))ᶜ)
    (hQc : IsPathConnected Q) (hQi : Manifold3.IsPi1Injective Q) {a : ℝ} (ha : a ≠ 0)
    (hF : F = R ⁻¹' collarBand C {a}) (hFQ : F ⊆ Q) (y : F)
    (hy : Surjective (FundamentalGroup.map
      (⟨inclusion hFQ, continuous_inclusion hFQ⟩ : C(F, Q)) y))
    (s : C.surface) : Surjective (FundamentalGroup.map (C.sideMap ha) s) := by
  subst hQ hF
  set B := (collarBand C (Ioo (-1) 1))ᶜ
  have hBC : B ⊆ C.surfaceᶜ := compl_subset_compl.2 (by
    rw [surface_eq_collarBand]
    exact collarBand_mono C (by norm_num))
  let coord : C(R ⁻¹' collarBand C {a}, C.surface) :=
    ⟨fun z => (C.coord ⟨R z, image_subset_range _ _ z.2⟩).1, continuous_fst.comp
      (C.continuous_coord.comp ((R.continuous.comp continuous_subtype_val).subtype_mk _))⟩
  let j : C(R ⁻¹' collarBand C {a}, R ⁻¹' B) := ⟨inclusion hFQ, continuous_inclusion hFQ⟩
  let k : C(B, ↥C.surfaceᶜ) := ⟨inclusion hBC, continuous_inclusion hBC⟩
  have hkey : (C.sideMap ha).comp coord = (k.comp (R.restrictPreimage B)).comp j :=
    ContinuousMap.ext fun z => Subtype.ext <| by
      obtain ⟨⟨u, t⟩, ⟨-, ht⟩, hz⟩ := z.2
      obtain rfl : t = a := ht
      show C.collar ((C.coord ⟨R z, _⟩).1, t) = R z
      rw [show C.coord ⟨R z, image_subset_range _ _ z.2⟩ = (u, t) from
        C.isOpenEmbedding.injective ((C.collar_coord _).trans hz.symm)]
      exact hz
  have hsurj : Surjective (FundamentalGroup.map (C.sideMap ha) (coord y)) := by
    refine Surjective.of_comp (g := FundamentalGroup.map coord y) ?_
    have h1 : Surjective (FundamentalGroup.map ((k.comp (R.restrictPreimage B)).comp j) y) := by
      intro d
      obtain ⟨v, rfl⟩ := surjective_map_compl_band C rfl hBC _ d
      obtain ⟨u, rfl⟩ := (bijective_map_restrictPreimage hR he hQc hQi (j y)).2 v
      obtain ⟨w, rfl⟩ := hy u
      refine ⟨w, ?_⟩
      rw [FundamentalGroup.map_comp_apply, FundamentalGroup.map_comp_apply]
    intro d
    suffices ∀ f, f = (C.sideMap ha).comp coord → Surjective (FundamentalGroup.map f y) by
      obtain ⟨w, hw⟩ := this _ rfl d
      exact ⟨w, by rw [comp_apply, ← FundamentalGroup.map_comp_apply]; exact hw⟩
    rintro f rfl
    exact hkey ▸ h1
  have := isPathConnected_iff_pathConnectedSpace.1 hS
  intro d
  obtain ⟨p⟩ := PathConnectedSpace.joined (coord y) s
  obtain ⟨u, hu⟩ := hsurj
    ((FundamentalGroup.fundamentalGroupMulEquivOfPath (p.map (C.sideMap ha).continuous)).symm d)
  refine ⟨FundamentalGroup.fundamentalGroupMulEquivOfPath p u, ?_⟩
  rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hu]
  exact (FundamentalGroup.fundamentalGroupMulEquivOfPath _).apply_symm_apply d

/-- **The kernel.**  If both sides carry the finitely generated group of the complement, a class
onto the integers of a map that avoids `1` off the surface has finitely generated kernel. -/
theorem fg_ker_windingHom_of_surjective_sides [PathConnectedSpace M]
    [LocallyPathConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hinj : Canon.IsPi1Injective C.surface) (hS : IsPathConnected C.surface)
    (hcompl : IsPreconnected C.surfaceᶜ) (f : C(M, Circle)) (hf : ∀ y ∉ C.surface, f y ≠ 1)
    {x : M} (hxC : x ∈ C.surfaceᶜ) [Group.FG (FundamentalGroup ↥C.surfaceᶜ ⟨x, hxC⟩)]
    (hsurj : Surjective (Canon.windingHom f x))
    (hm : ∀ s, Surjective (FundamentalGroup.map (C.sideMap (by norm_num : (-1 : ℝ) ≠ 0)) s))
    (hp : ∀ s, Surjective (FundamentalGroup.map (C.sideMap (one_ne_zero : (1 : ℝ) ≠ 0)) s)) :
    (Canon.windingHom f x).ker.FG := by
  obtain ⟨s, hs⟩ := hS.nonempty
  have : PathConnectedSpace ↥C.surfaceᶜ := isPathConnected_iff_pathConnectedSpace.1
    (C.isCompact.isClosed.isOpen_compl.isConnected_iff_isPathConnected.1 ⟨⟨x, hxC⟩, hcompl⟩)
  let πm := PathConnectedSpace.somePath (⟨x, hxC⟩ : ↥C.surfaceᶜ)
    (C.sideMap (by norm_num : (-1 : ℝ) ≠ 0) ⟨s, hs⟩)
  let πp := PathConnectedSpace.somePath (⟨x, hxC⟩ : ↥C.surfaceᶜ)
    (C.sideMap (one_ne_zero : (1 : ℝ) ≠ 0) ⟨s, hs⟩)
  obtain ⟨θ, hconj, -, hbij⟩ := C.exists_hnn_bijective_of_isPi1Injective hxC one_ne_zero
    (by norm_num) πp πm rfl rfl (smallLoops_of_nice (nice_of_isTopologicalManifold hM))
    (isPathConnected_iff_pathConnectedSpace.1 hS) hM.toOther hinj
  set ι := C.complHom hxC
  set t := C.crossing hxC one_ne_zero (by norm_num) πp πm
  obtain ⟨a, ha, -⟩ := IsBandSplit.exists_angle_lift
    (f.comp (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M))) fun y => hf y y.2
  have hι : ∀ u, Canon.windingHom f x (ι u) = 1 := fun u => by
    refine (Canon.windingHom_map f ⟨Subtype.val, continuous_subtype_val⟩ ⟨x, hxC⟩ u).symm.trans ?_
    rw [Canon.windingHom_eq_one_of_lift _ a ha]
    rfl
  -- the degree of the stable letter generates all degrees
  obtain ⟨g, hg⟩ := hsurj (Multiplicative.ofAdd 1)
  obtain ⟨g, rfl⟩ := hbij.2 g
  have hmem : ∀ g, Canon.windingHom f x (HNNExtension.lift ι t hconj g) ∈
      Subgroup.zpowers (Canon.windingHom f x t) := fun g => by
    induction g using HNNExtension.induction_on with
    | of u => simp [hι]
    | t => simp
    | mul a b ha hb =>
      rw [map_mul, map_mul]
      exact mul_mem ha hb
    | inv a ha => simpa using ha
  obtain ⟨k, hk⟩ := hmem g
  have h1 : k * (Canon.windingHom f x t).toAdd = 1 := by
    simpa using congrArg Multiplicative.toAdd (hk.trans hg)
  refine HNNExtension.fg_ker_of_top hbij ?_ ?_ hι ?_
  · exact MonoidHom.range_eq_top.2
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath πm).symm.surjective.comp (hm _))
  · exact MonoidHom.range_eq_top.2
      ((FundamentalGroup.fundamentalGroupMulEquivOfPath πp).symm.surjective.comp (hp _))
  · rcases Int.eq_one_or_neg_one_of_mul_eq_one' h1 with ⟨-, h⟩ | ⟨-, h⟩
    · exact .inl (Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd 1).symm))
    · exact .inr (Multiplicative.toAdd.injective (h.trans (toAdd_ofAdd (-1)).symm))

end CyclicSurgery

end
