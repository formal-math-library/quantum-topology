/-
The fundamental group of a surface of finite type has a reduced skein algebra.
-/
import Canon.Lemmas.CharacterVariety.FreeGroupReduced
import Canon.Lemmas.CharacterVariety.SurfaceGroup.SkeinReduced
import Canon.Lemmas.Knot.FibreGroup
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.PointPush.CentreTrivial

/-!
# Fundamental groups of surfaces of finite type

The fundamental group of a surface of finite type is finitely generated and the skein algebra of
the group over `ℂ` is reduced.

## Main results

* `Surface.IsOfType.fundamentalGroup_fg_and_isReduced`
-/

open scoped Manifold ContDiff

open Set

namespace Surface

open CharacterVariety

/-- The fundamental group of a surface of finite type is a free group of finite rank or a surface
group, so it is finitely generated and its skein algebra over `ℂ` is reduced. -/
theorem IsOfType.fundamentalGroup_fg_and_isReduced {S : Type*} [TopologicalSpace S] {g b p : ℕ}
    (h : IsOfType S g b p) (x : S) :
    Group.FG (FundamentalGroup S x) ∧
      IsReduced (GroupSkeinAlgebra ℂ (FundamentalGroup S x)) := by
  by_cases h0 : b + p = 0
  · have hT : IsOfType (standard g) g 0 0 :=
      isOfType_of_homeomorph_standard (Homeomorph.refl _)
    obtain ⟨f⟩ := h.nonempty_homotopyEquiv hT h0
    obtain ⟨e⟩ := nonempty_fundamentalGroup_standard_mulEquiv g (f x)
    let e' := (FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans e
    exact ⟨Group.fg_of_surjective (f := e'.symm.toMonoidHom.comp (PresentedGroup.mk _))
        (e'.symm.surjective.comp (PresentedGroup.mk_surjective _)),
      GroupSkeinAlgebra.isReduced_of_retract e'.toMonoidHom e'.symm.toMonoidHom
        (fun a => e'.symm_apply_apply a) (isReduced_groupSkeinAlgebra_surfaceRelator g)⟩
  · obtain ⟨m, hm⟩ : ∃ m, b + p = m + 1 := ⟨b + p - 1, by omega⟩
    rcases Nat.eq_zero_or_pos (g + m) with hz | hz
    · obtain ⟨rfl, rfl⟩ : g = 0 ∧ m = 0 := by omega
      have hD := isOfType_closedBall_euclidean
      have := hD.simplyConnectedSpace
      obtain ⟨f⟩ := h.nonempty_homotopyEquiv hD hm
      have hsub : Subsingleton (FundamentalGroup S x) :=
        (FundamentalGroup.mulEquivOfHomotopyEquiv f x).toEquiv.subsingleton
      exact ⟨Group.fg_of_surjective (f := (1 : FreeGroup (Fin 0) →* FundamentalGroup S x))
          fun a => ⟨1, Subsingleton.elim _ _⟩,
        GroupSkeinAlgebra.isReduced_of_retract 1 1 (fun a => Subsingleton.elim _ _)
          (isReduced_groupSkeinAlgebra_freeGroup (Fin 0))⟩
    · have hT : IsOfType ↥(BandModel.loneCarrier g m) g (m + 1) 0 :=
        (BandModel.isMarked_loneCarrier_outerChain hz).isOfType
      obtain ⟨f⟩ := h.nonempty_homotopyEquiv hT hm
      have : PathConnectedSpace ↥(BandModel.loneCarrier g m) :=
        isPathConnected_iff_pathConnectedSpace.1 (BandModel.isPathConnected_loneCarrier g m)
      have ha : BandModel.disc ⟨0, by simp⟩ ∈ range BandModel.disc := mem_range_self _
      obtain ⟨ψ, -⟩ := FundamentalGroup.exists_mulEquiv_freeGroup_of_disc_bands
        (isCompact_range BandModel.disc.continuous) BandModel.isSimplyConnected_range_disc
        (BandModel.loneBand g m) (BandModel.injective_loneBand g m)
        (fun _ _ hne => BandModel.disjoint_range_loneBand g m hne)
        (BandModel.range_loneBand_inter_range_disc g m) ha
      let e' := ((FundamentalGroup.mulEquivOfHomotopyEquiv f x).trans
        (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected (f x)
          ⟨_, mem_union_left _ ha⟩)).trans ψ
      exact ⟨Group.fg_of_surjective (f := e'.symm.toMonoidHom) e'.symm.surjective,
        GroupSkeinAlgebra.isReduced_of_retract e'.toMonoidHom e'.symm.toMonoidHom
          (fun a => e'.symm_apply_apply a) (isReduced_groupSkeinAlgebra_freeGroup _)⟩

end Surface
