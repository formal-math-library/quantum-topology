/-
An element fixes at most one plane over the boundary.
-/
import Canon.Bridge.Proofs.TorusTheorem.Homology.ToralPlaneSystem
import Canon.Bridge.Proofs.TorusTheorem.Malnormal.Separated
import Canon.Bridge.Proofs.TorusTheorem.Malnormal.Strip
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Separation

/-!
# The planes over the boundary are malnormal

Let a toral piece not be virtually boundary and let each free abelian group of rank two fix a
plane over the boundary.  Then planes with commensurable stabilisers agree, two planes with a
common translation have a strip function, and an element other than the unit fixes at most one
plane.

Route: the annulus theorem is replaced by the flux of strip functions and a nested cut of the
centraliser modulo the element.

## Main results

* `TorusTheorem.eq_of_relIndex_stabilizer_ne_zero`: commensurable stabilisers.
* `TorusTheorem.eq_of_smul_eq_of_toral`: malnormality.
-/

open Canon Function
open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary)
open Path.Homotopic.Quotient renaming mk → qmk

namespace TorusTheorem

variable {X : Type} [TopologicalSpace X]

/-- Outside the exceptional case two planes with commensurable stabilisers agree. -/
theorem eq_of_relIndex_stabilizer_ne_zero (hX : IsToralPiece X) (hvb : ¬ IsVirtuallyBoundary X)
    {x₀ : X} (u v : Piece x₀ (manifoldBoundary 3 X))
    (h : (MulAction.stabilizer (FundamentalGroup X x₀) u).relIndex
      (MulAction.stabilizer (FundamentalGroup X x₀) v) ≠ 0) : u = v := by
  obtain ⟨x, hx, q, rfl⟩ := u.exists_of
  obtain ⟨y, hy, q', rfl⟩ := v.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  obtain ⟨γ', rfl⟩ := Path.Homotopic.Quotient.mk_surjective q'
  let ι : C(manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have hstab : ∀ {z : X} (hz : z ∈ manifoldBoundary 3 X) (δ : Path x₀ z),
      MulAction.stabilizer (FundamentalGroup X x₀) (Piece.of hz (qmk δ)) =
        (FundamentalGroup.map ι ⟨z, hz⟩).range.map
          (FundamentalGroup.fundamentalGroupMulEquivOfPath δ).symm.toMonoidHom :=
    fun hz δ => (Subgroup.ext fun g =>
      MulAction.mem_stabilizer_iff.trans (Piece.smul_mk_eq_iff g hz δ)).trans
      (MonoidHom.range_comp _ _)
  let l : Path ((⟨x, hx⟩ : manifoldBoundary 3 X) : X)
      ((⟨y, hy⟩ : manifoldBoundary 3 X) : X) :=
    γ.symm.trans γ'
  have hl : (FundamentalGroup.fundamentalGroupMulEquivOfPath γ').toMonoidHom.comp
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom =
        (FundamentalGroup.fundamentalGroupMulEquivOfPath l).toMonoidHom := by
    refine MonoidHom.ext fun g => ?_
    obtain ⟨f, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective g
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply]
    rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
      FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  have hrel : ((FundamentalGroup.map ι ⟨x, hx⟩).range.map
      (FundamentalGroup.fundamentalGroupMulEquivOfPath l).toMonoidHom).relIndex
        (FundamentalGroup.map ι ⟨y, hy⟩).range ≠ 0 := by
    rw [hstab hx γ, hstab hy γ', ← Subgroup.relIndex_map_map_of_injective
      (f := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ').toMonoidHom) _ _
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ').injective] at h
    simp only [Subgroup.map_map, hl] at h
    convert h
    exact ((congrArg (fun f => Subgroup.map f _) (MonoidHom.ext fun g =>
      (FundamentalGroup.fundamentalGroupMulEquivOfPath γ').apply_symm_apply g)).trans
        (Subgroup.map_id _)).symm
  obtain ⟨η, hη⟩ :=
    NormalSurfaces.TorusUniqueness.exists_path_boundary_of_relIndex_ne_zero hX hvb l hrel
  refine Piece.of_eq_of_iff.2 ⟨η.map continuous_subtype_val, fun t => (η t).2, ?_⟩
  rw [Path.Homotopic.Quotient.eq.2 hη]
  simp only [l, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

/-- **Malnormality of the planes.**  In a toral piece that is not virtually boundary, and in which
each free abelian group of rank two fixes a plane, only the unit fixes two planes. -/
theorem eq_of_smul_eq_of_toral (hX : IsToralPiece X) (hvb : ¬ IsVirtuallyBoundary X) {x₀ : X}
    (hper : ∀ A : Subgroup (FundamentalGroup X x₀),
      Nonempty (A ≃* Multiplicative (ℤ × ℤ)) →
      ∃ w : Piece x₀ (manifoldBoundary 3 X), ∀ a ∈ A, a • w = w)
    {g : FundamentalGroup X x₀} (hg : g ≠ 1) {u v : Piece x₀ (manifoldBoundary 3 X)}
    (hu : g • u = u) (hv : g • v = v) : u = v := by
  obtain ⟨_, _, T, _, p, κ, _, K, ρ, coord, hP, -⟩ :=
    exists_isLiftedPiece (isBoundedPiece_of_isToralPiece hX) (fun _ : Unit => Set.univ)
      (fun _ => isOpen_univ) (Set.iUnion_const _)
  obtain ⟨w₀, rfl⟩ := hP.universal.surjective x₀
  have hS := isPlaneSystem hX (p w₀)
  have hnv := eq_of_relIndex_stabilizer_ne_zero hX hvb (x₀ := p w₀)
  exact eq_of_smul_eq_of_isStrip hS hnv hper
    (fun f a b hf ha hb hab => hP.exists_strip w₀ hS hnv hf ha hb hab) hg hu hv

end TorusTheorem
