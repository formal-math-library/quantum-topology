/-
A toral piece with a boundary group of finite index is Seifert fibred.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.NormalCyclic
import Canon.Lemmas.Manifold3.ThickenedTorus
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.BoundaryIndex
import Canon.Manifold3.Hyperbolisation.Proofs.Exceptional.Piece
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# Pieces that are virtually boundary are Seifert fibred

A toral piece with a boundary group of finite index is the product of the torus with the interval
or has connected boundary with a group of index two.  In the second case some class of infinite
order in the boundary group generates a normal subgroup: the square of a class outside, which is
central, or, if all these squares vanish, any class, as it is inverted by the classes outside.

Route: the twisted interval bundle is not identified; its fibration comes from the normal cyclic
subgroup theorem for geometrically atoroidal pieces.

## Main results

* `Subgroup.exists_zpowers_normal_of_index_eq_two`
* `TorusTheorem.nonempty_seifertFibration_of_isVirtuallyBoundary`
-/

open Set Function Topology
open Path.Homotopic.Quotient renaming mk → qmk
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open scoped unitInterval

namespace Subgroup

/-- A subgroup of index two isomorphic to `ℤ²` contains an element of infinite order that
generates a normal subgroup of the whole group. -/
theorem exists_zpowers_normal_of_index_eq_two {G : Type*} [Group G] {P : Subgroup G}
    (e : P ≃* Multiplicative (ℤ × ℤ)) (h2 : P.index = 2) :
    ∃ c ∈ P, ¬ IsOfFinOrder c ∧ (zpowers c).Normal := by
  have hcomm : ∀ a ∈ P, ∀ b ∈ P, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (e.injective (by rw [map_mul, map_mul, mul_comm]) :
      (⟨a, ha⟩ * ⟨b, hb⟩ : P) = ⟨b, hb⟩ * ⟨a, ha⟩)
  have hfin : ∀ a : P, a ≠ 1 → ¬ IsOfFinOrder (a : G) := fun a ha h =>
    not_isOfFinOrder_of_isMulTorsionFree (mt e.map_eq_one_iff.1 ha)
      (e.toMonoidHom.isOfFinOrder (Submonoid.isOfFinOrder_coe.1 h))
  have hnormal : ∀ c : G, (∀ g : G, g * c * g⁻¹ = c ∨ g * c * g⁻¹ = c⁻¹) →
      (zpowers c).Normal := fun c h => ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := mem_zpowers_iff.1 hn
    rw [← conj_zpow]
    rcases h g with h | h <;> rw [h]
    · exact zpow_mem (mem_zpowers c) k
    · exact zpow_mem (inv_mem (mem_zpowers c)) k⟩
  by_cases h : ∃ g, g ∉ P ∧ g * g ≠ 1
  · obtain ⟨g, hg, hg1⟩ := h
    have hc : g * g ∈ P := mul_self_mem_of_index_two h2 g
    refine ⟨g * g, hc, hfin ⟨_, hc⟩ fun e' => hg1 (congrArg Subtype.val e'),
      hnormal _ fun u => .inl ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    by_cases hu : u ∈ P
    · exact hcomm _ hu _ hc
    · have hv : g⁻¹ * u ∈ P := by
        rw [mul_mem_iff_of_index_two h2, inv_mem_iff]
        exact iff_of_false hg hu
      calc u * (g * g) = g * ((g⁻¹ * u) * (g * g)) := by group
        _ = g * ((g * g) * (g⁻¹ * u)) := by rw [hcomm _ hv _ hc]
        _ = g * g * u := by group
  · push Not at h
    have hp : (e.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))) ≠ 1 := by
      rw [ne_eq, map_eq_one_iff _ e.symm.injective]
      decide
    set c := e.symm (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)))
    refine ⟨c, c.2, hfin c hp, hnormal _ fun g => ?_⟩
    by_cases hg : g ∈ P
    · exact .inl (by rw [mul_inv_eq_iff_eq_mul]; exact hcomm _ hg _ c.2)
    · refine .inr ?_
      have hgc : g * c ∉ P := fun hm => hg ((mul_mem_cancel_right c.2).1 hm)
      rw [inv_eq_of_mul_eq_one_right (h g hg)]
      exact eq_inv_of_mul_eq_one_left (by rw [mul_assoc (g * c)]; exact h _ hgc)

end Subgroup

namespace TorusTheorem

open NormalSurfaces.TorusUniqueness (IsToralPiece IsVirtuallyBoundary
  isGeomAtoroidal_of_isVirtuallyBoundary)

/-- **A toral piece with a boundary group of finite index is Seifert fibred.** -/
theorem nonempty_seifertFibration_of_isVirtuallyBoundary {X : Type} [TopologicalSpace X]
    (hX : IsToralPiece X) (hXo : Manifold3.IsOrientableManifold X) (h : IsVirtuallyBoundary X) :
    Nonempty (Manifold3.SeifertFibration X) := by
  rcases h.product_or_index_eq_two hX with ⟨⟨e⟩⟩ | ⟨hconn, hidx⟩
  · exact ⟨((Manifold3.SeifertFibration.prodCircle Manifold3.ThickenedTorus.hasDiscNhds_annulus
        Manifold3.ThickenedTorus.isOrientableManifold).map
      { toFun := fun q => ((q.1.1, q.2), q.1.2)
        invFun := fun q => ((q.1.1, q.2), q.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }).map e.symm⟩
  have := hX.compactSpace
  have := hX.connectedSpace
  set Bd := Canon.manifoldBoundary 3 X with hBd
  let ι : C(Bd, X) := ⟨Subtype.val, continuous_subtype_val⟩
  have : ConnectedSpace Bd := isConnected_iff_connectedSpace.1 hconn
  have : LocallyPathConnectedSpace Bd :=
    (hX.isOrientableManifold.1.isClosedTopologicalManifold_boundary
      (m := 1)).isTopologicalManifoldWithBoundary.locallyPathConnectedSpace
  have : PathConnectedSpace Bd := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  obtain ⟨y₀, hy₀⟩ := hX.boundary_nonempty
  obtain ⟨t⟩ := hX.nonempty_torus y₀ hy₀
  let φ : Bd ≃ₜ Circle × Circle :=
    ((Homeomorph.setCongr (hconn.isPreconnected.connectedComponentIn hy₀)).symm).trans t
  obtain ⟨eT⟩ := NormalSurfaces.TorusUniqueness.nonempty_mulEquiv_torus (φ ⟨y₀, hy₀⟩)
  let e := (MonoidHom.ofInjective (hX.isPi1Injective ⟨y₀, hy₀⟩)).symm.trans
    ((MulEquiv.ofBijective _
      (Canon.fundamentalGroup_map_bijective_of_homeomorph φ ⟨y₀, hy₀⟩)).trans eT)
  obtain ⟨c, hcP, hc, hn⟩ := Subgroup.exists_zpowers_normal_of_index_eq_two e (hidx ⟨y₀, hy₀⟩)
  have := Subgroup.normal_of_index_eq_two (hidx ⟨y₀, hy₀⟩)
  refine nonempty_seifertFibration_of_normal hX hXo
    (isGeomAtoroidal_of_isVirtuallyBoundary hX h) y₀ c hc hn fun w => ?_
  set w₀ : Canon.Piece y₀ Bd := Canon.Piece.of hy₀ (qmk (Path.refl y₀))
  have hP : ∀ g ∈ (map ι ⟨y₀, hy₀⟩).range, g • w₀ = w₀ := by
    rintro g ⟨u, rfl⟩
    rw [Canon.Piece.smul_mk_eq_iff]
    refine ⟨u, ?_⟩
    show FundamentalGroup.fromPath ((qmk (Path.refl y₀)).trans (((map ι ⟨y₀, hy₀⟩ u).toPath).trans
      (qmk (Path.refl y₀)).symm)) = _
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
      ← Path.Homotopic.Quotient.mk_refl, ← Path.Homotopic.Quotient.mk_symm, Path.refl_symm,
      Path.Homotopic.Quotient.mk_refl]
    exact Path.Homotopic.Quotient.trans_refl _
  obtain ⟨g, rfl⟩ : ∃ g : FundamentalGroup X y₀, g • w₀ = w := by
    obtain ⟨y, hy, q, rfl⟩ := w.exists_of
    let η : Path (⟨y₀, hy₀⟩ : Bd) ⟨y, hy⟩ := PathConnectedSpace.somePath _ _
    let η' : Path y₀ y := η.map continuous_subtype_val
    refine ⟨(FundamentalGroup.fromPath (q.trans (qmk η').symm))⁻¹, ?_⟩
    rw [Canon.Piece.smul_of, inv_inv,
      ← Canon.Piece.of_trans hy₀ hy _ η' fun s => (η s).2]
    congr 1
    show ((q.trans (qmk η').symm).trans (qmk (Path.refl y₀))).trans (qmk η') = q
    rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hconj : g⁻¹ * c * g ∈ (map ι ⟨y₀, hy₀⟩).range := by
    simpa using Subgroup.Normal.conj_mem ‹_› c hcP g⁻¹
  conv_rhs => rw [← hP _ hconj, smul_smul]
  rw [smul_smul]
  group

end TorusTheorem
