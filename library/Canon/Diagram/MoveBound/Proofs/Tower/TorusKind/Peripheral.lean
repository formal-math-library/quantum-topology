/-
Subgroups that are virtually carried into the groups of boundary tori.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.ParallelTorus

/-!
# Peripheral groups of tori

A subgroup of the fundamental group of a piece is peripheral when along some path to the boundary
each of its elements has a power that comes from the boundary.  An inner torus with a peripheral
group is parallel to the boundary, and a torus parallel to the boundary has a peripheral group.
So a piece that is not geometrically atoroidal has an inner torus whose group is not peripheral,
and an inner torus whose group has powers of all elements of such a group is parallel to no
boundary torus.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsPeripheral`.
* `LowDimensionalTopology.Tower.IsPeripheral.exists_isParallelBy`.
* `LowDimensionalTopology.Tower.isPeripheral_of_isParallelBy`.
* `LowDimensionalTopology.Tower.exists_innerTorus_not_isPeripheral`.
-/

open Set Topology
open scoped unitInterval
open FundamentalGroup (map fundamentalGroupMulEquivOfPath)
open NormalSurfaces.TorusUniqueness

noncomputable section

namespace LowDimensionalTopology.Tower

variable {X : Type} [TopologicalSpace X]

/-- Along some path to the boundary each element of the subgroup has a power, other than the
trivial one, that comes from a loop of the boundary. -/
def IsPeripheral (x₀ : X) (K : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∃ (a : Canon.manifoldBoundary 3 X) (w : Path x₀ (a : X)), ∀ g ∈ K, ∃ k : ℕ, k ≠ 0 ∧
    fundamentalGroupMulEquivOfPath w g ^ k ∈
      (map (⟨Subtype.val, continuous_subtype_val⟩ : C(Canon.manifoldBoundary 3 X, X)) a).range

namespace IsPeripheral

variable {x₀ x₁ : X} {K K' : Subgroup (FundamentalGroup X x₀)}

/-- A subgroup with powers of all its elements in a peripheral one is peripheral. -/
theorem of_pow_mem (h : IsPeripheral x₀ K') (hK : ∀ g ∈ K, ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈ K') :
    IsPeripheral x₀ K := by
  obtain ⟨a, w, hw⟩ := h
  refine ⟨a, w, fun g hg => ?_⟩
  obtain ⟨k, hk, hgk⟩ := hK g hg
  obtain ⟨m, hm, hmem⟩ := hw _ hgk
  exact ⟨k * m, mul_ne_zero hk hm, by rwa [pow_mul, ← map_pow]⟩

/-- A change of the base point keeps being peripheral. -/
theorem map_path (h : IsPeripheral x₀ K) (p : Path x₀ x₁) :
    IsPeripheral x₁ (K.map (fundamentalGroupMulEquivOfPath p).toMonoidHom) := by
  obtain ⟨a, w, hw⟩ := h
  refine ⟨a, p.symm.trans w, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨k, hk, hgk⟩ := hw g hg
  refine ⟨k, hk, ?_⟩
  rw [MulEquiv.coe_toMonoidHom, FundamentalGroup.fundamentalGroupMulEquivOfPath_trans,
    FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
  exact hgk

/-- A conjugate of a peripheral subgroup is peripheral. -/
theorem map_conj (h : IsPeripheral x₀ K) (c : FundamentalGroup X x₀) :
    IsPeripheral x₀ (K.map (MulAut.conj c).toMonoidHom) := by
  obtain ⟨l, hl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath c)
  have : (MulAut.conj c).toMonoidHom = (fundamentalGroupMulEquivOfPath l).toMonoidHom :=
    MonoidHom.ext fun g => by
      rw [MulEquiv.coe_toMonoidHom, MulEquiv.coe_toMonoidHom,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_loop, hl]
  exact this ▸ h.map_path l

/-- **An inner torus with a peripheral group is parallel to the boundary.** -/
theorem exists_isParallelBy (hX : IsToralPiece X) {F : Set X} (hF : IsInnerTorus F) {x : F}
    (h : IsPeripheral (x : X) (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range) :
    ∃ a ∈ Canon.manifoldBoundary 3 X, ∃ W,
      IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W := by
  obtain ⟨a, w, hw⟩ := h
  exact ⟨a, a.2, exists_isParallelBy_of_commensurable hX hF x a w hw⟩

end IsPeripheral

/-- **A torus parallel to the boundary has a peripheral group.** -/
theorem isPeripheral_of_isParallelBy {F W : Set X} {a : X}
    (h : IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W) (x : F) :
    IsPeripheral (x : X) (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range := by
  obtain ⟨Φ, hΦ, -, h0, h1⟩ := h
  let e : Circle × Circle ≃ₜ F :=
    (hΦ.comp (isEmbedding_prodMkLeft (0 : I))).toHomeomorph.trans (Homeomorph.setCongr h0)
  obtain ⟨p, rfl⟩ := e.surjective x
  have hb : ∀ q, Φ (q, 1) ∈ Canon.manifoldBoundary 3 X := fun q =>
    connectedComponentIn_subset _ _ (h1 ▸ mem_range_self q)
  let ι₀ : C(Canon.manifoldBoundary 3 X, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let ιF : C(F, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let g₀ : C(Circle × Circle, Canon.manifoldBoundary 3 X) :=
    ⟨fun q => ⟨Φ (q, 1), hb q⟩, (hΦ.continuous.comp (by fun_prop)).subtype_mk _⟩
  let H : (ιF.comp (e : C(Circle × Circle, F))).Homotopy (ι₀.comp g₀) :=
    { toFun := fun z => Φ (z.2, z.1)
      continuous_toFun := hΦ.continuous.comp (by fun_prop)
      map_zero_left := fun q => rfl
      map_one_left := fun q => rfl }
  refine ⟨g₀ p, H.evalAt p, ?_⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨u, rfl⟩ := (Canon.fundamentalGroup_map_bijective_of_homeomorph e p).2 u
  refine ⟨1, one_ne_zero, map g₀ p u, ?_⟩
  rw [pow_one]
  exact ((Canon.fundamentalGroup_map_comp_apply ι₀ g₀ p u).symm.trans
    (FundamentalGroup.map_eq_mulEquivOfPath_evalAt H p u)).trans
      (congrArg _ (Canon.fundamentalGroup_map_comp_apply ιF (e : C(Circle × Circle, F)) p u))

/-- **A piece that is not geometrically atoroidal has an inner torus whose group is not
peripheral.** -/
theorem exists_innerTorus_not_isPeripheral (hX : IsToralPiece X) (h : ¬IsGeomAtoroidal X) :
    ∃ F : Set X, IsInnerTorus F ∧ ∀ x : F,
      ¬IsPeripheral (x : X) (map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range := by
  simp only [IsGeomAtoroidal, not_forall, exists_prop] at h
  obtain ⟨F, hF, hpar⟩ := h
  exact ⟨F, hF, fun x hx => hpar (hx.exists_isParallelBy hX hF)⟩

/-- **An inner torus with powers of a group that is not peripheral is parallel to no boundary
torus.** -/
theorem not_isParallelBy_of_pow_mem {F : Set X} {x : F} {x₀ : X} (p : Path (x : X) x₀)
    {K : Subgroup (FundamentalGroup X x₀)} (hK : ¬IsPeripheral x₀ K)
    (hpow : ∀ g ∈ K, ∃ k : ℕ, k ≠ 0 ∧ g ^ k ∈
      ((map (⟨Subtype.val, continuous_subtype_val⟩ : C(F, X)) x).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom)) :
    ∀ a W, ¬IsParallelBy F (connectedComponentIn (Canon.manifoldBoundary 3 X) a) W := fun _ _ h =>
  hK (((isPeripheral_of_isParallelBy h x).map_path p).of_pow_mem hpow)

end LowDimensionalTopology.Tower
