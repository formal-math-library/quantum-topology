/-
The group of a Seifert fibred piece in space with one boundary torus.
-/
import Canon.Bridge.Proofs.TorusTheorem.Fibre.Kernel
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.KillingClass
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Meridian
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.PieceGroup

/-!
# Seifert fibred pieces with one boundary torus

A Seifert fibred piece in space with one boundary torus has a meridian: a class of the torus that
normally generates the group.  So its base is a disc with at most two cones of coprime orders, and
the homomorphism to the integers that is one on the meridian has the product of the orders as its
absolute value on the fibre.

## Main results

* `LowDimensionalTopology.Tower.exists_meridian_borderedGroup`

This file contains auxiliary lemmas only.
-/

open Set Topology FundamentalGroup Manifold3 NormalSurfaces.SeifertClass
open LowDimensionalTopology.SeifertBordered
open NormalSurfaces.TorusUniqueness (IsToralPiece)
open NormalSurfaces.TorusFamily (IsOrbitClass)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- A group that one element normally generates and that has a non-trivial homomorphism to the
integers has one with value one on the element. -/
theorem exists_hom_eq_ofAdd_one {G : Type*} [Group G] {x : G}
    (htop : Subgroup.normalClosure ({x} : Set G) = ⊤) {ψ : G →* Multiplicative ℤ} (hψ : ψ ≠ 1) :
    ∃ F : G →* Multiplicative ℤ, F x = Multiplicative.ofAdd 1 := by
  set d := (ψ x).toAdd
  have hdvd : ∀ y, d ∣ (ψ y).toAdd := fun y => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (show ψ y ∈ Subgroup.zpowers (ψ x) from
      (htop ▸ Subgroup.normalClosure_le_normal (N := (Subgroup.zpowers (ψ x)).comap ψ)
        (singleton_subset_iff.2 (Subgroup.mem_zpowers (ψ x)))) (Subgroup.mem_top y))
    exact ⟨k, by rw [← hk, toAdd_zpow, smul_eq_mul, mul_comm]⟩
  have hd : d ≠ 0 := fun h0 => hψ (MonoidHom.ext fun y =>
    Multiplicative.toAdd.injective (zero_dvd_iff.1 (h0 ▸ hdvd y)))
  refine ⟨MonoidHom.mk' (fun y => .ofAdd ((ψ y).toAdd / d)) fun y z => ?_, ?_⟩
  · rw [map_mul, toAdd_mul, Int.add_ediv_of_dvd_left (hdvd y), ofAdd_add]
  · exact congrArg Multiplicative.ofAdd (Int.ediv_self hd)

variable {P : Set (EuclideanSpace ℝ (Fin 3))}

/-- **The meridian of a Seifert fibred piece.**  The group of a Seifert fibred piece in space with
one boundary torus is that of a disc with at most two cones of coprime orders, an element of the
torus normally generates it, and the fibre winds around that element as often as the product of
the orders. -/
theorem exists_meridian_borderedGroup (hX : IsToralPiece P)
    (hone : IsConnected (TopManifold.boundary 3 P)) (S : SeifertFibration P) (x₀ : P) :
    ∃ (r : ℕ) (α : Fin r → ℕ) (β : Fin r → ℤ) (φ : C(Circle × Circle, P))
      (p : Path (φ (1, 1)) x₀) (e : FundamentalGroup P x₀ ≃* BorderedGroup true 0 1 α β)
      (x : FundamentalGroup P x₀) (F : FundamentalGroup P x₀ →* Multiplicative ℤ),
      r ≤ 2 ∧ (∀ i, 2 ≤ α i) ∧ (∀ i, IsCoprime (α i : ℤ) (β i)) ∧
      (Pairwise fun i k => Nat.Coprime (α i) (α k)) ∧
      IsClosedEmbedding φ ∧ range φ = TopManifold.boundary 3 P ∧
      (∀ a b, S.fibres (φ a) (φ b) ↔ a.1 = b.1) ∧
      (∀ t, IsOrbitClass S t → e t = fibre ∨ e t = fibre⁻¹) ∧
      ((FundamentalGroup.map φ (1, 1)).range.map
        (fundamentalGroupMulEquivOfPath p).toMonoidHom).map e.toMonoidHom = peripheralSubgroup 0 ∧
      e x ∈ peripheralSubgroup 0 ∧ Subgroup.normalClosure {x} = ⊤ ∧
      F x = Multiplicative.ofAdd 1 ∧
      ∀ t, IsOrbitClass S t → (F t).toAdd.natAbs = ∏ i, α i := by
  have := hX.compactSpace
  have := hX.connectedSpace
  have hman : TopManifold.IsTopologicalManifold 3 P :=
    TopManifold.IsTopologicalManifold.ofOther hX.isOrientableManifold.1
  have := hman.pathConnectedSpace
  obtain ⟨ε, g, r, n, α, β, φ, e, hn, hg, hα, hco, hφ, hdis, hcov, hfib, horb, hper⟩ :=
    Chambers.exists_borderedGroup hX S x₀
  -- one torus
  obtain rfl : n = 1 := by
    by_contra h1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ n by omega)
    let j : Fin (2 + m) := ⟨1, by omega⟩
    obtain ⟨z, -, hz0, hz1⟩ := isPreconnected_closed_iff.1 hone.isPreconnected
      (range (φ 0)) (⋃ i ∈ {i | i ≠ 0}, range (φ i)) (hφ 0).isClosed_range
      ((toFinite _).isClosed_biUnion fun i _ => (hφ i).isClosed_range)
      (by
        rw [← hcov]
        exact iUnion_subset fun i => by
          by_cases hi : i = 0
          · exact hi ▸ subset_union_left
          · exact fun y hy => Or.inr (mem_biUnion hi hy))
      ⟨φ 0 (1, 1), hcov ▸ mem_iUnion_of_mem 0 (mem_range_self _), mem_range_self _⟩
      ⟨φ j (1, 1), hcov ▸ mem_iUnion_of_mem j (mem_range_self _),
        mem_biUnion (show j ≠ 0 from Fin.ne_of_val_ne one_ne_zero) (mem_range_self _)⟩
    obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.1 hz1
    exact disjoint_left.1 (hdis hi) hzi hz0
  have hr : range (φ 0) = TopManifold.boundary 3 P := by
    rw [← hcov]
    exact Subset.antisymm (subset_iUnion (fun i => range (φ i)) 0)
      (iUnion_subset fun i => by rw [Fin.fin_one_eq_zero i])
  obtain ⟨p, hp⟩ := hper 0
  -- the meridian
  obtain ⟨δ, hδ, -⟩ := exists_killing_class (isCompact_iff_compactSpace.2 hX.compactSpace)
    (isConnected_iff_connectedSpace.2 hX.connectedSpace) hman (φ 0) (hφ 0).isEmbedding hr
  let m := fundamentalGroupMulEquivOfPath p
  set x := m (map (φ 0) (1, 1) δ) with hx
  have htop : Subgroup.normalClosure ({x} : Set (FundamentalGroup P x₀)) = ⊤ := by
    rw [hx, ← Subgroup.map_top_of_surjective m.toMonoidHom m.surjective, ← hδ,
      Subgroup.map_normalClosure _ _ m.surjective, image_singleton]
    rfl
  have hex : e x ∈ peripheralSubgroup 0 := hp ▸ ⟨_, ⟨δ, rfl⟩, rfl⟩
  have htop' : Subgroup.normalClosure ({e x} : Set (BorderedGroup ε g 1 α β)) = ⊤ := by
    rw [← Subgroup.map_top_of_surjective e.toMonoidHom e.surjective, ← htop,
      Subgroup.map_normalClosure _ _ e.surjective, image_singleton]
    rfl
  obtain ⟨rfl, rfl, hr2, htwo, hdeg⟩ := exists_meridian_data hα hco hg hex htop'
  have hcop : Pairwise fun i k => Nat.Coprime (α i) (α k) := by
    by_cases h : 2 ≤ r
    · exact (htwo h).2
    · exact fun i k hik => (hik (Fin.ext (by omega))).elim
  obtain ⟨y, ψ, γ, -, hψ⟩ := TorusTheorem.exists_hom_ne_one_on_boundary hX
  obtain ⟨η⟩ : Nonempty (Path x₀ (y : P)) := PathConnectedSpace.joined _ _
  obtain ⟨F, hF⟩ := exists_hom_eq_ofAdd_one htop
    (ψ := ψ.comp (fundamentalGroupMulEquivOfPath η).toMonoidHom) fun h => hψ <| by
      obtain ⟨γ', rfl⟩ := (fundamentalGroupMulEquivOfPath η).surjective γ
      exact DFunLike.congr_fun h γ'
  refine ⟨r, α, β, φ 0, p, e, x, F, hr2, hα, hco, hcop, hφ 0, hr, hfib 0, horb,
    (Subgroup.map_map _ _ _).trans hp, hex, htop, hF, fun t ht => ?_⟩
  have h := hdeg (F.comp e.symm.toMonoidHom) ((congrArg F (e.symm_apply_apply x)).trans hF)
  rcases horb t ht with he | he
  · rwa [← he, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply] at h
  · rw [← inv_inv (fibre (ε := true) (g := 0) (n := 1) (α := α) (β := β)), ← he, map_inv,
      MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, e.symm_apply_apply, toAdd_inv,
      Int.natAbs_neg] at h
    exact h

end LowDimensionalTopology.Tower
