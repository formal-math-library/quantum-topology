/-
The plane without finitely many points of the real axis.
-/
import Canon.Lemmas.FundamentalGroup.GreatCircle
import Canon.Lemmas.Jacobi.AttachingPoints
import Canon.Other.Proofs.Lemmas.Topology.Plane.AxisPunctures
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The fundamental group of a punctured plane

## Main results

* `WaldhausenSphere.pathConnectedSpace_puncturedPlane`: the plane without finitely many real
  points is path connected.
* `WaldhausenSphere.isFreeGroup_puncturedPlane`: its fundamental groups are free.
* `WaldhausenSphere.nonempty_mulEquiv_freeGroup_complement`: with `g` punctures the group is free
  of rank `g`.
-/

open Set

noncomputable section

namespace WaldhausenSphere

/-- The plane without countably many points is path connected. -/
theorem pathConnectedSpace_compl {S : Set ℂ} (hS : S.Countable) : PathConnectedSpace ↥Sᶜ :=
  isPathConnected_iff_pathConnectedSpace.1 (hS.isPathConnected_compl_of_one_lt_rank
    (by rw [Complex.rank_real_complex]; norm_num))

/-- The plane without finitely many real points is path connected. -/
theorem pathConnectedSpace_puncturedPlane (M : Finset ℝ) :
    PathConnectedSpace ↥{z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)} := by
  have h : {z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)} = ((fun m : ℝ => (m : ℂ)) '' M)ᶜ := by
    ext z; simp [eq_comm]
  rw [h]
  exact pathConnectedSpace_compl (M.finite_toSet.image _).countable

/-- The plane without the first `g` points of the axis is path connected. -/
theorem pathConnectedSpace_complement (g : ℕ) :
    PathConnectedSpace ↥(Canon.AxisPunctures.complement g) := by
  have h : Canon.AxisPunctures.complement g = (range fun k : Fin g => ((k : ℕ) : ℂ))ᶜ := by
    ext z; simp [Canon.AxisPunctures.complement, eq_comm]
  rw [h]
  exact pathConnectedSpace_compl (countable_range _)

/-- The group of the plane without the first `g` points of the axis is free of rank `g`. -/
theorem nonempty_mulEquiv_freeGroup_complement (g : ℕ)
    (z : ↥(Canon.AxisPunctures.complement g)) :
    Nonempty (FreeGroup (Fin g) ≃* FundamentalGroup ↥(Canon.AxisPunctures.complement g) z) :=
  have := pathConnectedSpace_complement g
  ⟨(MulEquiv.ofBijective _ (Canon.AxisPunctures.bijective_lift_lasso g)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected _ z)⟩

/-- The plane without finitely many real points is the plane without the first points of the
axis. -/
theorem nonempty_homeomorph_complement (M : Finset ℝ) :
    Nonempty (↥{z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)} ≃ₜ ↥(Canon.AxisPunctures.complement M.card)) := by
  obtain ⟨ψ, hψ⟩ := Jacobi.TangleDiagram.exists_orderIso_map_eq
    (u := List.ofFn (M.orderEmbOfFin rfl)) (v := List.ofFn fun k : Fin M.card => ((k : ℕ) : ℝ))
    (List.pairwise_ofFn.2 fun i j h => (M.orderEmbOfFin rfl).strictMono h)
    (List.pairwise_ofFn.2 fun i j h => Nat.cast_lt.2 h) (by simp)
  rw [List.map_ofFn, List.ofFn_inj] at hψ
  let e : ℂ ≃ₜ ℂ := Complex.equivRealProdCLM.toHomeomorph.trans
    ((ψ.toHomeomorph.prodCongr (Homeomorph.refl ℝ)).trans
      Complex.equivRealProdCLM.symm.toHomeomorph)
  have hre : ∀ z, (e z).re = ψ z.re := fun z => by simp [e]
  have him : ∀ z, (e z).im = z.im := fun z => by simp [e]
  refine ⟨e.subtype fun z => ?_⟩
  have hM : ∀ m, m ∈ M ↔ ∃ k, M.orderEmbOfFin rfl k = m := fun m => by
    conv_lhs => rw [← Finset.mem_coe, ← M.range_orderEmbOfFin rfl]
    rfl
  constructor
  · intro h k hk
    refine h _ ((hM _).2 ⟨k, rfl⟩) (Complex.ext ?_ ?_)
    · rw [Complex.ofReal_re]
      refine ψ.injective ?_
      rw [← hre, hk, Complex.natCast_re, ← congrFun hψ k]
      rfl
    · rw [Complex.ofReal_im, ← him, hk, Complex.natCast_im]
  · intro h m hm hz
    obtain ⟨k, rfl⟩ := (hM m).1 hm
    refine h k (Complex.ext ?_ ?_)
    · rw [hre, hz, Complex.ofReal_re, Complex.natCast_re, ← congrFun hψ k]
      rfl
    · rw [him, hz, Complex.ofReal_im, Complex.natCast_im]

/-- The plane without finitely many real points has free fundamental groups. -/
theorem isFreeGroup_puncturedPlane (M : Finset ℝ) (z : ↥{z : ℂ | ∀ m ∈ M, z ≠ (m : ℂ)}) :
    IsFreeGroup (FundamentalGroup _ z) := by
  obtain ⟨e⟩ := nonempty_homeomorph_complement M
  obtain ⟨f⟩ := nonempty_mulEquiv_freeGroup_complement M.card (e z)
  exact IsFreeGroup.ofMulEquiv
    (f.trans (FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv z).symm)

end WaldhausenSphere
