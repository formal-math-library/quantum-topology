/-
Classes with finitely generated kernel and connected surfaces off which they vanish.
-/
import Canon.Manifold3.Fibration.Proofs.FibreSurface
import Canon.Manifold3.Hyperbolisation.Proofs.FibredKernel
import Canon.Other.Proofs.Lemmas.Manifold.HakenRigidity.NoFixedVertex
import Canon.Other.Proofs.Lemmas.Topology.CircleCollapse

/-!
# Connected surfaces dual to classes with finitely generated kernel

A homomorphism to the integers which kills the loops off a connected collared surface gives the
tree of the surface a height.  If its kernel is finitely generated the tree is a line, and the
surface carries the kernel.  A second homomorphism that kills the loops on the surface then has
the same kernel, so it has finitely generated kernel as well.

## Main results

* `Canon.TwoSidedCut.pi1Image_eq_ker_of_fg`
* `Canon.TwoSidedCut.fg_ker_of_killsSetLoops`
* `Canon.killsSetLoops_of_lift`

This file contains auxiliary lemmas only.
-/

noncomputable section

open Set Function Topology
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- A homomorphism kills the loops in a set if its kernel contains their classes, moved to the
base point along any path. -/
def KillsSetLoops (φ : FundamentalGroup M x₀ →* Multiplicative ℤ) (W : Set M) : Prop :=
  ∀ (w : W) (γ : Path x₀ (w : M)), CharacterVariety.pi1Image W w γ ≤ φ.ker

/-- The degree of a loop moved along a path is the degree of the loop. -/
theorem windingHom_conj_path (f : C(M, Circle)) {x a : M} (γ : Path x a)
    (δ : FundamentalGroup M a) :
    windingHom f x ((FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm δ) =
      windingHom f a δ := by
  induction δ using Path.Homotopic.Quotient.ind with | mk l => ?_
  obtain ⟨k, L, hL, hd⟩ := exists_lift_loop f l
  refine Eq.trans ?_ ((windingHom_conj f γ l L hL hd).trans (windingHom_of_lift f l L hL hd).symm)
  refine congrArg (windingHom f x) ?_
  rw [MulEquiv.symm_apply_eq]
  show qmk l = qmk (γ.symm.trans (((γ.trans l).trans γ.symm).trans γ))
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

/-- A map to the circle with a lift on a set has degree zero on the loops of the set. -/
theorem killsSetLoops_of_lift (f : C(M, Circle)) {W : Set M} {θ : M → ℝ} (hθ : ContinuousOn θ W)
    (hθf : ∀ x ∈ W, Circle.exp (θ x) = f x) : KillsSetLoops (windingHom f x₀) W := by
  rintro w γ _ ⟨δ, rfl⟩
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_coe,
    windingHom_conj_path]
  refine (windingHom_map f ⟨Subtype.val, continuous_subtype_val⟩ w δ).symm.trans ?_
  exact DFunLike.congr_fun (windingHom_eq_one_of_lift
    (f.comp ⟨Subtype.val, continuous_subtype_val⟩) ⟨W.domRestrict θ, hθ.domRestrict⟩
    (fun y => hθf y y.2) w) δ

/-- The inverse homomorphism and homomorphisms with a larger kernel kill the same loops. -/
theorem KillsSetLoops.mono {φ ψ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Set M}
    (h : KillsSetLoops φ W) (hle : φ.ker ≤ ψ.ker) : KillsSetLoops ψ W :=
  fun w γ => (h w γ).trans hle

/-- The stabiliser of a piece is killed. -/
theorem KillsSetLoops.apply_eq_one {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Set M}
    (h : KillsSetLoops φ W) {g : FundamentalGroup M x₀} {v : Piece x₀ W} (hg : g • v = v) :
    φ g = 1 := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  exact h ⟨x, hx⟩ q ((Piece.smul_mk_eq_iff g hx q).1 hg)

/-- A homomorphism which kills the loops of a set gives its pieces an equivariant height. -/
theorem KillsSetLoops.exists_height {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} {W : Set M}
    (h : KillsSetLoops φ W) :
    ∃ η : Piece x₀ W → ℤ, ∀ g v, η (g • v) = (φ g).toAdd + η v := by
  classical
  have hrep : ∀ v : Piece x₀ W, ∃ g : FundamentalGroup M x₀,
      g • (_root_.Quotient.mk (MulAction.orbitRel (FundamentalGroup M x₀) (Piece x₀ W)) v).out =
        v :=
    fun v => by
      have := _root_.Quotient.mk_out
        (s := MulAction.orbitRel (FundamentalGroup M x₀) (Piece x₀ W)) v
      obtain ⟨g, hg⟩ := this
      exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  choose c hc using hrep
  refine ⟨fun v => (φ (c v)).toAdd, fun g v => ?_⟩
  have hsame : _root_.Quotient.mk (MulAction.orbitRel (FundamentalGroup M x₀) (Piece x₀ W))
      (g • v) =
      _root_.Quotient.mk _ v := _root_.Quotient.sound ⟨g, rfl⟩
  have h1 := hc (g • v)
  rw [hsame] at h1
  have hfix : ((g * c v)⁻¹ * c (g • v)) •
      (_root_.Quotient.mk (MulAction.orbitRel (FundamentalGroup M x₀) (Piece x₀ W)) v).out =
      (_root_.Quotient.mk (MulAction.orbitRel (FundamentalGroup M x₀) (Piece x₀ W)) v).out := by
    rw [mul_smul, h1, inv_smul_eq_iff, mul_smul, hc v]
  have h2 := h.apply_eq_one hfix
  rw [map_mul, map_inv, inv_mul_eq_one, map_mul] at h2
  show (φ (c (g • v))).toAdd = (φ g).toAdd + (φ (c v)).toAdd
  rw [← h2]
  rfl

/-- A non-trivial homomorphism to the integers which kills the kernel of one onto the integers has
the same kernel. -/
theorem _root_.MonoidHom.ker_eq_of_ker_le_int {G : Type*} [Group G]
    {φ ψ : G →* Multiplicative ℤ} (hψ : Surjective ψ) (hle : ψ.ker ≤ φ.ker) (hφ : φ ≠ 1) :
    φ.ker = ψ.ker := by
  obtain ⟨t, ht⟩ := hψ (Multiplicative.ofAdd 1)
  have key : ∀ g, φ g = φ t ^ (ψ g).toAdd := fun g => by
    have hmem : (t ^ (ψ g).toAdd)⁻¹ * g ∈ ψ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, ht]
      exact Multiplicative.toAdd.injective (by simp)
    have := hle hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, inv_mul_eq_one] at this
    exact this.symm
  have ht1 : φ t ≠ 1 := fun h => hφ (MonoidHom.ext fun g => by rw [key g, h, one_zpow]; rfl)
  refine le_antisymm (fun g hg => ?_) hle
  rw [MonoidHom.mem_ker, key g] at hg
  rcases eq_or_ne (ψ g).toAdd 0 with h0 | h0
  · exact Multiplicative.toAdd.injective h0
  · have := congrArg Multiplicative.toAdd hg
    rw [toAdd_zpow, toAdd_one, smul_eq_mul] at this
    exact absurd (Multiplicative.toAdd.injective ((mul_eq_zero.1 this).resolve_left h0)) ht1

namespace TwoSidedCut

variable [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
  (E : TwoSidedCut M)

omit [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M] in
/-- A homomorphism which kills the loops off a collared surface kills those on it. -/
theorem killsSetLoops_surface {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (h : KillsSetLoops φ E.surfaceᶜ) : KillsSetLoops φ E.surface := fun w γ g hg => by
  refine h.apply_eq_one (v := E.minus (Piece.of w.2 (qmk γ))) ?_
  rw [← E.minus_smul, (Piece.smul_mk_eq_iff g w.2 γ).2 hg]

include hloc in
/-- **A connected surface dual to a class with finitely generated kernel carries the kernel.** -/
theorem pi1Image_eq_ker_of_fg {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hφ : Surjective φ) (hfg : φ.ker.FG) (h : KillsSetLoops φ E.surfaceᶜ)
    (hconn : IsPathConnected E.surface) (w : E.surface) (γ : Path x₀ (w : M)) :
    CharacterVariety.pi1Image E.surface w γ = φ.ker := by
  obtain ⟨t, ht⟩ := hφ (Multiplicative.ofAdd 1)
  have ht1 : (φ t).toAdd = 1 := by rw [ht]; rfl
  obtain ⟨η, hη⟩ := h.exists_height
  obtain ⟨α, d, hd, hαi, hα, hαt, hαK⟩ :=
    (E.isTree_graph hloc).exists_fixed_axis E.preservesAdj η hη ht1 hfg
  obtain ⟨e, he⟩ : ∃ e, s(E.minus e, E.plus e) = s(α 0, α 1) := by
    rcases (E.graph_adj_iff hloc).1 (hα 0) with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    · exact ⟨e, by rw [h1, h2, zero_add]⟩
    · exact ⟨e, by rw [h1, h2, zero_add, Sym2.eq_swap]⟩
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨-, -, h3⟩ := E.stabilizer_eq_ker_of_axis hloc ht1 η hη α hd hαi hα hαt hαK
    subset_rfl E.isCompact.isClosed (by simp) hconn hx q he
  have : PathConnectedSpace E.surface := isPathConnected_iff_pathConnectedSpace.1 hconn
  obtain ⟨g, hg⟩ := E.exists_smul_eq_of_connected
    (Piece.of hx (qmk q)) (Piece.of w.2 (qmk γ))
  refine Subgroup.ext fun k => ?_
  rw [← Piece.smul_mk_eq_iff k w.2 γ, ← hg, ← inv_smul_eq_iff, smul_smul, smul_smul,
    Piece.smul_mk_eq_iff, h3]
  rw [MonoidHom.mem_ker, MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_right_comm,
    inv_mul_cancel, one_mul]

include hloc in
/-- **Classes killing a surface that carries a finitely generated kernel.**  If a class with
finitely generated kernel kills the loops off a connected surface, every non-trivial class that
kills the loops on the surface has the same finitely generated kernel. -/
theorem fg_ker_of_killsSetLoops {φ ψ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (hψ : ψ ≠ 1) (hfg : ψ.ker.FG) (h : KillsSetLoops ψ E.surfaceᶜ)
    (hconn : IsPathConnected E.surface) (hφ : φ ≠ 1) (hφS : KillsSetLoops φ E.surface) :
    φ.ker.FG := by
  obtain ⟨χ, hχ, hker⟩ := ψ.exists_surjective_int hψ
  obtain ⟨x, hx⟩ := hconn.nonempty
  let γ : Path x₀ x := PathConnectedSpace.somePath _ _
  have himg := E.pi1Image_eq_ker_of_fg hloc hχ (hker ▸ hfg) (h.mono hker.ge) hconn ⟨x, hx⟩ γ
  rwa [MonoidHom.ker_eq_of_ker_le_int hχ (himg ▸ hφS ⟨x, hx⟩ γ) hφ, hker]

end TwoSidedCut

end Canon

end
