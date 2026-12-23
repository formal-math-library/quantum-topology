/-
Stallings' theorem for a class with finitely generated kernel of an oriented irreducible manifold.
-/
import Canon.Bridge.Proofs.Manifold.Orientable
import Canon.Lemmas.Bordism.CompactSurface
import Canon.Lemmas.CircleFibration.PowerBundle
import Canon.Lemmas.CircleFibration.SmoothFibred
import Canon.Lemmas.Surface.FirstHomology
import Canon.Manifold3.Stallings.Proofs
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.MarkedSurfaceOfLevel

/-!
# Fibring from the kernel

In an irreducible oriented compact 3-manifold an epimorphism onto the integers with finitely
generated kernel is the class of a fibration: the kernel is carried by a two-sided surface, which
is orientable, so it is not of order two, and Stallings' fibration theorem applies.

* `TwistedAlexanderB.isEmpty_mulEquiv_zmod_two_of_surface`: the group is not of order two.
* `TwistedAlexanderB.fibersOverCircle_of_fg_ker`: the class fibres.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

attribute [local instance 10] CommCStarAlgebra.toNormedCommRing

namespace TwistedAlexanderB

open Canon

/-- A connected two-sided surface of an oriented 3-manifold has no group of order two. -/
theorem isEmpty_mulEquiv_zmod_two_of_surface {N : Type} [TopologicalSpace N] [T2Space N]
    [CompactSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) {C : Set N} (hC : IsSmoothTwoSidedSurface C)
    (hCp : IsPathConnected C) (x : C) :
    IsEmpty (FundamentalGroup C x ≃* Multiplicative (ZMod 2)) := by
  obtain ⟨T, θ, -, -⟩ := hC.exists_markedSurface hC.1.isCompact o.toOther
  obtain ⟨c, hc⟩ :=
    BordismB.exists_hasChiMinus_of_compact (Manifold.Orientation.ofOther T.orientation)
  obtain ⟨k, P, hPo, hPd, hPu, hPt⟩ :=
    Surface.exists_hasChiMinus_iff.1 ⟨c, hc.of_homeomorph θ⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hPu.ge (mem_univ x))
  have : ConnectedSpace C := isConnected_iff_connectedSpace.1 hCp.isConnected
  have hcl : IsClosed (P j) := by
    rw [← isOpen_compl_iff, show (P j)ᶜ = ⋃ i ∈ {i | i ≠ j}, P i from
      Set.ext fun y => ⟨fun hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hPu.ge (mem_univ y))
        exact mem_biUnion (show i ≠ j from fun h => hy (h ▸ hi)) hi,
      fun hy hyj => by
        obtain ⟨i, hij, hi⟩ := mem_iUnion₂.1 hy
        exact disjoint_left.1 (hPd hij) hi hyj⟩]
    exact isOpen_biUnion fun i _ => hPo i
  have huniv : P j = univ := IsClopen.eq_univ ⟨hcl, hPo j⟩ ⟨x, hj⟩
  obtain ⟨g, b, hgb⟩ := hPt j
  have hgb' : Surface.IsOfType C g b 0 :=
    hgb.of_homeomorph ((Homeomorph.setCongr huniv).trans (Homeomorph.Set.univ C))
  obtain ⟨r, ⟨a⟩, -, -⟩ := hgb'.exists_addEquiv_abelianization x
  refine ⟨fun e => ?_⟩
  let a' : Multiplicative (ZMod 2) ≃ (Fin r → ℤ) :=
    (Abelianization.equivOfComm.trans e.abelianizationCongr.symm).toEquiv.trans
      (Additive.ofMul.trans a.toEquiv)
  have hfin : Finite (Fin r → ℤ) := Finite.of_equiv _ a'
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact absurd (a'.injective (Subsingleton.elim (a' 1) (a' (Multiplicative.ofAdd 1))))
      (by decide)
  · have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
    exact not_finite (Fin r → ℤ)

/-- **Fibring from a finitely generated kernel.**  An epimorphism onto the integers of the group of
an irreducible oriented compact 3-manifold with finitely generated kernel fibres. -/
theorem fibersOverCircle_of_fg_ker {N : Type} [TopologicalSpace N] [T2Space N]
    [SecondCountableTopology N] [CompactSpace N] [ConnectedSpace N]
    [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    (o : Manifold.Orientation (𝓡∂ 3) N) (hN : Manifold3.IsIrreducible N) {x₀ : N}
    {ψ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hψ : Surjective ψ) (hfg : ψ.ker.FG) :
    Manifold3.FibersOverCircle ψ := by
  obtain ⟨C, x, hx, q, hC, hCp, hCi, -, -, -, hker⟩ := Manifold3.exists_fibre_surface hN hψ hfg
  have h2 : ¬ Nonempty (ψ.ker ≃* Multiplicative (ZMod 2)) := by
    rintro ⟨e⟩
    let j := (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.toMonoidHom.comp
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(C, N)) ⟨x, hx⟩)
    have hj : Injective j :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath q).symm.injective.comp (hCi ⟨x, hx⟩)
    exact (isEmpty_mulEquiv_zmod_two_of_surface o hC hCp ⟨x, hx⟩).false
      ((MonoidHom.ofInjective hj).trans ((MulEquiv.subgroupCongr hker).trans e))
  obtain ⟨p, hp, -, ⟨e, he⟩, -, -, -⟩ :=
    Manifold3.exists_smoothSurfaceBundle_fiber_fundamentalGroup_proved hN x₀ ψ hψ hfg h2
  -- the class of the bundle is the epimorphism or its inverse
  let w : Multiplicative ℤ →* Multiplicative ℤ :=
    (Circle.windingNumber (p x₀)).comp e.symm.toMonoidHom
  have hw : ∀ γ, Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) =
      ψ γ ^ (w (Multiplicative.ofAdd 1)).toAdd := fun γ => by
    rw [show Circle.windingNumber (p x₀) (FundamentalGroup.map p x₀ γ) = w (ψ γ) by simp [w, ← he]]
    conv_lhs => rw [← ofAdd_toAdd (ψ γ), ← mul_one (ψ γ).toAdd, ← smul_eq_mul, ofAdd_zsmul,
      map_zpow]
    exact Multiplicative.toAdd.injective (by simp [mul_comm])
  have hσ : (w (Multiplicative.ofAdd 1)).toAdd = 1 ∨ (w (Multiplicative.ofAdd 1)).toAdd = -1 := by
    obtain ⟨γ, hγ⟩ : ∃ γ, Circle.windingNumber (p x₀) γ = Multiplicative.ofAdd 1 :=
      ⟨(Circle.fundamentalGroupEquiv (p x₀)).symm (Multiplicative.ofAdd 1),
        (Circle.ofAdd_round_monodromy_exp _ _).trans
          ((Circle.fundamentalGroupEquiv (p x₀)).apply_symm_apply _)⟩
    have h1 : w (Multiplicative.ofAdd (e γ).toAdd) = Multiplicative.ofAdd 1 := by simp [w, hγ]
    rw [← mul_one (e γ).toAdd, ← smul_eq_mul, ofAdd_zsmul, map_zpow] at h1
    have h2 := congrArg Multiplicative.toAdd h1
    rw [toAdd_zpow, smul_eq_mul, toAdd_ofAdd] at h2
    exact Int.eq_one_or_neg_one_of_mul_eq_one ((mul_comm _ _).trans h2)
  have hfib : Manifold3.FibersOverCircle (ψ ^ (w (Multiplicative.ofAdd 1)).toAdd) :=
    Manifold3.fibersOverCircle_of_smooth o p hp hw
  have hfibψ : Manifold3.FibersOverCircle ψ := by
    rcases hσ with h | h <;> rw [h] at hfib
    · rwa [zpow_one] at hfib
    · simpa using hfib.neg
  exact hfibψ

end TwistedAlexanderB
