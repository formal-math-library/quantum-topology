/-
A norm-minimising surface splits the group of a class with non-zero twisted polynomials.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Bridge.Proofs.TwistedAlexander.DualSplitting
import Canon.Lemmas.Alexander.McMullen.UniversalCrossed
import Canon.Lemmas.CharacterVariety.SurfaceTypeReduced
import Canon.Manifold3.ThurstonNorm.Proofs.Finiteness
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold

/-!
# Splitting along a norm-minimising surface

Let `φ` be an epimorphism of the group of a compact oriented 3-manifold onto the integers with
non-zero untwisted Alexander polynomial.  There is a connected π₁-injective surface dual to `φ`
whose complexity is the Thurston norm, and the group is split along it: it is the HNN extension
of the group of the complement by the group of the surface, which is free or a surface group.

## Main results

* `Canon.Labelling.map_complLoop_eq_one`: a class through which a set is labelled vanishes on
  its loops.
* `TwistedAlexanderB.exists_norm_surface_splitting`: the surface and the splitting.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

/-- A class through which a set is labelled vanishes on the loops of the set. -/
theorem Labelling.map_complLoop_eq_one {M : Type*} [TopologicalSpace M] {x₀ : M} {W : Set M}
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ}
    (L : Labelling (fun g (n : ℤ) => (φ g).toAdd + n) W) {u : M} (hu : u ∈ W) (η : Path x₀ u)
    (l : FundamentalGroup W ⟨u, hu⟩) :
    φ ((FundamentalGroup.fundamentalGroupMulEquivOfPath η).symm
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) ⟨u, hu⟩ l)) = 1 := by
  induction l using Path.Homotopic.Quotient.ind with | mk δ =>
  set g : FundamentalGroup M x₀ := (FundamentalGroup.fundamentalGroupMulEquivOfPath η).symm
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(W, M)) ⟨u, hu⟩ (qmk δ))
  have hg : g.toPath.trans (qmk η) = (qmk η).trans (qmk (δ.map continuous_subtype_val)) := by
    show ((qmk η).trans ((qmk (δ.map continuous_subtype_val)).trans (qmk η).symm)).trans (qmk η) = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
  have h1 := L.map_loop u hu g (qmk η)
  rw [hg, L.map_path u u hu hu (qmk η) (δ.map continuous_subtype_val) fun t => (δ t).2] at h1
  have h2 : (φ g⁻¹).toAdd = 0 := by
    change _ = (φ g⁻¹).toAdd + _ at h1
    linarith
  rw [map_inv, toAdd_inv, neg_eq_zero] at h2
  exact Multiplicative.toAdd.injective h2

end Canon

namespace TwistedAlexanderB

open Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}

/-- **Splitting along a norm-minimising surface.**  An epimorphism onto the integers with
non-zero twisted polynomials has a connected π₁-injective dual surface whose complexity is the
Thurston norm and along which the group splits, with finitely generated pieces; the group of the
surface is free or a surface group. -/
theorem exists_norm_surface_splitting (o : Manifold.Orientation (𝓡∂ 3) N)
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : Surjective φ)
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0) :
    ∃ (C : Set N) (c : C) (b : ↥Cᶜ) (m g n : ℕ)
      (p q : FundamentalGroup C c →* FundamentalGroup ↥Cᶜ b)
      (j : FundamentalGroup ↥Cᶜ b →* FundamentalGroup N x₀) (t : FundamentalGroup N x₀),
      IsSmoothTwoSidedSurface C ∧ IsConnected C ∧ IsPathConnected Cᶜ ∧ IsPi1Injective C ∧
      Manifold3.IsDualSurface φ C ∧ Manifold3.thurstonNormOfHom φ = m ∧
      Surface.IsOfType C g n 0 ∧ Surface.chiMinusOfType g n = m ∧ Surface.HasChiMinus C m ∧
      Injective p ∧ Injective q ∧ Injective j ∧ Detection.IsSplitting φ p q j t ∧
      Group.FG (FundamentalGroup ↥Cᶜ b) ∧ Group.FG (FundamentalGroup C c) ∧
      (0 < n → Nonempty (FundamentalGroup C c ≃* FreeGroup (Fin (2 * g + n - 1)))) ∧
      (n = 0 → Nonempty (FundamentalGroup C c ≃*
        Canon.CharacterVariety.CharacterRigidity.SurfaceGroup g)) := by
  have : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) N
  have hne : φ ≠ 1 := by
    rintro rfl
    obtain ⟨γ, hγ⟩ := hφ (Multiplicative.ofAdd 1)
    exact one_ne_zero (congrArg Multiplicative.toAdd hγ).symm
  -- the untwisted module is torsion
  obtain ⟨Δ, hΔ', hne'⟩ := hΔ PUnit 1 fun x => ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨r, hr, hH⟩ :=
    ((isModuleOrder_leftRegular_iff_isOrderB_regularRep φ _ Δ).1
      hΔ').exists_ne_zero_forall_smul_eq_zero hne'
  obtain ⟨m, hm⟩ :=
    ENat.ne_top_iff_exists.1 (Manifold3.thurstonNormOfHom_ne_top_of_compact o φ)
  obtain ⟨C, hC, hCc, hinj, hcompl, ⟨L⟩, g, n, htype, hgn⟩ :=
    exists_injective_surface_le_norm o hne hr hH hm.symm
  -- paths in the complement to the two sides of a collar
  obtain ⟨E, rfl⟩ := hC.isTwoSided.exists_twoSidedCut hC.1.isCompact
  have : Nonempty E.surface := hCc.nonempty.to_subtype
  have hS : PathConnectedSpace E.surface := htype.pathConnectedSpace
  have : PathConnectedSpace ↥E.surfaceᶜ := isPathConnected_iff_pathConnectedSpace.1 hcompl
  obtain ⟨s⟩ := ‹Nonempty E.surface›
  let b : ↥E.surfaceᶜ := E.sideMap one_ne_zero s
  let σa : Path (⟨(b : N), b.2⟩ : ↥E.surfaceᶜ) (E.sideMap one_ne_zero s) := Path.refl _
  let σb : Path (⟨(b : N), b.2⟩ : ↥E.surfaceᶜ)
      (E.sideMap (neg_ne_zero.2 (one_ne_zero (α := ℝ))) s) := PathConnectedSpace.somePath _ _
  let η : Path x₀ (b : N) := PathConnectedSpace.somePath _ _
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath η
  let φ' : FundamentalGroup N (b : N) →* Multiplicative ℤ := φ.comp e.symm.toMonoidHom
  have hker : ∀ l, φ' (E.complHom b.2 l) = 1 := fun l => L.map_complLoop_eq_one b.2 η l
  obtain ⟨⟨p, q, t, hp, hq, hspl⟩, f, hf, hdual⟩ :=
    E.exists_isSplitting_and_isDualSurface b.2 one_ne_zero _ σa σb
      (exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3)) hS
      isTopologicalManifoldWithBoundary_of_chartedSpace rfl rfl hinj
      (φ := φ') (hφ.comp e.symm.surjective) hker
  have hd : Manifold3.IsDualSurface φ E.surface := hdual x₀ φ fun γ => by
    have h1 := hf (e γ)
    rw [show φ' (e γ) = φ γ from congrArg φ (e.symm_apply_apply γ)] at h1
    rw [← h1]
    have hw : ∀ z (δ : FundamentalGroup Circle z),
        Circle.windingNumber z δ = Circle.fundamentalGroupEquiv z δ :=
      Circle.ofAdd_round_monodromy_exp
    rw [FundamentalGroup.map_fundamentalGroupMulEquivOfPath, hw, hw,
      Circle.fundamentalGroupEquiv_mulEquivOfPath]
  -- the complexity is the norm
  have hchi : Surface.HasChiMinus E.surface (Surface.chiMinusOfType g n) := by
    have h := Surface.hasChiMinus_of_fintype (S := E.surface) (ι := Unit) (fun _ => univ)
      (fun _ => g) (fun _ => n) (fun _ => isOpen_univ) (fun i k h => absurd rfl h)
      (iUnion_const _) fun _ => htype.of_homeomorph (Homeomorph.Set.univ _).symm
    simpa using h
  have hge : m ≤ Surface.chiMinusOfType g n := by
    have h : Manifold3.thurstonNormOfHom φ ≤ (Surface.chiMinusOfType g n : ℕ∞) :=
      iInf_le_of_le _ (iInf_le_of_le _ (iInf_le_of_le hd (iInf_le _ hchi)))
    rw [← hm] at h
    exact_mod_cast h
  have hgn' : Surface.chiMinusOfType g n = m := le_antisymm hgn hge
  -- the splitting at the base point
  have hspl' : Detection.IsSplitting φ (p.comp (MulEquiv.refl _).toMonoidHom)
      (q.comp (MulEquiv.refl _).toMonoidHom) (e.symm.toMonoidHom.comp (E.complHom b.2))
      (e.symm t) := hspl.congr e.symm rfl (MulEquiv.refl _)
  have hA : Group.FG (FundamentalGroup E.surface s) :=
    (htype.fundamentalGroup_fg_and_isReduced s).1
  have : Group.FG (FundamentalGroup N x₀) :=
    ChartedSpace.fundamentalGroup_fg_of_modelWithCorners (𝓡∂ 3) N x₀
  exact ⟨E.surface, s, b, m, g, n, _, _, _, _, hC, hCc, hcompl, hinj, hd, hm.symm, htype, hgn',
    hgn' ▸ hchi, hp, hq, hspl'.injective hp hq, hspl', hspl'.fg_base hp hq, hA,
    fun hn => htype.nonempty_mulEquiv_freeGroup hn s,
    fun hn => by subst hn; exact htype.nonempty_mulEquiv_surfaceGroup s⟩

end TwistedAlexanderB

end
