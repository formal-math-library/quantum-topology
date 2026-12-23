/-
A simply connected non-separating surface makes the class injective.
-/
import Canon.Bridge.Proofs.Surface.DegreeOne
import Canon.Bridge.Proofs.TwistedAlexander.SurfaceComponent
import Canon.Lemmas.TwistedAlexander.Detection.FreeSplitting
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree

/-!
# Spheres and discs that do not separate

Let all twisted Alexander polynomials of a non-trivial class of a manifold with residually finite
group be non-zero.  A connected surface with trivial group and connected complement gives a tree
with one free orbit of edges that is a loop, so the class is injective.  In particular a
norm-minimising surface is neither a sphere nor a disc unless the class is injective.

## Main results

* `TwistedAlexanderB.ker_eq_bot_of_subsingleton_surface`
* `TwistedAlexanderB.ker_eq_bot_of_isOfType_zero`: the case of the sphere and of the disc.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Manifold ContDiff LaurentPolynomial
open Path.Homotopic.Quotient renaming mk → qmk

namespace TwistedAlexanderB

open Canon

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N] [ConnectedSpace N]
  [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N] {x₀ : N}
  [Group.ResiduallyFinite (FundamentalGroup N x₀)]
  {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
  (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
    ∃ Δ : LaurentPolynomial ℤ,
      IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0)
  {C : Set N} (hC : IsSmoothTwoSidedSurface C) (hCp : IsPathConnected C)
  (hcompl : IsPathConnected Cᶜ) (c : C)

include hφ hΔ hC hCp hcompl

/-- **A surface with trivial group that does not separate** makes the class injective. -/
theorem ker_eq_bot_of_subsingleton_surface [Subsingleton (FundamentalGroup C c)] : φ.ker = ⊥ := by
  have : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := N)
  obtain ⟨E, rfl⟩ := hC.isTwoSided.exists_twoSidedCut hC.1.isCompact
  have : LocallyPathConnectedSpace E.surface := E.locallyPathConnectedSpace_surface
  let γ : Path x₀ (c : N) := PathConnectedSpace.somePath _ _
  let e₀ : Piece x₀ E.surface := Piece.of c.2 (qmk γ)
  have hfree : stabilizer (FundamentalGroup N x₀) e₀ = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    obtain ⟨l, rfl⟩ := (Piece.smul_mk_eq_iff g c.2 γ).1 hg
    rw [Subsingleton.elim (α := FundamentalGroup E.surface c) l 1, map_one]
  have hE : ∀ e, ∃ g : FundamentalGroup N x₀, g • e₀ = e :=
    Piece.exists_smul_of_isPathConnected hCp e₀
  have hpot : ∀ (A : Type) [AddCommGroup A] (F : Piece x₀ E.surface → A),
      ∃ P : Piece x₀ E.surfaceᶜ → A, ∀ e, P (E.plus e) - P (E.minus e) = F e := fun A _ F =>
    (E.isTree_graph hloc).exists_edgePotential (E.adj_ends hloc)
      (fun _ _ => E.ends_injective hloc) (fun e e' h1 h2 => E.minus_ne_plus hloc e e' ⟨h1, h2⟩) F
  have hconn : ∀ A : Set (Piece x₀ E.surfaceᶜ), (∀ e, E.minus e ∈ A ↔ E.plus e ∈ A) →
      ∀ v ∈ A, ∀ w, w ∈ A := fun A hA v hv w => by
    obtain ⟨W⟩ := (E.isTree_graph hloc).connected.preconnected v w
    induction W with
    | nil => exact hv
    | cons huv _ ih =>
      refine ih ?_
      rcases (E.graph_adj_iff hloc).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [(hA e).1 hv, (hA e).2 hv]
  have hall : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ r : ℤ[T;T⁻¹], r ≠ 0 ∧
        ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0 := fun G _ _ α hα => by
    obtain ⟨Δ, hΔ', hne⟩ := hΔ G α hα
    exact ((isModuleOrder_leftRegular_iff_isOrderB_regularRep φ α Δ).1
      hΔ').exists_ne_zero_forall_smul_eq_zero hne
  obtain ⟨τ, hτ⟩ := Piece.exists_smul_of_isPathConnected hcompl (E.minus e₀) (E.plus e₀)
  have hbot := exists_stabilizer_eq_bot φ E.minus_smul E.plus_smul hpot hconn e₀ hE hfree hφ hall
  exact ker_eq_bot_of_smul_eq φ E.minus_smul E.plus_smul hconn e₀ hE hφ hτ (hbot.elim id fun h => by
    rw [← hτ, stabilizer_smul_eq_stabilizer_map_conj] at h
    exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj τ).injective).1 h)

/-- **Spheres and discs.**  A sphere or disc that does not separate makes the class injective. -/
theorem ker_eq_bot_of_isOfType_zero {n : ℕ} (htype : Surface.IsOfType C 0 n 0) (hn : n ≤ 1) :
    φ.ker = ⊥ := by
  obtain ⟨y, hy⟩ := hCp.nonempty
  have : Subsingleton (FundamentalGroup C ⟨y, hy⟩) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn'
    · obtain ⟨e⟩ := htype.nonempty_mulEquiv_surfaceGroup ⟨y, hy⟩
      have : Subsingleton (Canon.CharacterVariety.CharacterRigidity.SurfaceGroup 0) := by
        refine subsingleton_of_forall_eq 1 fun z => ?_
        have : MonoidHom.id (Canon.CharacterVariety.CharacterRigidity.SurfaceGroup 0) = 1 :=
          PresentedGroup.ext fun i => i.1.elim0
        exact DFunLike.congr_fun this z
      exact e.toEquiv.subsingleton
    · obtain ⟨e⟩ := htype.nonempty_mulEquiv_freeGroup hn' ⟨y, hy⟩
      obtain rfl : n = 1 := by omega
      have : IsEmpty (Fin (2 * 0 + 1 - 1)) := inferInstanceAs (IsEmpty (Fin 0))
      exact e.toEquiv.subsingleton
  exact ker_eq_bot_of_subsingleton_surface hφ hΔ hC hCp hcompl ⟨y, hy⟩

end TwistedAlexanderB

end
