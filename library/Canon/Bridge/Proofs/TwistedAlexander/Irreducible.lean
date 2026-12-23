/-
Non-zero twisted Alexander polynomials and separating spheres in manifolds with residually finite
group.
-/
import Canon.Bridge.Proofs.KneserMilnor.Sides
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.TwistedAlexander.Detection.EdgeOrbit
import Canon.Lemmas.TwistedAlexander.Detection.FreeSplitting
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Manifold3.Irreducible
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree

/-!
# Spheres and twisted Alexander polynomials

Let `φ` be a non-trivial class of a manifold with residually finite group, all whose twisted
Alexander polynomials for surjections onto finite groups are non-zero.  A bicollared sphere gives
an action on a tree with free edges, so on one side of it all loops are null-homotopic in the
manifold, and if it does not separate then `φ` is injective.  So, when spheres with such a side
bound balls, every separating sphere bounds a ball.
This is how Friedl and Vidussi reduce their theorem to irreducible manifolds.

* `TwistedAlexanderB.nullhomotopic_side_of_sphere`: the trivial side.
* `TwistedAlexanderB.boundsBall_of_not_isPreconnected`: the reduction.
-/

noncomputable section

open Set Function Topology Metric MulAction
open scoped Manifold LaurentPolynomial
open Path.Homotopic.Quotient renaming mk → qmk

namespace TwistedAlexanderB

open Canon

/-- When a class of loops at `x` fixes no piece but by being trivial, the loops are
null-homotopic. -/
private theorem homotopic_refl_of_stabilizer_eq_bot {M : Type*} [TopologicalSpace M] {x₀ x : M}
    {W : Set M} (hx : x ∈ W) (p : Path.Homotopic.Quotient x₀ x)
    (h : stabilizer (FundamentalGroup M x₀) (Piece.of hx p) = ⊥)
    (l : Path x x) (hl : ∀ u, l u ∈ W) : l.Homotopic (Path.refl x) := by
  let g : FundamentalGroup M x₀ :=
    (FundamentalGroup.fromPath ((p.trans (qmk l)).trans p.symm))⁻¹
  have hg : g ∈ stabilizer (FundamentalGroup M x₀) (Piece.of hx p) := by
    rw [mem_stabilizer_iff, Piece.smul_of]
    refine (Piece.of_eq_of_iff.2 ⟨l, hl, ?_⟩).symm
    simp only [g, inv_inv]
    show ((p.trans (qmk l)).trans p.symm).trans p = _
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [h, Subgroup.mem_bot, inv_eq_one] at hg
  have h1 : (p.trans (qmk l)).trans p.symm = Path.Homotopic.Quotient.refl x₀ := hg
  have h2 := congrArg (fun z => (p.symm.trans z).trans p) h1
  simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans] at h2
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_refl,
    Path.Homotopic.Quotient.symm_trans, ← Path.Homotopic.Quotient.mk_refl] at h2
  exact Path.Homotopic.Quotient.exact h2

variable {N : Type} [TopologicalSpace N] [T2Space N] [PathConnectedSpace N]
  [LocallyPathConnectedSpace N] {x₀ : N}

/-- **The trivial side of a sphere.**  The twisted modules of all surjections of a residually
finite group onto finite groups are torsion: then the loops on one side of a bicollared sphere
are null-homotopic, and the class is injective when the two sides are joined. -/
theorem nullhomotopic_side_of_sphere
    (hloc : ∀ x : N, ∃ U ∈ 𝓝 x, ∀ (a : N) (l : Path a a), range l ⊆ U →
      l.Homotopic (Path.refl a))
    [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (hall : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ r : ℤ[T;T⁻¹], r ≠ 0 ∧ ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0)
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N} (hc : IsOpenEmbedding c)
    (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ((∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
        l.Homotopic (Path.refl _)) ∨
      ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
        l.Homotopic (Path.refl _)) ∧
    (JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)) → φ.ker = ⊥) := by
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  have hemb : IsEmbedding fun y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => c (y, 0) :=
    hc.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
  let h := hemb.toHomeomorph
  let C : TwoSidedCut N :=
    { surface := range fun y => c (y, 0)
      collar := fun z => c (h.symm z.1, z.2)
      isCompact := isCompact_range hemb.continuous
      isOpenEmbedding := hc.comp (h.symm.isOpenEmbedding.prodMap .id)
      collar_zero := fun s => congrArg Subtype.val (h.apply_symm_apply s) }
  set x := c (p, 0)
  have hx : x ∈ C.surface := ⟨p, rfl⟩
  have hcollar : ∀ a : ℝ, C.collar (⟨x, hx⟩, a) = c (p, a) := fun a => by
    show c (h.symm _, a) = _
    rw [show h.symm ⟨x, hx⟩ = p from h.symm_apply_apply p]
  have : SimplyConnectedSpace C.surface :=
    h.symm.toHomotopyEquiv.simplyConnectedSpace
  let γ : Path x₀ x := PathConnectedSpace.somePath x₀ x
  let e₀ : Piece x₀ C.surface := Piece.of hx (qmk γ)
  have hfree : stabilizer (FundamentalGroup N x₀) e₀ = ⊥ := by
    refine (Subgroup.eq_bot_iff_forall _).2 fun g hg => ?_
    obtain ⟨l, rfl⟩ := (Piece.smul_mk_eq_iff g hx γ).1 hg
    rw [Subsingleton.elim l 1, map_one]
  have hE : ∀ e, ∃ g : FundamentalGroup N x₀, g • e₀ = e := fun e => by
    obtain ⟨y, hy, q, rfl⟩ := e.exists_of
    obtain ⟨η⟩ := PathConnectedSpace.joined (⟨x, hx⟩ : C.surface) ⟨y, hy⟩
    let η' : Path x y := η.map continuous_subtype_val
    refine ⟨(FundamentalGroup.fromPath ((q.trans (qmk η').symm).trans (qmk γ).symm))⁻¹, ?_⟩
    rw [Piece.smul_of, inv_inv]
    refine Piece.of_eq_of_iff.2 ⟨η', fun u => (η u).2, ?_⟩
    show q = (((q.trans (qmk η').symm).trans (qmk γ).symm).trans (qmk γ)).trans (qmk η')
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hpot : ∀ (A : Type) [AddCommGroup A] (F : Piece x₀ C.surface → A),
      ∃ P : Piece x₀ C.surfaceᶜ → A, ∀ e, P (C.plus e) - P (C.minus e) = F e := fun A _ F =>
    (C.isTree_graph hloc).exists_edgePotential (C.adj_ends hloc)
      (fun _ _ => C.ends_injective hloc) (fun e e' h1 h2 => C.minus_ne_plus hloc e e' ⟨h1, h2⟩) F
  have hconn : ∀ A : Set (Piece x₀ C.surfaceᶜ), (∀ e, C.minus e ∈ A ↔ C.plus e ∈ A) →
      ∀ v ∈ A, ∀ w, w ∈ A := fun A hA v hv w => by
    obtain ⟨W⟩ := (C.isTree_graph hloc).connected.preconnected v w
    induction W with
    | nil => exact hv
    | cons huv _ ih =>
      refine ih ?_
      rcases (C.graph_adj_iff hloc).1 huv with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [(hA e).1 hv, (hA e).2 hv]
  -- the pieces next to the two points
  have hside : ∀ {a : ℝ} (ha : a ≠ 0), ∃ (hW : c (p, a) ∈ C.surfaceᶜ)
      (q : Path.Homotopic.Quotient x₀ (c (p, a))), C.side ha e₀ = Piece.of hW q := fun {a} ha => by
    refine ⟨fun hW => ha (C.collar_mem_surface_iff.1 ((hcollar a).symm ▸ hW)),
      ((qmk γ).trans (C.out ⟨x, hx⟩ a)).cast rfl (hcollar a).symm, ?_⟩
    rw [C.side_of, Piece.of_cast]
  obtain ⟨hWm, qm, hm⟩ := hside (neg_ne_zero.2 (one_ne_zero (α := ℝ)))
  obtain ⟨hWp, qp, hp⟩ := hside (one_ne_zero (α := ℝ))
  have hbot := exists_stabilizer_eq_bot φ C.minus_smul C.plus_smul hpot hconn e₀ hE hfree hφ hall
  refine ⟨hbot.imp (fun h l hl => homotopic_refl_of_stabilizer_eq_bot hWm qm (hm ▸ h) l hl)
    (fun h l hl => homotopic_refl_of_stabilizer_eq_bot hWp qp (hp ▸ h) l hl), fun hJ => ?_⟩
  obtain ⟨η, hη⟩ := hJ
  obtain ⟨τ, hτ⟩ : ∃ τ : FundamentalGroup N x₀, τ • C.minus e₀ = C.plus e₀ := by
    refine ⟨(FundamentalGroup.fromPath ((qp.trans (qmk η).symm).trans qm.symm))⁻¹, ?_⟩
    change _ • C.side _ e₀ = C.side _ e₀
    rw [hm, hp, Piece.smul_of, inv_inv]
    refine Piece.of_eq_of_iff.2 ⟨η, hη, ?_⟩
    show qp = (((qp.trans (qmk η).symm).trans qm.symm).trans qm).trans (qmk η)
    simp only [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  refine ker_eq_bot_of_smul_eq φ C.minus_smul C.plus_smul hconn e₀ hE hφ hτ (hbot.elim id ?_)
  intro h
  rw [← hτ, stabilizer_smul_eq_stabilizer_map_conj] at h
  exact (Subgroup.map_eq_bot_iff_of_injective _ (MulAut.conj τ).injective).1 h

/-- **Separating spheres bound balls.**  All twisted polynomials of a non-trivial class of a
manifold with residually finite group are non-zero, and a separating bicollared sphere with a side
on which loops are null-homotopic bounds a ball: then every separating sphere bounds a ball. -/
theorem boundsBall_of_not_isPreconnected {N : Type} [TopologicalSpace N] [T2Space N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] {x₀ : N}
    [Group.ResiduallyFinite (FundamentalGroup N x₀)]
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (hΔ : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ Δ : LaurentPolynomial ℤ,
        IsModuleOrder φ ((Representation.leftRegular ℤ G).comp α) 1 Δ ∧ Δ ≠ 0)
    (hball : ∀ (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N)
      (p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), IsOpenEmbedding c →
      ¬ JoinedIn (range fun y => c (y, 0))ᶜ (c (p, -1)) (c (p, 1)) →
      ((∀ l : Path (c (p, -1)) (c (p, -1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) ∨
        ∀ l : Path (c (p, 1)) (c (p, 1)), (∀ u, l u ∉ range fun y => c (y, 0)) →
          l.Homotopic (Path.refl _)) →
      Manifold3.BoundsBall (range fun y => c (y, 0)))
    {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → N} (hc : IsOpenEmbedding c)
    (hsep : ¬ IsPreconnected (range fun y => c (y, 0))ᶜ) :
    Manifold3.BoundsBall (range fun y => c (y, 0)) := by
  have : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := N)
  obtain ⟨v, hv⟩ := NormedSpace.sphere_nonempty (x := (0 : EuclideanSpace ℝ (Fin 3))).2
    (zero_le_one (α := ℝ))
  have hall : ∀ (G : Type) [Group G] [Finite G] (α : FundamentalGroup N x₀ →* G), Surjective α →
      ∃ r : ℤ[T;T⁻¹], r ≠ 0 ∧
        ∀ x : groupHomology (Rep.of (regularRep ℤ φ α)) 1, r • x = 0 := fun G _ _ α hα => by
    obtain ⟨Δ, hΔ', hne⟩ := hΔ G α hα
    exact ((isModuleOrder_leftRegular_iff_isOrderB_regularRep φ α Δ).1
      hΔ').exists_ne_zero_forall_smul_eq_zero hne
  obtain ⟨h1, -⟩ := nullhomotopic_side_of_sphere hloc hφ hall hc ⟨v, hv⟩
  obtain ⟨P, Q, hP, hQ, hPQ, hu, -, -, hp, hq⟩ := KneserMilnor.exists_sides hc hsep
  refine hball c ⟨v, hv⟩ hc (fun ⟨η, hη⟩ => ?_) h1
  rcases (isPreconnected_range η.continuous).subset_or_subset hP hQ hPQ
    (range_subset_iff.2 fun u => hu.ge (hη u)) with h | h
  · exact disjoint_left.1 hPQ (h ⟨0, η.source⟩) (hq _ _ (by norm_num))
  · exact disjoint_left.1 hPQ (hp _ _ one_pos) (h ⟨1, η.target⟩)

end TwistedAlexanderB
