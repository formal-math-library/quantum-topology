/-
A component with connected complement of a surface that carries a class with torsion module.
-/
import Canon.Lemmas.TwistedAlexander.Detection.CocycleObstruction
import Canon.Lemmas.TwistedAlexander.Detection.EdgeOrbit
import Canon.Lemmas.TwistedAlexander.IndexFactor
import Canon.Lemmas.RingTheory.ModuleOrder
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.SurfaceTree
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Labels
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# A component of a surface of a class with connected complement

Let `φ` be a non-trivial class of a manifold and `S` a two-sided surface such that `φ` vanishes on
the loops off `S`, that is, the complement of `S` is labelled by the integers on which the group
acts through `φ`.  If every component separated, the class would be a combination of the side
indicators of the components and so vanish.  If moreover some non-zero polynomial annihilates the
untwisted Alexander module of `φ`, then `φ` vanishes on the loops off a component that does not
separate: in the tree of this component there is one orbit of vertices and one of edges, and the
edge stabilisers lie in the kernel.  This is the connectedness of a norm minimising surface in the
argument of Friedl and Vidussi, after McMullen.

## Main results

* `Canon.TwoSidedCut.exists_isPathConnected_compl_component`: some component does not separate.
* `TwistedAlexanderB.exists_component_labelling`: the class vanishes off one such component.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff LaurentPolynomial unitInterval
open Path.Homotopic.Quotient renaming mk → qmk

namespace Canon

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- Pieces whose ends are joined in the set form one orbit. -/
theorem Piece.exists_smul_of_joinedIn {W : Set M} {x y : M} (hx : x ∈ W) (hy : y ∈ W)
    (h : JoinedIn W x y) (p : Path.Homotopic.Quotient x₀ x) (q : Path.Homotopic.Quotient x₀ y) :
    ∃ g : FundamentalGroup M x₀, g • Piece.of hx p = Piece.of hy q := by
  obtain ⟨η, hη⟩ := h
  refine ⟨(FundamentalGroup.fromPath ((q.trans (qmk η).symm).trans p.symm))⁻¹, ?_⟩
  rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
  refine ⟨η, hη, ?_⟩
  show q = (((q.trans (qmk η).symm).trans p.symm).trans p).trans (qmk η)
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc p.symm, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The pieces of a path connected set form one orbit. -/
theorem Piece.exists_smul_of_isPathConnected {W : Set M} (hW : IsPathConnected W)
    (v w : Piece x₀ W) : ∃ g : FundamentalGroup M x₀, g • v = w := by
  obtain ⟨x, hx, p, rfl⟩ := v.exists_of
  obtain ⟨y, hy, q, rfl⟩ := w.exists_of
  exact Piece.exists_smul_of_joinedIn hx hy (hW.joinedIn x hx y hy) p q

/-- A closed set that a connected space separates, with a neighbourhood made of itself and two
connected halves, has the halves on different open parts of its complement. -/
theorem exists_isOpen_separating [PreconnectedSpace M] {C P Q O : Set M} (hC : IsClosed C)
    (hsep : ¬ IsPreconnected Cᶜ) (hP : IsPreconnected P) (hQ : IsPreconnected Q)
    (hPC : Disjoint P C) (hQC : Disjoint Q C) (hO : IsOpen O) (hCO : C ⊆ O)
    (hOsub : O ⊆ C ∪ (P ∪ Q)) :
    ∃ A : Set M, IsOpen A ∧ IsOpen (Cᶜ \ A) ∧ A ⊆ Cᶜ ∧ P ⊆ A ∧ Disjoint Q A := by
  simp only [IsPreconnected, not_forall, exists_prop] at hsep
  obtain ⟨u, v, hu, hv, hcov, hun, hvn, huv⟩ := hsep
  rw [not_nonempty_iff_eq_empty] at huv
  set A := Cᶜ ∩ u
  set B := Cᶜ ∩ v
  have hA : IsOpen A := hC.isOpen_compl.inter hu
  have hB : IsOpen B := hC.isOpen_compl.inter hv
  have hAB : Disjoint A B :=
    Set.disjoint_left.2 fun z hz hz' => (subset_empty_iff.2 huv) ⟨hz.1, hz.2, hz'.2⟩
  have hcover : ∀ {R : Set M}, Disjoint R C → R ⊆ A ∪ B := fun hR z hz =>
    (hcov (Set.disjoint_left.1 hR hz)).imp (⟨Set.disjoint_left.1 hR hz, ·⟩)
      (⟨Set.disjoint_left.1 hR hz, ·⟩)
  -- both halves in one part would make the other clopen
  have hboth : ∀ A B : Set M, IsOpen A → IsOpen B → Disjoint A B → Cᶜ = A ∪ B → A.Nonempty →
      B.Nonempty → P ⊆ A → Q ⊆ A → False := by
    intro A B hA hB hAB hcov hAne hBne hPA hQA
    have hcl : IsClosed B := by
      refine ⟨?_⟩
      have : Bᶜ = A ∪ O := by
        ext z
        constructor
        · intro hz
          by_cases hzC : z ∈ C
          · exact Or.inr (hCO hzC)
          · exact Or.inl ((hcov.subset hzC).resolve_right hz)
        · rintro (hz | hz) hzB
          · exact Set.disjoint_left.1 hAB hz hzB
          · rcases hOsub hz with h | h | h
            · exact (hcov.symm.subset (Or.inr hzB)) h
            · exact Set.disjoint_left.1 hAB (hPA h) hzB
            · exact Set.disjoint_left.1 hAB (hQA h) hzB
      rw [this]
      exact hA.union hO
    obtain ⟨z, hz⟩ := hAne
    have huniv : B = univ := (IsClopen.eq_univ ⟨hcl, hB⟩ hBne)
    exact Set.disjoint_left.1 hAB hz (huniv ▸ mem_univ z)
  have hunion : Cᶜ = A ∪ B := by
    rw [← inter_union_distrib_left, inter_eq_left.2 hcov]
  have hin : ∀ R : Set M, IsPreconnected R → Disjoint R C → R ⊆ A ∨ R ⊆ B := fun R hR hRC =>
    (isPreconnected_iff_subset_of_disjoint.1 hR) A B hA hB (hcover hRC)
      (by rw [hAB.inter_eq, inter_empty])
  have hdiffA : Cᶜ \ A = B := by
    rw [hunion, union_sdiff_left, hAB.symm.sdiff_eq_left]
  have hdiffB : Cᶜ \ B = A := by
    rw [hunion, union_sdiff_right, hAB.sdiff_eq_left]
  rcases hin P hP hPC with hPA | hPB <;> rcases hin Q hQ hQC with hQA | hQB
  · exact (hboth A B hA hB hAB hunion hun hvn hPA hQA).elim
  · exact ⟨A, hA, hdiffA ▸ hB, inter_subset_left, hPA, hAB.symm.mono_left hQB⟩
  · exact ⟨B, hB, hdiffB ▸ hA, inter_subset_left, hPB, hAB.mono_left hQA⟩
  · exact (hboth B A hB hA hAB.symm (hunion.trans (union_comm A B)) hvn hun hPB hQB).elim

namespace TwoSidedCut

variable (E : TwoSidedCut M) [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]

/-- **A component that does not separate.**  When a non-trivial homomorphism to the integers
has equivariant heights on the pieces off a collared set, some component of the set has path
connected complement. -/
theorem exists_isPathConnected_compl_component
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N → l.Homotopic (Path.refl a))
    {φ : FundamentalGroup M x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    (h : Piece x₀ E.surfaceᶜ → ℤ) (hh : ∀ g v, h (g • v) = (φ g).toAdd + h v) :
    ∃ x ∈ E.surface, IsPathConnected (connectedComponentIn E.surface x)ᶜ := by
  classical
  by_contra! hsep
  have := E.locallyPathConnectedSpace_surface
  have : CompactSpace E.surface := isCompact_iff_compactSpace.1 E.isCompact
  have hT := E.isTree_graph (x₀ := x₀) hloc
  let K : ConnectedComponents E.surface → Set M := fun c =>
    Subtype.val '' (ConnectedComponents.mk ⁻¹' {c})
  have hK : ∀ s : E.surface, K (ConnectedComponents.mk s) =
      connectedComponentIn E.surface (s : M) := fun s => by
    rw [connectedComponentIn_eq_image s.2]
    exact congrArg (Subtype.val '' ·) connectedComponents_preimage_singleton
  have hmem : ∀ (c : ConnectedComponents E.surface) (z : E.surface × ℝ),
      E.collar z ∈ K c ↔ z.2 = 0 ∧ ConnectedComponents.mk z.1 = c := by
    rintro c ⟨s, t⟩
    constructor
    · rintro ⟨a, ha, he⟩
      obtain rfl : t = 0 := E.collar_mem_surface_iff.1 (he ▸ a.2)
      rw [E.collar_zero] at he
      exact ⟨rfl, Subtype.ext he ▸ ha⟩
    · rintro ⟨rfl : t = 0, ha⟩
      exact ⟨s, ha, (E.collar_zero s).symm⟩
  -- each component has a side indicator
  have hpart : ∀ c, ∃ P : M → ℤ,
      (∀ x y : M, ∀ η : Path x y, (∀ t, η t ∉ K c) → P x = P y) ∧
      ∀ u : E.surface, ConnectedComponents.mk u = c →
        P (E.collar (u, 1)) = 1 ∧ P (E.collar (u, -1)) = 0 := by
    intro c
    obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
    have hKc : IsClosed (K (ConnectedComponents.mk s)) :=
      (isClosed_singleton.preimage ConnectedComponents.continuous_coe).isCompact.image
        continuous_subtype_val |>.isClosed
    let half : Set ℝ → Set M := fun J => E.collar '' (connectedComponent s ×ˢ J)
    have hhalf : ∀ J : Set ℝ, IsPreconnected J → (0 : ℝ) ∉ J →
        IsPreconnected (half J) ∧ Disjoint (half J) (K (ConnectedComponents.mk s)) := by
      intro J hJ h0
      refine ⟨(isPreconnected_connectedComponent.prod hJ).image _
        E.isOpenEmbedding.continuous.continuousOn, Set.disjoint_left.2 ?_⟩
      rintro _ ⟨z, hz, rfl⟩ hzK
      exact h0 (((hmem _ z).1 hzK).1 ▸ hz.2)
    have hnp : ¬ IsPreconnected (K (ConnectedComponents.mk s))ᶜ := fun hp => by
      refine hsep s s.2 ?_
      rw [← hK]
      exact hKc.isOpen_compl.isConnected_iff_isPathConnected.1
        ⟨⟨E.collar (s, 1), fun h => one_ne_zero ((hmem _ _).1 h).1⟩, hp⟩
    obtain ⟨A, hA, hB, hAK, hplus, hminus⟩ := exists_isOpen_separating hKc hnp
      (hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi).1
      (hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio).1
      (hhalf (Ioi 0) isPreconnected_Ioi self_notMem_Ioi).2
      (hhalf (Iio 0) isPreconnected_Iio self_notMem_Iio).2
      (E.isOpenEmbedding.isOpenMap _ (isOpen_connectedComponent.prod isOpen_univ) :
        IsOpen (half univ))
      (fun z hz => by
        obtain ⟨a, ha, rfl⟩ := hz
        exact ⟨(a, 0), ⟨by rwa [connectedComponents_preimage_singleton] at ha, trivial⟩,
          E.collar_zero a⟩)
      (by
        rintro _ ⟨⟨a, t⟩, ⟨ha, -⟩, rfl⟩
        rcases lt_trichotomy t 0 with ht | ht | ht
        · exact Or.inr (Or.inr ⟨(a, t), ⟨ha, ht⟩, rfl⟩)
        · exact Or.inl ((hmem _ _).2 ⟨ht, ConnectedComponents.coe_eq_coe'.2 ha⟩)
        · exact Or.inr (Or.inl ⟨(a, t), ⟨ha, ht⟩, rfl⟩))
    refine ⟨A.indicator fun _ => 1, fun x y η hη => ?_, fun u hu => ?_⟩
    · have hsub : range η ⊆ A ∪ ((K (ConnectedComponents.mk s))ᶜ \ A) := by
        rintro _ ⟨t, rfl⟩
        exact (em (η t ∈ A)).imp id fun h => ⟨hη t, h⟩
      rcases (isPreconnected_iff_subset_of_disjoint.1 (isPreconnected_range η.continuous)) A _
        hA hB hsub (by rw [inter_sdiff_self, inter_empty]) with h' | h'
      · rw [indicator_of_mem (h' ⟨0, η.source⟩), indicator_of_mem (h' ⟨1, η.target⟩)]
      · rw [indicator_of_notMem (h' ⟨0, η.source⟩).2, indicator_of_notMem (h' ⟨1, η.target⟩).2]
    · have hu' : u ∈ connectedComponent s := ConnectedComponents.coe_eq_coe'.1 hu
      exact ⟨indicator_of_mem (hplus ⟨(u, 1), ⟨hu', (one_pos : (0 : ℝ) < 1)⟩, rfl⟩) _,
        indicator_of_notMem (Set.disjoint_left.1 hminus
          ⟨(u, -1), ⟨hu', (neg_one_lt_zero : (-1 : ℝ) < 0)⟩, rfl⟩) _⟩
  choose P hP hPside using hpart
  -- the jump of the heights across a component
  have hd : ∀ c, ∃ d : ℤ, ∀ (u : E.surface) (q : Path.Homotopic.Quotient x₀ (u : M)),
      ConnectedComponents.mk u = c →
      h (E.plus (Piece.of u.2 q)) - h (E.minus (Piece.of u.2 q)) = d := by
    intro c
    obtain ⟨s, rfl⟩ := ConnectedComponents.surjective_coe c
    refine ⟨h (E.plus (Piece.of s.2 (qmk (PathConnectedSpace.somePath x₀ (s : M))))) -
      h (E.minus (Piece.of s.2 (qmk (PathConnectedSpace.somePath x₀ (s : M))))), fun u q hu => ?_⟩
    have hj : JoinedIn E.surface (s : M) u := by
      have hu' : u ∈ pathComponent s := by
        rw [pathComponent_eq_connectedComponent]
        exact ConnectedComponents.coe_eq_coe'.1 hu
      exact (joinedIn_iff_joined s.2 u.2).2 hu'
    obtain ⟨g, hg⟩ := Piece.exists_smul_of_joinedIn s.2 u.2 hj
      (qmk (PathConnectedSpace.somePath x₀ (s : M))) q
    rw [← hg, E.plus_smul, E.minus_smul, hh, hh]
    ring
  choose d hd using hd
  have : Fintype (ConnectedComponents E.surface) := Fintype.ofFinite _
  -- the combination of the indicators with these jumps
  let L : Labelling (fun (_ : FundamentalGroup M x₀) (n : ℤ) => n) E.surfaceᶜ :=
    { toFun := fun x _ _ => ∑ c, d c * P c x
      map_loop := fun _ _ _ _ => rfl
      map_path := fun x y _ _ _ η hη => Finset.sum_congr rfl fun c _ => by
        rw [hP c x y η fun t ht => hη t (by
          obtain ⟨a, -, ha⟩ := ht
          exact ha ▸ a.2)] }
  have hLsmul : ∀ (g : FundamentalGroup M x₀) v, Piece.lift L (g • v) = Piece.lift L v := by
    intro g v
    obtain ⟨x, hx, q, rfl⟩ := v.exists_of
    rfl
  let D : Piece x₀ E.surfaceᶜ → ℤ := fun v => h v - Piece.lift L v
  have hedge : ∀ e, D (E.minus e) = D (E.plus e) := by
    intro e
    obtain ⟨x, hx, q, rfl⟩ := e.exists_of
    have hjump := hd _ ⟨x, hx⟩ q rfl
    have hsum : Piece.lift L (E.plus (Piece.of hx q)) - Piece.lift L (E.minus (Piece.of hx q)) =
        d (ConnectedComponents.mk (⟨x, hx⟩ : E.surface)) := by
      show (∑ c, d c * P c (E.collar (⟨x, hx⟩, 1))) -
        (∑ c, d c * P c (E.collar (⟨x, hx⟩, -1))) = _
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single
        (ConnectedComponents.mk (⟨x, hx⟩ : E.surface))]
      · rw [(hPside _ _ rfl).1, (hPside _ _ rfl).2]
        ring
      · intro c _ hc
        have hfib := hP c _ _ (E.fibrePath ⟨x, hx⟩ 1 (-1)) fun t ht => hc (by
          rw [fibrePath_apply] at ht
          exact ((hmem _ _).1 ht).2.symm)
        rw [hfib, sub_self]
      · exact fun hc => absurd (Finset.mem_univ _) hc
    simp only [D]
    linarith
  have hconst : ∀ v w, D v = D w := by
    intro v w
    obtain ⟨p⟩ := hT.connected.preconnected v w
    induction p with
    | nil => rfl
    | cons hadj _ ih =>
      refine Eq.trans ?_ ih
      rcases (E.graph_adj_iff hloc).1 hadj with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
      exacts [hedge e, (hedge e).symm]
  obtain ⟨v⟩ := hT.connected.nonempty
  refine hφ (MonoidHom.ext fun g => Multiplicative.toAdd.injective ?_)
  have := hconst (g • v) v
  simp only [D, hh, hLsmul] at this
  rw [MonoidHom.one_apply, toAdd_one]
  linarith

end TwoSidedCut

end Canon

namespace TwistedAlexanderB

open Canon

/-- A set whose pieces have stabilisers in the kernel of a class is labelled through the class. -/
theorem exists_labelling_of_stabilizer_le_ker {N : Type*} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} {W : Set N}
    (hstab : ∀ v : Piece x₀ W, MulAction.stabilizer (FundamentalGroup N x₀) v ≤ φ.ker) :
    Nonempty (Labelling (fun g (n : ℤ) => (φ g).toAdd + n) W) := by
  let q : Piece x₀ W → Piece x₀ W := fun v =>
    (Quotient.mk (MulAction.orbitRel (FundamentalGroup N x₀) (Piece x₀ W)) v).out
  have hq : ∀ v, ∃ γ : FundamentalGroup N x₀, γ • q v = v := fun v =>
    MulAction.mem_orbit_iff.1 (MulAction.mem_orbit_symm.1 (Quotient.mk_out
      (s := MulAction.orbitRel (FundamentalGroup N x₀) (Piece x₀ W)) v))
  choose γ hγ using hq
  have hsmul : ∀ (g : FundamentalGroup N x₀) v, q (g • v) = q v := fun g v =>
    congrArg Quotient.out (Quotient.sound (MulAction.mem_orbit v g))
  have hlab : ∀ g v, (φ (γ (g • v))).toAdd = (φ g).toAdd + (φ (γ v)).toAdd := fun g v => by
    have hmem : (g * γ v)⁻¹ * γ (g • v) ∈
        MulAction.stabilizer (FundamentalGroup N x₀) (q v) := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, mul_smul, hγ]
      conv_lhs => rw [← hsmul g v]
      exact hγ _
    have h1 := hstab (q v) hmem
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at h1
    rw [← h1, map_mul, toAdd_mul]
  exact ⟨{
    toFun := fun y hy p => (φ (γ (Piece.of hy p))).toAdd
    map_loop := fun y hy g p => by
      rw [← hlab, Piece.smul_of, inv_inv]
    map_path := fun y y' hy hy' p η hη => by rw [Piece.of_trans hy hy' p η hη] }⟩

/-- **The class vanishes off a component that does not separate.**  The complement of a smooth
two-sided surface is labelled through the non-trivial class and a non-zero polynomial annihilates
the untwisted module: some component has path connected complement, labelled through the class. -/
theorem exists_component_labelling {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [ConnectedSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
    {x₀ : N} {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : φ ≠ 1)
    {r : ℤ[T;T⁻¹]} (hr : r ≠ 0)
    (hH : ∀ z : groupHomology (Rep.of (regularRep ℤ φ
      (1 : FundamentalGroup N x₀ →* PUnit.{1}))) 1, r • z = 0)
    {S : Set N} (hS : IsSmoothTwoSidedSurface S)
    (L : Labelling (fun g (n : ℤ) => (φ g).toAdd + n) Sᶜ) :
    ∃ x ∈ S, IsPathConnected (connectedComponentIn S x)ᶜ ∧
      Nonempty (Labelling (fun g (n : ℤ) => (φ g).toAdd + n)
        (connectedComponentIn S x)ᶜ) := by
  classical
  have : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_modelWithCorners (𝓡∂ 3)
  have : PathConnectedSpace N := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc := exists_nhds_loops_nullhomotopic_of_model (𝓡∂ 3) (M := N)
  obtain ⟨E, rfl⟩ := hS.isTwoSided.exists_twoSidedCut hS.1.isCompact
  let act : MulAction (FundamentalGroup N x₀) ℤ := MulAction.compHom ℤ φ
  have hh : ∀ g v, Piece.lift L (g • v) = (φ g).toAdd + Piece.lift L v := fun g v =>
    Piece.lift_smul (V := ℤ) L g v
  obtain ⟨x, hx, hcompl⟩ := E.exists_isPathConnected_compl_component hloc hφ (Piece.lift L) hh
  refine ⟨x, hx, hcompl, ?_⟩
  have hcomp := hS.component x
  obtain ⟨D, hD⟩ := hcomp.isTwoSided.exists_twoSidedCut hcomp.1.isCompact
  have := E.locallyPathConnectedSpace_surface
  have hDE : D.surface ⊆ E.surface := hD ▸ connectedComponentIn_subset _ _
  have hCp : IsPathConnected D.surface := by
    rw [hD, connectedComponentIn_eq_image hx, ← pathComponent_eq_connectedComponent]
    exact isPathConnected_pathComponent.image continuous_subtype_val
  have hcompl' : IsPathConnected D.surfaceᶜ := hD.symm ▸ hcompl
  have hT := D.isTree_graph (x₀ := x₀) hloc
  have hadj : ∀ u v, (D.graph x₀).Adj u v →
      ∃ e, D.minus e = u ∧ D.plus e = v ∨ D.minus e = v ∧ D.plus e = u := fun u v huv => by
    rcases (D.graph_adj_iff hloc).1 huv with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
    exacts [⟨e, .inl ⟨h1, h2⟩⟩, ⟨e, .inr ⟨h1, h2⟩⟩]
  have hedge : ∀ e : Piece x₀ D.surface,
      MulAction.stabilizer (FundamentalGroup N x₀) e ≤ φ.ker := fun e g hg => by
    have h1 : g • E.plus (Piece.ofSubset hDE e) = E.plus (Piece.ofSubset hDE e) := by
      rw [← E.plus_smul, ← Piece.ofSubset_smul, MulAction.mem_stabilizer_iff.1 hg]
    have h2 := hh g (E.plus (Piece.ofSubset hDE e))
    rw [h1, right_eq_add] at h2
    exact MonoidHom.mem_ker.2 (Multiplicative.toAdd.injective (h2.trans toAdd_one.symm))
  obtain ⟨z, hz⟩ := hCp.nonempty
  let e₀ : Piece x₀ D.surface := Piece.of hz (qmk (PathConnectedSpace.somePath x₀ z))
  have hconn : ∀ A : Set (Piece x₀ D.surfaceᶜ), (∀ e, D.minus e ∈ A ↔ D.plus e ∈ A) →
      ∀ v ∈ A, ∀ w, w ∈ A := by
    intro A hA v hv w
    obtain ⟨p⟩ := hT.connected.preconnected v w
    induction p with
    | nil => exact hv
    | cons hab q ih =>
      obtain ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj _ _ hab
      exacts [ih ((hA e).1 hv), ih ((hA e).2 hv)]
  have hker := stabilizer_le_ker_of_smul_eq_zero φ D.minus D.plus D.minus_smul D.plus_smul
    (hT.exists_edgePotential (D.adj_ends hloc) (fun _ _ => D.ends_injective hloc)
      (fun e e' h1 h2 => D.minus_ne_plus hloc e e' ⟨h1, h2⟩))
    hconn (Piece.exists_smul_of_isPathConnected hcompl')
    (Piece.exists_smul_of_isPathConnected hCp) hr hH e₀ (hedge e₀) (D.plus e₀)
  rw [← hD]
  refine exists_labelling_of_stabilizer_le_ker fun v g hg => ?_
  obtain ⟨k, rfl⟩ := Piece.exists_smul_of_isPathConnected hcompl' (D.plus e₀) v
  have h1 : k⁻¹ * g * k ∈ MulAction.stabilizer (FundamentalGroup N x₀) (D.plus e₀) := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, mul_smul, MulAction.mem_stabilizer_iff.1 hg,
      inv_smul_smul]
  have h2 := hker h1
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, mul_comm (φ k)⁻¹, mul_assoc, inv_mul_cancel,
    mul_one] at h2
  exact h2

end TwistedAlexanderB

end
