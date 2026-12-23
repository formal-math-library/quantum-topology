import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ProductPiece
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Pairs
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.PieceGroups
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Tree
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Union

/-!
# A cut along π₁-injective tori and the stabilisers of its tree

Finitely many disjoint two-sided π₁-injective tori form one collared π₁-injective set. In the tree
of such a set the vertices are, up to the fundamental group, the components of the complement, the
stabiliser of a vertex is the fundamental group of its component, and an element fixing an edge
lies in the image of the group of a torus, so two of them commute.

## Main results

* `Canon.exists_twoSidedCut_sUnion`: a family of tori as one collared set.
* `Canon.TwoSidedCut.exists_smul_eq_iff`: the orbits of the vertices.
* `Canon.TwoSidedCut.nonempty_stabilizer_mulEquiv`: the stabiliser of a vertex.
* `Canon.TwoSidedCut.commute_of_fix_edge`: the stabiliser of an edge.
-/

noncomputable section

open Set Topology Function
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

universe u

variable {M : Type u} [TopologicalSpace M]

/-- The fundamental group of a product of two spaces with abelian groups is abelian. -/
theorem commute_fundamentalGroup_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : ∀ (x : X) (a b : FundamentalGroup X x), Commute a b)
    (hY : ∀ (y : Y) (a b : FundamentalGroup Y y), Commute a b) (p : X × Y)
    (a b : FundamentalGroup (X × Y) p) : Commute a b :=
  (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) (a * b)).symm.trans
    ((congrArg₂ Path.Homotopic.prod
      (show FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p (a * b) =
          FundamentalGroup.map ⟨Prod.fst, continuous_fst⟩ p (b * a) by
        rw [map_mul, map_mul]; exact (hX _ _ _).eq)
      (show FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p (a * b) =
          FundamentalGroup.map ⟨Prod.snd, continuous_snd⟩ p (b * a) by
        rw [map_mul, map_mul]; exact (hY _ _ _).eq)).trans
      (Path.Homotopic.prod_projLeft_projRight (a₁ := p.1) (b₁ := p.2) (b * a)))

/-- A homeomorphism is injective on fundamental groups. -/
theorem injective_map_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : Injective (FundamentalGroup.map (e : C(X, Y)) x) := by
  refine fundamentalGroup_map_injective_of_comp (g := (e.symm : C(Y, X))) ?_
  rw [show (e.symm : C(Y, X)).comp (e : C(X, Y)) = ContinuousMap.id X from
    ContinuousMap.ext e.symm_apply_apply]
  exact fundamentalGroup_map_id_injective _

/-- The fundamental group of a space homeomorphic to the torus is abelian. -/
theorem commute_fundamentalGroup_of_homeomorph_torus {X : Type*} [TopologicalSpace X]
    (e : X ≃ₜ Circle × Circle) (x : X) (a b : FundamentalGroup X x) : Commute a b := by
  have hC : ∀ (z : Circle) (c d : FundamentalGroup Circle z), Commute c d := fun z c d => by
    let φ := (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected z (1 : Circle)).trans
      Circle.degreeEquiv
    exact φ.injective (by rw [map_mul, map_mul, mul_comm])
  exact injective_map_homeomorph e x (by
    rw [map_mul, map_mul]; exact (commute_fundamentalGroup_prod hC hC _ _ _).eq)

/-- The inclusion of the component of a point of a set is bijective on fundamental groups, for
every subset that holds the component. -/
theorem bijective_map_inclusion_of_connectedComponentIn_subset {A U : Set M} (hAU : A ⊆ U)
    {x : M} (hx : x ∈ A) (h : connectedComponentIn U x ⊆ A) :
    Bijective (FundamentalGroup.map
      (⟨inclusion hAU, continuous_inclusion hAU⟩ : C(A, U)) ⟨x, hx⟩) := by
  let L : Set U := Subtype.val ⁻¹' A
  let e : A ≃ₜ L :=
    { toFun := fun z => ⟨⟨z, hAU z.2⟩, z.2⟩
      invFun := fun z => ⟨z.1.1, z.2⟩
      left_inv := fun z => rfl
      right_inv := fun z => rfl }
  have hL : connectedComponent (⟨x, hAU hx⟩ : U) ⊆ L := fun z hz =>
    h (by rw [connectedComponentIn_eq_image (hAU hx)]; exact ⟨z, hz, rfl⟩)
  have he : Bijective (FundamentalGroup.map (e : C(A, L)) ⟨x, hx⟩) := by
    refine ⟨injective_map_homeomorph e _, fun a => ⟨FundamentalGroup.map (e.symm : C(L, A))
      (e ⟨x, hx⟩) a, ?_⟩⟩
    exact (fundamentalGroup_map_comp_apply (e : C(A, L)) (e.symm : C(L, A)) _ a).symm.trans
      (fundamentalGroup_map_id (X := L) a)
  have hc := (bijective_map_val_of_connectedComponent_subset
    (x := (⟨x, hAU hx⟩ : U)) (L := L) hx hL).comp he
  have hfun : ⇑(FundamentalGroup.map (⟨inclusion hAU, continuous_inclusion hAU⟩ : C(A, U))
      ⟨x, hx⟩) =
      ⇑(FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(L, U)) (e ⟨x, hx⟩)) ∘
        ⇑(FundamentalGroup.map (e : C(A, L)) ⟨x, hx⟩) :=
    funext fun a => fundamentalGroup_map_comp_apply (⟨Subtype.val, continuous_subtype_val⟩ :
      C(L, U)) (e : C(A, L)) ⟨x, hx⟩ a
  rw [hfun]
  exact hc

/-- A component of a finite union of disjoint closed sets lies in one of them. -/
theorem connectedComponentIn_sUnion_subset {T : Set (Set M)} (hfin : T.Finite)
    (hclosed : ∀ S ∈ T, IsClosed S) (hdisj : T.PairwiseDisjoint id) {S : Set M} (hS : S ∈ T)
    {x : M} (hx : x ∈ S) : connectedComponentIn (⋃₀ T) x ⊆ S := by
  intro y hy
  by_contra hyS
  have hsub := connectedComponentIn_subset (⋃₀ T) x
  obtain ⟨z, -, hzS, S', ⟨hS', hne⟩, hzS'⟩ := isPreconnected_closed_iff.1
    (isPreconnected_connectedComponentIn (F := ⋃₀ T) (x := x)) S (⋃₀ (T \ {S})) (hclosed S hS)
    (by
      rw [sUnion_eq_biUnion]
      exact (hfin.sdiff).isClosed_biUnion fun R hR => hclosed R hR.1)
    (fun z hz => by
      obtain ⟨R, hR, hzR⟩ := hsub hz
      rcases eq_or_ne R S with rfl | hne
      · exact .inl hzR
      · exact .inr ⟨R, ⟨hR, hne⟩, hzR⟩)
    ⟨x, mem_connectedComponentIn ⟨S, hS, hx⟩, hx⟩
    ⟨y, hy, by
      obtain ⟨R, hR, hyR⟩ := hsub hy
      exact ⟨R, ⟨hR, fun e => hyS (e ▸ hyR)⟩, hyR⟩⟩
  exact (hdisj hS hS' (Ne.symm hne)).ne_of_mem hzS hzS' rfl

/-- A finite union of disjoint closed π₁-injective sets is π₁-injective. -/
theorem isPi1Injective_sUnion {T : Set (Set M)} (hfin : T.Finite)
    (hclosed : ∀ S ∈ T, IsClosed S) (hdisj : T.PairwiseDisjoint id)
    (hinj : ∀ S ∈ T, IsPi1Injective S) : IsPi1Injective (⋃₀ T) := by
  rintro ⟨x, S, hS, hx⟩
  have hsub : S ⊆ ⋃₀ T := subset_sUnion_of_mem hS
  refine Injective.of_comp_right ?_ (bijective_map_inclusion_of_connectedComponentIn_subset hsub
    hx (connectedComponentIn_sUnion_subset hfin hclosed hdisj hS hx)).2
  intro a b h
  simp only [comp_apply] at h
  exact hinj S hS ⟨x, hx⟩ ((fundamentalGroup_map_comp_apply _ _ _ a).trans
    (h.trans (fundamentalGroup_map_comp_apply _ _ _ b).symm))

/-- The group at a point of a finite union of disjoint closed sets with abelian groups is
abelian. -/
theorem commute_fundamentalGroup_sUnion {T : Set (Set M)} (hfin : T.Finite)
    (hclosed : ∀ S ∈ T, IsClosed S) (hdisj : T.PairwiseDisjoint id)
    (hcomm : ∀ S ∈ T, ∀ (y : S) (a b : FundamentalGroup S y), Commute a b) (x : ↥(⋃₀ T))
    (a b : FundamentalGroup ↥(⋃₀ T) x) : Commute a b := by
  obtain ⟨x, S, hS, hx⟩ := x
  have hb := bijective_map_inclusion_of_connectedComponentIn_subset (subset_sUnion_of_mem hS) hx
    (connectedComponentIn_sUnion_subset hfin hclosed hdisj hS hx)
  obtain ⟨a', rfl⟩ := hb.2 a
  obtain ⟨b', rfl⟩ := hb.2 b
  exact (hcomm S hS _ a' b').map _

/-- Finitely many disjoint compact two-sided π₁-injective tori form a collared π₁-injective set
with abelian groups. -/
theorem exists_twoSidedCut_sUnion [T2Space M] {T : Set (Set M)} (hfin : T.Finite)
    (hdisj : T.PairwiseDisjoint id) (htorus : ∀ S ∈ T, Nonempty (S ≃ₜ Circle × Circle))
    (htwo : ∀ S ∈ T, IsTwoSided S) (hinj : ∀ S ∈ T, IsPi1Injective S) :
    ∃ C : TwoSidedCut M, C.surface = ⋃₀ T ∧ IsPi1Injective C.surface ∧
      ∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b := by
  have hcpt : ∀ S ∈ T, IsCompact S := fun S hS => by
    obtain ⟨e⟩ := htorus S hS
    exact isCompact_iff_compactSpace.2 e.symm.compactSpace
  suffices h : ∃ C : TwoSidedCut M, C.surface = ⋃₀ T by
    obtain ⟨C, hC⟩ := h
    refine ⟨C, hC, ?_⟩
    rw [hC]
    exact ⟨isPi1Injective_sUnion hfin (fun S hS => (hcpt S hS).isClosed) hdisj hinj,
      commute_fundamentalGroup_sUnion hfin (fun S hS => (hcpt S hS).isClosed) hdisj fun S hS =>
        commute_fundamentalGroup_of_homeomorph_torus (htorus S hS).some⟩
  clear htorus hinj
  induction T, hfin using Set.Finite.induction_on with
  | empty =>
    exact ⟨{
      surface := ∅
      collar := fun z => z.1.2.elim
      isCompact := isCompact_empty
      isOpenEmbedding := .of_continuous_injective_isOpenMap
        (continuous_of_const fun z => z.1.2.elim) (fun z => z.1.2.elim)
        (fun U _ => by
          rw [show U = ∅ from eq_empty_of_forall_notMem fun z => z.1.2.elim, image_empty]
          exact isOpen_empty)
      collar_zero := fun s => s.2.elim }, sUnion_empty.symm⟩
  | @insert S T hS _ ih =>
    obtain ⟨C, hC⟩ := ih (hdisj.subset (subset_insert _ _))
      (fun R hR => htwo R (mem_insert_of_mem _ hR)) fun R hR => hcpt R (mem_insert_of_mem _ hR)
    obtain ⟨D, hD⟩ := (htwo S (mem_insert _ _)).exists_twoSidedCut (hcpt S (mem_insert _ _))
    obtain ⟨E, hE⟩ := D.exists_union C (by
      rw [hC, hD, disjoint_sUnion_right]
      exact fun R hR => hdisj (mem_insert _ _) (mem_insert_of_mem _ hR)
        fun e => hS (e ▸ hR))
    exact ⟨E, by rw [hE, hC, hD, sUnion_insert]⟩

namespace TwoSidedCut

variable (C : TwoSidedCut M) {x₀ : M}

/-- Two vertices lie in one orbit exactly when they lie over one component of the complement. -/
theorem exists_smul_eq_iff [LocallyPathConnectedSpace M] [T2Space M] {x y : M}
    (hx : x ∈ C.surfaceᶜ) (hy : y ∈ C.surfaceᶜ) (p : Quotient x₀ x) (q : Quotient x₀ y) :
    (∃ g : FundamentalGroup M x₀, g • Piece.of hx p = Piece.of hy q) ↔
      connectedComponentIn C.surfaceᶜ x = connectedComponentIn C.surfaceᶜ y := by
  have hopen : IsOpen C.surfaceᶜ := C.isCompact.isClosed.isOpen_compl
  constructor
  · rintro ⟨g, hg⟩
    rw [Piece.smul_of, Piece.of_eq_of_iff] at hg
    obtain ⟨η, hη, -⟩ := hg
    refine connectedComponentIn_eq ?_
    exact (isPreconnected_range η.continuous).subset_connectedComponentIn ⟨0, η.source⟩
      (range_subset_iff.2 hη) ⟨1, η.target⟩
  · intro h
    have hc : IsPathConnected (connectedComponentIn C.surfaceᶜ x) :=
      (hopen.connectedComponentIn).isConnected_iff_isPathConnected.1
        (isConnected_connectedComponentIn_iff.2 hx)
    obtain ⟨η, hη⟩ := hc.joinedIn x (mem_connectedComponentIn hx) y
      (h ▸ mem_connectedComponentIn hy)
    refine ⟨(FundamentalGroup.fromPath ((q.trans (qmk η).symm).trans p.symm))⁻¹, ?_⟩
    rw [Piece.smul_of, inv_inv, Piece.of_eq_of_iff]
    refine ⟨η, fun t => connectedComponentIn_subset _ _ (hη t), ?_⟩
    show q = (((q.trans (qmk η).symm).trans p.symm).trans p).trans (qmk η)
    simp only [Path.Homotopic.Quotient.trans_assoc]
    rw [← Path.Homotopic.Quotient.trans_assoc p.symm,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]

/-- The stabiliser of a vertex is the fundamental group of its component of the complement. -/
theorem nonempty_stabilizer_mulEquiv [T2Space M] (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hinj : IsPi1Injective C.surface) {x : M} (hx : x ∈ C.surfaceᶜ) (γ : Path x₀ x) :
    Nonempty (MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) ≃*
      FundamentalGroup ↥(connectedComponentIn C.surfaceᶜ x)
        ⟨x, mem_connectedComponentIn hx⟩) := by
  let f := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.toMonoidHom.comp
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥C.surfaceᶜ, M)) ⟨x, hx⟩)
  have hf : Injective f := (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).symm.injective.comp
    (C.isPi1Injective_compl hM hinj ⟨x, hx⟩)
  have hstab : MulAction.stabilizer (FundamentalGroup M x₀) (Piece.of hx (qmk γ)) = f.range :=
    Subgroup.ext fun g => Piece.smul_mk_eq_iff g hx γ
  exact ⟨(MulEquiv.subgroupCongr hstab).trans <| (MonoidHom.ofInjective hf).symm.trans
    (MulEquiv.ofBijective _ (bijective_map_inclusion_of_connectedComponentIn_subset
      (connectedComponentIn_subset _ _) (mem_connectedComponentIn hx) subset_rfl)).symm⟩

/-- Two elements fixing one edge commute when the cut set has abelian groups. -/
theorem commute_of_fix_edge [T2Space M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    (hcomm : ∀ (x : C.surface) (a b : FundamentalGroup C.surface x), Commute a b)
    {u v : Piece x₀ C.surfaceᶜ} (huv : (C.graph x₀).Adj u v) {g h : FundamentalGroup M x₀}
    (hgu : g • u = u) (hgv : g • v = v) (hhu : h • u = u) (hhv : h • v = v) : Commute g h := by
  obtain ⟨e, he⟩ : ∃ e, C.minus e = u ∧ C.plus e = v ∨ C.minus e = v ∧ C.plus e = u := by
    rcases (C.graph_adj_iff hloc).1 huv with ⟨e, he⟩ | ⟨e, he⟩
    exacts [⟨e, .inl he⟩, ⟨e, .inr he⟩]
  obtain ⟨x, hx, p, rfl⟩ := e.exists_of
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  have hfix : ∀ k : FundamentalGroup M x₀, k • u = u → k • v = v →
      k ∈ CharacterVariety.pi1Image C.surface ⟨x, hx⟩ γ := fun k hku hkv => by
    refine (C.mem_pi1Image_of_smul_ends hloc k hx γ).1 ?_
    rw [endsLabelling_apply, Prod.smul_mk]
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [hku, hkv]
    · rw [hku, hkv]
  obtain ⟨a, rfl⟩ := hfix g hgu hgv
  obtain ⟨b, rfl⟩ := hfix h hhu hhv
  exact (hcomm _ a b).map _

end TwoSidedCut

end Canon

end
