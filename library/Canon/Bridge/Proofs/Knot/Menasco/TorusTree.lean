/-
Tori of a manifold with ends: the tree of a torus and the end tori.
-/
import Canon.Bridge.Proofs.Knot.Menasco.EndTree
import Canon.Lemmas.Knot.Menasco.CommutingEdges

/-!
# The tree of a torus and of the tori of the ends

In a 3-manifold without boundary and with trivial second homotopy group let a π₁-injective torus
miss finitely many π₁-injective tori, each of which cuts off an end in the shape of a half collar.
If the group of the torus commutes with that of one end torus, a vertex of the tree of their union
meets two edges only, one over the torus and one over an end torus.  The components over this
vertex then make a connected flat side with these two tori as frontier, and a loop at the frontier
in its closure is homotopic into the frontier.  The part of the manifold off the ends need not be
compact; the closure of the side is compact if it is.

## Main results

* `Canon.IsFlatSide.isPi1Injective_closure`;
* `Canon.TwoSidedCut.exists_flatSide_of_commute`.
-/

noncomputable section

open Set Function Topology MulAction
open scoped Topology.Homotopy
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)

namespace Canon

/-- The closure of a π₁-injective flat side with compact frontier is π₁-injective. -/
theorem IsFlatSide.isPi1Injective_closure {M : Type*} [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {U : Set M}
    (hU : IsFlatSide U) (hc : IsCompact (frontier U)) (hi : IsPi1Injective U) :
    IsPi1Injective (closure U) := fun x => by
  have hint : ∀ z : closure U, z ∈ manifoldInterior 3 (closure U) ↔ (z : M) ∈ U := fun z => by
    rw [show z ∈ manifoldInterior 3 (closure U) ↔ z ∉ manifoldBoundary 3 (closure U) from
      not_not.symm, hU.manifoldBoundary_eq, mem_preimage, hU.1.frontier_eq]
    exact ⟨fun h => not_not.1 fun h' => h ⟨z.2, h'⟩, fun h h' => h'.2 h⟩
  obtain ⟨F, hF0, -, hFi, hF1⟩ := hU.isTopologicalManifoldWithBoundary.exists_push_into_interior
    isOpen_univ (isClosed_closure.isClosedEmbedding_subtypeVal.isCompact_preimage hc)
    (subset_univ _)
  have hin : ∀ z : closure U, F (1, z) ∈ manifoldInterior 3 (closure U) := fun z => by
    by_cases hz : (z : M) ∈ U
    · exact hFi 1 z ((hint z).2 hz)
    · exact hF1 z (show (z : M) ∈ frontier U from hU.1.frontier_eq ▸ ⟨z.2, hz⟩)
  let G : C(closure U, U) := ⟨fun z => ⟨F (1, z), (hint _).1 (hin z)⟩, by fun_prop⟩
  let H : C(U, closure U) := ⟨inclusion subset_closure, continuous_inclusion _⟩
  let Φ : (ContinuousMap.id (closure U)).Homotopy (H.comp G) :=
    { toContinuousMap := F
      map_zero_left := hF0
      map_one_left := fun z => rfl }
  have hG : Injective (FundamentalGroup.map G x) :=
    fundamentalGroup_map_injective_of_comp
      (fundamentalGroup_map_injective_of_homotopic ⟨Φ⟩ (fundamentalGroup_map_id_injective x))
  refine fundamentalGroup_map_injective_of_homotopic
    (f := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)).comp G)
    ⟨{ toFun := fun q => F (unitInterval.symm q.1, q.2)
       continuous_toFun := by fun_prop
       map_zero_left := fun z => congrArg (fun t => (F (t, z) : M)) unitInterval.symm_zero
       map_one_left := fun z => by
         show (F (unitInterval.symm 1, z) : M) = z
         rw [unitInterval.symm_one, hF0] }⟩ ?_
  intro a b hab
  exact hG ((hi (G x)) (by
    rwa [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]))

/-- A closed part of a set whose rest is closed in the set is not left by paths in the set. -/
private theorem mem_of_path {M : Type*} [TopologicalSpace M] {W A B : Set M} (hA : IsClosed A)
    (hB : IsClosed B) (hWAB : W ⊆ A ∪ B) (hAB : Disjoint (W ∩ A) B) {x y : M} (η : Path x y)
    (hη : ∀ t, η t ∈ W) (hx : x ∈ A) : y ∈ A := by
  by_contra hy
  obtain ⟨z, ⟨u, rfl⟩, hzA, hzB⟩ := isPreconnected_closed_iff.1
    (isPreconnected_range η.continuous) A B hA hB (range_subset_iff.2 fun t => hWAB (hη t))
    ⟨x, ⟨0, η.source⟩, hx⟩
    ⟨y, ⟨1, η.target⟩, (hWAB (η.target ▸ hη 1)).resolve_left hy⟩
  exact disjoint_left.1 hAB ⟨hη u, hzA⟩ hzB

namespace TwoSidedCut

/-- Finitely many collared sets that do not meet, and one more, form one. -/
theorem exists_union_finset {M : Type*} [TopologicalSpace M] [T2Space M] (C : TwoSidedCut M)
    {ι : Type*} (D : ι → TwoSidedCut M) (hCD : ∀ i, Disjoint C.surface (D i).surface)
    (hDD : Pairwise fun i j => Disjoint (D i).surface (D j).surface) (s : Finset ι) :
    ∃ X : TwoSidedCut M, X.surface = C.surface ∪ ⋃ i ∈ s, (D i).surface := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨C, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨X, hX⟩ := ih
    obtain ⟨Y, hY⟩ := X.exists_union (D a) (by
      rw [hX, disjoint_union_left, disjoint_iUnion₂_left]
      exact ⟨hCD a, fun j hj => hDD fun h => ha (h ▸ hj)⟩)
    refine ⟨Y, hY.trans ?_⟩
    rw [hX, Finset.set_biUnion_insert, union_assoc, union_comm _ (D a).surface]

variable {M : Type} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ConnectedSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- Where two tori with commuting groups are a π₁-injective torus and a torus of an end, the torus
and an end torus bound a connected flat side away from the ends, in which the loops at the frontier
come from it. -/
theorem exists_flatSide_of_commute (hπ₂ : ∀ x : M, Subsingleton (π_ 2 M x)) (C : TwoSidedCut M)
    (hC : Nonempty (C.surface ≃ₜ Circle × Circle)) (hCi : IsPi1Injective C.surface) {ι : Type*}
    [Finite ι] (D : ι → TwoSidedCut M) (hD : ∀ i, Nonempty ((D i).surface ≃ₜ Circle × Circle))
    (hDi : ∀ i, IsPi1Injective (D i).surface)
    (hcl : ∀ i, IsClosed ((D i).collar '' (univ ×ˢ Iic 0)))
    (hCD : ∀ i, Disjoint C.surface ((D i).collar '' (univ ×ˢ Iic 0)))
    (hDD : Pairwise fun i j =>
      Disjoint ((D i).collar '' (univ ×ˢ Iic 0)) ((D j).collar '' (univ ×ˢ Iic 0)))
    {x₀ : M} {i : ι}
    {e : Piece x₀ C.surface} {b : Piece x₀ (D i).surface}
    (hcomm : ∀ g ∈ stabilizer (FundamentalGroup M x₀) e,
      ∀ h ∈ stabilizer (FundamentalGroup M x₀) b, Commute g h) :
    ∃ U : Set M, IsFlatSide U ∧ frontier U = C.surface ∪ (D i).surface ∧ IsPreconnected U ∧
      U.Nonempty ∧ closure U ⊆ (⋃ j, (D j).collar '' (univ ×ˢ Iio 0))ᶜ ∧
      IsPi1Injective (closure U) ∧
      ∀ (z : M), z ∈ C.surface ∪ (D i).surface → ∀ l : Path z z, (∀ t, l t ∈ closure U) →
        ∃ η : Path z z, (∀ t, η t ∈ C.surface ∪ (D i).surface) ∧ qmk l = qmk η := by
  classical
  let : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have hM : manifoldInterior 3 M = univ := manifoldInterior_eq_univ_of_chartedSpace
  have hMm : IsTopologicalManifoldWithBoundary 3 M :=
    isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hM
  have := hMm.locallyPathConnectedSpace
  have : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a) := fun x =>
    letI := hMm.atlas
    exists_nhds_loops_nullhomotopic_of_model (modelWithCornersEuclideanHalfSpace 3) x
  -- the ends
  set N : ι → Set M := fun j => (D j).collar '' (univ ×ˢ Iio 0) with hNdef
  set Nb : ι → Set M := fun j => (D j).collar '' (univ ×ˢ Iic 0) with hNbdef
  have hNo : ∀ j, IsOpen (N j) := fun j =>
    (D j).isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_Iio)
  have hNNb : ∀ j, N j ⊆ Nb j := fun j => image_mono (prod_mono le_rfl Iio_subset_Iic_self)
  have hDNb : ∀ j, (D j).surface ⊆ Nb j := fun j x hx =>
    ⟨(⟨x, hx⟩, 0), ⟨trivial, le_refl (0 : ℝ)⟩, (D j).collar_zero _⟩
  have hNb : ∀ j, Nb j ⊆ N j ∪ (D j).surface := by
    rintro j _ ⟨⟨s, t⟩, ⟨-, ht : t ≤ 0⟩, rfl⟩
    rcases ht.lt_or_eq with ht | rfl
    · exact .inl ⟨(s, t), ⟨trivial, ht⟩, rfl⟩
    · exact .inr ((D j).collar_mem_surface_iff.2 rfl)
  have hCDs : ∀ j, Disjoint C.surface (D j).surface := fun j => (hCD j).mono_right (hDNb j)
  have hDDs : Pairwise fun j k => Disjoint (D j).surface (D k).surface := fun j k h =>
    (hDD h).mono (hDNb j) (hDNb k)
  -- the union of all the tori
  let _ := Fintype.ofFinite ι
  obtain ⟨X, hX⟩ := C.exists_union_finset D hCDs hDDs Finset.univ
  simp only [Finset.mem_univ, iUnion_true] at hX
  have hCX : C.surface ⊆ X.surface := hX.symm ▸ subset_union_left
  have hDX : ∀ j, (D j).surface ⊆ X.surface := fun j =>
    hX.symm ▸ (subset_iUnion (fun j => (D j).surface) j).trans subset_union_right
  have hXcases : ∀ {x}, x ∈ X.surface → x ∈ C.surface ∨ ∃ j, x ∈ (D j).surface := fun h => by
    rwa [hX, mem_union, mem_iUnion] at h
  have hNX : ∀ j, Disjoint (N j) X.surface := fun j => disjoint_left.2 fun x hx hxX => by
    rcases hXcases hxX with h | ⟨k, h⟩
    · exact disjoint_left.1 (hCD j) h (hNNb j hx)
    · rcases eq_or_ne k j with rfl | hk
      · obtain ⟨⟨s, t⟩, ⟨-, ht : t < 0⟩, rfl⟩ := hx
        exact ht.ne ((D k).collar_mem_surface_iff.1 h)
      · exact disjoint_left.1 (hDD hk) (hDNb k h) (hNNb j hx)
  have hNclosed : ∀ j {x y : M} (η : Path x y), (∀ t, η t ∈ X.surfaceᶜ) → x ∈ N j → y ∈ N j :=
    X.mem_end_of_path D hcl hDX
  -- the surfaces
  have hcS : ∀ {S : Set M}, Nonempty (S ≃ₜ Circle × Circle) →
      PathConnectedSpace S ∧ manifoldInterior 2 S = univ ∧
      ∀ s : S, Nonempty (FundamentalGroup S s ≃* Multiplicative (ℤ × ℤ)) := fun {S} ⟨φ⟩ => by
    refine ⟨φ.symm.surjective.pathConnectedSpace φ.symm.continuous, ?_, fun s => ?_⟩
    · have h := image_manifoldInterior (n := 2) φ.symm
      rw [manifoldInterior_torus, image_univ, φ.symm.range_coe] at h
      exact h.symm
    · exact ⟨(MulEquiv.ofBijective _ (fundamentalGroup_map_bijective_of_homeomorph φ s)).trans
        ((FundamentalGroup.torusEquiv (φ s).1 (φ s).2).trans
          (MulEquiv.prodMultiplicative ℤ ℤ).symm)⟩
  obtain ⟨hCp, hCs, hCg⟩ := hcS hC
  choose hDp hDs hDg using fun j => hcS (hD j)
  have hCc := C.isCompact.isClosed
  have hrestC : IsClosed (⋃ j, (D j).surface) :=
    isClosed_iUnion_of_finite fun j => (D j).isCompact.isClosed
  have hrestD : ∀ j, IsClosed (C.surface ∪ ⋃ k ∈ {k | k ≠ j}, (D k).surface) := fun j =>
    hCc.union ((toFinite _).isClosed_biUnion fun k _ => (D k).isCompact.isClosed)
  have hdisC : Disjoint C.surface (⋃ j, (D j).surface) := disjoint_iUnion_right.2 hCDs
  have hdisD : ∀ j, Disjoint (D j).surface (C.surface ∪ ⋃ k ∈ {k | k ≠ j}, (D k).surface) :=
    fun j => disjoint_union_right.2 ⟨(hCDs j).symm,
      disjoint_iUnion₂_right.2 fun k hk => hDDs (Ne.symm hk)⟩
  have hsubC : X.surface ⊆ C.surface ∪ ⋃ j, (D j).surface := hX.subset
  have hsubD : ∀ j, X.surface ⊆ (D j).surface ∪ (C.surface ∪ ⋃ k ∈ {k | k ≠ j}, (D k).surface) :=
    fun j x hx => by
      rcases hXcases hx with h | ⟨k, h⟩
      · exact .inr (.inl h)
      · rcases eq_or_ne k j with rfl | hk
        · exact .inl h
        · exact .inr (.inr (mem_iUnion₂.2 ⟨k, hk, h⟩))
  have hCclosed : ∀ {x y : M} (η : Path x y), (∀ t, η t ∈ X.surface) → x ∈ C.surface →
      y ∈ C.surface := fun η hη hx =>
    mem_of_path hCc hrestC hsubC (hdisC.mono_left inter_subset_right) η hη hx
  have hDclosed : ∀ j {x y : M} (η : Path x y), (∀ t, η t ∈ X.surface) → x ∈ (D j).surface →
      y ∈ (D j).surface := fun j {_ _} η hη hx =>
    mem_of_path (D j).isCompact.isClosed (hrestD j) (hsubD j)
      ((hdisD j).mono_left inter_subset_right) η hη hx
  let parts : Option ι → Set M := fun k => k.elim C.surface fun j => (D j).surface
  have hparts : X.surface = ⋃ k, parts k := by
    rw [hX, iUnion_option]
    rfl
  have hpartsc : ∀ k, IsClosed (parts k) := fun k => by
    cases k
    exacts [hCc, (D _).isCompact.isClosed]
  have hpartsd : Pairwise fun j k => Disjoint (parts j) (parts k) := fun j k h => by
    cases j <;> cases k
    exacts [(h rfl).elim, hCDs _, (hCDs _).symm, hDDs fun e => h (congrArg _ e)]
  have hXs : manifoldInterior 2 X.surface = univ :=
    manifoldInterior_eq_univ_of_cover parts hparts hpartsc hpartsd fun k => by
      cases k
      exacts [hCs, hDs _]
  have hXi : IsPi1Injective X.surface :=
    isPi1Injective_of_cover parts hparts hpartsc hpartsd fun k => by
      cases k
      exacts [hCi, hDi _]
  -- the edges
  set iC := Piece.ofSubset (x₀ := x₀) hCX
  let iD : ∀ j, Piece x₀ (D j).surface → Piece x₀ X.surface := fun j => Piece.ofSubset (hDX j)
  have hiC : Injective iC := Piece.ofSubset_injective hCc hrestC hdisC hCX hsubC
  have hiD : ∀ j, Injective (iD j) := fun j => Piece.ofSubset_injective (D j).isCompact.isClosed
    (hrestD j) (hdisD j) (hDX j) (hsubD j)
  have hkind : ∀ c : Piece x₀ X.surface, (∃ v, iC v = c) ∨ ∃ j w, iD j w = c := fun c => by
    obtain ⟨x, hx, p, rfl⟩ := c.exists_of
    exact (hXcases hx).imp (fun h => ⟨Piece.of h p, rfl⟩) fun ⟨j, h⟩ => ⟨j, Piece.of h p, rfl⟩
  have hkC : ∀ v, (iC v).LiesOver C.surface := fun v => by
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    exact ⟨x, hCX hx, p, rfl, hx⟩
  have hkD : ∀ j v, ¬ (iD j v).LiesOver C.surface := fun j v => by
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    show ¬ (Piece.of (hDX j hx) p).LiesOver C.surface
    rw [Piece.liesOver_of_iff hCclosed]
    exact fun h => (hCDs j).ne_of_mem h hx rfl
  have hstC : ∀ v, stabilizer (FundamentalGroup M x₀) (iC v) = stabilizer _ v := fun v =>
    Subgroup.ext fun g => ⟨fun (h : g • iC v = iC v) => hiC
        ((Piece.ofSubset_smul hCX g v).trans h),
      fun (h : g • v = v) => show g • iC v = iC v from
        (Piece.ofSubset_smul hCX g v).symm.trans (congrArg iC h)⟩
  have hstD : ∀ j v, stabilizer (FundamentalGroup M x₀) (iD j v) = stabilizer _ v := fun j v =>
    Subgroup.ext fun g => ⟨fun (h : g • iD j v = iD j v) => hiD j
        ((Piece.ofSubset_smul (hDX j) g v).trans h),
      fun (h : g • v = v) => show g • iD j v = iD j v from
        (Piece.ofSubset_smul (hDX j) g v).symm.trans (congrArg (iD j) h)⟩
  have hstab : ∀ c : Piece x₀ X.surface,
      Nonempty (stabilizer (FundamentalGroup M x₀) c ≃* Multiplicative (ℤ × ℤ)) := fun c => by
    rcases hkind c with ⟨v, rfl⟩ | ⟨j, v, rfl⟩
    · obtain ⟨s⟩ := (inferInstance : Nonempty C.surface)
      rw [hstC]
      exact ⟨(C.nonempty_mulEquiv_stabilizer hCi v s).some.trans (hCg s).some⟩
    · have := hDp j
      obtain ⟨s⟩ := (inferInstance : Nonempty (D j).surface)
      rw [hstD]
      exact ⟨((D j).nonempty_mulEquiv_stabilizer (hDi j) v s).some.trans (hDg j s).some⟩
  have hinf : ∀ c : Piece x₀ X.surface, Infinite (stabilizer (FundamentalGroup M x₀) c) :=
    fun c => Infinite.of_injective _ (hstab c).some.symm.injective
  -- the free ends of the edges over the end tori
  have hside : ∀ {r : ℝ} (hr : r ≠ 0) {j} {c : Piece x₀ X.surface},
      (X.side hr c).LiesOver (N j) → ∀ {r' : ℝ} (hr' : r' ≠ 0) {c' : Piece x₀ X.surface},
      X.side hr' c' = X.side hr c → c' = c := fun {_} hr {_ _} hN {_} hr' {_} heq =>
    X.eq_of_side_liesOver_end D hcl hDX hNX hr hN hr' heq
  have hat : ∀ {c : Piece x₀ X.surface} {u : Piece x₀ X.surfaceᶜ} {j},
      (X.minus c = u ∨ X.plus c = u) → u.LiesOver (N j) → c.LiesOver (D j).surface :=
    fun hcu hu => X.liesOver_of_side_liesOver_end D hcl hDX hNX hcu hu
  have hleafex : ∀ j v, (X.minus (iD j v)).LiesOver (N j) ∨ (X.plus (iD j v)).LiesOver (N j) :=
    X.side_ofSubset_liesOver_end D hDX hNX
  let leaf : Piece x₀ X.surface → Piece x₀ X.surfaceᶜ := fun c =>
    if (X.minus c).LiesOver (⋃ j, N j) then X.minus c else X.plus c
  have hover : ∀ {v : Piece x₀ X.surfaceᶜ}, v.LiesOver (⋃ j, N j) → ∃ j, v.LiesOver (N j) := by
    rintro v ⟨x, hx, p, rfl, hxN⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxN
    exact ⟨j, x, hx, p, rfl, hj⟩
  have hover' : ∀ {v : Piece x₀ X.surfaceᶜ} {j}, v.LiesOver (N j) → v.LiesOver (⋃ j, N j) :=
    fun ⟨x, hx, p, h, hxN⟩ => ⟨x, hx, p, h, mem_iUnion.2 ⟨_, hxN⟩⟩
  have huniq : ∀ {c : Piece x₀ X.surface} {v : Piece x₀ X.surfaceᶜ},
      (X.minus c = v ∨ X.plus c = v) → v.LiesOver (⋃ j, N j) →
      ∀ c', (X.minus c' = v ∨ X.plus c' = v) → c' = c := by
    rintro c v hcv hv c' hcv'
    obtain ⟨j, hj⟩ := hover hv
    rcases hcv with rfl | rfl <;> rcases hcv' with h | h <;> exact hside _ hj _ h
  have hleaf : ∀ c : Piece x₀ X.surface, ¬ c.LiesOver C.surface →
      (X.minus c = leaf c ∨ X.plus c = leaf c) ∧ (leaf c).LiesOver (⋃ j, N j) := fun c hc => by
    rcases hkind c with ⟨v, rfl⟩ | ⟨j, v, rfl⟩
    · exact absurd (hkC v) hc
    · by_cases h : (X.minus (iD j v)).LiesOver (⋃ j, N j)
      · exact ⟨.inl (if_pos h).symm, by rw [show leaf (iD j v) = _ from if_pos h]; exact h⟩
      · refine ⟨.inr (if_neg h).symm, ?_⟩
        rw [show leaf (iD j v) = _ from if_neg h]
        exact hover' ((hleafex j v).resolve_left fun h' => h (hover' h'))
  -- the vertex with two edges
  obtain ⟨f, w, hf, hwl, hwb, hwf, honly⟩ :=
    (X.isTree_graph (x₀ := x₀) hloc).exists_valence_two (G := FundamentalGroup M x₀) X.minus X.plus
      X.minus_smul X.plus_smul
      (fun u v => (X.graph_adj_iff hloc).trans
        ⟨fun h => h.elim (fun ⟨c, h⟩ => ⟨c, .inl h⟩) fun ⟨c, h⟩ => ⟨c, .inr h⟩,
          fun ⟨c, h⟩ => h.imp (fun h => ⟨c, h⟩) fun h => ⟨c, h⟩⟩)
      (fun c c' h1 h2 => X.ends_injective hloc h1 h2) hstab
      (fun u a a' ha ha' hne hfin c hc =>
        X.eq_or_eq_of_relIndex_ne_zero hM hπ₂ hXs hXi ha ha' hne (fun c _ => hinf c) hfin c hc)
      (fun c => c.LiesOver C.surface) leaf
      (fun c hc => ⟨(hleaf c hc).1, fun c' h' => huniq (hleaf c hc).1 (hleaf c hc).2 c' h'⟩)
      (hkC e) (hkD i b) (by rw [hstC, hstD]; exact hcomm)
  set bX := iD i b
  have hwN : ¬ w.LiesOver (⋃ j, N j) := fun h => hkD i b (by
    rw [← show f = iD i b from huniq hwb h f hwf]; exact hf)
  obtain ⟨fC, rfl⟩ : ∃ v, iC v = f := (hkind f).resolve_right fun ⟨j, v, h⟩ => hkD j v (h ▸ hf)
  have horbC : ∀ v, ∃ g : FundamentalGroup M x₀, iC v = g • iC fC := fun v => by
    obtain ⟨g, hg⟩ := C.exists_smul_eq_of_connected fC v
    exact ⟨g, (congrArg iC hg.symm).trans (Piece.ofSubset_smul hCX g fC)⟩
  have horbD : ∀ v, ∃ g : FundamentalGroup M x₀, iD i v = g • bX := fun v => by
    have := hDp i
    obtain ⟨g, hg⟩ := (D i).exists_smul_eq_of_connected b v
    exact ⟨g, (congrArg (iD i) hg.symm).trans (Piece.ofSubset_smul (hDX i) g b)⟩
  clear hwl
  -- each edge has one end in the chosen vertices
  set Ow := orbit (FundamentalGroup M x₀) w
  have hends : ∀ {c v}, (X.minus c = v ∨ X.plus c = v) → ∀ g : FundamentalGroup M x₀,
      X.minus (g • c) = g • v ∨ X.plus (g • c) = g • v := fun hc g => hc.imp
    (fun h => by rw [X.minus_smul, h]) fun h => by rw [X.plus_smul, h]
  have horbOnly : ∀ {c v}, v ∈ Ow → (X.minus c = v ∨ X.plus c = v) →
      ∃ g : FundamentalGroup M x₀, c = g • bX ∨ c = g • iC fC := by
    rintro c _ ⟨g, rfl⟩ hc
    refine ⟨g, ?_⟩
    have h := honly (g⁻¹ • c) ((hends hc g⁻¹).imp (fun h => h.trans (inv_smul_smul g w))
      fun h => h.trans (inv_smul_smul g w))
    exact h.imp inv_smul_eq_iff.1 inv_smul_eq_iff.1
  have hdiff : ∀ c, X.minus c ∈ Ow → X.plus c ∉ Ow := by
    rintro c ⟨g₁, h₁⟩ ⟨g₂, h₂⟩
    change g₁ • w = _ at h₁
    change g₂ • w = _ at h₂
    have a₁ := honly (g₁⁻¹ • c) (.inl (by rw [X.minus_smul, ← h₁, inv_smul_smul]))
    have a₂ := honly (g₂⁻¹ • c) (.inr (by rw [X.plus_smul, ← h₂, inv_smul_smul]))
    have hk : ∀ g : FundamentalGroup M x₀, g • bX ≠ iC fC := fun g h => by
      obtain ⟨v, hv⟩ : ∃ v, iD i v = g • bX := ⟨g • b, Piece.ofSubset_smul (hDX i) g b⟩
      exact hkD i v (hv.trans h ▸ hkC fC)
    have hsame : g₁⁻¹ • c = g₂⁻¹ • c := by
      rcases a₁ with a₁ | a₁ <;> rcases a₂ with a₂ | a₂
      · exact a₁.trans a₂.symm
      · exact absurd (by rw [mul_smul, ← a₁, smul_inv_smul, a₂]) (hk (g₂⁻¹ * g₁))
      · exact absurd (by rw [mul_smul, ← a₂, smul_inv_smul, a₁]) (hk (g₁⁻¹ * g₂))
      · exact a₁.trans a₂.symm
    refine X.minus_ne_plus_self hloc (g₁⁻¹ • c) ?_
    conv_rhs => rw [hsame]
    rw [X.minus_smul, ← h₁, inv_smul_smul, X.plus_smul, ← h₂, inv_smul_smul]
  set O : Set (Piece x₀ X.surfaceᶜ) :=
    Ow ∪ {v | v.LiesOver (⋃ j ∈ {j | j ≠ i}, N j)}
  have hO : ∀ (g : FundamentalGroup M x₀), ∀ v ∈ O, g • v ∈ O := fun g v hv =>
    hv.imp (mem_orbit_of_mem_orbit g) fun h => h.smul g
  have hOwN : ∀ {v}, v ∈ Ow → ¬ v.LiesOver (⋃ j, N j) := by
    rintro _ ⟨g, rfl⟩ h
    exact hwN (inv_smul_smul g w ▸ h.smul g⁻¹)
  have hOlf : ∀ {v : Piece x₀ X.surfaceᶜ}, v.LiesOver (⋃ j ∈ {j | j ≠ i}, N j) →
      ∃ j, j ≠ i ∧ v.LiesOver (N j) := by
    rintro v ⟨x, hx, p, rfl, hxN⟩
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hxN
    exact ⟨j, hj, x, hx, p, rfl, hxj⟩
  have hNjk : ∀ {j k} {v : Piece x₀ X.surfaceᶜ}, v.LiesOver (N j) → v.LiesOver (N k) → j = k := by
    intro j k v hj hk
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    rw [Piece.liesOver_of_iff (hNclosed j)] at hj
    rw [Piece.liesOver_of_iff (hNclosed k)] at hk
    exact by_contra fun h => disjoint_left.1 (hDD h) (hNNb j hj) (hNNb k hk)
  have hkDD : ∀ {j k v}, (iD k v).LiesOver (D j).surface → k = j := by
    intro j k v h
    obtain ⟨x, hx, p, rfl⟩ := v.exists_of
    change (Piece.of (hDX k hx) p).LiesOver _ at h
    rw [Piece.liesOver_of_iff (hDclosed j)] at h
    exact by_contra fun hne => (hDDs hne).ne_of_mem hx h rfl
  have hone : ∀ c, (X.minus c ∈ O ∧ X.plus c ∉ O) ∨ (X.plus c ∈ O ∧ X.minus c ∉ O) := fun c => by
    -- a translate of one of the two edges, or an edge over another end torus
    have hcase : (∃ g : FundamentalGroup M x₀, c = g • bX ∨ c = g • iC fC) ∨
        ∃ j v, j ≠ i ∧ iD j v = c := by
      rcases hkind c with ⟨v, rfl⟩ | ⟨j, v, rfl⟩
      · exact .inl ((horbC v).imp fun _ => .inr)
      · rcases eq_or_ne j i with rfl | hj
        · exact .inl ((horbD v).imp fun _ => .inl)
        · exact .inr ⟨j, v, hj, rfl⟩
    rcases hcase with ⟨g, hg⟩ | ⟨j, v, hj, rfl⟩
    · have hin : X.minus c ∈ Ow ∨ X.plus c ∈ Ow := by
        rcases hg with rfl | rfl
        · exact (hends hwb g).imp (fun h => ⟨g, h.symm⟩) fun h => ⟨g, h.symm⟩
        · exact (hends hwf g).imp (fun h => ⟨g, h.symm⟩) fun h => ⟨g, h.symm⟩
      have hnl : ∀ u, (X.minus c = u ∨ X.plus c = u) →
          ¬ u.LiesOver (⋃ j ∈ {j | j ≠ i}, N j) := fun u hu hl => by
        obtain ⟨k, hk, hlk⟩ := hOlf hl
        have hck := (hat hu hlk).smul g⁻¹
        rcases hg with rfl | rfl <;> rw [inv_smul_smul] at hck
        · exact hk (hkDD hck).symm
        · obtain ⟨x, hx, p, hv⟩ := fC.exists_of
          subst hv
          exact (hCDs k).ne_of_mem hx ((Piece.liesOver_of_iff (hDclosed k) (hCX hx) p).1 hck) rfl
      rcases hin with h | h
      · exact .inl ⟨.inl h, not_or.2 ⟨hdiff c h, hnl _ (.inr rfl)⟩⟩
      · exact .inr ⟨.inl h, not_or.2 ⟨fun h' => hdiff c h' h, hnl _ (.inl rfl)⟩⟩
    · obtain ⟨hlend, hlN⟩ := hleaf (iD j v) (hkD j v)
      obtain ⟨k, hk⟩ := hover hlN
      obtain rfl : j = k := hkDD (hat hlend hk)
      have hlO : leaf (iD j v) ∈ O := by
        obtain ⟨x, hx, p, he, hxN⟩ := hk
        exact .inr ⟨x, hx, p, he, mem_iUnion₂.2 ⟨j, hj, hxN⟩⟩
      have hnot : ∀ u, (X.minus (iD j v) = u ∨ X.plus (iD j v) = u) → u ≠ leaf (iD j v) →
          u ∉ O := by
        rintro u hu hne (hu' | hu')
        · obtain ⟨g, hg⟩ := horbOnly hu' hu
          have hjv : (iD j v).LiesOver (D j).surface := hat hlend hk
          rcases hg with hg | hg <;> have h := (hg ▸ hjv).smul g⁻¹ <;> rw [inv_smul_smul] at h
          · exact hj (hkDD h).symm
          · obtain ⟨x, hx, p, hv⟩ := fC.exists_of
            subst hv
            exact (hCDs j).ne_of_mem hx ((Piece.liesOver_of_iff (hDclosed j) (hCX hx) p).1 h) rfl
        · -- an edge with two free ends would be the whole tree
          obtain ⟨k, -, hlk⟩ := hOlf hu'
          have hclosed : ∀ {a a'}, (X.graph x₀).Adj a a' → (a = u ∨ a = leaf (iD j v)) →
              (a' = u ∨ a' = leaf (iD j v)) := fun {a a'} hadj ha => by
            obtain ⟨c, hca, hca'⟩ : ∃ c, (X.minus c = a ∨ X.plus c = a) ∧
                (X.minus c = a' ∨ X.plus c = a') := by
              rcases (X.graph_adj_iff hloc).1 hadj with ⟨c, h1, h2⟩ | ⟨c, h1, h2⟩
              exacts [⟨c, .inl h1, .inr h2⟩, ⟨c, .inr h2, .inl h1⟩]
            obtain rfl : c = iD j v := by
              rcases ha with rfl | rfl
              · exact huniq hu (hover' hlk) c hca
              · exact huniq hlend hlN c hca
            rcases hu with hu | hu <;> rcases hlend with hl | hl <;> rcases hca' with h | h
            all_goals first
              | exact absurd (hu.symm.trans hl) hne
              | exact .inl (h.symm.trans hu)
              | exact .inr (h.symm.trans hl)
          obtain ⟨q⟩ := (X.isTree_graph (x₀ := x₀) hloc).1.preconnected u w
          have hend : ∀ {a a'} (q : (X.graph x₀).Walk a a'), (a = u ∨ a = leaf (iD j v)) →
              (a' = u ∨ a' = leaf (iD j v)) := by
            intro a a' q
            induction q with
            | nil => exact id
            | cons h _ ih => exact fun hu => ih (hclosed h hu)
          rcases hend q (.inl rfl) with h | h
          · exact hwN (h ▸ hover' hlk)
          · exact hwN (h ▸ hlN)
      have hne := X.minus_ne_plus_self hloc (iD j v)
      rcases hlend with h | h
      · exact .inl ⟨h ▸ hlO, hnot _ (.inr rfl) fun h' => hne (h.trans h'.symm)⟩
      · exact .inr ⟨h ▸ hlO, hnot _ (.inl rfl) fun h' => hne (h'.trans h.symm)⟩
  -- the sides
  let σ : X.surface → ℝ := fun x =>
    if ∃ p : Quotient x₀ (x : M), X.plus (Piece.of x.2 p) ∈ O then 1 else -1
  have hσ : ∀ x, σ x ≠ 0 := fun x => by
    simp only [σ]; split_ifs <;> norm_num
  have hinv : ∀ (x : X.surface) (p p' : Quotient x₀ (x : M)), ∃ g : FundamentalGroup M x₀,
      Piece.of x.2 p' = g • Piece.of x.2 p := fun x p p' => by
    refine ⟨(FundamentalGroup.fromPath (p'.trans p.symm))⁻¹, ?_⟩
    rw [Piece.smul_of, inv_inv]
    refine congrArg (Piece.of x.2) ?_
    show p' = (p'.trans p.symm).trans p
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  have hsideeq : ∀ {r r' : ℝ} (h : r ≠ 0) (h' : r' ≠ 0) (c : Piece x₀ X.surface), r = r' →
      X.side h c = X.side h' c := by
    rintro r _ h h' c rfl; rfl
  have hinout : ∀ (x : X.surface) (p : Quotient x₀ (x : M)),
      X.side (hσ x) (Piece.of x.2 p) ∈ O ∧
        X.side (neg_ne_zero.2 (hσ x)) (Piece.of x.2 p) ∉ O := fun x p => by
    by_cases h : ∃ q : Quotient x₀ (x : M), X.plus (Piece.of x.2 q) ∈ O
    · have hs : σ x = 1 := if_pos h
      obtain ⟨q, hq⟩ := h
      obtain ⟨g, hg⟩ := hinv x q p
      have hp : X.plus (Piece.of x.2 p) ∈ O := by rw [hg, X.plus_smul]; exact hO g _ hq
      rw [hsideeq (hσ x) one_ne_zero _ hs, hsideeq (neg_ne_zero.2 (hσ x))
        (neg_ne_zero.2 one_ne_zero) _ (congrArg Neg.neg hs)]
      exact ((hone _).resolve_left fun h' => h'.2 hp)
    · have hs : σ x = -1 := if_neg h
      rw [hsideeq (hσ x) (neg_ne_zero.2 one_ne_zero) _ hs, hsideeq (neg_ne_zero.2 (hσ x))
        one_ne_zero _ (by rw [hs, neg_neg])]
      exact (hone _).resolve_right fun h' => h ⟨p, h'.1⟩
  have : LocallyPathConnectedSpace X.surface :=
    (isTopologicalManifoldWithBoundary_of_manifoldInterior_eq_univ hXs).locallyPathConnectedSpace
  have hσc : IsLocallyConstant σ := by
    refine (IsLocallyConstant.iff_exists_open σ).2 fun x =>
      ⟨pathComponent x, IsOpen.pathComponent x, mem_pathComponent_self x, fun y hy => ?_⟩
    obtain ⟨η⟩ := hy
    have hiff : (∃ p : Quotient x₀ (y : M), X.plus (Piece.of y.2 p) ∈ O) ↔
        ∃ p : Quotient x₀ (x : M), X.plus (Piece.of x.2 p) ∈ O := by
      constructor
      · rintro ⟨p, hp⟩
        refine ⟨p.trans (qmk (η.symm.map continuous_subtype_val)), ?_⟩
        rwa [Piece.of_trans y.2 x.2 p _ fun t => (η.symm t).2]
      · rintro ⟨p, hp⟩
        refine ⟨p.trans (qmk (η.map continuous_subtype_val)), ?_⟩
        rwa [Piece.of_trans x.2 y.2 p _ fun t => (η t).2]
    simp only [σ, hiff]
  have hin := fun x p => (hinout x p).1
  have hout := fun x p => (hinout x p).2
  obtain ⟨hflat, hclos, hfront⟩ := X.isFlatSide_closedPart_sdiff hO hσ hin hout hXs hσc
  have hOw : ∀ (g : FundamentalGroup M x₀), ∀ v ∈ Ow, g • v ∈ Ow := fun g v hv =>
    mem_orbit_of_mem_orbit g hv
  set R := X.closedPart Ow \ X.surface with hRdef
  have hRo : IsOpen R := X.isOpen_closedPart_sdiff hOw
  have hRv : ∀ {x} (hx : x ∈ X.surfaceᶜ), x ∈ R ↔
      ∀ p : Quotient x₀ x, Piece.of hx p ∈ Ow := fun {x} hx =>
    ⟨fun h => (h.1.resolve_left hx).2, fun h => ⟨.inr ⟨hx, h⟩, hx⟩⟩
  have hRN : ∀ {x j}, x ∈ R → x ∉ N j := fun {x j} hx hN => by
    obtain ⟨p⟩ := PathConnectedSpace.joined x₀ x
    exact hOwN ((hRv hx.2).1 hx (qmk p)) ⟨x, hx.2, _, rfl, mem_iUnion.2 ⟨j, hN⟩⟩
  set others := ⋃ j ∈ {j | j ≠ i}, Nb j with hothers
  have hoc : IsClosed others := (toFinite _).isClosed_biUnion fun j _ => hcl j
  have hRU : ∀ {x}, x ∈ R ↔ x ∈ X.closedPart O \ X.surface ∧ x ∉ others := fun {x} => by
    constructor
    · refine fun hx => ⟨⟨.inr ⟨hx.2, fun p => .inl ((hRv hx.2).1 hx p)⟩, hx.2⟩, fun h => ?_⟩
      obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 h
      exact hRN hx ((hNb j hj).resolve_right fun h' => hx.2 (hDX j h'))
    · rintro ⟨⟨hxc, hxX⟩, hxo⟩
      refine (hRv hxX).2 fun p => ((hxc.resolve_left hxX).2 p).resolve_right fun h => hxo ?_
      obtain ⟨j, hj, hlj⟩ := hOlf h
      rw [Piece.liesOver_of_iff (hNclosed j)] at hlj
      exact mem_iUnion₂.2 ⟨j, hj, hNNb j hlj⟩
  have hCDi : ∀ {x}, x ∈ C.surface ∪ (D i).surface → x ∉ others := fun {x} hx h => by
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 h
    rcases hx with hx | hx
    · exact disjoint_left.1 (hCD j) hx hxj
    · exact disjoint_left.1 (hDD (Ne.symm hj)) (hDNb i hx) hxj
  have hCDX : C.surface ∪ (D i).surface ⊆ X.surface := union_subset hCX (hDX i)
  have hfrR : frontier R = C.surface ∪ (D i).surface := by
    rw [hRo.frontier_eq]
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ⟨?_, fun h => h.2 (hCDX hx)⟩
    · have hxX : x ∈ X.surface := by_contra fun h => hx.2
        ⟨closure_minimal sdiff_subset (X.isClosed_closedPart hOw) hx.1, h⟩
      rcases hXcases hxX with h | ⟨j, hj⟩
      · exact .inl h
      rcases eq_or_ne j i with rfl | hji
      · exact .inr hj
      exfalso
      -- on another end torus the chosen side is no vertex of the orbit
      let V : Set X.surface := Subtype.val ⁻¹' (D j).surface
      have hV : IsOpen V := by
        convert ((hrestD j).preimage (continuous_subtype_val : Continuous
          (Subtype.val : X.surface → M))).isOpen_compl using 1
        exact ext fun z => ⟨fun h h' => (hdisD j).ne_of_mem h h' rfl,
          fun h => (hsubD j z.2).resolve_right h⟩
      obtain ⟨y, hy, hyR⟩ := _root_.mem_closure_iff.1 hx.1 _
        (X.isOpenEmbedding.isOpenMap _ (hV.prod isOpen_univ))
        ⟨(⟨x, hxX⟩, 0), ⟨hj, trivial⟩, X.collar_zero _⟩
      obtain ⟨⟨s, t⟩, ⟨hs, -⟩, rfl⟩ := hy
      have ht : t ≠ 0 := fun h => hyR.2 (X.collar_mem_surface_iff.2 h)
      have hpos : 0 < σ s * t := lt_of_le_of_ne
        ((X.collar_mem_closedPart_iff hO hσ hin hout s t).1 (hRU.1 hyR).1.1)
        (mul_ne_zero (hσ s) ht).symm
      obtain ⟨q⟩ := PathConnectedSpace.joined x₀ (X.collar (s, t))
      have hOw' := (hRv hyR.2).1 hyR (qmk q)
      rw [← X.side_edgeAt (hσ s) ht hpos] at hOw'
      have hsj : (X.edgeAt (qmk q)).LiesOver (D j).surface := ⟨s, s.2, _, rfl, hs⟩
      have hend : X.minus (X.edgeAt (qmk q)) ∈ Ow ∨ X.plus (X.edgeAt (qmk q)) ∈ Ow := by
        rcases (by simp only [σ]; split_ifs <;> simp : σ s = 1 ∨ σ s = -1) with h | h
        · rw [hsideeq (hσ s) one_ne_zero _ h] at hOw'
          exact .inr hOw'
        · rw [hsideeq (hσ s) (neg_ne_zero.2 one_ne_zero) _ h] at hOw'
          exact .inl hOw'
      obtain ⟨g, hg⟩ := hend.elim (fun h => horbOnly h (.inl rfl)) fun h => horbOnly h (.inr rfl)
      rcases hg with hg | hg <;> have h := (hg ▸ hsj).smul g⁻¹ <;> rw [inv_smul_smul] at h
      · exact hji (hkDD h).symm
      · obtain ⟨z, hz, p, hv⟩ := fC.exists_of
        subst hv
        exact (hCDs j).ne_of_mem hz ((Piece.liesOver_of_iff (hDclosed j) (hCX hz) p).1 h) rfl
    · refine _root_.mem_closure_iff.2 fun A hA hxA => ?_
      obtain ⟨y, hy, hyU⟩ := _root_.mem_closure_iff.1
        (frontier_subset_closure (hfront.symm ▸ hCDX hx))
        (A ∩ othersᶜ) (hA.inter hoc.isOpen_compl) ⟨hxA, hCDi hx⟩
      exact ⟨y, hy.1, hRU.2 ⟨hyU, hy.2⟩⟩
  have hclR : closure R = R ∪ (C.surface ∪ (D i).surface) := by
    rw [← hfrR, closure_eq_self_union_frontier]
  have hflatR : IsFlatSide R := by
    refine ⟨hRo, fun x hx => ?_⟩
    rw [hfrR] at hx
    obtain ⟨c, hxc, hc⟩ := hflat.2 x (hfront.symm ▸ hCDX hx)
    refine ⟨c.restrOpen othersᶜ hoc.isOpen_compl, ⟨hxc, hCDi hx⟩, fun y hy => ?_⟩
    rw [hRU]
    exact ⟨fun h => (hc y hy.1).1 h.1, fun h => ⟨(hc y hy.1).2 h, hy.2⟩⟩
  have hsubE : closure R ⊆ (⋃ j, N j)ᶜ := fun x hx h => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 h
    rcases hclR.subset hx with hx | hx
    · exact hRN hx hj
    · exact disjoint_left.1 (hNX j) hj (hCDX hx)
  have hclO : closure R ⊆ X.closedPart O := fun x hx => (hclR.subset hx).elim
    (fun h => (hRU.1 h).1.1) fun h => X.surface_subset_closedPart O (hCDX h)
  have hpc : IsPathConnected R := by
    obtain ⟨z, hz, p, hzp⟩ := w.exists_of
    have hmem : ∀ {y} (hy : y ∈ X.surfaceᶜ) (q : Quotient x₀ y),
        Piece.of hy q ∈ Ow → y ∈ R := fun hy q h =>
      ⟨X.mem_closedPart_of_mem hOw hy h, hy⟩
    refine ⟨z, hmem hz p (hzp ▸ mem_orbit_self w), fun {y} hy => ?_⟩
    obtain ⟨γ⟩ := PathConnectedSpace.joined x₀ y
    obtain ⟨g, hg⟩ := (hRv hy.2).1 hy (qmk γ)
    change g • w = _ at hg
    rw [← hzp, Piece.smul_of] at hg
    obtain ⟨η, hη, -⟩ := Piece.of_eq_of_iff.1 hg
    refine ⟨η, fun u => hmem (hη u)
      ((g⁻¹.toPath.trans p).trans (qmk (initialSegment η u))) ?_⟩
    rw [Piece.of_trans hz (hη u) _ (initialSegment η u) fun t => by
      obtain ⟨t', ht'⟩ : ∃ t', initialSegment η u t = η t' := ⟨_, rfl⟩
      exact ht' ▸ hη t', ← Piece.smul_of, hzp]
    exact mem_orbit w g
  have hRi : IsPi1Injective R := fun x => by
    let R' : Set ↥X.surfaceᶜ := Subtype.val ⁻¹' R
    let ψ : C(R', R) := ⟨fun z => ⟨z.1.1, z.2⟩, by fun_prop⟩
    let ψ' : C(R, R') := ⟨fun z => ⟨⟨z.1, (show _ ∧ _ from z.2).2⟩, z.2⟩, by fun_prop⟩
    have hcl' : IsClopen R' := by
      refine ⟨?_, hRo.preimage continuous_subtype_val⟩
      convert (X.isClosed_closedPart hOw).preimage
        (continuous_subtype_val : Continuous (Subtype.val : ↥X.surfaceᶜ → M)) using 1
      exact ext fun z => ⟨fun h => h.1, fun h => ⟨h, z.2⟩⟩
    have hb := bijective_map_val_of_connectedComponent_subset (L := R')
      (x := (⟨x.1, (show _ ∧ _ from x.2).2⟩ : ↥X.surfaceᶜ)) x.2
      (hcl'.connectedComponent_subset x.2)
    have hψ : Injective (FundamentalGroup.map ψ' x) :=
      fundamentalGroup_map_injective_of_comp (g := ψ) (fundamentalGroup_map_id_injective x)
    intro a a' haa
    refine hψ (hb.1 (X.isPi1Injective_compl hMm hXi ⟨x.1, (show _ ∧ _ from x.2).2⟩ ?_))
    erw [← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply,
      ← fundamentalGroup_map_comp_apply, ← fundamentalGroup_map_comp_apply]
    exact haa
  refine ⟨R, hflatR, hfrR, hpc.isConnected.isPreconnected, hpc.nonempty, hsubE,
    hflatR.isPi1Injective_closure (hfrR ▸ C.isCompact.union (D i).isCompact) hRi,
    fun z hz l hl => ?_⟩
  -- loops come from the two tori
  have hzX := hCDX hz
  obtain ⟨q₀⟩ := PathConnectedSpace.joined x₀ z
  set g : FundamentalGroup M x₀ :=
    (FundamentalGroup.fromPath (((qmk q₀).trans (qmk l)).trans (qmk q₀).symm))⁻¹
  have h := X.partVertex_trans hO hσ hin hout hσc (.inl hzX) (.inl hzX) (qmk q₀) l
    fun t => hclO (hl t)
  have hgp : Piece.of hzX ((qmk q₀).trans (qmk l)) = g • Piece.of hzX (qmk q₀) := by
    rw [Piece.smul_of]
    refine congrArg (Piece.of hzX) ?_
    simp only [g, inv_inv]
    show (qmk q₀).trans (qmk l) =
      (((qmk q₀).trans (qmk l)).trans (qmk q₀).symm).trans (qmk q₀)
    rw [Path.Homotopic.Quotient.trans_assoc _ (qmk q₀).symm, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [X.partVertex_of_mem hσ hzX, X.partVertex_of_mem hσ hzX, hgp, X.smul_side] at h
  set c := Piece.of hzX (qmk q₀)
  obtain ⟨u, hu, hgu, huO⟩ : ∃ u, (X.minus c = u ∨ X.plus c = u) ∧ g • u = u ∧ u ∈ O := by
    rcases (by simp only [σ]; split_ifs <;> simp : σ ⟨z, hzX⟩ = 1 ∨ σ ⟨z, hzX⟩ = -1)
      with hs | hs
    · rw [hsideeq (hσ _) one_ne_zero _ hs] at h
      refine ⟨_, .inr rfl, h, ?_⟩
      have h' := hin ⟨z, hzX⟩ (qmk q₀)
      rwa [hsideeq (hσ _) one_ne_zero _ hs] at h'
    · rw [hsideeq (hσ _) (neg_ne_zero.2 one_ne_zero) _ hs] at h
      refine ⟨_, .inl rfl, h, ?_⟩
      have h' := hin ⟨z, hzX⟩ (qmk q₀)
      rwa [hsideeq (hσ _) (neg_ne_zero.2 one_ne_zero) _ hs] at h'
  obtain ⟨k, hk⟩ : u ∈ Ow := huO.resolve_right fun h => by
    obtain ⟨j, hj, hlj⟩ := hOlf h
    have hcj := hat hu hlj
    rw [Piece.liesOver_of_iff (hDclosed j)] at hcj
    exact hCDi hz (mem_iUnion₂.2 ⟨j, hj, hDNb j hcj⟩)
  change k • w = u at hk
  have hc1 := honly (k⁻¹ • c) ((hends hu k⁻¹).imp (fun h => by rw [h, ← hk, inv_smul_smul])
    fun h => by rw [h, ← hk, inv_smul_smul])
  have hc2 := honly (k⁻¹ • g • c) (((hends (hends hu g) k⁻¹)).imp
    (fun h => by rw [h, hgu, ← hk, inv_smul_smul]) fun h => by rw [h, hgu, ← hk, inv_smul_smul])
  have hfix : g • c = c := by
    apply smul_left_cancel k⁻¹
    have hne : ∀ a : FundamentalGroup M x₀, a • bX ≠ iC fC := fun a ha => by
      have h := (ha.symm ▸ hkC fC : (a • bX).LiesOver C.surface).smul a⁻¹
      rw [inv_smul_smul] at h
      exact hkD i b h
    rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2
    · exact h2.trans h1.symm
    · exact absurd (by rw [mul_smul, mul_smul, ← h1, smul_inv_smul, h2]) (hne (k⁻¹ * g * k))
    · exact absurd (by rw [mul_smul, mul_smul, ← h2, smul_inv_smul, inv_smul_smul, h1])
        (hne (k⁻¹ * g⁻¹ * k))
    · exact h2.trans h1.symm
  obtain ⟨η, hη, hh⟩ := Piece.of_eq_of_iff.1 (hgp.trans hfix).symm
  refine ⟨η, fun t => ?_, ?_⟩
  · have hseg : ∀ s, initialSegment η t s ∈ X.surface := fun s => by
      obtain ⟨s', hs'⟩ : ∃ s', initialSegment η t s = η s' := ⟨_, rfl⟩
      exact hs' ▸ hη s'
    exact hz.imp (hCclosed (initialSegment η t) hseg) (hDclosed i (initialSegment η t) hseg)
  · have h2 := congrArg (Path.Homotopic.Quotient.trans (qmk q₀).symm) hh
    simpa [← Path.Homotopic.Quotient.trans_assoc] using h2

end TwoSidedCut

end Canon

end
