/-
A rooted gluing whose space, cut at the roots, is the exterior of a tube of a link.
-/
import Canon.Bridge.Proofs.TuraevViro.TubesExterior
import Canon.Bridge.Proofs.TuraevViro.VertexLink
import Canon.Lemmas.Topology.TetrahedralGluing.PillowRemoval
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.BarycentricHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Components
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Signs

/-!
# Rooted gluings of link exteriors

A triangulation of the exterior of a tube with truncated corners, subdivided once, is a gluing of
several tetrahedra whose roots are the truncated vertices. Their cusps are the boundary tori, so
have as many corners as twice their ends of edges; as the Euler characteristic of the exterior is
zero, every other vertex then has the link of a sphere.

## Main results

* `Knot.Tube.exists_isRooted_homeomorph_exterior`
-/

noncomputable section

open Set Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.GluedTriangulation

open _root_.Canon.TetrahedralGluing

variable {M : Type} [TopologicalSpace M] (T : GluedTriangulation M) {σ : T.Tetrahedron → ℤˣ}
  (hσ : T.IsSigned σ)

include hσ in
/-- If the boundary consists of tori and the Euler characteristic is zero, the cusps have deficit
zero or more and the other vertices are spherical. -/
theorem spherical_and_rootsNonneg_plain (hχ : eulerCharacteristic M = 0)
    (htorus : ∀ x ∈ manifoldBoundary 3 M,
      Nonempty (connectedComponentIn (manifoldBoundary 3 M) x ≃ₜ Circle × Circle)) :
    (∀ v, T.plain.tail v = v → v ∉ T.plainRoots → T.plain.IsSphericalVertex v) ∧
      _root_.TetrahedralGluing.RootsNonneg ⟨T.Tetrahedron, T.plain, T.plainRoots⟩ := by
  classical
  have := T.boundaryHomeomorph.2.1.t2Space
  have : T2Space T.GluedSpace := T.homeomorph.isEmbedding.t2Space
  let corners : T.Vertex → ℕ := fun c ↦
    Nat.card {y : T.Tetrahedron × Fin 4 // T.vertex y.1 y.2 = c}
  let ends : T.Vertex → ℕ := fun c ↦
    Nat.card {C : T.Cell {2, 3} // T.endVertex C = c}
  have hideal : ∀ c : T.Vertex, c.IsIdeal → 2 * ends c ≤ corners c := by
    intro c hc
    have hI : ∀ t v, T.vertex t v = c → T.IsIdealCorner t v := fun t v h ↦
      (T.isIdeal_vertex_iff t v).1 (h ▸ hc)
    obtain ⟨y, hy⟩ := T.nonempty_cuspSurface c
    have hyb : T.homeomorph y ∈ manifoldBoundary 3 M :=
      T.image_truncationTriangles ▸ mem_image_of_mem _ (cuspSurface_subset hI hy)
    have hcomp : T.homeomorph '' T.cuspSurface c =
        connectedComponentIn (manifoldBoundary 3 M) (T.homeomorph y) := by
      rw [cuspSurface_eq_connectedComponentIn hI hy, ← T.image_truncationTriangles]
      exact T.homeomorph.image_connectedComponentIn (cuspSurface_subset hI hy)
    obtain ⟨e⟩ := htorus _ hyb
    have hzero : HasEulerChar ↥(T.cuspSurface c) 0 := hasEulerChar_circle_prod_circle.of_homeomorph
      (((T.homeomorph.image _).trans (Homeomorph.setCongr hcomp)).trans e).symm
    obtain ⟨χ, hχ, hcount⟩ := T.hasEulerChar_cuspSurface (c := c)
    rw [hχ.unique hzero, card_cuspFlagClass_two] at hcount
    change 2 * (0 : ℤ) = 2 * (ends c : ℤ) - (corners c : ℤ) at hcount
    omega
  have hle : ∀ c : T.Vertex, 2 * ends c ≤ corners c + 4 := fun c ↦ by
    obtain ⟨x, rfl⟩ := Quot.exists_rep c
    exact two_mul_card_ends_le hσ x
  have : Fintype T.Vertex := Fintype.ofFinite _
  have hcorners : ∑ c, corners c = 4 * Fintype.card T.Tetrahedron := by
    have : ∀ c, Fintype {y : T.Tetrahedron × Fin 4 // T.vertex y.1 y.2 = c} :=
      fun c ↦ Fintype.ofFinite _
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_eq_fintype_card,
      Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hends : ∑ c, ends c = 2 * Nat.card T.Edge := by
    have : ∀ c, Fintype {C : T.Cell {2, 3} // T.endVertex C = c} := fun c ↦ Fintype.ofFinite _
    rw [← Nat.card_sigma, Nat.card_congr ((Equiv.sigmaFiberEquiv _).trans (T.edgeEndEquiv hσ)),
      Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, mul_comm]
  have hint : ∀ c : T.Vertex, ¬ c.IsIdeal → 2 * ends c = corners c + 4 := by
    intro c hc
    have hv : (Finset.univ.filter fun c : T.Vertex ↦ ¬ c.IsIdeal).card =
        T.numInteriorVertices := by
      rw [numInteriorVertices, TetrahedralGluing.InteriorVertex, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
    have he := T.eulerCharacteristic_eq
    rw [hχ] at he
    have hsum : ∑ c : T.Vertex, ((corners c : ℤ) + (if c.IsIdeal then 0 else 4) - 2 * ends c) =
        0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Nat.cast_sum,
        ← Nat.cast_sum, hcorners, hends, Finset.sum_ite, Finset.sum_const_zero, Finset.sum_const,
        hv, nsmul_eq_mul]
      push_cast
      linarith
    have := (Finset.sum_eq_zero_iff_of_nonneg fun d _ ↦ ?_).1 hsum c (Finset.mem_univ c)
    · rw [if_neg hc] at this
      omega
    · split_ifs with hd
      · have := hideal d hd
        omega
      · have := hle d
        omega
  constructor
  · intro v hv hvS
    obtain ⟨x, rfl⟩ := _root_.TetrahedralGluing.exists_cornerClass hv
    rw [_root_.TetrahedralGluing.IsSphericalVertex, card_edgeFrom,
      Nat.card_congr (cornerAtEquiv _ x)]
    exact hint _ fun h ↦ hvS ((T.cornerClass_mem_plainRoots_iff x).2
      ((T.isIdeal_vertex_iff x.1 x.2).1 h))
  · rintro r ⟨x, hx, rfl⟩
    show 2 * Nat.card (T.plain.EdgeFrom (T.plain.cornerClass x)) ≤
      Nat.card (T.plain.CornerAt (T.plain.cornerClass x))
    rw [card_edgeFrom, Nat.card_congr (cornerAtEquiv _ x)]
    exact hideal _ ((T.isIdeal_vertex_iff x.1 x.2).2 hx)

/-- In a connected manifold with boundary every corner is linked to a truncated one. -/
theorem exists_linked_plainRoot [PreconnectedSpace M] (hb : (manifoldBoundary 3 M).Nonempty)
    (x : T.Tetrahedron × Fin 4) :
    ∃ r ∈ T.plainRoots, T.plain.Linked (T.plain.cornerClass x) r := by
  classical
  obtain ⟨y, hy⟩ := hb
  rw [← T.image_truncationTriangles] at hy
  obtain ⟨_, ⟨p, rfl, a, ha, -⟩, -⟩ := hy
  refine ⟨_, (T.cornerClass_mem_plainRoots_iff (p.1.1, a)).2 ha, ?_⟩
  let P : T.Tetrahedron → Bool := fun t ↦
    decide (T.plain.Linked (T.plain.cornerClass (t, 0)) (T.plain.cornerClass (p.1.1, a)))
  have hP : ∀ t i, P (T.partner (t, i)).1 = P t := by
    intro t i
    obtain ⟨j, hj⟩ := exists_ne i
    have h := T.plain.endPair_map (t := t) (a := i) (i := j) (j := j) hj.symm hj.symm
    have hl : T.plain.Linked (T.plain.cornerClass ((T.partner (t, i)).1, 0))
        (T.plain.cornerClass (t, 0)) :=
      .trans _ (T.plain.cornerClass (t, j)) _
        ((show T.plain.cornerClass ((T.partner (t, i)).1, T.vertexMap (t, i) j) =
            T.plain.cornerClass (t, j) from h) ▸
          _root_.TetrahedralGluing.linked_cornerClass _ _ _ _)
        (_root_.TetrahedralGluing.linked_cornerClass _ _ _ _)
    simp only [P, decide_eq_decide]
    exact ⟨fun h' ↦ .trans _ _ _ (.symm _ _ hl) h', fun h' ↦ .trans _ _ _ hl h'⟩
  let g : T.GluedSpace → Bool :=
    Quot.lift (fun q ↦ P q.1.1) fun q q' ⟨i, _, hq, _⟩ ↦ by rw [hq, hP]
  have hg : Continuous g := continuous_quot_lift _
    ((continuous_sigma fun t ↦ continuous_const (y := P t) : Continuous fun z :
      Σ _ : T.Tetrahedron, stdSimplex ℝ (Fin 4) ↦ P z.1).comp continuous_subtype_val)
  have : PreconnectedSpace T.GluedSpace :=
    T.homeomorph.symm.surjective.denseRange.preconnectedSpace T.homeomorph.symm.continuous
  let q : T.TruncatedPieces := T.barycentre x.1
  have hconst : ∀ u v : T.GluedSpace, g u = g v :=
    fun _ _ ↦ PreconnectedSpace.constant ‹PreconnectedSpace T.GluedSpace› hg
  have hqp : P x.1 = P p.1.1 := hconst (Quot.mk _ q) (Quot.mk _ p)
  have hp : P p.1.1 = true :=
    decide_eq_true (_root_.TetrahedralGluing.linked_cornerClass _ _ _ _)
  exact .trans _ _ _ (_root_.TetrahedralGluing.linked_cornerClass _ _ _ 0)
    (of_decide_eq_true (hqp.trans hp))

end Canon.GluedTriangulation

namespace Knot.Tube

variable {n : ℕ} {L : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}

/-- The exterior of a tube of a link of the 3-sphere with components is the space of a rooted
gluing cut at the roots. -/
theorem exists_isRooted_homeomorph_exterior (T : Tube L) (hn : 0 < n) :
    ∃ (σ : Type) (K : TetrahedralGluing σ) (S : Set K.EndPair),
      K.IsRooted S ∧ TetrahedralGluing.RootsNonneg ⟨σ, K, S⟩ ∧
        Nonempty ({z : K.space // K.rootHeight S z ≤ 2 / 3} ≃ₜ ↥T.exterior) := by
  obtain ⟨cs, hM, o, hbd⟩ := T.exists_orientedLinkAtlas
  have : CompactSpace ↥T.exterior := isCompact_iff_compactSpace.1 T.isCompact_exterior
  have := T.pathConnectedSpace_linkExterior
  obtain ⟨T₀⟩ := Canon.nonempty_gluedTriangulation ↥T.exterior
  obtain ⟨s₀, hs₀⟩ := T₀.exists_isSigned o
  set G := T₀.barycentric
  have hs : G.IsSigned (T₀.flagSign s₀) := T₀.isSigned_flagSign hs₀
  -- the boundary tori
  have hmem : ∀ i (p : Circle × Circle), T.circleTube i (p.1, (p.2 : ℂ)) ∈ T.exterior :=
    fun i p ↦ by
    rw [exterior, mem_compl_iff, circleTube, T.apply_mem_openTube_iff]
    simp [Circle.norm_coe]
  let f : Fin n → Circle × Circle → ↥T.exterior := fun i p ↦ ⟨_, hmem i p⟩
  have hf : ∀ i, IsClosedEmbedding (f i) := fun i ↦ by
    refine Continuous.isClosedEmbedding ?_ fun p q h ↦ ?_
    · exact ((T.isOpenEmbedding_circleTube i).continuous.comp (by fun_prop)).subtype_mk _
    · have h' := T.injective_circleTube i (congrArg Subtype.val h)
      exact Prod.ext (congrArg Prod.fst h' :) (Subtype.ext (congrArg Prod.snd h' :))
  have hbound : Canon.manifoldBoundary 3 ↥T.exterior = ⋃ i, range (f i) := by
    rw [Canon.manifoldBoundary_eq_boundary]
    ext y
    simp only [hbd, mem_iUnion, mem_range]
    refine exists_congr fun i ↦ ⟨fun ⟨p, hp, h⟩ ↦ ?_, fun ⟨p, h⟩ ↦ ?_⟩
    · exact ⟨(p.1, ⟨p.2, mem_sphere_zero_iff_norm.2 hp⟩), Subtype.ext h⟩
    · exact ⟨(p.1, (p.2 : ℂ)), Circle.norm_coe _, congrArg Subtype.val h⟩
  have htorus : ∀ y ∈ Canon.manifoldBoundary 3 ↥T.exterior,
      Nonempty (connectedComponentIn (Canon.manifoldBoundary 3 ↥T.exterior) y ≃ₜ
        Circle × Circle) := by
    rw [hbound]
    intro y hy
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    refine ⟨(Homeomorph.setCongr ?_).trans (hf i).isEmbedding.toHomeomorph.symm⟩
    refine Subset.antisymm (fun z hz ↦ ?_)
      ((isPreconnected_range (hf i).continuous).subset_connectedComponentIn hi
        (subset_iUnion (fun i ↦ range (f i)) i))
    by_contra hzi
    let B : Set ↥T.exterior := ⋃ j : {j // j ≠ i}, range (f j)
    have hB : IsClosed B := isClosed_iUnion_of_finite fun j ↦ (hf j).isClosed_range
    have hcov : connectedComponentIn (⋃ j, range (f j)) y ⊆ range (f i) ∪ B := fun w hw ↦ by
      obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hw)
      rcases eq_or_ne j i with rfl | hne
      exacts [Or.inl hj, Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩)]
    obtain ⟨w, -, hwi, hwB⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _
      (hf i).isClosed_range hB hcov ⟨y, mem_connectedComponentIn hy, hi⟩
      ⟨z, hz, (hcov hz).resolve_left hzi⟩
    obtain ⟨⟨j, hji⟩, hwj⟩ := mem_iUnion.1 hwB
    obtain ⟨p, rfl⟩ := hwi
    obtain ⟨q, hq⟩ := hwj
    exact disjoint_left.1 (T.disjoint_range_circleTube hji) ⟨_, rfl⟩
      ⟨_, (congrArg Subtype.val hq).symm⟩
  have hne : (Canon.manifoldBoundary 3 ↥T.exterior).Nonempty :=
    ⟨f ⟨0, hn⟩ (1, 1), hbound ▸ mem_iUnion.2 ⟨_, _, rfl⟩⟩
  have hnt : Nontrivial G.Tetrahedron := by
    have : Nonempty T₀.Tetrahedron := by
      obtain ⟨p, -⟩ := Quot.exists_rep (T₀.homeomorph.symm (f ⟨0, hn⟩ (1, 1)))
      exact ⟨p.1.1⟩
    exact inferInstanceAs (Nontrivial T₀.Flag)
  obtain ⟨hsph, hnonneg⟩ :=
    G.spherical_and_rootsNonneg_plain hs T.eulerCharacteristic_linkExterior htorus
  obtain ⟨e⟩ := G.nonempty_plainCutHomeomorph
  exact ⟨G.Tetrahedron, G.plain, G.plainRoots,
    { finite := inferInstance
      nontrivial := hnt
      noReversedEdge := Canon.TetrahedralGluing.hasNoReversedEdge_plain hs
      isVertex := by
        rintro _ ⟨c, -, rfl⟩
        exact G.plain.tail_cornerClass c
      spherical := hsph
      exists_root := G.exists_linked_plainRoot hne },
    hnonneg, ⟨e.trans G.homeomorph⟩⟩

end Knot.Tube

end
