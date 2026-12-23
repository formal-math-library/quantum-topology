/-
The surface of the tubes of a link with tunnels, cut along meridians and middle circles of tunnels.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.LinkTunnels
import Canon.Lemmas.FloerAnalysis.SURG.UpperComplement

/-!
# The pieces of the surface of a link with tunnels

The closed tubes of a link with tunnels are bounded by the boundary tori without the feet and the
sides of the tunnels.  Cut along the middle circle of every tunnel and, on every torus, along a
meridian or another curve that does not separate it, this surface falls into one connected piece for
every component: the torus without the curve and the feet, with the half sides which end on it.

## Main definitions and results

* `FloerAnalysis.Link.frontier_linkBody`: the surface;
* `FloerAnalysis.Link.surfaceCuts`: sets on the tori and the middle circles;
* `FloerAnalysis.Link.lowerCuts`: the meridians and the middle circles;
* `FloerAnalysis.Link.isConnected_torus_diff_meridian`,
  `FloerAnalysis.Link.isConnected_torus_diff_feet`: a torus without a meridian and feet;
* `FloerAnalysis.Link.isPreconnected_union_sides`: such a torus with parts of the sides;
* `FloerAnalysis.Link.linkPiece`: the piece of a component;
* `FloerAnalysis.Link.isPreconnected_linkPiece`, `FloerAnalysis.Link.frontier_sdiff_surfaceCuts`,
  `FloerAnalysis.Link.disjoint_linkPiece`: the pieces are the components of the cut surface.
-/

noncomputable section

open Set Filter Metric Function
open scoped Manifold ContDiff Topology Real

namespace FloerAnalysis.Link

open Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (closedFeet endHeight abs_endHeight exists_endHeight_eq planePoint
  planePoint_sq exists_planePoint_eq sidePoint sidePoint_two sidePoint_sq sidePoint_endHeight
  sidePoint_injective sideSq sideSq_eq_one tunnelSide tunnelFeet tunnelSide_eq
  continuous_sidePoint continuous_planePoint isCompact_closedFeet isClosed_tunnelModel
  frontier_tunnelModel isPreconnected_diff_of_isConnected)

variable {M : Canon.ClosedOrientedManifold 3} {n t : ℕ} {L : Knot.Link (𝓡 3) M.carrier n}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier}

section Charts

variable (hφ : IsTunnelCharts T.closedTube φ)
include hφ

/-- A chart of a tunnel is an open embedding. -/
theorem isOpenEmbedding_tunnel (j : Fin t) : Topology.IsOpenEmbedding (φ j) :=
  .of_continuous_injective_isOpenMap (hφ.1 j).1.contMDiff.continuous (hφ.1 j).2
    (hφ.1 j).1.isLocalHomeomorph.isOpenMap

/-- A point of one chart is in an image under all charts when it is in the set. -/
theorem mem_iUnion_tunnel_iff {j : Fin t} {q : E3} {A : Set E3} :
    φ j q ∈ ⋃ k, φ k '' A ↔ q ∈ A := by
  refine ⟨fun h => ?_, fun h => mem_iUnion.2 ⟨j, mem_image_of_mem _ h⟩⟩
  obtain ⟨k, x, hx, hxq⟩ := mem_iUnion.1 h
  rcases eq_or_ne k j with rfl | hne
  · rwa [← (hφ.1 k).2 hxq]
  · exact absurd (show φ j q ∈ range (φ k) ∩ range (φ j) from ⟨⟨x, hxq⟩, mem_range_self q⟩)
      fun hh => (hφ.2.1 hne).le_bot hh

/-- The body is read in a chart as the model. -/
theorem preimage_linkBody (j : Fin t) : φ j ⁻¹' linkBody T φ = tunnelModel := by
  ext q
  rw [linkBody, mem_preimage, mem_union, mem_iUnion_tunnel_iff hφ, ← mem_preimage, hφ.2.2 j,
    tunnelModel_eq]
  exact ⟨fun h => h.elim Or.inl id, Or.inr⟩

/-- The boundary tori are read in a chart as the two planes of the feet. -/
theorem preimage_tori (j : Fin t) :
    φ j ⁻¹' (⋃ i, T.boundaryTorus i) = {q | |q 2| = 1} := by
  rw [← T.frontier_closedTube,
    (isOpenEmbedding_tunnel hφ j).isOpenMap.preimage_frontier_eq_frontier_preimage
      (isOpenEmbedding_tunnel hφ j).continuous, hφ.2.2 j]
  have hc : Continuous fun q : E3 => |q 2| := by fun_prop
  refine subset_antisymm (frontier_le_subset_eq continuous_const hc |>.trans fun q hq => hq.symm)
    fun q (hq : |q 2| = 1) => ?_
  rw [(isClosed_le continuous_const hc).frontier_eq]
  refine ⟨hq.ge, fun hint => ?_⟩
  obtain ⟨s, hs, hs1, hs0⟩ :=
    ((((continuous_id.smul continuous_const).tendsto' 1 q (one_smul ℝ q)).mono_left
      (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))).eventually (isOpen_interior.mem_nhds hint) |>.and
      (eventually_mem_nhdsWithin.and
        ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  have h2 : (1 : ℝ) ≤ |(s • q) 2| := interior_subset (s := {q : E3 | 1 ≤ |q 2|}) hs
  rw [PiLp.smul_apply, smul_eq_mul, abs_mul, hq, mul_one, abs_of_pos hs0] at h2
  exact not_lt.2 h2 hs1

omit hφ in
/-- The part of the model between the feet is compact. -/
theorem isCompact_tunnelPart :
    IsCompact (tunnelModel ∩ {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
  refine IsCompact.inter_left ?_ isClosed_tunnelModel
  refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
    ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
      (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun y hy => ?_
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
    Fin.sum_univ_three]
  have h := (sq_le_one_iff_abs_le_one _).2 hy.2
  simp only [Real.norm_eq_abs, sq_abs]
  linarith [hy.1]

/-- The body is the tubes with the parts of the tunnels between the feet. -/
theorem linkBody_eq : linkBody T φ =
    T.closedTube ∪ ⋃ i, φ i '' (tunnelModel ∩ {q | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}) := by
  refine subset_antisymm ?_ ?_
  · rw [linkBody, union_tunnelModel_eq hφ.2.2]
    exact union_subset_union_right _ (iUnion_mono fun i => image_mono fun q hq =>
      ⟨hq.1, (sq_add_sq_lt_one_of_mem_tunnelPiece hq).le, le_of_lt hq.2⟩)
  · exact union_subset_union_right _ (iUnion_mono fun i => image_mono inter_subset_left)

/-- The body is compact. -/
theorem isCompact_linkBody : IsCompact (linkBody T φ) := by
  rw [linkBody_eq hφ]
  exact T.isCompact_closedTube.union (isCompact_iUnion fun i =>
    isCompact_tunnelPart.image (isOpenEmbedding_tunnel hφ i).continuous)

/-- **The surface of the tubes with tunnels**: the boundary tori without the feet, and the sides
of the tunnels. -/
theorem frontier_linkBody :
    frontier (linkBody T φ) =
      ((⋃ i, T.boundaryTorus i) \ ⋃ j, φ j '' tunnelFeet) ∪ ⋃ j, φ j '' tunnelSide := by
  ext y
  by_cases hy : ∃ j, y ∈ range (φ j)
  · obtain ⟨j, q, rfl⟩ := hy
    rw [mem_union, Set.mem_sdiff, mem_iUnion_tunnel_iff hφ, mem_iUnion_tunnel_iff hφ,
      ← mem_preimage, (isOpenEmbedding_tunnel hφ j).isOpenMap.preimage_frontier_eq_frontier_preimage
        (isOpenEmbedding_tunnel hφ j).continuous, preimage_linkBody hφ, frontier_tunnelModel,
      ← mem_preimage (f := φ j) (s := ⋃ i, T.boundaryTorus i), preimage_tori hφ, mem_union,
      Set.mem_sdiff]
    exact or_comm
  · rw [not_exists] at hy
    have hno : ∀ A : Set E3, y ∉ ⋃ i, φ i '' A := fun A h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hy i (image_subset_range _ _ hi)
    set C := {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1 ∧ |q 2| ≤ 1}
    have hC : IsCompact C := by
      refine (isCompact_closedBall (0 : E3) 2).of_isClosed_subset
        ((isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const).inter
          (isClosed_le (f := fun y : E3 => |y 2|) (by fun_prop) continuous_const)) fun y hy => ?_
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_left two_pos.le,
        Fin.sum_univ_three]
      have h := (sq_le_one_iff_abs_le_one _).2 hy.2
      simp only [Real.norm_eq_abs, sq_abs]
      linarith [hy.1]
    have hopen : ∀ᶠ x in 𝓝 y, x ∉ ⋃ i, φ i '' C :=
      (isCompact_iUnion fun i => hC.image (isOpenEmbedding_tunnel hφ i).continuous).isClosed
        |>.isOpen_compl.mem_nhds (hno C)
    have heq : ∀ᶠ x in 𝓝 y, x ∈ linkBody T φ ↔ x ∈ T.closedTube := by
      filter_upwards [hopen] with x hx
      refine ⟨fun h => ?_, fun h => Or.inl h⟩
      rw [linkBody, union_tunnelModel_eq hφ.2.2] at h
      refine h.resolve_right fun h => hx ?_
      obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 h
      exact mem_iUnion.2
        ⟨i, q, ⟨(sq_add_sq_lt_one_of_mem_tunnelPiece hq).le, le_of_lt hq.2⟩, rfl⟩
    have hout : y ∈ frontier (linkBody T φ) ↔ y ∈ frontier T.closedTube := by
      simp only [frontier_eq_closure_inter_closure, mem_inter_iff, mem_closure_iff_frequently,
        mem_compl_iff]
      exact and_congr (frequently_congr heq)
        (frequently_congr (heq.mono fun x hx => not_congr hx))
    rw [hout, T.frontier_closedTube, mem_union, Set.mem_sdiff]
    simp only [hno, not_false_eq_true, and_true, or_false]

/-- The boundary tori off the closed feet lie on the surface. -/
theorem apply_mem_frontier_linkBody {i : Fin n} {s : ℝ} {v : Circle}
    (h : T i (s, (v : ℂ)) ∉ ⋃ j, φ j '' closedFeet) :
    T i (s, (v : ℂ)) ∈ frontier (linkBody T φ) := by
  rw [frontier_linkBody hφ]
  refine Or.inl ⟨mem_iUnion.2 ⟨i, _, ⟨mem_univ _, mem_sphere_zero_iff_norm.2 v.norm_coe⟩, rfl⟩,
    fun h' => h ?_⟩
  exact iUnion_mono (fun j => image_mono fun q (hq : q ∈ tunnelFeet) =>
    (⟨hq.1, hq.2.le⟩ : q ∈ closedFeet)) h'

/-- Each end plane of a tunnel lies on one boundary torus. -/
theorem exists_endTorus : ∃ c : Fin t × Bool → Fin n, ∀ x (q : E3), q 2 = endHeight x.2 →
    φ x.1 q ∈ T.boundaryTorus (c x) := by
  have hclosed : ∀ i, IsClosed (T.boundaryTorus i) := fun i => by
    have h : T.boundaryTorus i =
        T i '' (Icc 0 (2 * π) ×ˢ sphere (0 : ℂ) 1) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩
      refine ⟨(s + (-⌊s / (2 * π)⌋ : ℤ) * (2 * π), v), ⟨?_, hv⟩, T.apply_add_int_mul i s _ v⟩
      have h1 := Int.floor_le (s / (2 * π))
      have h2 := Int.lt_floor_add_one (s / (2 * π))
      have e : s / (2 * π) * (2 * π) = s := div_mul_cancel₀ _ Real.two_pi_pos.ne'
      push_cast
      constructor <;> nlinarith [Real.two_pi_pos]
    rw [h]
    exact ((isCompact_Icc.prod (isCompact_sphere _ _)).image (T.continuous i)).isClosed
  suffices h : ∀ x : Fin t × Bool, ∃ i, ∀ q : E3, q 2 = endHeight x.2 →
      φ x.1 q ∈ T.boundaryTorus i by
    choose c hc using h
    exact ⟨c, hc⟩
  intro x
  set A : Set E3 := {q | q 2 = endHeight x.2}
  have hA : IsPreconnected A :=
    (convex_hyperplane (f := fun q : E3 => q 2) (IsLinearMap.mk (fun _ _ => rfl) fun _ _ => rfl)
      _).isPreconnected
  have hmem : ∀ q ∈ A, φ x.1 q ∈ ⋃ i, T.boundaryTorus i := fun q hq => by
    rw [← mem_preimage, preimage_tori hφ, mem_ofPred_eq, show q 2 = endHeight x.2 from hq,
      abs_endHeight]
  set q₀ : E3 := planePoint x.2 0 1
  have hq₀ : q₀ ∈ A := (planePoint_sq x.2 le_rfl 1).2
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hmem q₀ hq₀)
  refine ⟨i, fun q hq => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hmem q hq)
  rcases eq_or_ne k i with rfl | hne
  · exact hk
  have himg := hA.image (φ x.1) (isOpenEmbedding_tunnel hφ x.1).continuous.continuousOn
  obtain ⟨z, -, hzi, hz⟩ := isPreconnected_closed_iff.1 himg (T.boundaryTorus i)
    (⋃ l : {l : Fin n // l ≠ i}, T.boundaryTorus l) (hclosed i)
    (isClosed_iUnion_of_finite fun l => hclosed l)
    (by
      rintro _ ⟨q', hq', rfl⟩
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hmem q' hq')
      by_cases e : l = i
      exacts [Or.inl (e ▸ hl), Or.inr (mem_iUnion.2 ⟨⟨l, e⟩, hl⟩)])
    ⟨_, mem_image_of_mem _ hq₀, hi⟩ ⟨_, mem_image_of_mem _ hq, mem_iUnion.2 ⟨⟨k, hne⟩, hk⟩⟩
  obtain ⟨l, hl⟩ := mem_iUnion.1 hz
  exact absurd hzi fun h => disjoint_left.1 (T.disjoint_boundaryTorus l.2) hl h

end Charts

/-- Sets on the tori and the middle circles of the tunnels. -/
def surfaceCuts (φ : Fin t → E3 → M.carrier) (Γ : Fin n → Set M.carrier) : Set M.carrier :=
  (⋃ i, Γ i) ∪ ⋃ j, range fun u : Circle => φ j (sidePoint 0 u)

/-- The meridians at `a` and the middle circles of the tunnels. -/
def lowerCuts (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) (a : Fin n → ℝ) : Set M.carrier :=
  surfaceCuts φ fun i => range fun u : Circle => T i (a i, (u : ℂ))

/-- The heights of the half side towards an end. -/
def halfHeights (b : Bool) : Set ℝ := if b then Icc 0 1 else Icc (-1) 0

/-- The piece of the `i`-th component: the part of the surface on its torus and on the half sides
which end on it, away from the cuts. -/
def linkPiece (T : Knot.Tube L) (φ : Fin t → E3 → M.carrier) (Γ : Fin n → Set M.carrier)
    (c : Fin t × Bool → Fin n) (i : Fin n) : Set M.carrier :=
  (frontier (linkBody T φ) ∩ (T.boundaryTorus i ∪ ⋃ x : {x : Fin t × Bool // c x = i},
    (fun y : ℝ × Circle => φ x.1.1 (sidePoint y.1 y.2)) '' (halfHeights x.1.2 ×ˢ univ))) \
    surfaceCuts φ Γ

/-- The heights of a half side have absolute value at most one. -/
theorem abs_le_one_of_mem_halfHeights {b : Bool} {z : ℝ} (hz : z ∈ halfHeights b) : |z| ≤ 1 := by
  cases b <;> simp [halfHeights] at hz <;> rw [abs_le] <;> constructor <;> linarith

variable (hφ : IsTunnelCharts T.closedTube φ) {c : Fin t × Bool → Fin n}
  (hc : ∀ x (q : E3), q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus (c x)) {a : Fin n → ℝ}
  {Γ : Fin n → Set M.carrier}

include hφ hc

omit hc in
/-- **The cut surface is the union of the pieces.** -/
theorem frontier_sdiff_surfaceCuts :
    frontier (linkBody T φ) \ surfaceCuts φ Γ = ⋃ i, linkPiece T φ Γ c i := by
  refine subset_antisymm (fun y ⟨hy, hn⟩ => ?_)
    (iUnion_subset fun i => fun y hy => ⟨hy.1.1, hy.2⟩)
  have hy' := hy
  rw [frontier_linkBody hφ] at hy
  rcases hy with ⟨hT, -⟩ | hs
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hT
    exact mem_iUnion.2 ⟨i, ⟨hy', Or.inl hi⟩, hn⟩
  · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hs
    rw [tunnelSide_eq] at hq
    obtain ⟨⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := hq
    set b : Bool := decide (0 ≤ z)
    have hzb : z ∈ halfHeights b := by
      by_cases h : 0 ≤ z
      · simp [b, halfHeights, h, hz.2.le]
      · simp [b, halfHeights, h, hz.1.le, (not_le.1 h).le]
    exact mem_iUnion.2 ⟨c (j, b), ⟨hy', Or.inr (mem_iUnion.2 ⟨⟨(j, b), rfl⟩, (z, u),
      ⟨hzb, mem_univ _⟩, rfl⟩)⟩, hn⟩

/-- Distinct pieces are disjoint. -/
theorem disjoint_linkPiece {i k : Fin n} (hik : i ≠ k) :
    Disjoint (linkPiece T φ Γ c i) (linkPiece T φ Γ c k) := by
  have hend : ∀ {i : Fin n} {x : Fin t × Bool} {z : ℝ} {u : Circle}, z ∈ halfHeights x.2 →
      φ x.1 (sidePoint z u) ∈ T.boundaryTorus i → c x = i := by
    intro i x z u hz hT
    have h1 : |z| = 1 := by
      have := (Set.ext_iff.1 (preimage_tori hφ x.1) (sidePoint z u)).1 (mem_iUnion.2 ⟨i, hT⟩)
      rwa [mem_ofPred_eq, sidePoint_two] at this
    have h2 : z = endHeight x.2 := by
      rcases x with ⟨j, b⟩
      cases b <;> rcases eq_or_eq_neg_of_abs_eq h1 with h | h <;>
        simp [halfHeights, h] at hz <;> simp [endHeight, h] <;> linarith
    by_contra hne
    exact disjoint_left.1 (T.disjoint_boundaryTorus hne)
      (hc x _ (by rw [sidePoint_two, h2])) hT
  refine disjoint_left.2 ?_
  rintro y ⟨⟨-, hi⟩, hn⟩ ⟨⟨-, hk⟩, -⟩
  rcases hi with hi | hi <;> rcases hk with hk | hk
  · exact disjoint_left.1 (T.disjoint_boundaryTorus hik) hi hk
  · obtain ⟨⟨x, hx⟩, ⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hk
    exact hik ((hend hz hi).symm.trans hx)
  · obtain ⟨⟨x, hx⟩, ⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hi
    exact hik (hx.symm.trans (hend hz hk))
  · obtain ⟨⟨x, hx⟩, ⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hi
    obtain ⟨⟨x', hx'⟩, ⟨z', u'⟩, ⟨hz', -⟩, e⟩ := mem_iUnion.1 hk
    simp only at e
    have hj : x'.1 = x.1 := by
      by_contra hne
      exact disjoint_left.1 (hφ.2.1 hne) ⟨_, rfl⟩ ⟨_, e.symm⟩
    rw [hj] at e
    obtain ⟨rfl, rfl⟩ :=
      sidePoint_injective (abs_le_one_of_mem_halfHeights hz') ((hφ.1 x.1).2 e)
    rcases x with ⟨j, b⟩
    rcases x' with ⟨j', b'⟩
    obtain rfl : j' = j := hj
    rcases eq_or_ne b' b with rfl | hb
    · exact hik (hx.symm.trans hx')
    · have hz0 : z' = 0 := by
        cases b <;> cases b' <;> simp [halfHeights] at hz hz' hb <;>
          linarith [hz.1, hz.2, hz'.1, hz'.2]
      exact hn (Or.inr (mem_iUnion.2 ⟨j', u', by rw [hz0]⟩))

omit hc in
/-- A piece is closed in the cut surface. -/
theorem exists_isClosed_linkPiece (i : Fin n) :
    ∃ K, IsClosed K ∧ linkPiece T φ Γ c i = K \ surfaceCuts φ Γ := by
  refine ⟨_, isClosed_frontier.inter ((IsCompact.union ?_ (isCompact_iUnion fun x => ?_)).isClosed),
    rfl⟩
  · have h : T.boundaryTorus i = T i '' (Icc 0 (2 * π) ×ˢ sphere (0 : ℂ) 1) := by
      refine subset_antisymm ?_ (image_mono (prod_mono (subset_univ _) subset_rfl))
      rintro _ ⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩
      refine ⟨(s + (-⌊s / (2 * π)⌋ : ℤ) * (2 * π), v), ⟨?_, hv⟩, T.apply_add_int_mul i s _ v⟩
      have h1 := Int.floor_le (s / (2 * π))
      have h2 := Int.lt_floor_add_one (s / (2 * π))
      have e : s / (2 * π) * (2 * π) = s := div_mul_cancel₀ _ Real.two_pi_pos.ne'
      push_cast
      constructor <;> nlinarith [Real.two_pi_pos]
    rw [h]
    exact (isCompact_Icc.prod (isCompact_sphere _ _)).image (T.continuous i)
  · refine (IsCompact.prod ?_ isCompact_univ).image
      ((isOpenEmbedding_tunnel hφ x.1.1).continuous.comp continuous_sidePoint)
    rcases x with ⟨⟨j, b⟩, hx⟩
    cases b <;> simp [halfHeights] <;> exact isCompact_Icc

omit hφ hc in
/-- A boundary torus without a meridian is connected. -/
theorem isConnected_torus_diff_meridian (i : Fin n) :
    IsConnected (T.boundaryTorus i \ range fun u : Circle => T i (a i, (u : ℂ))) := by
  have h : T.boundaryTorus i \ (range fun u : Circle => T i (a i, (u : ℂ))) =
      (fun p : ℝ × Circle => T i (p.1, (p.2 : ℂ))) ''
      (Ioo (a i) (a i + 2 * π) ×ˢ univ) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨⟨s, v⟩, ⟨-, hv⟩, rfl⟩, hm'⟩
      set u : Circle := ⟨v, hv⟩
      obtain ⟨k, hk, hk'⟩ : ∃ k : ℤ, a i ≤ s + k * (2 * π) ∧ s + k * (2 * π) < a i + 2 * π := by
        refine ⟨-⌊(s - a i) / (2 * π)⌋, ?_, ?_⟩ <;>
        · have h1 := Int.floor_le ((s - a i) / (2 * π))
          have h2 := Int.lt_floor_add_one ((s - a i) / (2 * π))
          have e : (s - a i) / (2 * π) * (2 * π) = s - a i :=
            div_mul_cancel₀ _ Real.two_pi_pos.ne'
          push_cast
          nlinarith [Real.two_pi_pos]
      refine ⟨(s + k * (2 * π), u), ⟨⟨hk.lt_of_ne fun e => hm' ⟨u, ?_⟩, hk'⟩, mem_univ _⟩,
        T.apply_add_int_mul i s k v⟩
      show T i (a i, v) = T i (s, v)
      rw [e, T.apply_add_int_mul]
    · rintro _ ⟨⟨s, u⟩, ⟨hs, -⟩, rfl⟩
      refine ⟨⟨(s, u), ⟨mem_univ _, u.2⟩, rfl⟩, ?_⟩
      rintro ⟨u', hu'⟩
      obtain ⟨-, -, k, hk⟩ := T.injective hu'
      have h1 : (-1 : ℝ) < k := by nlinarith [hs.2, Real.two_pi_pos]
      have h2 : (k : ℝ) < 0 := by nlinarith [hs.1, Real.two_pi_pos]
      have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
      have h2' : k < 0 := by exact_mod_cast h2
      omega
  rw [h]
  refine ((isConnected_Ioo (by linarith [Real.two_pi_pos])).prod isConnected_univ).image _ ?_
  exact ((T.continuous i).comp (continuous_fst.prodMk
    (continuous_subtype_val.comp continuous_snd))).continuousOn

omit hc in
/-- A boundary torus stays connected without closed feet, and without a set away from the charts of
the tunnels that does not separate it. -/
theorem isConnected_torus_diff_feet {i : Fin n} {Γ : Set M.carrier}
    (hm : ∀ j, Disjoint Γ (range (φ j))) (hA : IsConnected (T.boundaryTorus i \ Γ)) :
    IsConnected ((T.boundaryTorus i \ Γ) \
      ⋃ x : {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
        φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}) := by
  classical
  set A := T.boundaryTorus i \ Γ with hAdef
  set D : {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i} →
      Set M.carrier := fun x =>
    φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}
  have hDc : ∀ x, IsClosed (D x) := fun x => by
    refine (IsCompact.image ?_ (isOpenEmbedding_tunnel hφ x.1.1).continuous).isClosed
    refine isCompact_closedFeet.of_isClosed_subset
      ((isClosed_eq (f := fun y : E3 => y 2) (by fun_prop) continuous_const).inter
        (isClosed_le (f := fun y : E3 => y 0 ^ 2 + y 1 ^ 2) (by fun_prop) continuous_const))
      fun y hy => ⟨?_, hy.2⟩
    rw [show y 2 = endHeight x.1.2 from hy.1, abs_endHeight]
  suffices h : ∀ s : Finset {x : Fin t × Bool //
      ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
      IsConnected (A \ ⋃ x ∈ s, D x) by
    simpa using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hA
  | @insert x s hx ih =>
    rw [Finset.set_biUnion_insert, union_comm, ← sdiff_sdiff]
    set U : Set M.carrier := φ x.1.1 '' {q | 0 < endHeight x.1.2 * q 2}
    have hU : IsOpen U := (isOpenEmbedding_tunnel hφ x.1.1).isOpenMap _
      (isOpen_lt continuous_const (f := fun _ : E3 => (0 : ℝ)) (by fun_prop))
    have hDU : D x ⊆ U := by
      rintro _ ⟨q, ⟨hq, -⟩, rfl⟩
      refine mem_image_of_mem _ ?_
      rw [mem_ofPred_eq, hq, ← abs_mul_abs_self, abs_endHeight, one_mul]
      exact one_pos
    have hann : ((A \ ⋃ y ∈ s, D y) ∩ U) \ D x =
        φ x.1.1 '' ((fun y : ℝ × Circle => planePoint x.1.2 y.1 y.2) '' (Ioi 1 ×ˢ univ)) := by
      ext y
      constructor
      · rintro ⟨⟨⟨⟨hT, -⟩, -⟩, q, hq, rfl⟩, hnD⟩
        have h1 : |q 2| = 1 :=
          (Set.ext_iff.1 (preimage_tori hφ x.1.1) q).1 (mem_iUnion.2 ⟨i, hT⟩)
        have h2 : q 2 = endHeight x.1.2 := by
          obtain ⟨⟨j, b⟩, hxp⟩ := x
          rcases eq_or_eq_neg_of_abs_eq h1 with h | h <;> cases b <;>
            simp_all [endHeight] <;> linarith
        have h3 : 1 < q 0 ^ 2 + q 1 ^ 2 := not_le.1 fun hle => hnD (mem_image_of_mem _ ⟨h2, hle⟩)
        obtain ⟨u, hu⟩ := exists_planePoint_eq h2 (one_pos.trans h3)
        exact mem_image_of_mem _ ⟨(q 0 ^ 2 + q 1 ^ 2, u), ⟨h3, mem_univ _⟩, hu⟩
      · rintro ⟨_, ⟨⟨ρ, u⟩, ⟨h1, -⟩, rfl⟩, rfl⟩
        obtain ⟨hr, hz⟩ := planePoint_sq x.1.2 (zero_le_one.trans (le_of_lt h1)) u
        refine ⟨⟨⟨⟨x.2 _ hz, fun h => disjoint_left.1 (hm x.1.1) h ⟨_, rfl⟩⟩, ?_⟩,
          mem_image_of_mem _ ?_⟩, ?_⟩
        · simp only [mem_iUnion, not_exists]
          rintro y - ⟨q, ⟨-, hq⟩, hqe⟩
          have hmem : planePoint x.1.2 ρ u ∈ {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1} :=
            (mem_iUnion_tunnel_iff hφ).1 (mem_iUnion.2 ⟨y.1.1, q, hq, hqe⟩)
          rw [mem_ofPred_eq, hr] at hmem
          exact not_lt.2 hmem h1
        · rw [mem_ofPred_eq, hz, ← abs_mul_abs_self, abs_endHeight, one_mul]
          exact one_pos
        · rintro ⟨q, ⟨-, hq⟩, hqe⟩
          rw [(hφ.1 x.1.1).2 hqe, hr] at hq
          exact not_lt.2 hq h1
    have hconn' : IsConnected (((A \ ⋃ y ∈ s, D y) ∩ U) \ D x) := by
      rw [hann]
      exact ((isConnected_Ioi.prod isConnected_univ).image _
        (continuous_planePoint x.1.2).continuousOn).image _
          (isOpenEmbedding_tunnel hφ x.1.1).continuous.continuousOn
    exact ⟨hconn'.nonempty.mono (sdiff_subset_sdiff_left inter_subset_left),
      isPreconnected_diff_of_isConnected ih.isPreconnected hU (hDc x) hDU hconn'⟩

/-- A boundary torus without feet, with parts of the sides of the tunnels that reach it, is
connected. -/
theorem isPreconnected_union_sides {i : Fin n} {Γ : Set M.carrier}
    (hm : ∀ j, Disjoint Γ (range (φ j))) (hA : IsConnected (T.boundaryTorus i \ Γ))
    {I : Fin t × Bool → Set ℝ} (hI : ∀ x, IsPreconnected (I x)) (hI1 : ∀ x, endHeight x.2 ∈ I x) :
    IsPreconnected (((T.boundaryTorus i \ Γ) \
        ⋃ x : {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
          φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}) ∪
      ⋃ x : {x : Fin t × Bool // c x = i},
        (fun y : ℝ × Circle => φ x.1.1 (sidePoint y.1 y.2)) '' (I x.1 ×ˢ univ)) := by
  have hQ := isConnected_torus_diff_feet hφ hm hA
  set Q := (T.boundaryTorus i \ Γ) \
      ⋃ x : {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
        φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}
  set H : {x : Fin t × Bool // c x = i} → Set M.carrier := fun x =>
    (fun y : ℝ × Circle => φ x.1.1 (sidePoint y.1 y.2)) '' (I x.1 ×ˢ univ)
  obtain ⟨p₀, hp₀⟩ := hQ.nonempty
  refine isPreconnected_of_forall p₀ ?_
  rintro y (hy | hy)
  · exact ⟨Q, subset_union_left, hp₀, hy, hQ.isPreconnected⟩
  obtain ⟨x, hx⟩ := mem_iUnion.1 hy
  refine ⟨Q ∪ H x, union_subset_union_right _ (subset_iUnion H x), Or.inl hp₀, Or.inr hx, ?_⟩
  set y₁ := φ x.1.1 (planePoint x.1.2 1 1)
  have hcl : y₁ ∈ closure Q := by
    have hcont : Continuous fun ρ : ℝ => φ x.1.1 (planePoint x.1.2 ρ 1) :=
      (isOpenEmbedding_tunnel hφ x.1.1).continuous.comp
        ((continuous_planePoint x.1.2).comp (continuous_id.prodMk continuous_const))
    refine mem_closure_of_tendsto
      ((hcont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Ioi 1))) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 1 < ρ)
    obtain ⟨hr, hz⟩ := planePoint_sq x.1.2 (zero_le_one.trans hρ.le) 1
    refine ⟨⟨(congrArg T.boundaryTorus x.2).subset (hc x.1 _ hz),
      fun h => disjoint_left.1 (hm x.1.1) h ⟨_, rfl⟩⟩, fun h => ?_⟩
    obtain ⟨y, q, ⟨-, hq⟩, hqe⟩ := mem_iUnion.1 h
    have hmem : planePoint x.1.2 ρ 1 ∈ {q : E3 | q 0 ^ 2 + q 1 ^ 2 ≤ 1} :=
      (mem_iUnion_tunnel_iff hφ).1 (mem_iUnion.2 ⟨y.1.1, q, hq, hqe⟩)
    rw [mem_ofPred_eq, hr] at hmem
    exact not_lt.2 hmem hρ
  have hy₁ : y₁ ∈ H x :=
    ⟨(endHeight x.1.2, 1), ⟨hI1 x.1, mem_univ _⟩, by simp only [sidePoint_endHeight]; rfl⟩
  have hHx : IsPreconnected (H x) := ((hI x.1).prod isPreconnected_univ).image _
    (((isOpenEmbedding_tunnel hφ x.1.1).continuous.comp continuous_sidePoint).continuousOn)
  rw [show Q ∪ H x = (Q ∪ {y₁}) ∪ H x by
    rw [union_assoc, singleton_union, insert_eq_of_mem hy₁]]
  exact (hQ.isPreconnected.subset_closure subset_union_left
    (union_subset subset_closure (singleton_subset_iff.2 hcl))).union y₁ (Or.inr rfl) hy₁ hHx

/-- **A piece is connected.** -/
theorem isPreconnected_linkPiece (hΓ : ∀ i, Γ i ⊆ T.boundaryTorus i)
    (hm : ∀ i j, Disjoint (Γ i) (range (φ j))) {i : Fin n}
    (hi : IsConnected (T.boundaryTorus i \ Γ i)) : IsPreconnected (linkPiece T φ Γ c i) := by
  set Q := (T.boundaryTorus i \ Γ i) \
      ⋃ x : {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
        φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1}
  have hown : ∀ {x : Fin t × Bool} {q : E3}, q 2 = endHeight x.2 →
      φ x.1 q ∈ T.boundaryTorus i → c x = i := fun hq h => by
    by_contra hne
    exact disjoint_left.1 (T.disjoint_boundaryTorus hne) (hc _ _ hq) h
  have hfeetQ : ∀ {j : Fin t} {q : E3}, |q 2| = 1 → q 0 ^ 2 + q 1 ^ 2 ≤ 1 → φ j q ∉ Q := by
    rintro j q hq hr ⟨⟨hT, -⟩, hn⟩
    obtain ⟨b, hb⟩ := exists_endHeight_eq hq
    refine hn (mem_iUnion.2 ⟨⟨(j, b), fun q' hq' => ?_⟩, q, ⟨hb, hr⟩, rfl⟩)
    exact hown (x := (j, b)) hb hT ▸ hc (j, b) q' hq'
  set H : {x : Fin t × Bool // c x = i} → Set M.carrier := fun x =>
    (fun y : ℝ × Circle => φ x.1.1 (sidePoint y.1 y.2)) ''
      ((halfHeights x.1.2 \ {0}) ×ˢ univ)
  have hcut : ∀ {y}, y ∈ T.boundaryTorus i → y ∉ Γ i → y ∉ surfaceCuts φ Γ := by
    intro y hy hn h
    rcases h with h | h
    · obtain ⟨k, hk⟩ := mem_iUnion.1 h
      rcases eq_or_ne k i with rfl | hne
      · exact hn hk
      · exact disjoint_left.1 (T.disjoint_boundaryTorus hne) (hΓ k hk) hy
    · obtain ⟨j, u, rfl⟩ := mem_iUnion.1 h
      have := (Set.ext_iff.1 (preimage_tori hφ j) (sidePoint 0 u)).1 (mem_iUnion.2 ⟨i, hy⟩)
      simp [sidePoint_two] at this
  have hset : linkPiece T φ Γ c i = Q ∪ ⋃ x, H x := by
    refine subset_antisymm ?_ (union_subset ?_ (iUnion_subset fun x => ?_))
    · rintro y ⟨⟨hfr, hy⟩, hn⟩
      rcases hy with hy | hy
      · by_cases hf : y ∈ Q
        · exact Or.inl hf
        have hnm : y ∉ Γ i := fun h => hn (Or.inl (mem_iUnion.2 ⟨i, h⟩))
        obtain ⟨⟨⟨j, b⟩, hx⟩, q, ⟨hq, hr⟩, rfl⟩ := mem_iUnion.1 (show y ∈ ⋃ x :
            {x : Fin t × Bool // ∀ q : E3, q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus i},
            φ x.1.1 '' {q | q 2 = endHeight x.1.2 ∧ q 0 ^ 2 + q 1 ^ 2 ≤ 1} from
          by_contra fun h => hf ⟨⟨hy, hnm⟩, h⟩)
        have hr1 : q 0 ^ 2 + q 1 ^ 2 = 1 := by
          refine le_antisymm hr (not_lt.1 fun hlt => ?_)
          have hq1 : |q 2| = 1 := by rw [show q 2 = endHeight b from hq, abs_endHeight]
          rw [frontier_linkBody hφ] at hfr
          rcases hfr with ⟨-, hnf⟩ | hs
          · exact hnf (mem_iUnion.2 ⟨j, q, ⟨hq1, hlt⟩, rfl⟩)
          · exact ((mem_iUnion_tunnel_iff hφ).1 hs).1.ne hq1
        obtain ⟨u, hu⟩ := exists_planePoint_eq hq (hr1 ▸ one_pos)
        refine Or.inr (mem_iUnion.2 ⟨⟨(j, b), hown (x := (j, b)) hq hy⟩, (endHeight b, u),
          ⟨⟨?_, ?_⟩, mem_univ _⟩, ?_⟩)
        · cases b <;> simp [halfHeights, endHeight]
        · simpa using (abs_pos.1 ((abs_endHeight b).symm ▸ one_pos))
        · rw [hr1] at hu
          simp only [sidePoint_endHeight, hu]
      · obtain ⟨x, ⟨z, u⟩, ⟨hz, -⟩, rfl⟩ := mem_iUnion.1 hy
        refine Or.inr (mem_iUnion.2 ⟨x, (z, u), ⟨⟨hz, fun h0 => hn (Or.inr ?_)⟩, mem_univ _⟩, rfl⟩)
        exact mem_iUnion.2 ⟨x.1.1, u, by obtain rfl : z = 0 := h0; rfl⟩
    · intro y hy
      refine ⟨⟨?_, Or.inl hy.1.1⟩, hcut hy.1.1 hy.1.2⟩
      rw [frontier_linkBody hφ]
      refine Or.inl ⟨mem_iUnion.2 ⟨i, hy.1.1⟩, fun h => ?_⟩
      obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 h
      exact hfeetQ hq.1 (le_of_lt hq.2) hy
    · rintro _ ⟨⟨z, u⟩, ⟨⟨hz, hz0⟩, -⟩, rfl⟩
      have hz1 := abs_le_one_of_mem_halfHeights hz
      refine ⟨⟨?_, Or.inr (mem_iUnion.2 ⟨x, (z, u), ⟨hz, mem_univ _⟩, rfl⟩)⟩, ?_⟩
      · rw [frontier_linkBody hφ]
        rcases hz1.lt_or_eq with h | h
        · exact Or.inr (mem_iUnion.2 ⟨x.1.1, _, tunnelSide_eq ▸ mem_image_of_mem
            (fun p : ℝ × Circle => sidePoint p.1 p.2)
            (⟨abs_lt.1 h, mem_univ _⟩ : (z, u) ∈ Ioo (-1 : ℝ) 1 ×ˢ univ), rfl⟩)
        · refine Or.inl ⟨(Set.ext_iff.1 (preimage_tori hφ x.1.1) _).2
            (by rw [mem_ofPred_eq, sidePoint_two, h]), fun hf => ?_⟩
          have h' := ((mem_iUnion_tunnel_iff hφ).1 hf).2
          rw [sidePoint_sq, sideSq_eq_one h] at h'
          exact lt_irrefl _ h'
      · rintro (h | h)
        · obtain ⟨k, hk⟩ := mem_iUnion.1 h
          exact disjoint_left.1 (hm k x.1.1) hk ⟨_, rfl⟩
        · obtain ⟨j, u', hu'⟩ := mem_iUnion.1 h
          simp only at hu'
          obtain rfl : j = x.1.1 := by
            by_contra hne
            exact disjoint_left.1 (hφ.2.1 hne) ⟨_, rfl⟩ ⟨_, hu'.symm⟩
          exact hz0 (sidePoint_injective hz1 ((hφ.1 _).2 hu'.symm)).1
  rw [hset]
  refine isPreconnected_union_sides hφ hc (hm i) hi (I := fun x => halfHeights x.2 \ {0})
    (fun x => ?_) fun x => ?_ <;> rcases x with ⟨j, b⟩ <;>
    cases b <;> simp [halfHeights, endHeight, Icc_sdiff_right, Icc_sdiff_left, isPreconnected_Ico,
      isPreconnected_Ioc]

end FloerAnalysis.Link

end
