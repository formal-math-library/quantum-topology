/-
Dots on cobordisms in the cylinder that are placed into the holes of a picture.
-/
import Canon.Lemmas.BarNatan.DiskCob3.PlacedUnderlying
import Canon.Lemmas.BarNatan.DottedPlanarMap
import Canon.Lemmas.BarNatan.Reading.Boundary

/-!
# Dots on placed cobordisms

## Main definition

* `BarNatan.DiskCob3.IsDotted`: the dotted cobordism that describes a surface in the cylinder on
  which finitely many points are marked.

## Main results

* `BarNatan.DiskCob3.exists_isDotted`, `BarNatan.DiskCob3.IsDotted.unique`: every marked surface is
  described by exactly one dotted cobordism.
* `BarNatan.ArcPicture.isDotted_actSurface`: marked surfaces placed into the cylinders over the
  holes of a picture are described by the planar composition of the dotted cobordisms that describe
  them.
-/

open Set Metric Topology FurtherNotions AlgebraicTopology Jordan

noncomputable section

namespace BarNatan

open Underlying (component closedPieces)

namespace DiskCob3

variable {k : ℕ} {O O' : BarNatan.Smoothing k} {c : O.Loop → Set ℂ} {c' : O'.Loop → Set ℂ}
  {C Δ : Set (ℂ × ℝ)} {X Y : DottedCobordism O O'}

variable (c c' C Δ X) in
/-- **The dotted cobordism `X` describes the surface `C`** in the cylinder on which the points of
`Δ` are marked: without its dots it describes `C`, a component has as many dots as marked points,
and the components without boundary are counted with their marked points. -/
structure IsDotted : Prop where
  isUnderlying : IsUnderlying c c' C X.toCobordism
  dots_eq : ∀ x, X.dots x = (Δ ∩ component C (edge c c' x)).ncard
  count_closed : ∀ g d : ℕ, X.closed.count (g, d) =
    {Q ∈ closedPieces C | eulerCharacteristic Q = 2 - 2 * (g : ℤ) ∧ (Δ ∩ Q).ncard = d}.ncard

/-- A marked surface is described by one dotted cobordism only. -/
theorem IsDotted.unique (h : IsDotted c c' C Δ X) (h' : IsDotted c c' C Δ Y) : X = Y := by
  refine DottedCobordism.ext'
    (fun x y => (h.isUnderlying.rel_iff x y).trans (h'.isUnderlying.rel_iff x y).symm)
    (fun x => congrArg (fun Z => Z.genus x) (h.isUnderlying.unique h'.isUnderlying))
    (fun x => (h.dots_eq x).trans (h'.dots_eq x).symm) (Multiset.ext.2 fun p => ?_)
  exact (h.count_closed p.1 p.2).trans (h'.count_closed p.1 p.2).symm

/-- Every marked surface is described by a dotted cobordism. -/
theorem exists_isDotted {S S' : Smoothing (circlePoints k)} (hS : S.IsReading O c)
    (hS' : S'.IsReading O' c') (hC : IsCobordism S S' C) (Δ : Set (ℂ × ℝ)) :
    ∃ X, IsDotted c c' C Δ X := by
  obtain ⟨X, h⟩ := Reading.exists_isUnderlying hS hS' hC.isSurface
  have hfin : (closedPieces C).Finite := hC.finite_pieces.subset fun _ h => h.1
  choose! g hg using hC.isSurface.exists_genus
  have hχ : ∀ P ∈ closedPieces C, ∀ n : ℕ, n = g P ↔ eulerCharacteristic P = 2 - 2 * (n : ℤ) := by
    intro P hP n
    rw [hg P hP.1]
    erw [congrArg pieces (sdiff_eq_empty.2 hP.2)]
    rw [pieces, image_empty, ncard_empty]
    omega
  have hcount {β : Type} [DecidableEq β] (f : Set (ℂ × ℝ) → β) (b : β) :
      (hfin.toFinset.val.map f).count b = {P ∈ closedPieces C | b = f P}.ncard := by
    rw [Multiset.count_map, ← Finset.filter_val, Finset.card_val, ← ncard_coe_finset]
    simp
  refine ⟨{ X with
    dots := fun x => (Δ ∩ component C (edge c c' x)).ncard
    dots_congr := fun x y hxy => by rw [(h.rel_iff x y).1 hxy]
    closed := hfin.toFinset.val.map fun P => (g P, (Δ ∩ P).ncard) },
    ⟨h.rel_iff, h.euler_eq, fun n => ?_⟩, fun _ => rfl, fun n d => ?_⟩
  · change (Multiset.map Prod.fst (Multiset.map _ _)).count n = _
    rw [Multiset.map_map, hcount]
    exact congrArg ncard (ext fun P => and_congr_right fun hP => hχ P hP n)
  · rw [hcount]
    refine congrArg ncard (ext fun P => and_congr_right fun hP => ?_)
    rw [Prod.ext_iff, ← hχ P hP n, eq_comm (a := d)]

end DiskCob3

namespace ArcPicture

open DiskCob3 (IsCobordism IsDotted edge)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {ks : ι → ℕ} {k : ℕ} {P : ArcPicture ι ks k}
  {D : ArcDiagram ι ks k} {L : Fin D.loops → Set ℂ} {O O' : ∀ i, Smoothing (ks i)}
  {c : ∀ i, (O i).Loop → Set ℂ} {c' : ∀ i, (O' i).Loop → Set ℂ} {C Δ : ι → Set (ℂ × ℝ)}

omit [DecidableEq ι] in
/-- The marked points of placed surfaces in a set. -/
theorem ncard_iUnion_place_inter (hC : ∀ i, C i ⊆ CylinderCobordism.solidCylinder)
    (hΔ : ∀ i, (Δ i).Finite) (hΔC : ∀ i, Δ i ⊆ C i) (K : Set (ℂ × ℝ)) :
    ((⋃ i, Prod.map (P.coord i) id '' Δ i) ∩ K).ncard =
      ∑ i, (Δ i ∩ Prod.map (P.coord i) id ⁻¹' K).ncard := by
  rw [iUnion_inter, ncard_iUnion_of_finite (fun i => ((hΔ i).image _).inter_of_left _),
    finsum_eq_sum_of_fintype]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [← image_inter_preimage, ncard_image_of_injective _ (P.isClosedEmbedding_place i).injective]
  · exact fun i j hij => (disjoint_place hij ((hΔC i).trans (hC i)) ((hΔC j).trans (hC j))).mono
      inter_subset_left inter_subset_left

variable (hP : P.IsCollared) (hL : BijOn L univ {A ∈ P.arcs | IsJordanCurve A})
  {S S' : ∀ i, DiskCob3.Smoothing (circlePoints (ks i))} (hS : ∀ i, (S i).IsReading (O i) (c i))
  (hS' : ∀ i, (S' i).IsReading (O' i) (c' i)) (hC : ∀ i, IsCobordism (S i) (S' i) (C i))
  (hΔ : ∀ i, (Δ i).Finite) (hΔC : ∀ i, Δ i ⊆ C i) {X : ∀ i, DottedCobordism (O i) (O' i)}
  (hX : ∀ i, IsDotted (c i) (c' i) (C i) (Δ i) (X i))
  (hG : ∀ x, ∃ A ∈ P.arcs, IsArc A (P.mark x) (P.mark (D.pair x))) (hD : D.IsDrawable)

include hP hL hS hS' hC hΔ hΔC hX hG hD

/-- The marked points in one hole on a component of the surface. -/
theorem ncard_inter_place_preimage (u : D.MapVertex O O') (i : ι) :
    (Δ i ∩ Prod.map (P.coord i) id ⁻¹'
      component (P.actSurface C) (spot P D L c c' S S' u)).ncard =
        ∑ r ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈
          D.mapCls (fun i => (X i).toCobordism) u).image (X i).toCobordism.cls,
          r.sup (X i).dots := by
  classical
  have hmem := fun Q => mem_pieces_and_subset_iff (u := u) (i := i) (Q := Q) hP hL hS hS' hC
    (fun i => (hX i).isUnderlying) hG hD
  set K := component (P.actSurface C) (spot P D L c c' S S' u)
  rw [← (hX i).isUnderlying.sum_image (f := fun Q => (Δ i ∩ Q).ncard) (fun x => by
    rw [DottedCobordism.sup_dots_cls, (hX i).dots_eq])]
  have hK : K ∈ pieces (P.actSurface C) := by
    have h := isConnected_spot hP hL hS hS' hC hG hD u
    exact Underlying.component_mem_pieces h.1 h.2
  let F := (hΔ i).toFinset.filter fun w => Prod.map (P.coord i) id w ∈ K
  have hF : Δ i ∩ Prod.map (P.coord i) id ⁻¹' K = F := by
    ext w
    simp [F]
  have hT (Q : Set (ℂ × ℝ)) : Q ∈ (Finset.univ.filter fun p => D.holePort O O' i p ∈
      D.mapCls (fun i => (X i).toCobordism) u).image
        (fun x => component (C i) (edge (c i) (c' i) x)) ↔
          Q ∈ pieces (C i) ∧ Prod.map (P.coord i) id '' Q ⊆ K := by
    rw [hmem, Finset.mem_image]
    simp only [Finset.mem_filter_univ]
  rw [hF, ncard_coe_finset,
    Finset.card_eq_sum_card_fiberwise (f := connectedComponentIn (C i)) fun w hw => (hT _).2 ?_]
  · refine Finset.sum_congr rfl fun Q hQ => ?_
    obtain ⟨hQ, hQK⟩ := (hT Q).1 hQ
    rw [← ncard_coe_finset]
    congr 1
    ext w
    simp only [Finset.coe_filter, mem_ofPred_eq, F, Finset.mem_filter,
      Finite.mem_toFinset, mem_inter_iff]
    constructor
    · rintro ⟨⟨hw, -⟩, rfl⟩
      exact ⟨hw, mem_connectedComponentIn (hΔC i hw)⟩
    · rintro ⟨hw, hwQ⟩
      have h := mem_connectedComponentIn (hΔC i hw)
      exact ⟨⟨hw, hQK (mem_image_of_mem _ hwQ)⟩,
        Underlying.eq_of_mem_pieces ⟨w, hΔC i hw, rfl⟩ hQ h hwQ⟩
  · obtain ⟨hw, hwK⟩ := Finset.mem_filter.1 hw
    have h := hΔC i ((hΔ i).mem_toFinset.1 hw)
    refine ⟨⟨w, h, rfl⟩, subset_of_mem_pieces_of_mem hK (isPreconnected_connectedComponentIn.image _
      (P.isClosedEmbedding_place i).continuous.continuousOn)
      ((image_mono (connectedComponentIn_subset _ _)).trans fun _ h => .inr (mem_iUnion.2 ⟨i, h⟩))
      ⟨w, mem_connectedComponentIn h, rfl⟩ hwK⟩

/-- **Marked surfaces placed into the holes of a picture** are described by the planar composition
of the dotted cobordisms that describe them. -/
theorem isDotted_actSurface :
    IsDotted (placedLoop D (fun i => (O i).toArcDiagram) P (fun i => (S i).picture) L c)
      (placedLoop D (fun i => (O' i).toArcDiagram) P (fun i => (S' i).picture) L c')
      (P.actSurface C) (⋃ i, Prod.map (P.coord i) id '' Δ i) (D.dotMap X) where
  isUnderlying := by
    rw [D.toCobordism_dotMap]
    exact isUnderlying_actSurface hP hL hS hS' hC (fun i => (hX i).isUnderlying) hG hD
  dots_eq x := by
    rw [ncard_iUnion_place_inter (fun i => (hC i).subset_solidCylinder) hΔ hΔC]
    exact Finset.sum_congr rfl fun i _ =>
      (ncard_inter_place_preimage hP hL hS hS' hC hΔ hΔC hX hG hD (D.outPort O O' x) i).symm
  count_closed g d := by
    rw [ncard_closedPieces_actSurface hP hL hS hS' hC (fun i => (hX i).isUnderlying) hG hD
      (q := fun i Q => eulerCharacteristic Q = 2 - 2 * (g : ℤ) ∧ (Δ i ∩ Q).ncard = d)
      fun i Q hQ => by
        rw [← eulerCharacteristic_eq_of_homeomorph
          ((P.isClosedEmbedding_place i).isEmbedding.homeomorphImage Q),
          ncard_iUnion_place_inter (fun i => (hC i).subset_solidCylinder) hΔ hΔC,
          Finset.sum_eq_single i, preimage_image_eq _ (P.isClosedEmbedding_place i).injective]
        · refine fun j _ hj => (ncard_eq_zero ((hΔ j).inter_of_left _)).2
            (eq_empty_iff_forall_notMem.2 fun w hw => disjoint_left.1 (disjoint_place (P := P) hj
              ((hΔC j).trans (hC j).subset_solidCylinder)
              ((subset_of_mem_pieces hQ.1).trans (hC i).subset_solidCylinder))
              (mem_image_of_mem _ hw.1) hw.2)
        · exact fun h => absurd (Finset.mem_univ i) h]
    change (∑ i, (X i).closed).count (g, d) = _
    rw [Multiset.count_sum']
    exact Finset.sum_congr rfl fun i _ => (hX i).count_closed g d

end ArcPicture

end BarNatan

end
