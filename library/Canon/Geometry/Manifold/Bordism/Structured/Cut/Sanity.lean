import Canon.Geometry.Manifold.Bordism.Local.Cut
import Canon.Geometry.Manifold.Bordism.Structured.Cut
import Canon.Lemmas.Manifold.StructuredFamilyManifolds
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Tests for cuts and cut grids of families

The three parts of a cut partition the total space into two open sets and a closed set which lies
in the closure of each side. Three sets form a cut exactly when they are the sign sets of a smooth
function with `0` regular on every fibre, and tuples of cuts form a grid exactly when, for every
choice, some smooth map with `0` regular on every fibre has the chosen cuts as coordinates; so
neither openness condition changes anything. On the plane over the point the lines parallel to
the axes are cuts, ordered as their levels, exchanged by the exchange of the coordinates; two
directions cannot be cut along one line, the boxes form compact grids, globular exactly when the
horizontal lines coincide, and a strip is not compact; a grid may be globular though two cuts of
a later direction separate away from the cuts of the earlier one. On the plane over the line vertical lines
are cuts and fibres are not, and a closed vertical strip is proper over the line but not compact.
-/

namespace Manifold

namespace StructuredSite

namespace CutTest

open CategoryTheory Limits Opposite Set Topology Simplicial
open scoped Manifold ContDiff
open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity FEmb

noncomputable section

variable {S : StructuredSite} {d : ℕ} {X Y : S.FEmb d} {m m' : Multisimplex d}

/-! ### The parts of a cut -/

/-- The parts below and above are open, the middle is closed. -/
theorem isOpen_lt_gt_isClosed_eq (C : X.Cut) : IsOpen C.lt ∧ IsOpen C.gt ∧ IsClosed C.eq := by
  obtain ⟨h, ⟨hs, -⟩, hl, he, hg⟩ := C.exists_height
  rw [← hl, ← he, ← hg]
  exact ⟨isOpen_Iio.preimage hs.continuous, isOpen_Ioi.preimage hs.continuous,
    isClosed_singleton.preimage hs.continuous⟩

/-- The three parts partition the total space. -/
theorem parts_partition (C : X.Cut) : C.lt ∪ C.eq ∪ C.gt = univ ∧ Disjoint C.lt C.eq ∧
    Disjoint C.eq C.gt ∧ Disjoint C.lt C.gt := by
  obtain ⟨h, -, hl, he, hg⟩ := C.exists_height
  rw [← hl, ← he, ← hg]
  refine ⟨eq_univ_of_forall fun x => ?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (h x) 0 with h0 | h0 | h0
    exacts [Or.inl (Or.inl h0), Or.inl (Or.inr h0), Or.inr h0]
  all_goals
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [mem_preimage, mem_Iio, mem_Ioi, mem_singleton_iff] at hx hx'
    linarith

/-- As cuts rise their parts below grow and their parts above shrink. -/
theorem lt_subset_gt_subset_of_le (C D : X.Cut) (h : C ≤ D) : C.lt ⊆ D.lt ∧ D.gt ⊆ C.gt := by
  refine ⟨Cut.lt_subset_lt h, ?_⟩
  rw [C.gt_eq_compl_leSet, D.gt_eq_compl_leSet]
  exact compl_subset_compl.2 h

/-- The middle of a cut lies in the closure of the part above: in particular it is never the
whole of a nonempty total space. -/
theorem eq_subset_closure_gt (C : X.Cut) : C.eq ⊆ closure C.gt := by
  obtain ⟨h, hh, -, he, hg⟩ := C.exists_height
  rw [← he, ← hg]
  intro x hx
  rw [mem_closure_iff_nhds]
  intro t ht
  by_contra hc
  exact hh.not_eventually_nonpos hx (Filter.mem_of_superset ht fun y hy =>
    show h y ≤ 0 from not_lt.1 fun h' => hc ⟨y, hy, h'⟩)

/-- No cut of a nonempty family has the whole total space as its middle. -/
theorem eq_ne_univ [Nonempty X.Tot] (C : X.Cut) : C.eq ≠ univ := fun h => by
  have hgt : C.gt = ∅ := Set.disjoint_univ.1 ((h ▸ (parts_partition C).2.2.1).symm)
  have := eq_subset_closure_gt C (h ▸ mem_univ (Classical.arbitrary X.Tot))
  rw [hgt, closure_empty] at this
  exact this

/-- Three sets form a cut exactly when they are the sign sets of a smooth function with `0` a
regular value on every fibre. -/
theorem exists_cut_iff (lt eq gt : Set X.Tot) :
    (∃ C : X.Cut, C.lt = lt ∧ C.eq = eq ∧ C.gt = gt) ↔
      ∃ h : X.Tot → ℝ, ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ℝ) ∞ h ∧
        (∀ u, X.IsFiberwiseRegularValueAt h 0 u) ∧
        h ⁻¹' Iio 0 = lt ∧ h ⁻¹' {0} = eq ∧ h ⁻¹' Ioi 0 = gt := by
  constructor
  · rintro ⟨C, rfl, rfl, rfl⟩
    obtain ⟨h, hh, hsign⟩ := C.exists_height
    exact ⟨h, hh.1, hh.2.2, hsign⟩
  · rintro ⟨h, hs, h0, rfl, rfl, rfl⟩
    obtain ⟨h', hh', hsign⟩ := X.exists_isHeightFunction hs h0
    exact ⟨⟨_, _, _, h', hh', hsign⟩, rfl, rfl, rfl⟩

/-- Tuples of cuts form a grid exactly when for every set of directions and every choice of cuts
some smooth map with `0` regular on every fibre has coordinates with the signs of the cuts, `0`
being regular for each coordinate too. -/
theorem exists_cutGrid_iff (T : ∀ i, Fin ((m i).len + 1) →o X.Cut) :
    (∃ C : X.CutGrid m, C.tuple = T) ↔
      ∀ (s : Finset (Fin d)) (j : ∀ i, Fin ((m i).len + 1)),
        ∃ h : X.Tot → (↥s → ℝ),
          ContMDiff (𝓡 (S.reduction.obj X.total).dim) 𝓘(ℝ, ↥s → ℝ) ∞ h ∧
          (∀ u, X.IsFiberwiseRegularValueAt h 0 u) ∧ ∀ i : s,
            (∀ u, X.IsFiberwiseRegularValueAt (fun x => h x i) 0 u) ∧
            (fun x => h x i) ⁻¹' Iio 0 = (T i (j i)).lt ∧
            (fun x => h x i) ⁻¹' {0} = (T i (j i)).eq ∧
            (fun x => h x i) ⁻¹' Ioi 0 = (T i (j i)).gt := by
  constructor
  · rintro ⟨C, rfl⟩ s j
    obtain ⟨h, hh, hi⟩ := C.transversal s j
    exact ⟨h, hh.1, hh.2.2.2, fun i => ⟨(hi i).1.2.2, (hi i).2⟩⟩
  · intro hT
    refine ⟨⟨T, fun s j => ?_⟩, rfl⟩
    obtain ⟨h, hs, h0, hi⟩ := hT s j
    obtain ⟨h', hh', hi'⟩ := X.exists_isJointHeightFunction hs h0 fun i => (hi i).1
    exact ⟨h', hh', fun i => ⟨(hi' i).1, (hi' i).2.1.trans (hi i).2.1,
      (hi' i).2.2.1.trans (hi i).2.2.1, (hi' i).2.2.2.trans (hi i).2.2.2⟩⟩

/-- Pullback takes preimages of the parts. -/
theorem comap_parts (φ : X ⟶ Y) (C : Y.Cut) :
    (Cut.comap φ C).lt = S.reduction.map φ.total ⁻¹' C.lt ∧
      (Cut.comap φ C).eq = S.reduction.map φ.total ⁻¹' C.eq ∧
      (Cut.comap φ C).gt = S.reduction.map φ.total ⁻¹' C.gt :=
  ⟨rfl, rfl, rfl⟩

/-- The regions are closed. -/
theorem isClosed_region (C : X.CutGrid m) (j j' : ∀ i, Fin ((m i).len + 1)) :
    IsClosed (C.region j j') := by
  have hle : ∀ D : X.Cut, IsClosed D.leSet ∧ IsClosed D.geSet := fun D => by
    obtain ⟨h, ⟨hs, -⟩, hl, he, hg⟩ := D.exists_height
    have e1 : D.leSet = h ⁻¹' Iic 0 := by
      rw [Cut.leSet, ← hl, ← he, ← preimage_union]
      exact congrArg _ Iio_union_right
    have e2 : D.geSet = h ⁻¹' Ici 0 := by
      rw [Cut.geSet, ← hg, ← he, ← preimage_union]
      exact congrArg _ Ioi_union_left
    exact ⟨e1 ▸ isClosed_Iic.preimage hs.continuous, e2 ▸ isClosed_Ici.preimage hs.continuous⟩
  exact isClosed_iInter fun i => (hle _).2.inter (hle _).1

/-- The functor of grids deletes and repeats cuts and pulls back: its value on a pair of maps. -/
theorem cutGrids_map_tuple {p q : (Multisimplex d)ᵒᵖ × (S.FEmb d)ᵒᵖ} (f : p ⟶ q)
    (C : p.2.unop.CutGrid p.1.unop) (i : Fin d) (j : Fin ((q.1.unop i).len + 1)) :
    ((cutGrids S d).map f C).tuple i j =
      Cut.comap f.2.unop (C.tuple i ((f.1.unop i).toOrderHom j)) :=
  rfl

/-- The functor of cuts pulls back and is ordered by the closed lower sides. -/
theorem cuts_map_apply (φ : X ⟶ Y) (C D : Y.Cut) :
    (cuts S d).map φ.op C = Cut.comap φ C ∧ (C ≤ D ↔ C.lt ∪ C.eq ⊆ D.lt ∪ D.eq) :=
  ⟨rfl, Iff.rfl⟩

/-! ### The cuts of the site of manifolds -/

/-- On the site of manifolds the cuts are those of the other presentation of the site: there the
regular pairs form a neighbourhood of `{0} × U` instead of an open set around it. -/
theorem exists_cut_iff_manSite (Z : manSite.FEmb d) (lt eq gt : Set Z.redTotal) :
    (∃ C : (familyOfManifolds Z).Cut, C.lt = lt ∧ C.eq = eq ∧ C.gt = gt) ↔
      ∃ C : StructuredManifoldSite.FEmb.Cut Z, C.lt = lt ∧ C.eq = eq ∧ C.gt = gt := by
  constructor
  · rintro ⟨C, rfl, rfl, rfl⟩
    obtain ⟨h, hh, hsign⟩ := C.exists_height
    refine ⟨⟨C.lt, C.eq, C.gt, h, ⟨hh.1, hh.2.1.mem_nhdsSet.2 ?_⟩, hsign⟩, rfl, rfl, rfl⟩
    rintro ⟨t, u⟩ ⟨ht, -⟩
    obtain rfl : t = 0 := ht
    exact hh.2.2 u
  · rintro ⟨C, rfl, rfl, rfl⟩
    obtain ⟨h, ⟨hs, hr⟩, hl, he, hg⟩ := C.exists_height
    exact (exists_cut_iff (X := familyOfManifolds Z) _ _ _).2
      ⟨h, hs, fun u => subset_of_mem_nhdsSet hr (show ((0 : ℝ), u) ∈ _ from ⟨rfl, trivial⟩),
        hl, he, hg⟩

/-- On the site of manifolds the grids are those of the other presentation too. -/
theorem exists_cutGrid_iff_manSite (Z : manSite.FEmb d) (lt eq gt : ∀ i, Fin ((m i).len + 1) →
    Set Z.redTotal) :
    (∃ C : (familyOfManifolds Z).CutGrid m, ∀ i j, (C.tuple i j).lt = lt i j ∧
        (C.tuple i j).eq = eq i j ∧ (C.tuple i j).gt = gt i j) ↔
      ∃ C : StructuredManifoldSite.FEmb.CutGrid Z m, ∀ i j, (C.tuple i j).lt = lt i j ∧
        (C.tuple i j).eq = eq i j ∧ (C.tuple i j).gt = gt i j := by
  constructor
  · rintro ⟨C, hC⟩
    have hold : ∀ i j, ∃ D : StructuredManifoldSite.FEmb.Cut Z, D.lt = (C.tuple i j).lt ∧
        D.eq = (C.tuple i j).eq ∧ D.gt = (C.tuple i j).gt := fun i j =>
      (exists_cut_iff_manSite Z _ _ _).1 ⟨C.tuple i j, rfl, rfl, rfl⟩
    choose D hD using hold
    refine ⟨⟨fun i => ⟨D i, fun a b hab => ?_⟩, fun s j => ?_⟩, fun i j =>
      ⟨(hD i j).1.trans (hC i j).1, (hD i j).2.1.trans (hC i j).2.1,
        (hD i j).2.2.trans (hC i j).2.2⟩⟩
    · change (D i a).lt ∪ (D i a).eq ⊆ (D i b).lt ∪ (D i b).eq
      rw [(hD i a).1, (hD i a).2.1, (hD i b).1, (hD i b).2.1]
      exact (C.tuple i).monotone hab
    · obtain ⟨h, hh, hi⟩ := C.transversal s j
      refine ⟨h, ⟨hh.1, hh.2.1.mem_nhds hh.2.2.2⟩, fun i => ⟨⟨(hi i).1.1,
        (hi i).1.2.1.mem_nhdsSet.2 ?_⟩, (hi i).2.1.trans (hD i (j i)).1.symm,
        (hi i).2.2.1.trans (hD i (j i)).2.1.symm, (hi i).2.2.2.trans (hD i (j i)).2.2.symm⟩⟩
      rintro ⟨t, u⟩ ⟨ht, -⟩
      obtain rfl : t = 0 := ht
      exact (hi i).1.2.2 u
  · rintro ⟨C, hC⟩
    have hnew : ∀ i j, ∃ D : (familyOfManifolds Z).Cut, D.lt = (C.tuple i j).lt ∧
        D.eq = (C.tuple i j).eq ∧ D.gt = (C.tuple i j).gt := fun i j =>
      (exists_cut_iff_manSite Z _ _ _).2 ⟨C.tuple i j, rfl, rfl, rfl⟩
    choose D hD using hnew
    let T : ∀ i, Fin ((m i).len + 1) →o (familyOfManifolds Z).Cut := fun i => ⟨D i, fun a b hab => by
      change (D i a).lt ∪ (D i a).eq ⊆ (D i b).lt ∪ (D i b).eq
      rw [(hD i a).1, (hD i a).2.1, (hD i b).1, (hD i b).2.1]
      exact (C.tuple i).monotone hab⟩
    obtain ⟨E, hE⟩ := (exists_cutGrid_iff (X := familyOfManifolds Z) T).2 fun s j => by
      obtain ⟨h, hh, hi⟩ := C.transversal s j
      exact ⟨h, hh.1, fun u => mem_of_mem_nhds hh.2 u, fun i =>
        ⟨fun u => subset_of_mem_nhdsSet (hi i).1.2 (show ((0 : ℝ), u) ∈ _ from ⟨rfl, trivial⟩),
          (hi i).2.1.trans (hD i (j i)).1.symm, (hi i).2.2.1.trans (hD i (j i)).2.1.symm,
          (hi i).2.2.2.trans (hD i (j i)).2.2.symm⟩⟩
    refine ⟨E, fun i j => ?_⟩
    rw [hE]
    exact ⟨(hD i j).1.trans (hC i j).1, (hD i j).2.1.trans (hC i j).2.1,
      (hD i j).2.2.trans (hC i j).2.2⟩

/-! ### The plane over the point -/

/-- A smooth map of the plane with surjective differential everywhere is regular on the fibre. -/
theorem isFiberwiseRegularValueAt_of_surjective {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {h : planeMan → E}
    (hsurj : ∀ x w, ∃ v : TangentSpace (𝓡 2) x, mfderiv (𝓡 2) 𝓘(ℝ, E) h x v = w)
    (t : E) (u : point) : planePointFamily.IsFiberwiseRegularValueAt h t u :=
  fun x _ _ w =>
    let ⟨v, hv⟩ := hsurj x w
    ⟨v, Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) _ _, hv⟩

/-- When every value is regular on every fibre, the regular pairs form an open set. -/
theorem isOpen_setOf_regular {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (h : X.Tot → E)
    (hu : ∀ t u, X.IsFiberwiseRegularValueAt h t u) :
    IsOpen {q : E × X.Bas | X.IsFiberwiseRegularValueAt h q.1 q.2} ∧
      IsOpen {t | ∀ u, X.IsFiberwiseRegularValueAt h t u} := by
  rw [show {q : E × X.Bas | X.IsFiberwiseRegularValueAt h q.1 q.2} = univ from
    eq_univ_of_forall fun q => hu q.1 q.2,
    show {t : E | ∀ u, X.IsFiberwiseRegularValueAt h t u} = univ from eq_univ_of_forall hu]
  exact ⟨isOpen_univ, isOpen_univ⟩

/-- Example: the cut of the plane along the line `zᵢ = a`. -/
def coordCut (i : Fin 2) (a : ℝ) : planePointFamily.Cut where
  lt := {z : planeMan | planeCoord i z < a}
  eq := {z : planeMan | planeCoord i z = a}
  gt := {z : planeMan | a < planeCoord i z}
  exists_height := ⟨fun z : planeMan => planeCoord i z - a,
    ⟨contMDiff_planeCoord_sub i a, (isOpen_setOf_regular (X := planePointFamily) _
        (isFiberwiseRegularValueAt_of_surjective (exists_mfderiv_planeCoord_sub_eq i a))).1,
      fun u => isFiberwiseRegularValueAt_of_surjective (exists_mfderiv_planeCoord_sub_eq i a) 0 u⟩,
    Set.ext fun z => sub_neg (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_eq_zero (a := planeCoord i z) (b := a),
    Set.ext fun z => sub_pos (a := planeCoord i z) (b := a)⟩

/-- The cut along the `y`-axis: half planes and the axis. -/
theorem planePoint_mem_coordCut (a b : ℝ) :
    (planePoint a b ∈ (coordCut 0 0).lt ↔ a < 0) ∧ (planePoint a b ∈ (coordCut 0 0).eq ↔ a = 0) ∧
      (planePoint a b ∈ (coordCut 0 0).gt ↔ 0 < a) := by
  change (planeCoord 0 (planePoint a b) < 0 ↔ a < 0) ∧ (planeCoord 0 (planePoint a b) = 0 ↔ a = 0) ∧
    (0 < planeCoord 0 (planePoint a b) ↔ 0 < a)
  rw [planeCoord_planePoint_zero]
  exact ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- Cuts along parallel lines are ordered as their levels. -/
theorem coordCut_le_iff (i : Fin 2) (a b : ℝ) : coordCut i a ≤ coordCut i b ↔ a ≤ b := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ : ∃ z : planeMan, planeCoord i z = a := by
      fin_cases i
      · exact ⟨planePoint a 0, planeCoord_planePoint_zero a 0⟩
      · exact ⟨planePoint 0 a, planeCoord_planePoint_one 0 a⟩
    rcases h (Or.inr hz : z ∈ (coordCut i a).leSet) with h' | h'
    · exact hz ▸ le_of_lt h'
    · exact hz ▸ le_of_eq h'
  · intro h z hz
    have hz' : planeCoord i z ≤ b :=
      le_trans (le_iff_lt_or_eq.2 (show planeCoord i z < a ∨ planeCoord i z = a from hz)) h
    exact (lt_or_eq_of_le hz' : planeCoord i z < b ∨ planeCoord i z = b)

/-- The exchange of the coordinates, as a morphism. -/
def swap : planePointFamily ⟶ planePointFamily where
  total := planeSwapHom
  base := 𝟙 point
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding
    (isTerminalPoint.hom_ext _ _) isOpenEmbedding_planeSwapHom

/-- The exchange of the coordinates exchanges the cuts along the axes, and moves some cut. -/
theorem comap_swap_coordCut (i : Fin 2) (a : ℝ) :
    Cut.comap swap (coordCut i a) = coordCut (Equiv.swap 0 1 i) a ∧
      Cut.comap swap (coordCut 0 0) ≠ coordCut 0 0 := by
  have key : ∀ i a, Cut.comap swap (coordCut i a) = coordCut (Equiv.swap 0 1 i) a := by
    intro i a
    refine Cut.ext (Set.ext fun z : planeMan => ?_) (Set.ext fun z : planeMan => ?_)
      (Set.ext fun z : planeMan => ?_)
    · change planeCoord i (planeSwapHom z) < a ↔ planeCoord (Equiv.swap 0 1 i) z < a
      rw [planeCoord_planeSwapHom]
    · change planeCoord i (planeSwapHom z) = a ↔ planeCoord (Equiv.swap 0 1 i) z = a
      rw [planeCoord_planeSwapHom]
    · change a < planeCoord i (planeSwapHom z) ↔ a < planeCoord (Equiv.swap 0 1 i) z
      rw [planeCoord_planeSwapHom]
  refine ⟨key i a, fun h => ?_⟩
  have h1 : planePoint 0 1 ∈ (coordCut 0 0).eq := planeCoord_planePoint_zero 0 1
  rw [← h, key] at h1
  have h2 : planeCoord (Equiv.swap 0 1 0) (planePoint 0 1) = 0 := h1
  rw [Equiv.swap_apply_left, planeCoord_planePoint_one] at h2
  exact one_ne_zero h2

/-- Example: the grid of vertical lines in direction `0` and horizontal lines in direction `1`. -/
def boxGrid (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    planePointFamily.CutGrid m where
  tuple i := ⟨fun j => coordCut i (c i j), fun _ _ h => (coordCut_le_iff i _ _).2 ((c i).monotone h)⟩
  transversal s j := by
    have hL := exists_mfderiv_planeLevels_eq (k := fun i : ↥s => (i : Fin 2))
      Subtype.val_injective fun i => c i (j i)
    have hu : ∀ t u, planePointFamily.IsFiberwiseRegularValueAt
        (planeLevels (fun i : ↥s => (i : Fin 2)) fun i : ↥s => c i (j i)) t u :=
      isFiberwiseRegularValueAt_of_surjective hL
    refine ⟨planeLevels (fun i : ↥s => (i : Fin 2)) (fun i : ↥s => c i (j i)),
      ⟨contMDiff_planeLevels _ _, (isOpen_setOf_regular (X := planePointFamily) _ hu).2,
        (isOpen_setOf_regular (X := planePointFamily) _ hu).1, hu 0⟩, fun i =>
      ⟨⟨contMDiff_planeCoord_sub _ _, (isOpen_setOf_regular (X := planePointFamily) _
          (isFiberwiseRegularValueAt_of_surjective (exists_mfderiv_planeCoord_sub_eq _ _))).1,
        fun u => isFiberwiseRegularValueAt_of_surjective (exists_mfderiv_planeCoord_sub_eq _ _) 0 u⟩,
        Set.ext fun z => sub_neg (a := planeCoord i z) (b := c i (j i)),
        Set.ext fun z => sub_eq_zero (a := planeCoord i z) (b := c i (j i)),
        Set.ext fun z => sub_pos (a := planeCoord i z) (b := c i (j i))⟩⟩

/-- Deleting the first of two cuts leaves the second. -/
theorem reindex_delete_first (C : X.CutGrid fun _ => ⦋1⦌) (i : Fin d) :
    (CutGrid.reindex (m' := fun _ => ⦋0⦌) (fun _ => SimplexCategory.δ 0) C).tuple i 0 =
      C.tuple i 1 :=
  rfl

/-- For the lines of a box this is the line at the second level. -/
theorem reindex_delete_first_boxGrid (c : ∀ i, Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ)
    (i : Fin 2) :
    (CutGrid.reindex (m' := fun _ => ⦋0⦌) (fun _ => SimplexCategory.δ 0)
      (boxGrid (fun _ => ⦋1⦌) c)).tuple i 0 = coordCut i (c i 1) :=
  reindex_delete_first _ i

/-- Two directions cannot be cut along one nonempty line: they would not be transversal. -/
theorem tuple_zero_ne_tuple_one {m : Multisimplex 2} (C : planePointFamily.CutGrid m)
    (j : ∀ i, Fin ((m i).len + 1)) (hne : (C.tuple 0 (j 0)).eq.Nonempty) :
    C.tuple 0 (j 0) ≠ C.tuple 1 (j 1) := by
  intro heq
  obtain ⟨x, hx⟩ := hne
  obtain ⟨h, hreg, hfor⟩ := C.transversal Finset.univ j
  obtain ⟨⟨hs0, -⟩, -, he0, hg0⟩ := hfor ⟨0, Finset.mem_univ _⟩
  obtain ⟨⟨hs1, -⟩, hl1, he1, -⟩ := hfor ⟨1, Finset.mem_univ _⟩
  have hx0 : h x ⟨0, Finset.mem_univ _⟩ = 0 := (Set.ext_iff.1 he0 x).2 hx
  have hx1 : h x ⟨1, Finset.mem_univ _⟩ = 0 := (Set.ext_iff.1 he1 x).2 (heq ▸ hx)
  have hzero : h x = 0 := by
    funext i
    obtain ⟨i, hi⟩ := i
    fin_cases i
    · exact hx0
    · exact hx1
  obtain ⟨v, -, hv⟩ := hreg.2.2.2 _ x rfl hzero
    (fun i => if i = ⟨0, Finset.mem_univ _⟩ then 1 else -1)
  have hne01 : (⟨1, Finset.mem_univ _⟩ : ↥(Finset.univ : Finset (Fin 2))) ≠
      ⟨0, Finset.mem_univ _⟩ := fun e => absurd (congrArg Subtype.val e) (by decide)
  let g₀ : planeMan → ℝ := fun z => h z ⟨0, Finset.mem_univ _⟩
  let g₁ : planeMan → ℝ := fun z => h z ⟨1, Finset.mem_univ _⟩
  have hv0 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₀ x v = (1 : ℝ) :=
    (mfderiv_pi_apply (M := planeMan) hreg.1 x v _).symm.trans
      ((congrFun hv _).trans (if_pos rfl))
  have hv1 : mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g₁ x v = (-1 : ℝ) :=
    (mfderiv_pi_apply (M := planeMan) hreg.1 x v _).symm.trans
      ((congrFun hv _).trans (if_neg hne01))
  obtain ⟨y, hy0, hy1⟩ := exists_pos_and_neg_of_mfderiv (g₀ := g₀) (g₁ := g₁) hs0 hs1 hx0 hx1 v
    (hv0 ▸ one_pos) (hv1 ▸ neg_one_lt_zero)
  have hygt : y ∈ (C.tuple 0 (j 0)).gt := (Set.ext_iff.1 hg0 y).1 hy0
  have hylt : y ∈ (C.tuple 1 (j 1)).lt := (Set.ext_iff.1 hl1 y).1 hy1
  rw [heq] at hygt
  exact Set.disjoint_left.1 (parts_partition _).2.2.2 hylt hygt

/-- Two directions of a grid of the plane never share a nonempty cut. -/
theorem not_exists_cutGrid_shared :
    ¬ ∃ C : planePointFamily.CutGrid fun _ => ⦋0⦌,
      C.tuple 0 0 = C.tuple 1 0 ∧ (C.tuple 0 0).eq.Nonempty :=
  fun ⟨C, h, hne⟩ => tuple_zero_ne_tuple_one C (fun _ => 0) hne h

/-- No grid has both directions cut along the `y`-axis. -/
theorem not_exists_cutGrid_both_axis :
    ¬ ∃ C : planePointFamily.CutGrid fun _ => ⦋0⦌,
      C.tuple 0 0 = coordCut 0 0 ∧ C.tuple 1 0 = coordCut 0 0 := by
  rintro ⟨C, h0, h1⟩
  refine tuple_zero_ne_tuple_one C (fun _ => 0) ?_ (h0.trans h1.symm)
  rw [h0]
  exact ⟨planePoint 0 0, planeCoord_planePoint_zero 0 0⟩

/-- The regions of a grid of lines are the closed boxes. -/
theorem region_boxGrid (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ)
    (j j' : ∀ i, Fin ((m i).len + 1)) :
    (boxGrid m c).region j j' =
      {z : planeMan | ∀ i, c i (j i) ≤ planeCoord i z ∧ planeCoord i z ≤ c i (j' i)} := by
  ext z
  simp only [CutGrid.region, mem_iInter, mem_inter_iff, mem_setOf_eq]
  refine forall_congr' fun i => and_congr ?_ ?_
  · change (c i (j i) < planeCoord i z ∨ planeCoord i z = c i (j i)) ↔ _
    exact (or_congr Iff.rfl eq_comm).trans le_iff_lt_or_eq.symm
  · change (planeCoord i z < c i (j' i) ∨ planeCoord i z = c i (j' i)) ↔ _
    exact le_iff_lt_or_eq.symm

/-- A grid of lines parallel to both axes is compact. -/
theorem isCompact_boxGrid (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (boxGrid m c).IsCompact := by
  intro j j' _
  let K : Set (Fin 2 → ℝ) := Set.pi univ fun i => Icc (c i (j i)) (c i (j' i))
  let e : planeMan ≃ₜ (Fin 2 → ℝ) :=
    planeDiffeo.toHomeomorph.trans (EuclideanSpace.equiv (Fin 2) ℝ).toHomeomorph
  have hK : IsCompact ((boxGrid m c).region j j') := by
    refine (e.isCompact_preimage.2 (isCompact_univ_pi fun _ => isCompact_Icc : IsCompact K))
      |>.of_isClosed_subset (isClosed_region _ j j') ?_
    rw [region_boxGrid]
    exact fun z hz i _ => hz i
  have : CompactSpace ((boxGrid m c).region j j') := isCompact_iff_compactSpace.1 hK
  exact Continuous.isProperMap
    (f := fun x : ↥((boxGrid m c).region j j') => planePointFamily.redProj x.1)
    ((ContMDiff.continuous (ContMDiffMap.contMDiff planeToPoint)).comp continuous_subtype_val)

/-- A grid of lines parallel to both axes is globular exactly when its horizontal lines
coincide. -/
theorem isGlobular_boxGrid_iff (m : Multisimplex 2) (c : ∀ i, Fin ((m i).len + 1) →o ℝ) :
    (boxGrid m c).IsGlobular ↔ ∀ l, c 1 l = c 1 0 := by
  constructor
  · intro hG l
    obtain ⟨N, -, hcore, hagree⟩ := hG 0 0
    have hp : planePoint (c 0 0) (c 1 l) ∈ N := by
      refine hcore ⟨planeCoord_planePoint_zero _ _, ?_⟩
      refine mem_iInter₂.2 fun k hk0 => ?_
      obtain rfl : k = 1 := by fin_cases k <;> simp_all
      constructor
      · rcases lt_or_eq_of_le ((c 1).monotone (Fin.zero_le l)) with h | h
        · exact Or.inl (show c 1 0 < planeCoord 1 _ by rwa [planeCoord_planePoint_one])
        · exact Or.inr (show planeCoord 1 _ = c 1 0 by rw [planeCoord_planePoint_one, h])
      · rcases lt_or_eq_of_le ((c 1).monotone (Fin.le_last l)) with h | h
        · exact Or.inl (show planeCoord 1 _ < c 1 _ by rwa [planeCoord_planePoint_one])
        · exact Or.inr (show planeCoord 1 _ = c 1 _ by rw [planeCoord_planePoint_one, h])
    have h2 : planePoint (c 0 0) (c 1 l) ∈ (coordCut 1 (c 1 l)).eq ∩ N :=
      ⟨planeCoord_planePoint_one _ _, hp⟩
    have h1 : (coordCut 1 (c 1 l)).eq ∩ N = (coordCut 1 (c 1 0)).eq ∩ N :=
      (hagree 1 (by decide) l).2.1
    rw [h1] at h2
    exact (planeCoord_planePoint_one (c 0 0) (c 1 l)).symm.trans h2.1
  · intro hconst i j
    refine ⟨univ, isOpen_univ, subset_univ _, fun k hik l => ?_⟩
    obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd hik (Fin.not_lt_zero i)
      · rfl
    have e : (boxGrid m c).tuple 1 l = (boxGrid m c).tuple 1 0 :=
      congrArg (coordCut 1) (hconst l)
    rw [e]
    exact ⟨rfl, rfl, rfl⟩

/-- The levels of the strip: `x = 0` and `x = 1` in direction `0`, twice `x = 1 / 2` in
direction `1`. -/
def stripLevels (i : Fin 2) : Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ :=
  if i = 0 then ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
  else ⟨fun _ => 1 / 2, fun _ _ _ => le_rfl⟩

/-- The lines of the strip form a grid: lines of different directions do not meet. -/
theorem exists_stripGrid :
    ∃ C : planePointFamily.CutGrid fun _ => ⦋1⦌, C.tuple = fun i =>
      ⟨fun j => coordCut 0 (stripLevels i j),
        fun _ _ h => (coordCut_le_iff 0 _ _).2 ((stripLevels i).monotone h)⟩ := by
  rw [exists_cutGrid_iff]
  intro s j
  refine ⟨planeLevels (fun _ : ↥s => (0 : Fin 2)) fun i : ↥s => stripLevels i (j i),
    contMDiff_planeLevels _ _, fun u x hu hx w => ?_, fun i =>
    ⟨fun u => isFiberwiseRegularValueAt_of_surjective (exists_mfderiv_planeCoord_sub_eq 0 _) 0 u,
      Set.ext fun z => sub_neg (a := planeCoord 0 z) (b := stripLevels i (j i)),
      Set.ext fun z => sub_eq_zero (a := planeCoord 0 z) (b := stripLevels i (j i)),
      Set.ext fun z => sub_pos (a := planeCoord 0 z) (b := stripLevels i (j i))⟩⟩
  refine isFiberwiseRegularValueAt_of_surjective
    (exists_mfderiv_planeLevels_eq (fun a b _ => ?_) _) 0 u x hu hx w
  have ha : planeCoord 0 x - stripLevels a (j a) = 0 := congrFun hx a
  have hb : planeCoord 0 x - stripLevels b (j b) = 0 := congrFun hx b
  have key : ∀ k k' : Fin 2, stripLevels k (j k) = stripLevels k' (j k') → k = k' := by
    have h01 : stripLevels 0 (j 0) ≠ stripLevels 1 (j 1) := by
      change ((j 0 : ℕ) : ℝ) ≠ 1 / 2
      intro h
      have h2 : ((2 * (j 0 : ℕ) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_injective h2
      omega
    intro k k' h
    fin_cases k <;> fin_cases k'
    exacts [rfl, absurd h h01, absurd h.symm h01, rfl]
  exact Subtype.ext (key a b (by linarith))

/-- The grid of the strip is not compact, one of its regions being the whole line `x = 1 / 2`,
although no point lies on one cut of each direction. -/
theorem exists_not_isCompact :
    ∃ C : planePointFamily.CutGrid fun _ => ⦋1⦌, ¬ C.IsCompact ∧ ∀ j, C.region j j = ∅ := by
  obtain ⟨C, hC⟩ := exists_stripGrid
  refine ⟨C, fun hc => ?_, fun j => eq_empty_of_forall_notMem fun z hz => ?_⟩
  rotate_left
  · have h0 := mem_iInter.1 hz 0
    have h1 := mem_iInter.1 hz 1
    rw [hC] at h0 h1
    have e : ∀ (i : Fin 2) (a : ℝ), z ∈ (coordCut i a).geSet ∩ (coordCut i a).leSet →
        planeCoord i z = a := fun i a h => by
      rcases h with ⟨h | h, h' | h'⟩
      exacts [absurd (lt_trans h' h : planeCoord i z < planeCoord i z) (lt_irrefl _), h', h, h]
    have e0 : planeCoord 0 z = ((j 0 : ℕ) : ℝ) := e 0 _ h0
    have e1 : planeCoord 0 z = 1 / 2 := e 0 _ h1
    have h2 : ((2 * (j 0 : ℕ) : ℕ) : ℝ) = ((1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  have hp := hc (fun _ => 0) (fun _ => 1) fun _ => Fin.zero_le _
  have hK := hp.isCompact_preimage (K := univ) (isCompact_univ_iff.2 (inferInstanceAs
    (CompactSpace point)))
  rw [preimage_univ] at hK
  have hsub : ∀ t : ℝ, planePoint (1 / 2) t ∈ C.region (fun _ => 0) fun _ => 1 := by
    intro t
    refine mem_iInter.2 fun i => ?_
    rw [hC]
    change (stripLevels i 0 < planeCoord 0 _ ∨ planeCoord 0 _ = stripLevels i 0) ∧
      (planeCoord 0 _ < stripLevels i 1 ∨ planeCoord 0 _ = stripLevels i 1)
    rw [planeCoord_planePoint_zero]
    fin_cases i
    · change (((0 : ℕ) : ℝ) < 1 / 2 ∨ _) ∧ ((1 / 2 : ℝ) < ((1 : ℕ) : ℝ) ∨ _)
      exact ⟨Or.inl (by norm_num), Or.inl (by norm_num)⟩
    · exact ⟨Or.inr rfl, Or.inr rfl⟩
  have himg := hK.image ((continuous_planeCoord 1).comp continuous_subtype_val)
  refine noncompact_univ ℝ ((congrArg IsCompact ?_).mp himg)
  exact eq_univ_of_forall fun t => ⟨⟨_, hsub t⟩, trivial, planeCoord_planePoint_one _ t⟩

/-- The shear of the plane by `l` times a bump supported on `x > 1`. -/
def shearHom (l : ℝ) : planeMan ⟶ planeMan :=
  (⟨fun z => planePoint (planeCoord 0 z) (planeCoord 1 z - l * expNegInvGlue (planeCoord 0 z - 1)),
    contMDiff_planePoint_comp (contMDiff_planeCoord 0) ((contMDiff_planeCoord 1).sub
      ((((contDiff_const (c := l)).mul expNegInvGlue.contDiff).comp
        (contDiff_id.sub contDiff_const)).contMDiff.comp (contMDiff_planeCoord 0)))⟩ :
    C^∞⟮𝓡 2, planeMan; 𝓡 2, planeMan⟯)

/-- The shears of opposite factors are inverse. -/
theorem shearHom_comp_neg (l : ℝ) : shearHom l ≫ shearHom (-l) = 𝟙 planeMan := by
  refine ContMDiffMap.ext fun z => ?_
  change planePoint (planeCoord 0 (shearHom l z)) (planeCoord 1 (shearHom l z) -
    -l * expNegInvGlue (planeCoord 0 (shearHom l z) - 1)) = z
  rw [show planeCoord 0 (shearHom l z) = planeCoord 0 z from planeCoord_planePoint_zero _ _,
    show planeCoord 1 (shearHom l z) = planeCoord 1 z - l * expNegInvGlue (planeCoord 0 z - 1) from
      planeCoord_planePoint_one _ _, neg_mul, sub_neg_eq_add, sub_add_cancel]
  exact planePoint_planeCoord z

/-- A shear, as a morphism of the plane over the point. -/
def shear (l : ℝ) : planePointFamily ⟶ planePointFamily where
  total := shearHom l
  base := 𝟙 point
  isFiberwiseOpenEmbedding := isFiberwiseOpenEmbedding_of_openEmbedding
    (isTerminalPoint.hom_ext _ _)
    (haveI : IsIso (C := manSite.C) (shearHom l) :=
      ⟨shearHom (-l), shearHom_comp_neg l, by
        have e := shearHom_comp_neg (-l)
        rw [neg_neg] at e
        exact e⟩
    isOpenEmbedding_of_isIso (S := manSite) (shearHom l))

/-- A shear fixes the vertical axis and moves the horizontal one to the graph of its bump. -/
theorem comap_shear_coordCut (l : ℝ) :
    Cut.comap (shear l) (coordCut 0 0) = coordCut 0 0 ∧
      ∀ z : planeMan, z ∈ (Cut.comap (shear l) (coordCut 1 0)).leSet ↔
        planeCoord 1 z ≤ l * expNegInvGlue (planeCoord 0 z - 1) := by
  constructor
  · refine Cut.ext (Set.ext fun z : planeMan => ?_) (Set.ext fun z : planeMan => ?_)
      (Set.ext fun z : planeMan => ?_)
    · exact iff_of_eq (congrArg (· < (0 : ℝ)) (planeCoord_planePoint_zero _ _))
    · exact iff_of_eq (congrArg (· = (0 : ℝ)) (planeCoord_planePoint_zero _ _))
    · exact iff_of_eq (congrArg ((0 : ℝ) < ·) (planeCoord_planePoint_zero _ _))
  · intro z
    change planeCoord 1 (shearHom l z) < 0 ∨ planeCoord 1 (shearHom l z) = 0 ↔ _
    rw [show planeCoord 1 (shearHom l z) = planeCoord 1 z - l * expNegInvGlue (planeCoord 0 z - 1)
      from planeCoord_planePoint_one _ _, ← le_iff_lt_or_eq, sub_nonpos]

/-- The sheared cuts rise with the factor of the shear. -/
theorem comap_shear_mono (i : Fin 2) {a b : ℝ} (hab : a ≤ b) :
    Cut.comap (shear a) (coordCut i 0) ≤ Cut.comap (shear b) (coordCut i 0) := by
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, fun z hz => ?_⟩
  · rw [(comap_shear_coordCut a).1, (comap_shear_coordCut b).1]
  · exact ((comap_shear_coordCut b).2 z).2 ((((comap_shear_coordCut a).2 z).1 hz).trans
      (mul_le_mul_of_nonneg_right hab (expNegInvGlue.nonneg _)))

/-- Globularity asks for agreement near the middles only: the horizontal axis and a graph over it
that leaves it at `x = 1` are two cuts of direction `1` beside the vertical axis in direction `0`;
they agree for `x < 1`, so the grid is globular, and differ at `x = 2`. -/
theorem exists_isGlobular_differ_away :
    ∃ C : planePointFamily.CutGrid fun _ => ⦋1⦌,
      C.IsGlobular ∧ C.tuple 1 0 ≠ C.tuple 1 (Fin.last _) := by
  let T : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o planePointFamily.Cut) := fun i =>
    ⟨fun l => Cut.comap (shear ((l : ℕ) : ℝ)) (coordCut i 0),
      fun _ _ hab => comap_shear_mono i (Nat.cast_le.2 hab)⟩
  refine ⟨⟨T, fun s j => ?_⟩, fun i j => ⟨{z : planeMan | planeCoord 0 z < 1},
    (isOpen_Iio.preimage (continuous_planeCoord 0)), ?_, fun k hk l => ?_⟩, fun h => ?_⟩
  · obtain ⟨h, hh, hi⟩ := (CutGrid.comap (shear ((j 1 : ℕ) : ℝ))
      (boxGrid (fun _ => ⦋0⦌) fun _ => ⟨fun _ => 0, fun _ _ _ => le_rfl⟩)).transversal s fun _ => 0
    refine ⟨h, hh, fun i => ?_⟩
    have e : Cut.comap (shear ((j 1 : ℕ) : ℝ)) (coordCut i 0) = T i (j i) := by
      obtain ⟨i, hi⟩ := i
      fin_cases i
      · exact (comap_shear_coordCut _).1.trans (comap_shear_coordCut _).1.symm
      · rfl
    rw [← e]
    exact hi i
  · intro z hz
    fin_cases i
    · have h0 : z ∈ (Cut.comap (shear ((j : ℕ) : ℝ)) (coordCut 0 0)).eq := hz.1
      rw [(comap_shear_coordCut _).1] at h0
      exact (show planeCoord 0 z = 0 from h0).trans_lt one_pos
    · have h0 := (mem_iInter₂.1 hz.2 0 (by decide)).2
      change z ∈ (Cut.comap (shear _) (coordCut 0 0)).leSet at h0
      rw [(comap_shear_coordCut _).1] at h0
      rcases h0 with h0 | h0
      · exact (show planeCoord 0 z < 0 from h0).trans one_pos
      · exact (show planeCoord 0 z = 0 from h0).trans_lt one_pos
  · obtain rfl : k = 1 := by
      fin_cases k
      · exact absurd hk (Fin.not_lt_zero i)
      · rfl
    have e : ∀ z : planeMan, planeCoord 0 z < 1 → planeCoord 1 (shearHom ((l : ℕ) : ℝ) z) =
        planeCoord 1 (shearHom (((0 : Fin 2) : ℕ) : ℝ) z) := fun z hz => by
      refine (planeCoord_planePoint_one _ _).trans (Eq.trans ?_ (planeCoord_planePoint_one _ _).symm)
      rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.2 hz.le), mul_zero, mul_zero]
    exact ⟨Set.ext fun z => and_congr_left fun hz => iff_of_eq (congrArg (· < (0 : ℝ)) (e z hz)),
      Set.ext fun z => and_congr_left fun hz => iff_of_eq (congrArg (· = (0 : ℝ)) (e z hz)),
      Set.ext fun z => and_congr_left fun hz => iff_of_eq (congrArg ((0 : ℝ) < ·) (e z hz))⟩
  · have hp : planePoint 2 (expNegInvGlue 1) ∈ (T 1 (Fin.last _)).leSet := by
      refine ((comap_shear_coordCut _).2 _).2 ?_
      rw [planeCoord_planePoint_zero, planeCoord_planePoint_one]
      norm_num
    rw [show T 1 (Fin.last _) = T 1 0 from h.symm] at hp
    have hp' := ((comap_shear_coordCut _).2 _).1 hp
    rw [planeCoord_planePoint_one, planeCoord_planePoint_zero] at hp'
    have := expNegInvGlue.pos_of_pos one_pos
    norm_num at hp'
    linarith

/-- In a globular grid the cuts of an earlier direction may differ on a cut of a later one: in the
grid of two vertical lines and one horizontal line they differ at the point where they cross. -/
theorem exists_isGlobular_earlier_differ :
    ∃ (C : planePointFamily.CutGrid fun _ => ⦋1⦌) (x : planeMan), C.IsGlobular ∧
      x ∈ (C.tuple 1 0).eq ∧
      x ∈ (C.tuple 0 0).geSet ∩ (C.tuple 0 (Fin.last _)).leSet ∧
      x ∈ (C.tuple 0 (Fin.last _)).eq ∧ x ∉ (C.tuple 0 0).eq := by
  let c : Fin 2 → (Fin ((⦋1⦌ : SimplexCategory).len + 1) →o ℝ) := fun i =>
    if i = 0 then ⟨fun j => ((j : ℕ) : ℝ), fun _ _ h => Nat.cast_le.2 h⟩
    else ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  refine ⟨boxGrid (fun _ => ⦋1⦌) c, planePoint 1 0, (isGlobular_boxGrid_iff _ c).2 fun _ => rfl,
    planeCoord_planePoint_one 1 0, ⟨Or.inl ?_, Or.inr ?_⟩, ?_, fun h => ?_⟩
  · change ((0 : ℕ) : ℝ) < planeCoord 0 (planePoint 1 0)
    rw [planeCoord_planePoint_zero]
    norm_num
  · change planeCoord 0 (planePoint 1 0) = ((1 : ℕ) : ℝ)
    rw [planeCoord_planePoint_zero, Nat.cast_one]
  · change planeCoord 0 (planePoint 1 0) = ((1 : ℕ) : ℝ)
    rw [planeCoord_planePoint_zero, Nat.cast_one]
  · have h' : planeCoord 0 (planePoint 1 0) = ((0 : ℕ) : ℝ) := h
    rw [planeCoord_planePoint_zero, Nat.cast_zero] at h'
    exact one_ne_zero h'

/-! ### The plane over the line -/

/-- Example: a vertical line is a cut of the plane over the line; it meets each fibre once. -/
theorem exists_vertical_cut (a : ℝ) :
    ∃ C : planeLineFamily.Cut, C.eq = {z : planeMan | planeCoord 0 z = a} := by
  obtain ⟨h', hh', -, he, -⟩ := planeLineFamily.exists_isHeightFunction
    (h := fun z : planeMan => planeCoord 0 z - a) (contMDiff_planeCoord_sub 0 a)
    fun u x _ _ w => by
      obtain ⟨v, hv⟩ := exists_mfderiv_planeDiffeo_eq x (w • EuclideanSpace.single 0 1)
      refine ⟨v, (mfderiv_planeToLine_eq_zero_iff 1 x v).2 (by rw [hv]; simp), ?_⟩
      have e : @Eq ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) (fun z : planeMan => planeCoord 0 z - a) x v) w := by
        rw [mfderiv_eq_of_hasFDerivAt (contMDiff_planeCoord_sub 0 a)
          (hasFDerivAt_planeCoord_sub 0 a x) v, hv]
        simp
      exact e
  exact ⟨⟨h' ⁻¹' Iio 0, h' ⁻¹' {0}, h' ⁻¹' Ioi 0, h', hh', rfl, rfl, rfl⟩,
    he.trans (Set.ext fun z => sub_eq_zero)⟩

/-- A fibre of the plane over the line is the middle of no cut. -/
theorem not_exists_cut_eq_fiber (b : ℝ) :
    ¬ ∃ C : planeLineFamily.Cut, C.eq = {z : planeMan | planeCoord 1 z = b} := by
  rintro ⟨C, hC⟩
  obtain ⟨h, hh, -, he, -⟩ := C.exists_height
  have hmem : ∀ z : planeMan, planeCoord 1 z = b → h z = 0 := fun z hz => by
    have : z ∈ h ⁻¹' {0} := by rw [he, hC]; exact hz
    exact this
  obtain ⟨v, hv0, hv⟩ := hh.2.2 (linePoint b) (planePoint 0 b)
    ((planeToLine_eq_iff 1 _ _).2 (by rw [planeCoord_planePoint_one, lineCoord_linePoint]))
    (hmem _ (planeCoord_planePoint_one 0 b)) (1 : ℝ)
  let g : planeMan → ℝ := h
  have hg : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ g := hh.1
  have hd := hasFDerivAt_comp_planeDiffeo_symm hg (planePoint 0 b)
  have hv' : @Eq ℝ (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) g (planePoint 0 b) v) 1 := hv
  rw [mfderiv_eq_of_hasFDerivAt hg hd v] at hv'
  replace hv0 := (mfderiv_planeToLine_eq_zero_iff 1 (planePoint 0 b) v).1 hv0
  set y : EuclideanSpace ℝ (Fin 2) := mfderiv (𝓡 2) (𝓡 2) planeDiffeo (planePoint 0 b) v
  have ey : y = (EuclideanSpace.proj (𝕜 := ℝ) 0 y) •
      (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2)) := by
    ext i
    fin_cases i
    · simp
    · simpa using hv0
  rw [ey, map_smul, eq_zero_of_hasFDerivAt_of_forall_eq_zero hd fun s => hmem _ (by
    simp [planeCoord, planePoint]), smul_zero] at hv'
  exact zero_ne_one hv'

end

end CutTest

end StructuredSite

end Manifold
