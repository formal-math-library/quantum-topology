/-
The parts of the flat surface at the classes of the points of its pattern.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.FlatDiscSides
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.Pullback.FlatSides
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Places
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# Classes of points and the flat surface

Two discs through one place meet the edges at its carrier in points that are joined along the
surface.  So the discs at the points of one class of the pattern are a closed and open connected
part of the flat surface, and a class without a point on the boundary gives a part without one.

## Main definitions

* `NormalSurfaces.Knottedness.IsStageData.pointPiece`, `IsStageData.classPart`.

## Main results

* `NormalSurfaces.Knottedness.IsStageData.exists_linked_of_mem`: discs through one place.
* `NormalSurfaces.Knottedness.IsStageData.isPreconnected_classPart`.
* `NormalSurfaces.Knottedness.IsStageData.isClopen_classPart`.
* `NormalSurfaces.Knottedness.IsStageData.notMem_edgeSet_of_glued`.
-/

open Set Function Relation NormalSurface NormalSurfaces NormalSurfaces.Retriangulate Manifold3
open NormalSurfaces.Haken.Hierarchy LowDimensionalTopology.Tower TetrahedralGluing StateCircles

noncomputable section

namespace NormalSurfaces.Knottedness.IsStageData

open _root_.NormalSurfaces.Knottedness.Simplicial PatternedComplex

variable {n : ℕ} {d : ℕ × List (List ℕ)} {v : Fin n → Fin 4 → Fin (d.1 + 1)} (h : IsStageData v)
  {x : Fin n × Fin 10 → ℕ}
  (hx : IsLabelledNumbers v x)

/-- Steps along the surface go back. -/
theorem reflTransGen_surfaceStep_symm {p q : Point (h.edgePoints x)}
    (e : ReflTransGen (h.numbersPattern hx).SurfaceStep p q) :
    ReflTransGen (h.numbersPattern hx).SurfaceStep q p :=
  ReflTransGen.mono (r := swap (h.numbersPattern hx).SurfaceStep)
    (fun a b (e' : (h.numbersPattern hx).SurfaceStep b a) => e'.symm) _ _
    (reflTransGen_swap.2 e)

/-- The points of one curve are joined along the surface. -/
theorem reflTransGen_of_sameCurve {p q : Point (h.edgePoints x)}
    (e : (h.numbersPattern hx).SameCurve p q) :
    ReflTransGen (h.numbersPattern hx).SurfaceStep p q := by
  induction e with
  | rel a b e => exact .single (e.elim Or.inl fun e => Or.inr (Or.inl e))
  | refl => exact .refl
  | symm _ _ _ ih => exact h.reflTransGen_surfaceStep_symm hx ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The placed disc of a point. -/
def pointPiece (h : IsStageData v) (hx : IsLabelledNumbers v x) (p : Point (h.edgePoints x)) :
    Set (Fin (d.1 + 1) → ℝ) :=
  (fun y : stdSimplex ℝ (Fin 4) => placeMap v (h.dartCoord p.1).1 y) ''
    flatPiece x (h.dartCoord p.1).1 (h.pointDisc hx p).1 (h.pointDisc hx p).2

/-- The placed discs at the class of a point. -/
def classPart (h : IsStageData v) (hx : IsLabelledNumbers v x) (p₀ : Point (h.edgePoints x)) :
    Set (Fin (d.1 + 1) → ℝ) :=
  ⋃ p : {p // ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p}, h.pointPiece hx p.1

/-- A point is on its disc. -/
theorem pointPlace_mem_pointPiece (p : Point (h.edgePoints x)) :
    h.pointPlace p ∈ h.pointPiece hx p :=
  ⟨⟨h.pointSpot p, (h.pointSpot_mem p).1⟩,
    mem_flatPiece_iff.2 (h.discLevel_pointDisc hx p).2, rfl⟩

/-- A placed disc is convex. -/
theorem convex_pointPiece (p : Point (h.edgePoints x)) : Convex ℝ (h.pointPiece hx p) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
  rw [mem_flatPiece_iff] at hy hz
  refine ⟨⟨a • (y : Fin 4 → ℝ) + b • (z : Fin 4 → ℝ),
    convex_stdSimplex ℝ (Fin 4) y.2 z.2 ha hb hab⟩, mem_flatPiece_iff.2 ?_, ?_⟩
  · show discLevel x _ _ (a • (y : Fin 4 → ℝ) + b • (z : Fin 4 → ℝ)) = _
    simp only [discLevel_eq_sum] at hy hz ⊢
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hy, hz]
    linear_combination (((h.pointDisc hx p).2 : ℝ) + 1) * hab
  · show placeMap v _ (a • (y : Fin 4 → ℝ) + b • (z : Fin 4 → ℝ)) = _
    rw [map_add, map_smul, map_smul]

/-- A placed disc is closed. -/
theorem isClosed_pointPiece (p : Point (h.edgePoints x)) : IsClosed (h.pointPiece hx p) :=
  ((isClosed_flatPiece x _ _ _).isCompact.image ((placeMap v
    (h.dartCoord p.1).1).continuous_of_finiteDimensional.comp continuous_subtype_val)).isClosed

/-- The disc of a point is in the surface. -/
theorem pointPiece_subset_placedBand (p : Point (h.edgePoints x)) :
    h.pointPiece hx p ⊆ placedBand v x {0} := by
  rintro _ ⟨y, hy, rfl⟩
  exact mem_iUnion.2 ⟨_, y, ⟨_, _, (h.discLevel_pointDisc hx p).1,
    mem_singleton_iff.2 (sub_eq_zero.2 (mem_flatPiece_iff.1 hy))⟩, rfl⟩

include hx in
/-- A place on a disc has weight at labels of both of its sides. -/
theorem exists_ne_zero_of_mem_flatPiece {t : Fin n} {k : Fin 7} {j : ℕ}
    (hj : j < x (t, k.castLE (by norm_num))) {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ flatPiece x t k j) :
    ∃ a b, a ∈ separatedCorners k ∧ b ∉ separatedCorners k ∧ (y : Fin 4 → ℝ) a ≠ 0 ∧
      (y : Fin 4 → ℝ) b ≠ 0 := by
  rw [mem_flatPiece_iff, discLevel_eq_sum] at hy
  have hs := isLevelSplit_discWeight hx.numbers t k
  have hj' : (j : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast hj
  have hy0 : ∀ i, 0 ≤ (y : Fin 4 → ℝ) i := y.2.1
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  obtain ⟨b, hb, hb'⟩ : ∃ b, b ∉ separatedCorners k ∧ (y : Fin 4 → ℝ) b ≠ 0 := by
    by_contra! hno
    have : ∑ i, (y : Fin 4 → ℝ) i * discWeight x t k i ≤ 0 := Finset.sum_nonpos fun i _ => by
      by_cases hi : i ∈ separatedCorners k
      · exact mul_nonpos_of_nonneg_of_nonpos (hy0 i) (hs.nonpos i hi)
      · simp [hno i hi]
    linarith
  obtain ⟨a, ha, ha'⟩ : ∃ a, a ∈ separatedCorners k ∧ (y : Fin 4 → ℝ) a ≠ 0 := by
    by_contra! hno
    have : ∑ i, (y : Fin 4 → ℝ) i * ((x (t, k.castLE (by norm_num)) : ℝ) + 1) ≤
        ∑ i, (y : Fin 4 → ℝ) i * discWeight x t k i := Finset.sum_le_sum fun i _ => by
      by_cases hi : i ∈ separatedCorners k
      · simp [hno i hi]
      · exact mul_le_mul_of_nonneg_left (hs.le i hi) (hy0 i)
    rw [← Finset.sum_mul, coord_sum, one_mul] at this
    linarith
  exact ⟨a, b, ha, hb, ha', hb'⟩

variable (hT : h.simplicialComplex.IsTriangular) (hinj : Injective h.vertexLabel)
include hT hinj

/-- **Discs through one place meet the edges at it in points joined along the surface.** -/
theorem exists_linked_of_mem {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {p : Point (h.edgePoints x)} {u : Fin n}
    {k' : Fin 7} {j' : ℕ} {y' : stdSimplex ℝ (Fin 4)} (hj' : j' < x (u, k'.castLE (by norm_num)))
    (hy' : y' ∈ flatPiece x u k' j') (hz : placeMap v u y' ∈ h.pointPiece hx p) :
    ∃ w w', (h.numbersPattern hx).SameCurve p w ∧ h.Linked hx w w' ∧
      (h.dartCoord w'.1).1 = u ∧ h.pointDisc hx w' = (k', j') := by
  obtain ⟨y, hy, hyz⟩ := hz
  dsimp only at hyz
  set t := (h.dartCoord p.1).1
  have hj := (h.discLevel_pointDisc hx p).1
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := exists_ne_zero_of_mem_flatPiece hx hj hy
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  obtain ⟨e₀, hd⟩ : ∃ e₀ : Fin h.simplicialComplex.size,
      h.dartCoord e₀ = (t, (a, TruncatedTetrahedron.otherIndex a b)) :=
    ⟨(edgeDartEquiv n).symm _, Equiv.apply_symm_apply _ _⟩
  have hfar : far (a, TruncatedTetrahedron.otherIndex a b) = b := ends_otherIndex a b hab
  obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx e₀ (k := (h.pointDisc hx p).1)
    (j := (h.pointDisc hx p).2) (by rw [hd]; exact hj)
    (by rw [hd]; simp only [hfar]; exact iff_of_true ha hb)
  have hwt : (h.dartCoord (⟨e₀, i⟩ : Point (h.edgePoints x)).1).1 = t := by simp only [hd]
  obtain ⟨a', ha'', -⟩ := exists_label_of_ne_zero hx.label_injective hyz ha'
  obtain ⟨b', hb'', -⟩ := exists_label_of_ne_zero hx.label_injective hyz hb'
  obtain ⟨w', hl, hu, hwa, hwb⟩ := h.exists_linked hx hT hinj (⟨e₀, i⟩ : Point (h.edgePoints x))
    (u := u) ⟨a', by simp only [hd]; exact ha''⟩ ⟨b', by simp only [hd, hfar]; exact hb''⟩
  refine ⟨⟨e₀, i⟩, w', (h.sameCurve_numbersPattern_iff hx _ _).2 ⟨hwt.symm, hi.symm⟩, hl, hu, ?_⟩
  -- the disc through the place meets the edge at the same point
  have hplace : h.pointPlace w' = h.pointPlace (⟨e₀, i⟩ : Point (h.edgePoints x)) :=
    (Linked.spec h hx hs hl).2.2.2.1
  refine h.pointDisc_eq hx (by rw [hu]; exact hj') ?_
  have hlev := (h.discLevel_pointDisc hx (⟨e₀, i⟩ : Point (h.edgePoints x))).2
  rw [hi, hwt] at hlev
  have habs := abs_offset_eq hx (u := ⟨h.pointSpot w', (h.pointSpot_mem w').1⟩)
    (u' := ⟨h.pointSpot (⟨e₀, i⟩ : Point (h.edgePoints x)), (h.pointSpot_mem _).1⟩) hyz.symm
    (V := v) (show placeMap v u (h.pointSpot w') = placeMap v t (h.pointSpot ⟨e₀, i⟩) by
      rw [← hu, ← hwt]; exact hplace)
    hj' hj (sub_eq_zero.2 (mem_flatPiece_iff.1 hy')) (sub_eq_zero.2 (mem_flatPiece_iff.1 hy))
  replace habs : |discLevel x u k' (h.pointSpot w') - ((j' : ℝ) + 1)| =
      |discLevel x t (h.pointDisc hx p).1 (h.pointSpot (⟨e₀, i⟩ : Point (h.edgePoints x))) -
        (((h.pointDisc hx p).2 : ℝ) + 1)| := habs
  rw [hlev, sub_self, abs_zero, abs_eq_zero, sub_eq_zero] at habs
  rw [hu]
  exact habs

/-- Points whose discs meet are joined along the surface. -/
theorem reflTransGen_of_mem_pointPiece {p q : Point (h.edgePoints x)} {z : Fin (d.1 + 1) → ℝ}
    (hp : z ∈ h.pointPiece hx p) (hq : z ∈ h.pointPiece hx q)
    {s : Point (h.edgePoints x) → Bool} (hs : (h.numbersPattern hx).IsCoorientation s) :
    ReflTransGen (h.numbersPattern hx).SurfaceStep p q := by
  obtain ⟨y', hy', rfl⟩ := hq
  obtain ⟨w, w', h₁, h₂, h₃, h₄⟩ :=
    h.exists_linked_of_mem hx hT hinj hs (h.discLevel_pointDisc hx q).1 hy' hp
  exact ((h.reflTransGen_of_sameCurve hx h₁).trans (Linked.spec h hx hs h₂).1).trans
    (h.reflTransGen_of_sameCurve hx ((h.sameCurve_numbersPattern_iff hx _ _).2 ⟨h₃, h₄⟩))

omit hT hinj in
/-- The discs at a class are closed. -/
theorem isClosed_classPart (p₀ : Point (h.edgePoints x)) : IsClosed (h.classPart hx p₀) :=
  isClosed_iUnion_of_finite fun p => h.isClosed_pointPiece hx p.1

omit hT hinj in
/-- The discs at a class are in the surface. -/
theorem classPart_subset_placedBand (p₀ : Point (h.edgePoints x)) :
    h.classPart hx p₀ ⊆ placedBand v x {0} :=
  iUnion_subset fun p => h.pointPiece_subset_placedBand hx p.1

omit hT hinj in
/-- A disc of a class is in its part. -/
theorem pointPiece_subset_classPart {p₀ p : Point (h.edgePoints x)}
    (hp : ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p) :
    h.pointPiece hx p ⊆ h.classPart hx p₀ :=
  subset_iUnion (fun p : {p // ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p} =>
    h.pointPiece hx p.1) ⟨p, hp⟩

omit hT hinj in
/-- **The discs at a class are connected.** -/
theorem isPreconnected_classPart {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) (p₀ : Point (h.edgePoints x)) :
    IsPreconnected (h.classPart hx p₀) := by
  have key : ∀ p, ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ p → ∃ C, IsPreconnected C ∧
      C ⊆ h.classPart hx p₀ ∧ h.pointPlace p₀ ∈ C ∧ h.pointPiece hx p ⊆ C := by
    intro p hp
    induction hp with
    | refl => exact ⟨_, (h.convex_pointPiece hx p₀).isPreconnected,
        h.pointPiece_subset_classPart hx .refl, h.pointPlace_mem_pointPiece hx p₀, subset_rfl⟩
    | @tail a b hab hstep ih =>
      obtain ⟨C, hC, hCs, hC0, hCa⟩ := ih
      -- a place on both discs
      obtain ⟨z, hza, hzb⟩ : (h.pointPiece hx a ∩ h.pointPiece hx b).Nonempty := by
        rcases hstep with rfl | rfl | rfl
        · refine ⟨h.pointPlace a, h.pointPlace_mem_pointPiece hx a, ?_⟩
          rw [pointPiece, (h.pointDisc_arc hx a).1, (h.pointDisc_arc hx a).2]
          exact h.pointPlace_mem_pointPiece hx a
        · refine ⟨h.pointPlace a, h.pointPlace_mem_pointPiece hx a, ?_⟩
          rw [← (h.sidePlace_flipPoint hx hs a true).2]
          exact h.pointPlace_mem_pointPiece hx _
        · refine ⟨h.pointPlace a, h.pointPlace_mem_pointPiece hx a, ?_⟩
          by_cases hk : h.simplicialComplex.kind a.1 = .glued
          · rw [← (h.sidePlace_gluePoint hx hs hk true).2]
            exact h.pointPlace_mem_pointPiece hx _
          · rw [(h.numbersPattern hx).gluePoint_eq_self hk]
            exact h.pointPlace_mem_pointPiece hx a
      exact ⟨C ∪ h.pointPiece hx b, hC.union z (hCa hza) hzb
        (h.convex_pointPiece hx b).isPreconnected,
        union_subset hCs (h.pointPiece_subset_classPart hx (hab.tail hstep)), Or.inl hC0,
        subset_union_right⟩
  refine isPreconnected_of_forall (h.pointPlace p₀) fun z hz => ?_
  obtain ⟨⟨p, hp⟩, hzp⟩ := mem_iUnion.1 hz
  obtain ⟨C, hC, hCs, hC0, hCp⟩ := key p hp
  exact ⟨C, hCs, hC0, hCp hzp, hC⟩

/-- **The discs at a class are open in the surface.** -/
theorem isClopen_classPart {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) (p₀ : Point (h.edgePoints x)) :
    IsClopen (Subtype.val ⁻¹' h.classPart hx p₀ : Set (placedBand v x {0})) := by
  refine ⟨(h.isClosed_classPart hx p₀).preimage continuous_subtype_val, ?_⟩
  -- the other discs are the rest
  have e : (Subtype.val ⁻¹' h.classPart hx p₀ : Set (placedBand v x {0})) =
      (Subtype.val ⁻¹' ⋃ q : {q // ¬ ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ q},
        h.pointPiece hx q.1)ᶜ := by
    ext ⟨z, hz⟩
    simp only [classPart, mem_preimage, mem_compl_iff, mem_iUnion]
    refine ⟨fun ⟨⟨p, hp⟩, hzp⟩ ⟨⟨q, hq⟩, hzq⟩ =>
      hq (hp.trans (h.reflTransGen_of_mem_pointPiece hx hT hinj hzp hzq hs)), fun hno => ?_⟩
    obtain ⟨u, y, ⟨k, j, hj, hy⟩, rfl⟩ := mem_iUnion.1 hz
    replace hy := mem_flatPiece_iff.2 (sub_eq_zero.1 (mem_singleton_iff.1 hy))
    obtain ⟨a, b, ha, hb, -, -⟩ := exists_ne_zero_of_mem_flatPiece hx hj hy
    obtain ⟨e₀, hd⟩ : ∃ e₀ : Fin h.simplicialComplex.size,
        h.dartCoord e₀ = (u, (a, TruncatedTetrahedron.otherIndex a b)) :=
      ⟨(edgeDartEquiv n).symm _, Equiv.apply_symm_apply _ _⟩
    have hfar : far (a, TruncatedTetrahedron.otherIndex a b) = b :=
      ends_otherIndex a b fun e => hb (e ▸ ha)
    obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx e₀ (k := k) (j := j) (by rw [hd]; exact hj)
      (by rw [hd]; simp only [hfar]; exact iff_of_true ha hb)
    have hmem : placeMap v u y ∈ h.pointPiece hx (⟨e₀, i⟩ : Point (h.edgePoints x)) := by
      simp only [pointPiece, hi, hd]
      exact ⟨y, hy, rfl⟩
    by_contra hcon
    exact hno ⟨⟨⟨e₀, i⟩, fun hr => hcon ⟨⟨_, hr⟩, hmem⟩⟩, hmem⟩
  have hC : IsClosed (⋃ q : {q : Point (h.edgePoints x) //
      ¬ ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ q}, h.pointPiece hx q.1) :=
    isClosed_iUnion_of_finite fun q => h.isClosed_pointPiece hx q.1
  exact e ▸ (hC.preimage continuous_subtype_val).isOpen_compl

/-- **A class without points on the boundary gives a part without boundary**, when a point of the
boundary lies in a face of one tetrahedron alone. -/
theorem notMem_edgeSet_of_glued {s : Point (h.edgePoints x) → Bool}
    (hs : (h.numbersPattern hx).IsCoorientation s) {E : Set (Fin (d.1 + 1) → ℝ)}
    (hlone : ∀ z ∈ E, ∃ (u : Fin n) (y : stdSimplex ℝ (Fin 4)) (e : Fin 4),
      placeMap v u y = z ∧ (y : Fin 4 → ℝ) e = 0 ∧ ∀ q, ¬ Stage.Matched v (u, e) q)
    {p₀ : Point (h.edgePoints x)}
    (hcl : ∀ q, ReflTransGen (h.numbersPattern hx).SurfaceStep p₀ q →
      h.simplicialComplex.kind q.1 = .glued)
    {z : Fin (d.1 + 1) → ℝ} (hz : z ∈ h.classPart hx p₀) : z ∉ E := fun hzE => by
  obtain ⟨⟨p, hp⟩, hzp⟩ := mem_iUnion.1 hz
  obtain ⟨u, y, e, rfl, hye, hno⟩ := hlone z hzE
  obtain ⟨t, y₀, hy₀, hyy⟩ := mem_iUnion.1 (h.pointPiece_subset_placedBand hx p hzp)
  obtain ⟨k, j, hj, hy⟩ := (hx.mem_flatBand_iff (by simp) (by simp) hyy).2 hy₀
  replace hy := mem_flatPiece_iff.2 (sub_eq_zero.1 (mem_singleton_iff.1 hy))
  obtain ⟨w, w', h₁, h₂, h₃, h₄⟩ := h.exists_linked_of_mem hx hT hinj hs hj hy hzp
  obtain ⟨a, b, ha, hb, ha', hb'⟩ := exists_ne_zero_of_mem_flatPiece hx hj hy
  obtain ⟨z', hz', hends⟩ := exists_dart_of_edge a b e (fun e' => hb (e' ▸ ha))
    (fun e' => ha' (e' ▸ hye)) (fun e' => hb' (e' ▸ hye))
  obtain ⟨e₀, hd⟩ : ∃ e₀ : Fin h.simplicialComplex.size, h.dartCoord e₀ = (u, z') :=
    ⟨(edgeDartEquiv n).symm _, Equiv.apply_symm_apply _ _⟩
  obtain ⟨i, hi⟩ := h.exists_pointDisc_eq hx e₀ (k := k) (j := j) (by rw [hd]; exact hj) (by
    rw [hd]
    rcases hends with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩ <;> simp only [e₁, e₂]
    · exact iff_of_true ha hb
    · exact iff_of_false hb (not_not.2 ha))
  have hlake := hcl ⟨e₀, i⟩ (((hp.trans (h.reflTransGen_of_sameCurve hx h₁)).trans
    (Linked.spec h hx hs h₂).1).trans (h.reflTransGen_of_sameCurve hx
      ((h.sameCurve_numbersPattern_iff hx _ _).2 ⟨h₃.trans (by rw [hd]), h₄.trans hi.symm⟩)))
  obtain ⟨q, hq⟩ := exists_matched_of_kind h (d := edgeDartEquiv n e₀) hlake
  have hd' : edgeDartEquiv n e₀ = (u, z') := hd
  rw [hd'] at hq
  exact hno q (hz' ▸ hq)

end NormalSurfaces.Knottedness.IsStageData
