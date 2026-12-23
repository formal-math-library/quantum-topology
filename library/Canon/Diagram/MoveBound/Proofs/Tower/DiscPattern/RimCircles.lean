/-
The rim of one side of a cut.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.Producer
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SegmentCircles
import Canon.Diagram.MoveBound.Proofs.Tower.DiscPattern.SideChoice
import Canon.Diagram.MoveBound.Proofs.Tower.Waldhausen.ClassNumbers
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.SideChoice

/-!
# The rim of a side

The closed new lakes on one side of a surface meet the old lakes in the sides of their arcs in the
old lakes.  At one place of an edge there is one point of the surface on a lake with each
direction of the edge, as the tetrahedra at an edge are joined through faces, so each of these
segments is followed by one other and the rim is finitely many disjoint circles.  Inner points
near a point of the rim in the old lake are off the closed side, and a lake without its rim is
dense in it.

## Main results

* `LowDimensionalTopology.Tower.exists_rim_circles`.

This file contains auxiliary lemmas only.
-/

open Set Filter Function Topology Canon Manifold3
open NormalSurface NormalSurfaces NormalSurfaces.Retriangulate NormalSurfaces.Knottedness
open NormalSurfaces.Haken NormalSurfaces.Knottedness.PatternedComplex
open NormalSurfaces.Knottedness.Simplicial (far apex)

noncomputable section

namespace LowDimensionalTopology.Tower

/-- An edge of a face is run in one direction or the other. -/
theorem exists_dart_of_face : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ z : Simplicial.EdgeDart, apex z = c ∧ (z.1 = a ∧ far z = b ∨ z.1 = b ∧ far z = a) := by
  decide +kernel

variable {n N : ℕ} {V : Fin n → Fin 4 → Fin N} {h : IsStageData V}
  {P : h.simplicialComplex.Pattern} {x : Fin n × Fin 10 → ℕ}

/-- The darts of one face are of one kind. -/
theorem kind_eq_of_face {d d' : Fin h.simplicialComplex.size}
    (ht : (dartEquiv h d).1 = (dartEquiv h d').1)
    (ha : apex (dartEquiv h d).2 = apex (dartEquiv h d').2) :
    h.simplicialComplex.kind d = h.simplicialComplex.kind d' := by
  show Simplicial.kindOf V (dartEquiv h d) = Simplicial.kindOf V (dartEquiv h d')
  rw [Simplicial.kindOf, Simplicial.kindOf, ht, ha]

/-- An old dart of a lake of the cut complex begins in a lake. -/
theorem kind_origin_of_lake {u : P.CutDart} (hu : ∀ p, u ≠ .beside p)
    (hk : P.cutKind u = .lake) : h.simplicialComplex.kind (P.origin u) = .lake := by
  rcases u with y | p | p
  exacts [hk, hk, absurd rfl (hu p)]

/-- The head of a side of an arc in an old lake. -/
theorem cutPos_along (p : Point P.count) : cutPos x P (cutEquiv P (.along p)) =
    placeMap V (dartEquiv h p.1).1 (dartPoint x p.1 (4 * p.2.1 + 3)) := by
  rw [cutPos, Equiv.symm_apply_apply]
  rfl

/-- The tail of a side of an arc in a new lake. -/
theorem cutPos_beside (p : Point P.count) : cutPos x P (cutEquiv P (.beside p)) =
    placeMap V (dartEquiv h (P.arc p).1).1 (dartPoint x (P.arc p).1 (4 * (P.arc p).2.1 + 5)) := by
  rw [cutPos, Equiv.symm_apply_apply]
  rfl

/-- The place of a point of a dart in the space depends on the labels of the dart. -/
theorem placeMap_dartPoint_congr {d d' : Fin h.simplicialComplex.size} (m : ℕ)
    (ha : V (dartEquiv h d).1 (dartEquiv h d).2.1 = V (dartEquiv h d').1 (dartEquiv h d').2.1)
    (hb : V (dartEquiv h d).1 (far (dartEquiv h d).2) =
      V (dartEquiv h d').1 (far (dartEquiv h d').2))
    (hg : dartGaps x d = dartGaps x d') :
    placeMap V (dartEquiv h d).1 (dartPoint x d m) =
      placeMap V (dartEquiv h d').1 (dartPoint x d' m) := by
  rw [dartPoint, dartPoint, placeMap_edgePoint, placeMap_edgePoint, ha, hb, hg]

variable (hC : CarriesPattern x P)
include hC

/-- An arc joins two edges. -/
theorem fst_arc_ne (p : Point P.count) : (P.arc p).1 ≠ p.1 := by
  obtain ⟨hx, rfl⟩ : ∃ hx, P = h.numbersPattern hx := ⟨hC.1, hC.eq_numbersPattern⟩
  exact (isArcSystem_triangleArc h.next_next_next_simplicialComplex (h.edgePoints_eq x)
    h.next_simplicialComplex_ne).dart_ne p

/-- An inner point of a side of an arc is inside the face of the arc. -/
theorem combination_spec (p : Point P.count) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    let y := (1 - r) • cutBary x (.along p : P.CutDart) + r • cutBary x (.beside p : P.CutDart)
    y ∈ cutBody (fullCuts (cutCell x (.along p : P.CutDart)).2) ∧
      y (apex (dartEquiv h p.1).2) = 0 ∧ ∀ c, c ≠ apex (dartEquiv h p.1).2 → 0 < y c := by
  intro y
  have h₁ := cutBary_mem_cell hC.1 hC.2.1 hC.2.2 (.along p : P.CutDart)
  have h₂ := cutBary_mem_cell hC.1 hC.2.1 hC.2.2 (.beside p : P.CutDart)
  rw [show cutCell x (.beside p : P.CutDart) = cutCell x (.along p : P.CutDart) from
    cutCell_flip hC.1 hC.2.1 hC.2.2 (.along p : P.CutDart)] at h₂
  refine ⟨⟨sumOne_line_mem _ h₁.1 _ h₂.1 r, fun i => ?_⟩, ?_⟩
  · rw [isAffineForm_cutForm]
    exact add_nonneg (mul_nonneg (by linarith) (h₁.2 i)) (mul_nonneg hr₀.le (h₂.2 i))
  set z := (dartEquiv h p.1).2
  set z' := (dartEquiv h (P.arc p).1).2
  obtain ⟨ht, ha⟩ := eq_of_sameRegion_simplicial (P.sameRegion_arc p)
  have hz : z' ≠ z := fun e =>
    fst_arc_ne hC p ((dartEquiv h).injective (Prod.ext ht e))
  have hs : ∀ (d : Fin h.simplicialComplex.size) (m : ℕ), 0 < m → m < 4 * dartGaps x d →
      ∀ c, 0 ≤ dartPoint x d m c ∧
        (c = (dartEquiv h d).2.1 ∨ c = far (dartEquiv h d).2 → 0 < dartPoint x d m c) ∧
        (c ≠ (dartEquiv h d).2.1 → c ≠ far (dartEquiv h d).2 → dartPoint x d m c = 0) := by
    intro d m hm₀ hm₁ c
    have hN : (0 : ℝ) < dartGaps x d := Nat.cast_pos.2 (dartGaps_pos d)
    have h0 : (0 : ℝ) < m / (4 * dartGaps x d) := by positivity
    have h1 : (m : ℝ) / (4 * dartGaps x d) < 1 :=
      (div_lt_one (by positivity)).2 (by exact_mod_cast hm₁)
    have hne := (Simplicial.ends_ne (dartEquiv h d).2).1
    by_cases e₁ : c = (dartEquiv h d).2.1
    · subst e₁
      simp [dartPoint, edgePoint, hne]
      exact ⟨h1.le, h1⟩
    · by_cases e₂ : c = far (dartEquiv h d).2
      · subst e₂
        simp [dartPoint, edgePoint, hne.symm]
        exact ⟨h0.le, h0⟩
      · simp [dartPoint, edgePoint, e₁, e₂]
  have b₁ : 4 * p.2.1 + 3 < 4 * dartGaps x p.1 := by
    have := p.2.2; have := hC.2.1 p.1; omega
  have b₂ : 4 * (P.arc p).2.1 + 5 < 4 * dartGaps x (P.arc p).1 := by
    have := (P.arc p).2.2; have := hC.2.1 (P.arc p).1; omega
  have hy : ∀ c, y c = (1 - r) * dartPoint x p.1 (4 * p.2.1 + 3) c +
      r * dartPoint x (P.arc p).1 (4 * (P.arc p).2.1 + 5) c := fun c => rfl
  refine ⟨?_, fun c hc => ?_⟩
  · rw [hy, (hs _ _ (by omega) b₁ _).2.2 (Simplicial.ends_ne _).2.1.symm
      (Simplicial.ends_ne _).2.2.symm, (hs _ _ (by omega) b₂ _).2.2
      (fun e => (Simplicial.ends_ne z').2.1 (e.symm.trans ha.symm))
      (fun e => (Simplicial.ends_ne z').2.2 (e.symm.trans ha.symm))]
    ring
  · rw [hy]
    have n₁ := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - r) (hs p.1 _ (by omega) b₁ c).1
    have n₂ := mul_nonneg hr₀.le (hs (P.arc p).1 _ (by omega) b₂ c).1
    rcases ends_of_apex_eq z z' ha hz c hc with e | e | e | e
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith) ((hs _ _ (by omega) b₁ c).2.1 (.inl e))) n₂
    · exact add_pos_of_pos_of_nonneg
        (mul_pos (by linarith) ((hs _ _ (by omega) b₁ c).2.1 (.inr e))) n₂
    · exact add_pos_of_nonneg_of_pos n₁ (mul_pos hr₀ ((hs _ _ (by omega) b₂ c).2.1 (.inl e)))
    · exact add_pos_of_nonneg_of_pos n₁ (mul_pos hr₀ ((hs _ _ (by omega) b₂ c).2.1 (.inr e)))

omit hC in
/-- An inner point of a side is a combination of its ends. -/
theorem exists_combination_of_mem_openEdge {p : Point P.count} {z : Fin N → ℝ}
    (hz : z ∈ openEdge (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p))) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ z = placeMap V (dartEquiv h p.1).1
      ((1 - r) • cutBary x (.along p : P.CutDart) + r • cutBary x (.beside p : P.CutDart)) := by
  rw [openEdge, cut_flip, openSegment_symm, openSegment_eq_image] at hz
  obtain ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ := hz
  refine ⟨r, hr₀, hr₁, ?_⟩
  have ht := (eq_of_sameRegion_simplicial (P.sameRegion_arc p)).1
  show (1 - r) • cutPos x P (cutEquiv P (.along p)) +
    r • cutPos x P (cutEquiv P (.beside p)) = _
  rw [cutPos_along, cutPos_beside, ht, map_add, map_smul, map_smul]
  rfl

/-- An inner point of a side of an arc in an old lake is in one cell alone. -/
theorem cutCell_eq_of_combination {p : Point P.count}
    (hp : h.simplicialComplex.kind p.1 = .lake) {K : Σ t, Position x t} {r : ℝ} (hr₀ : 0 < r)
    (hr₁ : r < 1) {y' : Fin 4 → ℝ} (hy' : y' ∈ cutBody (fullCuts K.2))
    (he : placeMap V K.1 y' = placeMap V (dartEquiv h p.1).1
      ((1 - r) • cutBary x (.along p : P.CutDart) + r • cutBary x (.beside p : P.CutDart))) :
    cutCell x (.along p : P.CutDart) = K := by
  obtain ⟨t, pp⟩ := K
  obtain ⟨hy, h0, hpos⟩ := combination_spec hC p hr₀ hr₁
  by_cases ht : t = (dartEquiv h p.1).1
  · subst ht
    obtain rfl := placeMap_injective hC.1.label_injective _ he
    exact congrArg (Sigma.mk _) (position_unique hy hy')
  · obtain ⟨a', hm, -, -⟩ := exists_matched_face hC.1 ht he.symm h0 hpos
    exact absurd (kind_of_matched hm) (by rw [hp]; decide)

/-- **A side of an arc in an old lake meets no other.** -/
theorem eq_of_openEdge_meet {p q : Point P.count} (hp : h.simplicialComplex.kind p.1 = .lake)
    (hne : (openEdge (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p)) ∩
      segment ℝ (cutPos x P (cutEquiv P (.beside q)))
        (cutPos x P (cutEquiv P (.along q)))).Nonempty) : p = q := by
  have H := isCornerDarts_cut hC.1 hC.2.1 hC.2.2
  have hQ := isPlaced_cutPos hC.1 hC.2.1 hC.2.2
  obtain ⟨z, hz, hzq⟩ := hne
  replace hzq : z ∈ segment ℝ (cutPos x P (cutEquiv P (.beside q)))
      (cutPos x P ((h.simplicialComplex.cut P).flip (cutEquiv P (.beside q)))) := by
    rw [cut_flip]; exact hzq
  have hzf := hQ.segment_subset_facet (Equiv.Perm.SameCycle.refl _ _) hzq
  have hcell : (h.simplicialComplex.cut P).cellSetoid (cutEquiv P (.beside p))
      (cutEquiv P (.beside q)) := by
    have hb : z ∈ cellBody (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside q)) :=
      facet_subset_cellBody (Setoid.refl' _ _) hzf
    have hB := H.cellBody_eq (cutEquiv P (.beside q))
    obtain ⟨y', hy', hye⟩ := hB.subset hb
    obtain ⟨r, hr₀, hr₁, hzr⟩ := exists_combination_of_mem_openEdge hz
    have hflip : cutCell x ((cutEquiv P).symm (cutEquiv P (.beside p))) =
        cutCell x (.along p : P.CutDart) := by
      rw [Equiv.symm_apply_apply]
      exact cutCell_flip hC.1 hC.2.1 hC.2.2 (.along p : P.CutDart)
    exact H.cellSetoid_iff.2
      (hflip.trans (cutCell_eq_of_combination hC hp hr₀ hr₁ hy' (hye.trans hzr)))
  rcases hQ.region_of_mem_openEdge _ _ hcell ⟨z, hz, hzf⟩ with hr | hr
  · exact Pattern.CutDart.beside.inj
      ((cutEquiv P).injective (hQ.eq_of_mem_openEdge _ _ hr ⟨z, hz, hzq⟩))
  · rw [cut_flip] at hr
    obtain ⟨q', hq'⟩ := beside_of_sameRegion hr.symm
    exact absurd hq' (by simp [Pattern.cutFlip])

variable (hlink : IsEdgeLinked V)
include hlink

omit hC in
/-- **One point on a lake at one place of an edge.** -/
theorem eq_of_lake_of_labels {p q : Point P.count} (hp : h.simplicialComplex.kind p.1 = .lake)
    (hq : h.simplicialComplex.kind q.1 = .lake)
    (ha : V (dartEquiv h p.1).1 (dartEquiv h p.1).2.1 =
      V (dartEquiv h q.1).1 (dartEquiv h q.1).2.1)
    (hb : V (dartEquiv h p.1).1 (far (dartEquiv h p.1).2) =
      V (dartEquiv h q.1).1 (far (dartEquiv h q.1).2))
    (hi : p.2.1 = q.2.1) : p = q := by
  let Step : Point P.count → Point P.count → Prop := fun r r' =>
    h.simplicialComplex.kind (P.flipPoint r).1 = .glued ∧ r' = P.gluePoint (P.flipPoint r)
  have hM : Relation.ReflTransGen Step p q := by
    refine h.induction_of_labels hlink (M := Relation.ReflTransGen Step p) (fun r hr hk => ?_)
      (fun r hr hk => hr.tail ⟨hk, rfl⟩) .refl ha hb hi
    rcases hr.cases_tail with rfl | ⟨r₀, hr₀, -, rfl⟩
    · rw [hp] at hk
      cases hk
    · rwa [P.gluePoint_gluePoint, P.flipPoint_flipPoint]
  rcases hM.cases_tail with rfl | ⟨r₀, -, hk, rfl⟩
  · rfl
  · rw [P.fst_gluePoint, h.simplicialComplex.kind_glue, hk] at hq
    cases hq

/-- Sides of arcs in old lakes with one tail are one. -/
theorem eq_of_cutPos_beside {p q : Point P.count} (hp : h.simplicialComplex.kind p.1 = .lake)
    (hq : h.simplicialComplex.kind q.1 = .lake)
    (he : cutPos x P (cutEquiv P (.beside p)) = cutPos x P (cutEquiv P (.beside q))) : p = q := by
  rw [cutPos_beside, cutPos_beside] at he
  have := (P.arc p).2.2
  have := hC.2.1 (P.arc p).1
  rcases labels_of_placeMap_eq hC.1 (by omega) (by omega) he with ⟨la, lb, lm⟩ | ⟨-, -, lm⟩
  · exact P.arc.injective (eq_of_lake_of_labels hlink ((P.kind_arc p).trans hp)
      ((P.kind_arc q).trans hq) la lb (by omega))
  · omega

/-- Sides of arcs in old lakes with one head are one. -/
theorem eq_of_cutPos_along {p q : Point P.count} (hp : h.simplicialComplex.kind p.1 = .lake)
    (hq : h.simplicialComplex.kind q.1 = .lake)
    (he : cutPos x P (cutEquiv P (.along p)) = cutPos x P (cutEquiv P (.along q))) : p = q := by
  rw [cutPos_along, cutPos_along] at he
  have := p.2.2
  have := hC.2.1 p.1
  rcases labels_of_placeMap_eq hC.1 (by omega) (by omega) he with ⟨la, lb, lm⟩ | ⟨-, -, lm⟩
  · exact eq_of_lake_of_labels hlink hp hq la lb (by omega)
  · omega

variable {s : Point P.count → Bool} (hs : P.IsCoorientation s)
include hs

omit hlink in
/-- **A side of an arc in an old lake is followed by one.** -/
theorem exists_next_rim {p : Point P.count} (hp : h.simplicialComplex.kind p.1 = .lake) :
    ∃ q : Point P.count, h.simplicialComplex.kind q.1 = .lake ∧ s q = s p ∧
      cutPos x P (cutEquiv P (.beside q)) = cutPos x P (cutEquiv P (.along p)) := by
  have hQ := isPlaced_cutPos hC.1 hC.2.1 hC.2.2
  let Step : Point P.count → Point P.count → Prop := fun r r' =>
    h.simplicialComplex.kind (P.flipPoint r).1 = .glued ∧ r' = P.gluePoint (P.flipPoint r)
  have hnext : ∀ r, cutPos x P (cutEquiv P (.beside (P.arc (P.flipPoint r)))) =
      cutPos x P (cutEquiv P (.along r)) := fun r => by
    have := hQ.pos_next (cutEquiv P (.beside r))
    rwa [cut_next, cut_flip] at this
  have hinv : ∀ r, Relation.ReflTransGen Step p r →
      s r = s p ∧ cutPos x P (cutEquiv P (.along r)) = cutPos x P (cutEquiv P (.along p)) := by
    intro r hr
    induction hr with
    | refl => exact ⟨rfl, rfl⟩
    | @tail r r' _ hstep ih =>
      obtain ⟨hk, rfl⟩ := hstep
      refine ⟨by rw [hs.glue _ hk, hs.flip, Bool.not_not, ih.1], ?_⟩
      have hk' : P.cutKind (.along (P.arc (P.flipPoint r))) = .glued := (P.kind_arc _).trans hk
      have := hQ.pos_glue (cutEquiv P (.along (P.arc (P.flipPoint r))))
        (by rw [cut_kind]; exact hk')
      rw [cut_glue, cut_flip] at this
      simp only [Pattern.cutGlue, Pattern.cutFlip, P.arc_arc] at this
      rw [if_pos ((P.kind_arc _).trans hk)] at this
      rw [this, hnext, ih.2]
  obtain ⟨r, hr, hk⟩ : ∃ r, Relation.ReflTransGen Step p r ∧
      h.simplicialComplex.kind (P.flipPoint r).1 ≠ .glued := by
    by_contra hcon
    push Not at hcon
    let g : {r // Relation.ReflTransGen Step p r} → {r // Relation.ReflTransGen Step p r} :=
      fun r => ⟨P.gluePoint (P.flipPoint r.1), r.2.tail ⟨hcon r.1 r.2, rfl⟩⟩
    have hg : Injective g := fun r r' e => Subtype.ext (by
      have := congrArg (fun u => P.flipPoint (P.gluePoint u.1)) e
      simpa [g, P.gluePoint_gluePoint] using this)
    obtain ⟨r, hr⟩ := Finite.surjective_of_injective hg ⟨p, .refl⟩
    have h1 : h.simplicialComplex.kind (P.gluePoint (P.flipPoint r.1)).1 = .glued := by
      rw [P.fst_gluePoint, h.simplicialComplex.kind_glue]
      exact hcon r.1 r.2
    rw [show P.gluePoint (P.flipPoint r.1) = p from congrArg Subtype.val hr, hp] at h1
    cases h1
  obtain ⟨hsr, hpos⟩ := hinv r hr
  refine ⟨P.arc (P.flipPoint r), ?_, by rw [hs.arc, hs.flip, Bool.not_not, hsr],
    (hnext r).trans hpos⟩
  rw [P.kind_arc]
  revert hk
  rcases hkind : h.simplicialComplex.kind (P.flipPoint r).1 with _ | _ | _
  all_goals first | exact fun _ => rfl | exact fun hk => absurd rfl hk |
    exact fun _ => absurd hkind (h.kind_simplicialComplex_ne_cap _)

/-- **A place of a band end on an edge in an old lake is an end of a rim side.** -/
theorem exists_rim_of_end {p : Point P.count} {t' : Fin n} {a' : Fin 4} {w : Fin 4 → ℝ}
    {y : Fin N → ℝ} (hy : y = cutPos x P (cutEquiv P (.along p)) ∨
      y = cutPos x P (cutEquiv P (.beside p)))
    (hw : w a' = 0) (hwy : placeMap V t' w = y)
    (hlake : ∀ d, (dartEquiv h d).1 = t' → apex (dartEquiv h d).2 = a' →
      h.simplicialComplex.kind d = .lake) :
    ∃ q : Point P.count, h.simplicialComplex.kind q.1 = .lake ∧ s q = s p ∧
      (y = cutPos x P (cutEquiv P (.along q)) ∨ y = cutPos x P (cutEquiv P (.beside q))) := by
  classical
  -- the lake dart at the place of a point
  have key : ∀ (r : Point P.count) (m : ℕ), 0 < m → m < 4 * dartGaps x r.1 →
      y = placeMap V (dartEquiv h r.1).1 (dartPoint x r.1 m) →
      ∃ r' r₀ : Point P.count, h.simplicialComplex.kind r'.1 = .lake ∧
        (r₀ = r' ∨ r₀ = P.flipPoint r') ∧ s r₀ = s r ∧ r₀.2.1 = r.2.1 ∧
        dartGaps x r₀.1 = dartGaps x r.1 ∧
        y = placeMap V (dartEquiv h r₀.1).1 (dartPoint x r₀.1 m) := by
    intro r m hm₀ hm₁ hr
    set t := (dartEquiv h r.1).1
    have hN : (0 : ℝ) < dartGaps x r.1 := Nat.cast_pos.2 (dartGaps_pos r.1)
    have h0 : (0 : ℝ) < m / (4 * dartGaps x r.1) := by positivity
    have h1 : (m : ℝ) / (4 * dartGaps x r.1) < 1 :=
      (div_lt_one (by positivity)).2 (by exact_mod_cast hm₁)
    have hne := (Simplicial.ends_ne (dartEquiv h r.1).2).1
    obtain ⟨c₁, hc₁, hw₁⟩ := exists_label_of_ne_zero hC.1.label_injective
      (hr.symm.trans hwy.symm) (b := (dartEquiv h r.1).2.1) (by
        simp [dartPoint, edgePoint, hne]
        exact (sub_pos.2 h1).ne')
    obtain ⟨c₂, hc₂, hw₂⟩ := exists_label_of_ne_zero hC.1.label_injective
      (hr.symm.trans hwy.symm) (b := far (dartEquiv h r.1).2) (by
        simp [dartPoint, edgePoint, hne.symm, hm₀.ne', (dartGaps_pos r.1).ne'])
    have e₁ : c₁ ≠ a' := fun e => by
      rw [e, hw] at hw₁
      simp [dartPoint, edgePoint, hne] at hw₁
      linarith
    have e₂ : c₂ ≠ a' := fun e => by
      rw [e, hw] at hw₂
      simp [dartPoint, edgePoint, hne.symm] at hw₂
      linarith
    obtain ⟨z, hza, hz⟩ := exists_dart_of_face c₁ c₂ a'
      (fun e => hne (hC.1.label_injective t (by rw [← hc₁, ← hc₂, e]))) e₁ e₂
    set d := (dartEquiv h).symm (t', z) with hd
    have hde : dartEquiv h d = (t', z) := Equiv.apply_symm_apply _ _
    have hk := hlake d (by rw [hde]) (by rw [hde]; exact hza)
    rcases hz with ⟨z₁, z₂⟩ | ⟨z₁, z₂⟩
    · have la : V (dartEquiv h d).1 (dartEquiv h d).2.1 = V t (dartEquiv h r.1).2.1 := by
        rw [hde, z₁]; exact hc₁
      have lb : V (dartEquiv h d).1 (far (dartEquiv h d).2) = V t (far (dartEquiv h r.1).2) := by
        rw [hde, z₂]; exact hc₂
      have hg : dartGaps x d = dartGaps x r.1 := hC.1.edgeGaps_eq _ _ _ _ _ _ la lb
      refine ⟨⟨d, ⟨r.2.1, by have := r.2.2; have := hC.2.1 r.1; have := hC.2.1 d; omega⟩⟩, _, hk,
        .inl rfl, h.side_eq_of_labels hlink hs la lb rfl, rfl, hg, ?_⟩
      rw [hr, placeMap_dartPoint_congr m la lb hg]
    · set d' := h.simplicialComplex.flip d
      have hde' : dartEquiv h d' = (t', Simplicial.flip z) := by rw [dartEquiv_flip, hde]
      have la : V (dartEquiv h d').1 (dartEquiv h d').2.1 = V t (dartEquiv h r.1).2.1 := by
        rw [hde', (Simplicial.ends_flip_rot _).1, z₂]; exact hc₁
      have lb : V (dartEquiv h d').1 (far (dartEquiv h d').2) = V t (far (dartEquiv h r.1).2) := by
        rw [hde', (Simplicial.ends_flip_rot _).2.1, z₁]; exact hc₂
      have hg : dartGaps x d' = dartGaps x r.1 := hC.1.edgeGaps_eq _ _ _ _ _ _ la lb
      let r₀ : Point P.count :=
        ⟨d', ⟨r.2.1, by have := r.2.2; have := hC.2.1 r.1; have := hC.2.1 d'; omega⟩⟩
      refine ⟨P.flipPoint r₀, r₀, ?_, .inr (P.flipPoint_flipPoint r₀).symm,
        h.side_eq_of_labels hlink hs la lb rfl, rfl, hg, ?_⟩
      · rw [P.fst_flipPoint]
        show h.simplicialComplex.kind (h.simplicialComplex.flip (h.simplicialComplex.flip d)) = _
        rw [h.simplicialComplex.flip_flip]
        exact hk
      · rw [hr, placeMap_dartPoint_congr m la lb hg]
  have hflip : ∀ r : Point P.count, dartPoint x (P.flipPoint r).1 (4 * (P.flipPoint r).2.1 + 3) =
      dartPoint x r.1 (4 * r.2.1 + 5) ∧
      dartPoint x (P.flipPoint r).1 (4 * (P.flipPoint r).2.1 + 5) =
        dartPoint x r.1 (4 * r.2.1 + 3) ∧
      (dartEquiv h (P.flipPoint r).1).1 = (dartEquiv h r.1).1 := fun r => by
    have := r.2.2
    have := hC.2.1 r.1
    rw [P.val_flipPoint, P.fst_flipPoint]
    exact ⟨dartPoint_flip _ (by omega), dartPoint_flip _ (by omega), by rw [dartEquiv_flip]⟩
  rcases hy with hy | hy
  · rw [cutPos_along] at hy
    have := p.2.2
    have := hC.2.1 p.1
    obtain ⟨r, r₀, hk, hr₀, hsr, hi, -, hr⟩ := key p _ (by omega) (by omega) hy
    rw [← hi] at hr
    rcases hr₀ with rfl | rfl
    · exact ⟨r₀, hk, hsr, .inl (hr.trans (cutPos_along r₀).symm)⟩
    · refine ⟨P.arc r, (P.kind_arc r).trans hk, by rw [hs.arc, ← hs.flip, hsr], .inr ?_⟩
      rw [hr, (hflip r).1, (hflip r).2.2, cutPos_beside, P.arc_arc]
  · rw [cutPos_beside] at hy
    have := (P.arc p).2.2
    have := hC.2.1 (P.arc p).1
    obtain ⟨r, r₀, hk, hr₀, hsr, hi, -, hr⟩ := key (P.arc p) _ (by omega) (by omega) hy
    rw [← hi] at hr
    rw [hs.arc] at hsr
    rcases hr₀ with rfl | rfl
    · refine ⟨P.arc r₀, (P.kind_arc r₀).trans hk, by rw [hs.arc, hsr, Bool.not_not], .inr ?_⟩
      rw [hr, cutPos_beside, P.arc_arc]
    · rw [hs.flip] at hsr
      refine ⟨r, hk, by simpa using hsr, .inl ?_⟩
      rw [hr, (hflip r).2.1, (hflip r).2.2, cutPos_along]

omit hs hlink in
/-- An inner point of a lake is in no lake of other regions. -/
theorem notMem_facet_of_inner {d e : Fin (h.simplicialComplex.cut P).size}
    (hd : (h.simplicialComplex.cut P).kind d = .lake)
    (hne : ¬ (h.simplicialComplex.cut P).SameRegion d e) {z : Fin N → ℝ}
    (hz : z ∈ intrinsicInterior ℝ (facet (h.simplicialComplex.cut P) (cutPos x P) d)) :
    z ∉ facet (h.simplicialComplex.cut P) (cutPos x P) e := fun hze => by
  rcases (isPlaced_cutPos hC.1 hC.2.1 hC.2.2).region_of_mem_inner d e ⟨z, hz, hze⟩ with hr | hr
  · exact hne hr
  · rw [hd] at hr
    exact absurd hr.1 (by decide)

/-- **The rim of the closed side in the old lakes.** -/
theorem exists_rim_of_meet {p : Point P.count} {u : P.CutDart} (hu : ∀ q, u ≠ .beside q)
    (hk : P.cutKind u = .lake) {y : Fin N → ℝ}
    (hp : y ∈ facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P (.beside p)))
    (hy : y ∈ facet (h.simplicialComplex.cut P) (cutPos x P) (cutEquiv P u)) :
    ∃ q : Point P.count, h.simplicialComplex.kind q.1 = .lake ∧ s q = s p ∧
      y ∈ segment ℝ (cutPos x P (cutEquiv P (.beside q))) (cutPos x P (cutEquiv P (.along q))) := by
  have hQ := isPlaced_cutPos hC.1 hC.2.1 hC.2.2
  obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 (hQ.frontier_region _ (by_contra fun hf =>
    notMem_facet_of_inner hC (by rw [cut_kind]; rfl)
      (fun hr => (beside_of_sameRegion hr).elim hu)
      (mem_intrinsicInterior_of_notMem_frontier hp hf) hy))
  obtain ⟨p', rfl, hsp⟩ := exists_beside_of_sameRegion hs he
  rw [cut_flip] at hye
  change y ∈ segment ℝ (cutPos x P (cutEquiv P (.beside p')))
    (cutPos x P (cutEquiv P (.along p'))) at hye
  by_cases hlake : h.simplicialComplex.kind p'.1 = .lake
  · exact ⟨p', hlake, hsp, hye⟩
  obtain ⟨w, ⟨-, hw⟩, hwy⟩ := facet_cutPos_old hC.1 hC.2.1 hC.2.2 hu hy
  set t' := (dartEquiv h (P.origin u)).1
  set a' := apex (dartEquiv h (P.origin u)).2
  have hface : ∀ d, (dartEquiv h d).1 = t' → apex (dartEquiv h d).2 = a' →
      h.simplicialComplex.kind d = .lake := fun d h₁ h₂ =>
    (kind_eq_of_face h₁ h₂).trans (kind_origin_of_lake hu hk)
  rw [← insert_endpoints_openSegment] at hye
  have hend : y = cutPos x P (cutEquiv P (.along p')) ∨
      y = cutPos x P (cutEquiv P (.beside p')) := by
    rcases hye with rfl | rfl | hye
    · exact .inr rfl
    · exact .inl rfl
    exfalso
    obtain ⟨r, hr₀, hr₁, rfl⟩ := exists_combination_of_mem_openEdge (x := x) (p := p')
      (by rw [openEdge, cut_flip]; exact hye)
    obtain ⟨-, h0, hpos⟩ := combination_spec hC p' hr₀ hr₁
    by_cases ht : t' = (dartEquiv h p'.1).1
    · rw [ht] at hwy
      have hwy' := placeMap_injective hC.1.label_injective _ hwy
      refine hlake (hface p'.1 ht.symm (by_contra fun hne => ?_))
      exact (hpos a' (Ne.symm hne)).ne' (by rw [← hwy']; exact hw)
    · obtain ⟨a'', hm, -, hpos'⟩ := exists_matched_face hC.1 ht hwy.symm h0 hpos
      obtain rfl : a' = a'' := by_contra fun hne => (hpos' a' hne).ne' hw
      have := kind_origin_of_lake hu hk
      rw [kind_of_matched (d := P.origin u) hm.symm] at this
      cases this
  obtain ⟨q, hq, hsq, hyq⟩ := exists_rim_of_end hC hlink hs hend hw hwy hface
  refine ⟨q, hq, hsq.trans hsp, ?_⟩
  rcases hyq with rfl | rfl
  exacts [right_mem_segment _ _ _, left_mem_segment _ _ _]

omit hC hlink hs

/-- **The rim of a side.**  A closed side is the closure of its open part, which holds its points
with a neighbourhood in the boundary inside it, and the rest is finitely many disjoint circles. -/
theorem exists_rim_circles {d : ℕ × List (List ℕ)} (hd : IsTetrahedronList d)
    (hman : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace d))
    {V : Fin (tetraList d).length → Fin 4 → Fin (d.1 + 1)}
    (hV : ∀ t, ∃ σ : Equiv.Perm (Fin 4), ∀ a, (V t a : ℕ) = cornerLabel (tetraList d) t (σ a))
    {h : IsStageData V} {Q : h.simplicialComplex.Pattern}
    {x : Fin (tetraList d).length × Fin 10 → ℕ} (hx : CarriesPattern x Q)
    (hpl : IsPLManifoldSet 3 (cutComplement V x)) {s : Point Q.count → Bool}
    (hs : Q.IsCoorientation s) (b : Bool) :
    closedSide (P := Q) x s b ⊆ closure (sideRegion (P := Q) x s b) ∧
      (∀ y ∈ closedSide (P := Q) x s b,
        (∀ᶠ z in 𝓝[plBoundary 3 (cutComplement V x)] y, z ∈ closedSide (P := Q) x s b) →
        y ∈ sideRegion (P := Q) x s b) ∧
      ∃ (k : ℕ) (r : Fin k → C(Circle, Fin (d.1 + 1) → ℝ)),
        (∀ i, IsEmbedding (r i)) ∧ Pairwise (fun i j => Disjoint (range (r i)) (range (r j))) ∧
        closedSide (P := Q) x s b \ sideRegion (P := Q) x s b = ⋃ i, range (r i) := by
  classical
  choose σ' hσ' using hV
  obtain ⟨V₀, hV₀, -, -, -, -⟩ := exists_memberLabels hd
  have hlink : IsEdgeLinked V := (isEdgeLinked_of_manifold hd hV₀ hman).perm
    fun t a => Fin.ext ((hσ' t a).trans (hV₀ t _))
  have hQ := isPlaced_cutPos hx.1 hx.2.1 hx.2.2
  have hlabel := fun p q la lb li => h.side_eq_of_labels hlink (p := p) (q := q) hs la lb li
  set C := h.simplicialComplex.cut Q
  have hsideKind : ∀ {e}, Pattern.OnSide s b ((cutEquiv Q).symm e) →
      ∃ p, e = cutEquiv Q (.beside p) ∧ (!s p) = b := by
    intro e he
    obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective e
    rw [Equiv.symm_apply_apply] at he
    rcases u with u | u | p <;> simp only [Pattern.OnSide] at he
    exact ⟨p, rfl, he⟩
  have hbeside : ∀ p, (!s p) = b → facet C (cutPos x Q) (cutEquiv Q (.beside p)) ⊆
      closedSide x s b :=
    fun p hp => subset_biUnion_of_mem (u := fun e => facet C (cutPos x Q) e) (by
      show Pattern.OnSide s b _
      rw [Equiv.symm_apply_apply]
      exact hp)
  have hbd : ∀ e, C.kind e ≠ .glued → facet C (cutPos x Q) e ⊆
      plBoundary 3 (cutComplement V x) := by
    intro e he
    rw [← placedSpace_cutPos hx.1 hx.2.1 hx.2.2] at hpl ⊢
    exact hQ.facet_subset_plBoundary hpl he
  -- off the open part a point is in an old lake
  have hold : ∀ y ∈ closedSide (P := Q) x s b, y ∉ sideRegion (P := Q) x s b → ∃ u,
      (∀ q, u ≠ .beside q) ∧ Q.cutKind u = .lake ∧ y ∈ facet C (cutPos x Q) (cutEquiv Q u) := by
    intro y hy hyR
    obtain ⟨e, ⟨hek, hes⟩, hye⟩ := mem_iUnion₂.1 (not_not.1 fun hn =>
      hyR ⟨closedSide_subset_plBoundary hx.1 hx.2.1 hx.2.2 hpl b hy, hn⟩)
    obtain ⟨u, rfl⟩ := (cutEquiv Q).surjective e
    rw [cut_kind] at hek
    refine ⟨u, fun q hq => ?_, hek, hye⟩
    subst hq
    rw [Equiv.symm_apply_apply] at hes
    have hc : y ∈ closedSide (P := Q) x s (!s q) := subset_biUnion_of_mem
      (u := fun e => facet C (cutPos x Q) e) (x := cutEquiv Q (.beside q)) (by
        show Pattern.OnSide s _ _
        rw [Equiv.symm_apply_apply]
        rfl) hye
    exact disjoint_left.1 (disjoint_closedSide hx.1 hx.2.1 hx.2.2 hlabel hs (Ne.symm hes))
      hy hc
  -- the segments beside an inner point
  have hinner : ∀ (e : Fin C.size) (y : Fin (d.1 + 1) → ℝ), y ∈ facet C (cutPos x Q) e →
      ∃ x₀ ∈ intrinsicInterior ℝ (facet C (cutPos x Q) e), y ∈ closure (openSegment ℝ x₀ y) ∧
        openSegment ℝ x₀ y ⊆ facet C (cutPos x Q) e ∧ ∀ e',
          (openSegment ℝ x₀ y ∩ facet C (cutPos x Q) e').Nonempty →
          x₀ ∈ facet C (cutPos x Q) e' := by
    intro e y hy
    have hne : (facet C (cutPos x Q) e).Nonempty := ⟨y, hy⟩
    obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior (convex_convexHull ℝ _)
    have hx₀' := intrinsicInterior_subset hx₀
    refine ⟨x₀, hx₀, segment_subset_closure_openSegment (right_mem_segment ℝ x₀ y),
      (convex_convexHull ℝ _).openSegment_subset hx₀' hy, ?_⟩
    rintro e' ⟨z, hz, hze⟩
    rw [openSegment_eq_image] at hz
    obtain ⟨r, ⟨hr₀, hr₁⟩, rfl⟩ := hz
    exact (mem_facet_of_inner hx.1 hx.2.1 hx.2.2 hx₀' hy hr₀ hr₁ hze).1
  refine ⟨fun y hy => ?_, fun y hy hev => by_contra fun hyR => ?_, ?_⟩
  · obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy
    obtain ⟨x₀, hx₀, hcl, hsub, hmeet⟩ := hinner e y hye
    obtain ⟨p, rfl, hp⟩ := hsideKind he
    have hk : C.kind (cutEquiv Q (.beside p)) = .lake := by rw [cut_kind]; rfl
    refine closure_mono (t := sideRegion (P := Q) x s b)
      (fun z hz => ⟨hbd _ (by rw [hk]; decide) (hsub hz), fun hzo => ?_⟩) hcl
    obtain ⟨e, ⟨-, hes⟩, hze⟩ := mem_iUnion₂.1 hzo
    refine notMem_facet_of_inner hx hk (fun hr => hes ?_) hx₀ (hmeet e ⟨z, hz, hze⟩)
    obtain ⟨q, rfl, hq⟩ := exists_beside_of_sameRegion hs hr
    rw [Equiv.symm_apply_apply]
    show (!s q) = b
    rw [hq, hp]
  · obtain ⟨u, hu, huk, hyu⟩ := hold y hy hyR
    obtain ⟨x₀, hx₀, hcl, hsub, hmeet⟩ := hinner _ y hyu
    have hk : C.kind (cutEquiv Q u) = .lake := by rw [cut_kind]; exact huk
    have hsub' : openSegment ℝ x₀ y ⊆ plBoundary 3 (cutComplement V x) :=
      hsub.trans (hbd _ (by rw [hk]; decide))
    have : (𝓝[openSegment ℝ x₀ y] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    obtain ⟨z, hz, hzs⟩ := ((hev.filter_mono (nhdsWithin_mono y hsub')).and
      (eventually_mem_nhdsWithin)).exists
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨p, rfl, -⟩ := hsideKind he
    exact notMem_facet_of_inner hx hk (fun hr => (beside_of_sameRegion hr.symm).elim hu) hx₀
      (hmeet _ ⟨z, hzs, hze⟩)
  let ι := {p : Point Q.count // h.simplicialComplex.kind p.1 = .lake ∧ (!s p) = b}
  choose σ hσk hσs hσp using fun p : ι => exists_next_rim hx hs p.2.1
  let next : ι → ι := fun p => ⟨σ p, hσk p, by rw [hσs]; exact p.2.2⟩
  obtain ⟨k, r, hr, hdisj, hun⟩ := exists_circles_of_segments
    (fun p : ι => cutPos x Q (cutEquiv Q (.beside p.1))) next
    (fun p q e => Subtype.ext (eq_of_cutPos_beside hx hlink p.2.1 q.2.1 e))
    (fun p q e => Subtype.ext (eq_of_cutPos_along hx hlink p.2.1 q.2.1
      ((hσp p).symm.trans ((congrArg (fun q : ι => cutPos x Q (cutEquiv Q (.beside q.1)))
        e).trans (hσp q)))))
    (fun p e => hQ.pos_flip_ne (cutEquiv Q (.beside p.1)) (by
      rw [cut_flip]
      exact (hσp p).symm.trans e))
    (fun p q hne => Subtype.ext (eq_of_openEdge_meet hx p.2.1 (by
      rw [openEdge, cut_flip]
      show (openSegment ℝ (cutPos x Q (cutEquiv Q (.beside p.1)))
          (cutPos x Q (cutEquiv Q (.along p.1))) ∩
        segment ℝ (cutPos x Q (cutEquiv Q (.beside q.1)))
          (cutPos x Q (cutEquiv Q (.along q.1)))).Nonempty
      rw [← hσp p, ← hσp q]
      exact hne)))
  refine ⟨k, r, hr, hdisj, ?_⟩
  rw [hun]
  refine Subset.antisymm (fun y hy => ?_) (iUnion_subset fun p y hy => ?_)
  · obtain ⟨u, hu, huk, hyu⟩ := hold y hy.1 hy.2
    obtain ⟨e, he, hye⟩ := mem_iUnion₂.1 hy.1
    obtain ⟨p, rfl, hp⟩ := hsideKind he
    obtain ⟨q, hq, hsq, hyq⟩ := exists_rim_of_meet hx hlink hs hu huk hye hyu
    refine mem_iUnion.2 ⟨⟨q, hq, by rw [hsq, hp]⟩, ?_⟩
    show y ∈ segment ℝ (cutPos x Q (cutEquiv Q (.beside q)))
      (cutPos x Q (cutEquiv Q (.beside (σ _))))
    rw [hσp]
    exact hyq
  · change y ∈ segment ℝ _ (cutPos x Q (cutEquiv Q (.beside (σ p)))) at hy
    rw [hσp] at hy
    have h₁ : y ∈ facet C (cutPos x Q) (cutEquiv Q (.beside p.1)) :=
      hQ.segment_subset_facet (Equiv.Perm.SameCycle.refl _ _) (by rw [cut_flip]; exact hy)
    have h₂ : y ∈ facet C (cutPos x Q) (cutEquiv Q (.along p.1)) :=
      hQ.segment_subset_facet (Equiv.Perm.SameCycle.refl _ _) (by
        rw [cut_flip, segment_symm]; exact hy)
    refine ⟨hbeside p.1 p.2.2 h₁, fun hR => hR.2 (mem_biUnion (x := cutEquiv Q (.along p.1))
      ⟨by rw [cut_kind]; exact p.2.1, ?_⟩ h₂)⟩
    rw [Equiv.symm_apply_apply]
    exact id

end LowDimensionalTopology.Tower
