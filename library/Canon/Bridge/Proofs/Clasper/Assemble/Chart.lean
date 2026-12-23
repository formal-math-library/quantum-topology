/-
The star charts of a graph clasper of the other part of the library.
-/
import Canon.Bridge.Proofs.Clasper.Assemble.Model
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# The star charts of a graph clasper of the other part of the library

Given a model of the star charts in the two kinds of charts of the other part of the library, each constituent
of a graph clasper gets a star chart.  Two points of star charts have the same image only if they
are the same point, or lie in the boxes at the two ends of one edge and correspond under the
symmetry of its band.

## Main definitions and results

* `Clasper.StarModel.chart`: the star chart.
* `Clasper.StarModel.chart_eq_iff`: when two points have the same image.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Clasper.StarModel

open Canon.Clasper (Constituent joint edgeTurn joinMap edgeRegion)

variable (m : StarModel) {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} (P : Canon.GraphClasper o.toOther)

/-- The reversal of the band at a joint. -/
def reversalAt (x : Σ v, Fin (P.kind v).numEnds) : Bool := (P.joined x).choose

omit m in
/-- At a joint the two charts agree through the reversal. -/
theorem joined_reversalAt (x : Σ v, Fin (P.kind v).numEnds) {r : EuclideanSpace ℝ (Fin 3)}
    (hr : r ∈ joint) :
    P.constituentChart x.1 ((P.kind x.1).turn x.2 r) =
      P.edgeChart (P.endEquiv x).1 (edgeTurn (P.endEquiv x).2 (joinMap (reversalAt P x) r)) :=
  (P.joined x).choose_spec r hr

/-- The kinds of the constituents at the ends of an edge and the reversals of its joints. -/
def edgeData (e : Fin P.numEdges) (β : Bool) : Constituent × Bool :=
  (P.kind (P.endEquiv.symm (e, β)).1, reversalAt P (P.endEquiv.symm (e, β)))

omit m in
/-- The data of an edge at one of its ends. -/
theorem edgeData_endEquiv (x : Σ v, Fin (P.kind v).numEnds) :
    edgeData P (P.endEquiv x).1 (P.endEquiv x).2 = (P.kind x.1, reversalAt P x) := by
  rw [edgeData, P.endEquiv.symm_apply_apply]

/-- The twist of an edge. -/
def edgeTwist (e : Fin P.numEdges) : Bool := m.twist (edgeData P e)

/-- The image of a point of the box of overlap at an end. -/
def boxPoint (x : Σ v, Fin (P.kind v).numEnds) (q : ℝ × ℂ) : M :=
  P.edgeChart (P.endEquiv x).1 (m.endMap (edgeData P (P.endEquiv x).1) (P.endEquiv x).2 q)

open Classical in
/-- The star chart of a constituent. -/
def chart (v : Fin P.numConstituents) (p : ℝ × ℂ) : M :=
  if p ∈ m.body (P.kind v) then P.constituentChart v (m.bodyMap (P.kind v) p)
  else if h : ∃ j q, q ∈ stdOverlap ∧ slotRot (endSlotOf (P.kind v) j) q = p then
    m.boxPoint P ⟨v, h.choose⟩ h.choose_spec.choose
  else P.constituentChart v 0

variable {P}

/-- On its body the star chart is the constituent's chart. -/
theorem chart_of_mem {v : Fin P.numConstituents} {p : ℝ × ℂ} (h : p ∈ m.body (P.kind v)) :
    m.chart P v p = P.constituentChart v (m.bodyMap (P.kind v) p) :=
  if_pos h

/-- On a box of overlap the star chart is the edge's chart. -/
theorem chart_slotRot (v : Fin P.numConstituents) (j : Fin (P.kind v).numEnds) {q : ℝ × ℂ}
    (hq : q ∈ stdOverlap) :
    m.chart P v (slotRot (endSlotOf (P.kind v) j) q) = m.boxPoint P ⟨v, j⟩ q := by
  by_cases hA : slotRot (endSlotOf (P.kind v) j) q ∈ m.body (P.kind v)
  · obtain ⟨r, hr, hb, he⟩ := m.agree _ j q hq hA (edgeData P (P.endEquiv ⟨v, j⟩).1)
      (P.endEquiv ⟨v, j⟩).2 (congrArg Prod.fst (edgeData_endEquiv P ⟨v, j⟩))
    rw [edgeData_endEquiv P ⟨v, j⟩] at he
    rw [m.chart_of_mem hA, hb, joined_reversalAt P ⟨v, j⟩ hr, boxPoint, he]
  · have h : ∃ j' q', q' ∈ stdOverlap ∧ slotRot (endSlotOf (P.kind v) j') q' =
        slotRot (endSlotOf (P.kind v) j) q := ⟨j, q, hq, rfl⟩
    rw [chart, if_neg hA, dif_pos h]
    obtain ⟨h1, h2⟩ := eq_of_slotRot_eq_slotRot h.choose_spec.choose_spec.1 hq
      h.choose_spec.choose_spec.2
    rw [h2, Fin.castLE_injective _ h1]

/-- A point of a star chart is in the body or in a box of overlap. -/
theorem mem_body_or_box {k : Constituent} {p : ℝ × ℂ} (hp : p ∈ starDomain k) :
    p ∈ m.body k ∨ ∃ j, p ∈ endBox k j :=
  (m.cover k hp).imp id mem_iUnion.1

/-- The box of overlap is open. -/
theorem isOpen_stdOverlap' : IsOpen stdOverlap := by
  refine (isOpen_lt (continuous_abs.comp continuous_fst) continuous_const).and
    ((isOpen_lt continuous_const (Complex.continuous_re.comp continuous_snd)).and
      ((isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const).and
        (isOpen_lt (continuous_abs.comp (Complex.continuous_im.comp continuous_snd))
          continuous_const)))

omit [IsManifold (𝓡 3) ∞ M] m in
/-- The inverse rotation of a slot. -/
theorem slotRot_inv (j : Fin 3) (p : ℝ × ℂ) :
    slotRot j (p.1, (slotDir j)⁻¹ * p.2) = p := by
  simp [slotRot, slotDir_ne_zero j]

/-- The body of a star chart goes into the constituent's part of the region. -/
theorem bodyMap_mem_domain {v : Fin P.numConstituents} {p : ℝ × ℂ}
    (h : p ∈ m.body (P.kind v)) : m.bodyMap (P.kind v) p ∈ (P.kind v).domain :=
  (P.kind v).region_subset_domain (m.mapsTo_bodyMap _ h)

omit m in
/-- A chart of a constituent or of an edge preserves orientation. -/
theorem preservesAt_of_isPositiveEmbeddingOn {U : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → M}
    (hg : Canon.Clasper.IsPositiveEmbeddingOn o.toOther U g) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ U) : (Manifold.Orientation.euclidean 3).PreservesAt o g y := by
  have h := hg.preservesOrientationAt hy
  rw [← Manifold.Orientation.toOther_euclidean] at h
  exact ((Manifold.Orientation.euclidean 3).preservesAt_iff_other o g y).2 h

omit m in
/-- A constituent's chart is defined on an open set. -/
theorem isOpen_domain (k : Constituent) : IsOpen k.domain := by
  cases k
  · exact isOpen_univ
  · exact (isOpen_ne_fun (Canon.UnknotTube.contDiff_coord 0).continuous continuous_const).union
      (isOpen_ne_fun (Canon.UnknotTube.contDiff_coord 1).continuous continuous_const)
  · exact isOpen_univ

/-- A star chart is smooth and preserves orientation. -/
theorem contMDiffAt_chart {v : Fin P.numConstituents} {p : ℝ × ℂ}
    (hp : p ∈ starDomain (P.kind v)) :
    ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (m.chart P v) p ∧
      stdOr.PreservesAt o (m.chart P v) p := by
  have hd : ∀ {f : ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {S : Set (ℝ × ℂ)} {g : EuclideanSpace ℝ
      (Fin 3) → M} {U : Set (EuclideanSpace ℝ (Fin 3))} {x : ℝ × ℂ}, ContDiffOn ℝ ∞ f S →
      IsOpen S → x ∈ S → stdOr.PreservesAt (Manifold.Orientation.euclidean 3) f x →
      Canon.Clasper.IsPositiveEmbeddingOn o.toOther U g → IsOpen U → f x ∈ U →
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (g ∘ f) x ∧ stdOr.PreservesAt o (g ∘ f) x := by
    intro f S g U x hf hS hx hfo hg hU hfx
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ f x :=
      (hf.contDiffAt (hS.mem_nhds hx)).contMDiffAt
    have h2 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ g (f x) := hg.contMDiffAt hU hfx
    exact ⟨h2.comp x h1, (preservesAt_of_isPositiveEmbeddingOn hg hfx).comp hfo
      (h2.mdifferentiableAt (by simp)) (h1.mdifferentiableAt (by simp))⟩
  obtain hA | ⟨j, q, hq, rfl⟩ := m.mem_body_or_box hp
  · obtain ⟨h1, h2⟩ := hd (m.contDiffOn_bodyMap _) (m.isOpen_body _) hA
      (m.preservesAt_bodyMap _ p hA) (P.constituentChart_isPositiveEmbeddingOn v)
      (isOpen_domain _) (m.bodyMap_mem_domain hA)
    have he : P.constituentChart v ∘ m.bodyMap (P.kind v) =ᶠ[𝓝 p] m.chart P v := by
      filter_upwards [(m.isOpen_body _).mem_nhds hA] with y hy using (m.chart_of_mem hy).symm
    exact ⟨h1.congr_of_eventuallyEq he.symm, h2.congr_of_eventuallyEq he⟩
  · set k := endSlotOf (P.kind v) j
    let b : ℝ × ℂ → ℝ × ℂ := fun y => (y.1, (slotDir k)⁻¹ * y.2)
    have hb : ∀ y, slotRot k (b y) = y := slotRot_inv k
    have hbq : b (slotRot k q) = q := slotRot_injective k (hb _)
    obtain ⟨h1, h2⟩ := hd (m.contDiffOn_endMap (edgeData P (P.endEquiv ⟨v, j⟩).1)
        (P.endEquiv ⟨v, j⟩).2)
      isOpen_stdOverlap' hq (m.preservesAt_endMap _ _ q hq)
      (P.edgeChart_isPositiveEmbeddingOn (P.endEquiv ⟨v, j⟩).1) isOpen_univ (mem_univ _)
    have hbs : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ b (slotRot k q) :=
      (contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)).contMDiff.contMDiffAt
    have hrs : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (slotRot k) q :=
      (contDiff_slotRot k).contMDiff.mdifferentiableAt (by simp)
    have hbo : stdOr.PreservesAt stdOr b (slotRot k q) := by
      refine (preservesAt_slotRot k q).of_comp_right ?_ (hbs.mdifferentiableAt (by simp)) hrs
      exact (Manifold.Orientation.preservesAt_id _ q).congr_of_eventuallyEq
        (.of_forall fun y => (slotRot_injective k (hb (slotRot k y))).symm)
    have h1' := ((hbq.symm ▸ h1 :).comp _ hbs :)
    have h2' := (hbq.symm ▸ h2 :).comp hbo
      (((hbq.symm ▸ h1 :)).mdifferentiableAt (by simp)) (hbs.mdifferentiableAt (by simp))
    have he : (P.edgeChart (P.endEquiv ⟨v, j⟩).1 ∘
        m.endMap (edgeData P (P.endEquiv ⟨v, j⟩).1) (P.endEquiv ⟨v, j⟩).2) ∘ b =ᶠ[𝓝 (slotRot k q)]
        m.chart P v := by
      filter_upwards [(isOpen_slotRot_image k isOpen_stdOverlap').mem_nhds
        (mem_image_of_mem _ hq)] with y ⟨q', hq', hy⟩
      subst hy
      show _ = m.chart P v (slotRot k q')
      rw [m.chart_slotRot v j hq']
      show P.edgeChart _ (m.endMap _ _ (b (slotRot k q'))) = _
      rw [slotRot_injective k (hb (slotRot k q'))]
      rfl
    exact ⟨h1'.congr_of_eventuallyEq he.symm, h2'.congr_of_eventuallyEq he⟩

/-- The symmetry of an edge's band carries the boxes at its two ends to each other. -/
theorem boxPoint_eq_iff {x y : Σ v, Fin (P.kind v).numEnds}
    (he : (P.endEquiv x).1 = (P.endEquiv y).1) (hxy : x ≠ y) {q q' : ℝ × ℂ}
    (hq : q ∈ stdOverlap) (hq' : q' ∈ stdOverlap) :
    m.boxPoint P x q = m.boxPoint P y q' ↔
      q' = stdFlip (m.edgeTwist P (P.endEquiv x).1) q := by
  obtain ⟨⟨e, β⟩, rfl⟩ := P.endEquiv.symm.surjective x
  obtain ⟨⟨e', β'⟩, rfl⟩ := P.endEquiv.symm.surjective y
  simp only [Equiv.apply_symm_apply] at he
  subst he
  have hne : β ≠ β' := fun h => hxy (by rw [h])
  simp only [boxPoint, edgeTwist, Equiv.apply_symm_apply]
  rw [((P.edgeChart_isPositiveEmbeddingOn e).injOn.eq_iff (mem_univ _) (mem_univ _))]
  cases β <;> cases β' <;> simp only [ne_eq, not_true_eq_false] at hne
  · exact m.endMap_eq_iff _ q hq q' hq'
  · rw [eq_comm, m.endMap_eq_iff _ q' hq' q hq]
    constructor <;> intro h <;> rw [h, stdFlip_stdFlip]

/-- Two points of star charts have the same image only as the same point or as partners in the
boxes at the two ends of an edge. -/
theorem chart_eq_iff {v w : Fin P.numConstituents} {p p' : ℝ × ℂ}
    (hp : p ∈ starDomain (P.kind v)) (hp' : p' ∈ starDomain (P.kind w)) :
    m.chart P v p = m.chart P w p' ↔ (v = w ∧ p = p') ∨
      ∃ x y : Σ v, Fin (P.kind v).numEnds, x ≠ y ∧ (P.endEquiv x).1 = (P.endEquiv y).1 ∧
        x.1 = v ∧ y.1 = w ∧ ∃ q ∈ stdOverlap, p = slotRot (endSlotOf _ x.2) q ∧
          p' = slotRot (endSlotOf _ y.2) (stdFlip (m.edgeTwist P (P.endEquiv x).1) q) := by
  constructor
  · intro h
    have key : ∀ {v w : Fin P.numConstituents} {p : ℝ × ℂ} (j : Fin (P.kind w).numEnds)
        {q : ℝ × ℂ}, p ∈ m.body (P.kind v) → q ∈ stdOverlap →
        m.chart P v p = m.boxPoint P ⟨w, j⟩ q → ∃ j', p ∈ endBox (P.kind v) j' := by
      intro v w p j q hp hq h
      rw [m.chart_of_mem hp] at h
      obtain ⟨j', hje, _, ⟨r, hr, rfl⟩, e'⟩ := by
        simpa only [mem_iUnion] using P.inter_subset v (P.endEquiv ⟨w, j⟩).1
          ⟨mem_image_of_mem _ (m.mapsTo_bodyMap _ hp),
            h ▸ mem_image_of_mem _ (m.mapsTo_endMap _ _ hq)⟩
      have hed : m.endMap (edgeData P (P.endEquiv ⟨v, j'⟩).1) (P.endEquiv ⟨w, j⟩).2 q =
          edgeTurn (P.endEquiv ⟨v, j'⟩).2
            (joinMap (edgeData P (P.endEquiv ⟨v, j'⟩).1 (P.endEquiv ⟨v, j'⟩).2).2 r) := by
        rw [edgeData_endEquiv P ⟨v, j'⟩]
        refine (P.edgeChart_isPositiveEmbeddingOn (P.endEquiv ⟨v, j'⟩).1).injOn (mem_univ _)
          (mem_univ _) ?_
        rw [← joined_reversalAt P ⟨v, j'⟩ hr, e', h, boxPoint, hje]
      have hd : (P.kind v).turn j' r ∈ (P.kind v).domain :=
        (Constituent.turn_mem _ j' ⟨⟨by linarith [hr.1.1], hr.1.2⟩, hr.2⟩
          (by nlinarith [hr.1.1, sq_nonneg (r 1)])).2
      exact ⟨j', m.mem_endBox _ j' p hp r hr _ _ (congrArg Prod.fst
          (edgeData_endEquiv P ⟨v, j'⟩)) _ q
        hq hed
        ((P.constituentChart_isPositiveEmbeddingOn v).injOn (m.bodyMap_mem_domain hp) hd e'.symm)⟩
    have boxes : ∀ (i : Fin (P.kind v).numEnds) (j : Fin (P.kind w).numEnds) {q q' : ℝ × ℂ},
        q ∈ stdOverlap → q' ∈ stdOverlap → p = slotRot (endSlotOf _ i) q →
        p' = slotRot (endSlotOf _ j) q' → m.boxPoint P ⟨v, i⟩ q = m.boxPoint P ⟨w, j⟩ q' →
        (v = w ∧ p = p') ∨
          ∃ x y : Σ v, Fin (P.kind v).numEnds, x ≠ y ∧ (P.endEquiv x).1 = (P.endEquiv y).1 ∧
            x.1 = v ∧ y.1 = w ∧ ∃ q ∈ stdOverlap, p = slotRot (endSlotOf _ x.2) q ∧
              p' = slotRot (endSlotOf _ y.2) (stdFlip (m.edgeTwist P (P.endEquiv x).1) q) := by
      intro i j q q' hq hq' hpi hpj he
      have hedge : (P.endEquiv ⟨v, i⟩).1 = (P.endEquiv ⟨w, j⟩).1 := by
        by_contra hne
        exact disjoint_left.1 (P.edges_disjoint hne) (mem_image_of_mem _ (m.mapsTo_endMap _ _ hq))
          ⟨_, m.mapsTo_endMap _ _ hq', he.symm⟩
      by_cases hxy : (⟨v, i⟩ : Σ v, Fin (P.kind v).numEnds) = ⟨w, j⟩
      · obtain ⟨rfl, hij⟩ := Sigma.mk.inj_iff.1 hxy
        obtain rfl := eq_of_heq hij
        have := m.injOn_endMap _ _ hq hq'
          ((P.edgeChart_isPositiveEmbeddingOn _).injOn (mem_univ _) (mem_univ _) he)
        exact Or.inl ⟨rfl, by rw [hpi, hpj, this]⟩
      · exact Or.inr ⟨_, _, hxy, hedge, rfl, rfl, q, hq, hpi,
          by rw [← (m.boxPoint_eq_iff hedge hxy hq hq').1 he]; exact hpj⟩
    obtain hA | ⟨i, q, hq, hpi⟩ := m.mem_body_or_box hp <;>
      obtain hB | ⟨j, q', hq', hpj⟩ := m.mem_body_or_box hp'
    · have h' := h
      rw [m.chart_of_mem hA, m.chart_of_mem hB] at h'
      have hvw : v = w := by
        by_contra hne
        exact disjoint_left.1 (P.constituents_disjoint hne)
          (mem_image_of_mem _ (m.mapsTo_bodyMap _ hA))
          ⟨_, m.mapsTo_bodyMap _ hB, h'.symm⟩
      subst hvw
      exact Or.inl ⟨rfl, m.injOn_bodyMap _ hA hB ((P.constituentChart_isPositiveEmbeddingOn v).injOn
        (m.bodyMap_mem_domain hA) (m.bodyMap_mem_domain hB) h')⟩
    · rw [← hpj] at h
      rw [m.chart_slotRot w j hq'] at h
      obtain ⟨i, q, hq, hpi⟩ := key j hA hq' h
      rw [← hpi, m.chart_slotRot v i hq] at h
      exact boxes i j hq hq' hpi.symm hpj.symm h
    · rw [← hpi, m.chart_slotRot v i hq] at h
      obtain ⟨j, q', hq', hpj⟩ := key i hB hq h.symm
      rw [← hpj, m.chart_slotRot w j hq'] at h
      exact boxes i j hq hq' hpi.symm hpj.symm h
    · rw [← hpi, ← hpj, m.chart_slotRot v i hq, m.chart_slotRot w j hq'] at h
      exact boxes i j hq hq' hpi.symm hpj.symm h
  · rintro (⟨rfl, rfl⟩ | ⟨⟨v', i⟩, ⟨w', j⟩, hne, he, rfl, rfl, q, hq, rfl, rfl⟩)
    · rfl
    · rw [m.chart_slotRot v' i hq, m.chart_slotRot w' j (stdOverlap_stdFlip_mem _ hq)]
      exact (m.boxPoint_eq_iff he hne hq (stdOverlap_stdFlip_mem _ hq)).2 rfl

end Clasper.StarModel
