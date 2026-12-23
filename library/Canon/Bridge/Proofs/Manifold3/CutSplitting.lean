/-
The core of a cut frame splits the manifold along the surface.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.Manifold3.Hierarchy.SplittingMap
import Canon.Lemmas.TopManifold.Corner
import Canon.Lemmas.TopManifold.SubmanifoldBoundary
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore

/-!
# The splitting map of a cut frame

The core of a cut frame is what is left of the manifold off the open slab of half width one.
Collapsing the levels `1 ≤ |t| ≤ 2` onto `0 ≤ |t| ≤ 2` maps it onto the manifold, glues its two
copies of the surface and is injective elsewhere.  The boundary of the core consists of the old
boundary and the two copies.

## Main results

* `Manifold3.exists_isSplitting_cutCore`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Manifold3

/-- The levels of half width one are collapsed to zero, those of half width two or more kept. -/
private def collapse (t : ℝ) : ℝ :=
  max (min (2 * t - 2) t) 0 + min (max (2 * t + 2) t) 0

private theorem collapse_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    collapse t = max (min (2 * t - 2) t) 0 := by
  rw [collapse, min_eq_right (le_max_of_le_right ht), add_zero]

private theorem collapse_neg (t : ℝ) : collapse (-t) = -collapse t := by
  simp only [collapse, max_def, min_def]
  split_ifs <;> linarith

private theorem collapse_of_two_le {t : ℝ} (ht : 2 ≤ |t|) : collapse t = t := by
  simp only [collapse, max_def, min_def]
  rcases le_abs.1 ht with h | h <;> split_ifs <;> linarith

private theorem collapse_eq_zero {t : ℝ} (ht : |t| ≤ 1) : collapse t = 0 := by
  obtain ⟨h1, h2⟩ := abs_le.1 ht
  simp only [collapse, max_def, min_def]
  split_ifs <;> linarith

private theorem collapse_mem {t : ℝ} (ht : t ∈ Ioo (-3 : ℝ) 3) :
    collapse t ∈ Ioo (-3 : ℝ) 3 := by
  simp only [collapse, max_def, min_def]
  constructor <;> split_ifs <;> linarith [ht.1, ht.2]

private theorem collapse_of_one_le {t : ℝ} (ht : 1 ≤ t) : collapse t = min (2 * t - 2) t := by
  rw [collapse_of_nonneg (zero_le_one.trans ht), max_eq_left (le_min (by linarith) (by linarith))]

private theorem collapse_pos {t : ℝ} (ht : 1 < t) : 0 < collapse t := by
  rw [collapse_of_one_le ht.le]
  exact lt_min (by linarith) (by linarith)

private theorem abs_le_one_of_collapse {t : ℝ} (h : collapse t = 0) : |t| ≤ 1 := by
  by_contra hlt
  rcases lt_abs.1 (not_le.1 hlt) with h1 | h1
  · exact (collapse_pos h1).ne' h
  · exact (collapse_pos h1).ne' (by rw [collapse_neg, h, neg_zero])

private theorem collapse_injOn {a b : ℝ} (ha : 1 < |a|) (hb : 1 < |b|)
    (h : collapse a = collapse b) : a = b := by
  have key : ∀ a b : ℝ, 1 < a → 1 < b → collapse a = collapse b → a = b := fun a b ha hb h => by
    rw [collapse_of_one_le ha.le, collapse_of_one_le hb.le] at h
    simp only [min_def] at h
    split_ifs at h <;> linarith
  rcases lt_abs.1 ha with h1 | h1 <;> rcases lt_abs.1 hb with h2 | h2
  · exact key a b h1 h2 h
  · linarith [collapse_pos h1, collapse_pos h2, collapse_neg b]
  · linarith [collapse_pos h1, collapse_pos h2, collapse_neg a]
  · exact neg_inj.1 (key (-a) (-b) h1 h2 (by rw [collapse_neg, collapse_neg, h]))

private theorem exists_collapse_eq {u : ℝ} (hu : u ∈ Ioo (-3 : ℝ) 3) :
    ∃ t ∈ Ioo (-3 : ℝ) 3, 1 ≤ |t| ∧ collapse t = u := by
  rcases le_total 0 u with h | h
  · refine ⟨max u (u / 2 + 1), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact lt_max_of_lt_left (by linarith [hu.1])
    · exact max_lt hu.2 (by linarith [hu.2])
    · exact le_abs.2 (Or.inl (le_max_of_le_right (by linarith)))
    · rw [collapse_of_nonneg (le_max_of_le_left h)]
      simp only [max_def, min_def]
      split_ifs <;> linarith
  · refine ⟨-max (-u) (-u / 2 + 1), ⟨?_, ?_⟩, ?_, ?_⟩
    · exact neg_lt_neg (max_lt (by linarith [hu.1]) (by linarith [hu.1]))
    · exact neg_lt.1 (lt_max_of_lt_left (by linarith [hu.2]))
    · rw [abs_neg]
      exact le_abs.2 (Or.inl (le_max_of_le_right (by linarith)))
    · rw [collapse_neg, collapse_of_nonneg (le_max_of_le_left (neg_nonneg.2 h))]
      simp only [max_def, min_def]
      split_ifs <;> linarith

/-- Over a point of a proper surface the bottom of the product with the unit interval is a
boundary point. -/
private theorem mem_boundary_prod_bottom {M : Type*} [TopologicalSpace M] {S : Set M}
    (hS : TopManifold.IsProperSubmanifold 3 2 S) (s : S) :
    ((s, 0) : S × unitInterval) ∈ TopManifold.boundary 3 (S × unitInterval) := by
  have h0 : (0 : unitInterval) ∈ TopManifold.boundary 1 unitInterval := by
    rw [TopManifold.boundary_unitInterval]
    exact Or.inl rfl
  rcases hS.2.2 s s.2 with h | h
  · obtain ⟨φ, hφ⟩ := h.exists_chart_subtype hS.1 s.2
    exact (TopManifold.mem_boundary_prod_iff' (k := 1) (m := 2) ⟨φ, hφ⟩
      (TopManifold.exists_halfSpaceChart_unitInterval 0)).2 h0
  · obtain ⟨φ, hφ, -⟩ := h.exists_chart_subtype hS.1 s.2
    exact (TopManifold.mem_boundary_prod_iff_of_halfSpace_charts (k := 2) ⟨φ, hφ⟩
      (TopManifold.exists_halfSpaceChart_unitInterval 0)).2 (Or.inr h0)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}

omit [T2Space M] [CompactSpace M] in
/-- The points of the core just off the copy at level `σ = ±1` form a product with a half-open
interval, so the copy lies in the boundary of the core. -/
private theorem slab_mem_boundary_cutCore (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (D : Canon.CutFrame S) {σ : ℝ} (hσ : |σ| = 1) {p : S × Ioo (-3 : ℝ) 3}
    (hp : (p.2 : ℝ) = σ) (hmem : D.slab p ∈ D.cutCore) :
    (⟨D.slab p, hmem⟩ : D.cutCore) ∈ TopManifold.boundary 3 D.cutCore := by
  let lev : unitInterval → Ioo (-3 : ℝ) 3 := fun u => ⟨σ * (1 + u), abs_lt.1 (by
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2])⟩
  have habs : ∀ u : unitInterval, |(lev u : ℝ)| = 1 + u := fun u => by
    show |σ * (1 + (u : ℝ))| = _
    rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [u.2.1])]
  have hlev : Continuous lev := by fun_prop
  have hlevi : Injective lev := fun u v h => Subtype.ext (by
    have h' : σ * (1 + (u : ℝ)) = σ * (1 + v) := congrArg Subtype.val h
    have := mul_left_cancel₀ (fun h0 : σ = 0 => by simp [h0] at hσ) h'
    linarith)
  let O : Set (S × unitInterval) := {q | (q.2 : ℝ) < 1}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  let g : S × unitInterval → D.cutCore := fun q => ⟨D.slab (q.1, lev q.2), fun h => by
    have h' : |(lev q.2 : ℝ)| < 1 := (D.isOpenEmbedding.injective.mem_set_image).1 h
    rw [habs] at h'
    linarith [q.2.2.1]⟩
  have hg : IsEmbedding g := .of_comp (by
      have := D.isOpenEmbedding.continuous
      fun_prop) continuous_subtype_val
    (D.isOpenEmbedding.isEmbedding.comp
      (IsEmbedding.id.prodMap (hlev.isClosedEmbedding hlevi).isEmbedding))
  have hgO : IsOpenEmbedding (fun q : O => g q) := by
    refine ⟨hg.comp IsEmbedding.subtypeVal, ?_⟩
    have hrange : range (fun q : O => g q) =
        Subtype.val ⁻¹' (D.slab '' {q | σ * (q.2 : ℝ) ∈ Ioo (0 : ℝ) 2}) := by
      have hσ2 : σ * σ = 1 := by rw [← abs_mul_abs_self σ, hσ, one_mul]
      ext x
      constructor
      · rintro ⟨⟨q, hq : (q.2 : ℝ) < 1⟩, rfl⟩
        refine ⟨(q.1, lev q.2), ?_, rfl⟩
        show σ * (σ * (1 + (q.2 : ℝ))) ∈ Ioo (0 : ℝ) 2
        rw [← mul_assoc, hσ2, one_mul]
        constructor <;> linarith [q.2.2.1]
      · rintro ⟨⟨s, t⟩, ht : σ * (t : ℝ) ∈ Ioo (0 : ℝ) 2, hx⟩
        have h1 : 1 ≤ σ * (t : ℝ) := by
          rw [← abs_of_pos ht.1, abs_mul, hσ, one_mul]
          exact not_lt.1 fun h => x.2 ⟨(s, t), h, hx⟩
        refine ⟨⟨(s, ⟨σ * t - 1, by linarith, by linarith [ht.2]⟩),
          show σ * (t : ℝ) - 1 < 1 by linarith [ht.2]⟩, Subtype.ext ?_⟩
        refine Eq.trans ?_ hx
        exact congrArg D.slab (Prod.ext rfl (Subtype.ext
          (show σ * (1 + (σ * (t : ℝ) - 1)) = t by
            rw [add_sub_cancel, ← mul_assoc, hσ2, one_mul])))
    rw [hrange]
    exact (D.isOpenEmbedding.isOpenMap _ (isOpen_Ioo.preimage (by fun_prop))).preimage
      continuous_subtype_val
  have h := (TopManifold.mem_boundary_iff_of_isOpenEmbedding hgO
    ⟨(p.1, 0), show ((0 : unitInterval) : ℝ) < 1 by norm_num⟩).2
    ((TopManifold.mem_boundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal _).1
      (mem_boundary_prod_bottom hS p.1))
  convert h using 1
  exact Subtype.ext (congrArg D.slab (Prod.ext rfl (Subtype.ext
    (show (p.2 : ℝ) = σ * (1 + (0 : ℝ)) by rw [hp, add_zero, mul_one]))))

/-- **The core of a cut frame splits the manifold along the surface.**  It maps onto the manifold,
glues its two copies of the surface, fixes what is off the slab of half width two, and its
boundary is the old one with the two copies. -/
theorem exists_isSplitting_cutCore (hS : TopManifold.IsProperSubmanifold 3 2 S)
    (D : Canon.CutFrame S) :
    ∃ (q : D.cutCore → M) (A B : Set D.cutCore), IsSplitting q S A B ∧
      ∀ x : D.cutCore, (x : M) ∉ D.slab '' {p | |(p.2 : ℝ)| < 2} → q x = x := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.2.1.isCompact
  let g : S × Ioo (-3 : ℝ) 3 → M := fun p => D.slab (p.1, ⟨collapse p.2, collapse_mem p.2.2⟩)
  let Q : M → M := extend D.slab g id
  have hQin : ∀ p, Q (D.slab p) = D.slab (p.1, ⟨collapse p.2, collapse_mem p.2.2⟩) := fun p =>
    D.isOpenEmbedding.injective.extend_apply _ _ p
  have hQout : ∀ x ∉ range D.slab, Q x = x := fun x hx => extend_apply' _ _ _ hx
  have hQfix : ∀ x ∉ D.slab '' {p | |(p.2 : ℝ)| < 2}, Q x = x := fun x hx => by
    by_cases hr : x ∈ range D.slab
    · obtain ⟨p, rfl⟩ := hr
      rw [hQin]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext
        (collapse_of_two_le (not_lt.1 fun h => hx ⟨p, h, rfl⟩))))
    · exact hQout x hr
  have hQc : Continuous Q :=
    Canon.continuous_extend_of_isOpenEmbedding D.isOpenEmbedding
      (by
        have := D.isOpenEmbedding.continuous
        have : Continuous collapse := by unfold collapse; fun_prop
        fun_prop)
      continuous_id (D.isClosed_slab_image_le hS.2.1 (b := 2) (by norm_num))
      (image_subset_range _ _) fun p hp => congrArg D.slab (Prod.ext rfl (Subtype.ext
        (collapse_of_two_le (show (2 : ℝ) ≤ |(p.2 : ℝ)| from
          le_of_lt (not_le.1 fun h => hp ⟨p, h, rfl⟩)))))
  have hQS : ∀ p, Q (D.slab p) ∈ S ↔ |(p.2 : ℝ)| ≤ 1 := fun p => by
    rw [hQin]
    constructor
    · intro h
      exact abs_le_one_of_collapse (congrArg (fun r : S × Ioo (-3 : ℝ) 3 => (r.2 : ℝ))
        (D.isOpenEmbedding.injective ((D.slab_zero ⟨_, h⟩).symm)))
    · intro h
      rw [show (⟨collapse p.2, collapse_mem p.2.2⟩ : Ioo (-3 : ℝ) 3) = ⟨0, by norm_num⟩ from
        Subtype.ext (collapse_eq_zero h), D.slab_zero]
      exact p.1.2
  have hSrange : S ⊆ range D.slab := fun x hx => ⟨_, D.slab_zero ⟨x, hx⟩⟩
  have hcore : ∀ p, D.slab p ∈ D.cutCore ↔ 1 ≤ |(p.2 : ℝ)| := fun p => by
    rw [Canon.CutFrame.cutCore, mem_compl_iff, D.isOpenEmbedding.injective.mem_set_image]
    exact not_lt (a := |(p.2 : ℝ)|) (b := 1)
  let lev : ℝ → Set D.cutCore := fun σ => Subtype.val ⁻¹' (D.slab '' {p | (p.2 : ℝ) = σ})
  have hclosed : ∀ σ ∈ Ioo (-3 : ℝ) 3, IsClosed (lev σ) := fun σ hσ => by
    have himg : D.slab '' {p | (p.2 : ℝ) = σ} = range fun s : S => D.slab (s, ⟨σ, hσ⟩) := by
      ext x
      constructor
      · rintro ⟨⟨s, t⟩, ht : (t : ℝ) = σ, hx⟩
        refine ⟨s, Eq.trans ?_ hx⟩
        exact congrArg D.slab (Prod.ext rfl (Subtype.ext ht.symm))
      · rintro ⟨s, hx⟩
        exact ⟨(s, ⟨σ, hσ⟩), rfl, hx⟩
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [himg]
    exact (isCompact_range (D.isOpenEmbedding.continuous.comp (by fun_prop))).isClosed
  have hinjlev : ∀ σ, InjOn (fun x : D.cutCore => Q x) (lev σ) := by
    rintro σ x ⟨p, hp : (p.2 : ℝ) = σ, hpx⟩ y ⟨r, hr : (r.2 : ℝ) = σ, hry⟩ h
    have hpr : p = r := by
      have h' : Q x = Q y := h
      rw [← hpx, ← hry, hQin, hQin] at h'
      exact Prod.ext (congrArg Prod.fst (D.isOpenEmbedding.injective h') : _)
        (Subtype.ext (hp.trans hr.symm))
    exact Subtype.ext (by rw [← hpx, ← hry, hpr])
  have himglev : ∀ σ : ℝ, |σ| = 1 → (fun x : D.cutCore => Q x) '' lev σ = S := fun σ hσ => by
    ext x
    constructor
    · rintro ⟨y, ⟨p, hp : (p.2 : ℝ) = σ, hpy⟩, rfl⟩
      show Q y ∈ S
      rw [← hpy, hQS, hp, hσ]
    · intro hx
      have hσ3 : σ ∈ Ioo (-3 : ℝ) 3 := abs_lt.1 (by rw [hσ]; norm_num)
      refine ⟨⟨D.slab (⟨x, hx⟩, ⟨σ, hσ3⟩), (hcore _).2 hσ.ge⟩, ⟨_, rfl, rfl⟩, ?_⟩
      show Q _ = x
      rw [hQin, show (⟨collapse σ, collapse_mem hσ3⟩ : Ioo (-3 : ℝ) 3) = ⟨0, by norm_num⟩ from
        Subtype.ext (collapse_eq_zero hσ.le), D.slab_zero]
  have hpre : (fun x : D.cutCore => Q x) ⁻¹' S = lev 1 ∪ lev (-1) := by
    ext ⟨x, hx⟩
    constructor
    · intro h
      by_cases hr : x ∈ range D.slab
      · obtain ⟨p, rfl⟩ := hr
        rcases abs_eq (zero_le_one' ℝ) |>.1 (le_antisymm ((hQS p).1 h) ((hcore p).1 hx)) with h' | h'
        · exact Or.inl ⟨p, h', rfl⟩
        · exact Or.inr ⟨p, h', rfl⟩
      · have h' : Q x ∈ S := h
        rw [hQout x hr] at h'
        exact absurd (hSrange h') hr
    · rintro (⟨p, hp : (p.2 : ℝ) = _, hpx⟩ | ⟨p, hp : (p.2 : ℝ) = _, hpx⟩) <;>
      · show Q x ∈ S
        rw [← show D.slab p = x from hpx, hQS, hp]
        norm_num
  refine ⟨fun x => Q x, lev 1, lev (-1),
    { continuous := hQc.comp continuous_subtype_val
      surjective := fun y => ?_
      isClosed_left := hclosed 1 (by norm_num)
      isClosed_right := hclosed (-1) (by norm_num)
      disjoint := ?_
      image_left := himglev 1 abs_one
      image_right := himglev (-1) (by norm_num)
      injOn_left := hinjlev 1
      injOn_right := hinjlev (-1)
      preimage_eq := hpre
      injOn_compl := ?_
      boundary_eq := ?_ }, fun x hx => hQfix x hx⟩
  · by_cases hy : y ∈ range D.slab
    · obtain ⟨⟨s, u⟩, rfl⟩ := hy
      obtain ⟨t, ht, ht1, htu⟩ := exists_collapse_eq u.2
      refine ⟨⟨D.slab (s, ⟨t, ht⟩), (hcore _).2 ht1⟩, ?_⟩
      show Q _ = _
      rw [hQin]
      exact congrArg D.slab (Prod.ext rfl (Subtype.ext htu))
    · exact ⟨⟨y, fun h => hy (image_subset_range _ _ h)⟩, hQout y hy⟩
  · refine disjoint_left.2 ?_
    rintro x ⟨p, hp : (p.2 : ℝ) = 1, hpx⟩ ⟨r, hr : (r.2 : ℝ) = -1, hrx⟩
    rw [D.isOpenEmbedding.injective (hpx.trans hrx.symm), hr] at hp
    norm_num at hp
  · rintro ⟨x, hx⟩ hxS ⟨y, hy⟩ hyS h
    have h' : Q x = Q y := h
    refine Subtype.ext ?_
    show x = y
    by_cases hr : x ∈ range D.slab <;> by_cases hr' : y ∈ range D.slab
    · obtain ⟨p, rfl⟩ := hr
      obtain ⟨r, rfl⟩ := hr'
      rw [hQin, hQin] at h'
      have e := D.isOpenEmbedding.injective h'
      refine congrArg D.slab (Prod.ext (congrArg Prod.fst e : _) (Subtype.ext ?_))
      exact collapse_injOn (lt_of_not_ge fun hle => hxS ((hQS p).2 hle))
        (lt_of_not_ge fun hle => hyS ((hQS r).2 hle))
        (congrArg (fun z : S × Ioo (-3 : ℝ) 3 => (z.2 : ℝ)) e)
    · obtain ⟨p, rfl⟩ := hr
      rw [hQin, hQout y hr'] at h'
      exact absurd ⟨_, h'⟩ hr'
    · obtain ⟨r, rfl⟩ := hr'
      rw [hQin, hQout x hr] at h'
      exact absurd ⟨_, h'.symm⟩ hr
    · rwa [hQout x hr, hQout y hr'] at h'
  · have hbd : ∀ x, Q x ∈ TopManifold.boundary 3 M ↔ x ∈ TopManifold.boundary 3 M := fun x => by
      rw [TopManifold.boundary_eq_other_of_chartedSpace]
      by_cases hr : x ∈ range D.slab
      · obtain ⟨p, rfl⟩ := hr
        rw [hQin, D.slab_mem_boundary, D.slab_mem_boundary]
      · rw [hQout x hr]
    have hlevbd : ∀ σ : ℝ, |σ| = 1 → lev σ ⊆ TopManifold.boundary 3 D.cutCore := by
      rintro σ hσ ⟨_, hx⟩ ⟨p, hp : (p.2 : ℝ) = σ, rfl⟩
      exact slab_mem_boundary_cutCore hS D hσ hp hx
    let W : Set M := (D.slab '' {p | |(p.2 : ℝ)| ≤ 1})ᶜ
    have hW : IsOpen W := (D.isClosed_slab_image_le hS.2.1 (by norm_num)).isOpen_compl
    have hWcore : W ⊆ D.cutCore :=
      compl_subset_compl.2 (image_mono fun p (hp : |(p.2 : ℝ)| < 1) => hp.le)
    have hincl : IsOpenEmbedding (inclusion hWcore) := by
      refine ⟨IsEmbedding.inclusion hWcore, ?_⟩
      rw [range_inclusion]
      exact hW.preimage continuous_subtype_val
    ext x
    by_cases hx : x ∈ lev 1 ∪ lev (-1)
    · refine iff_of_true ?_ ?_
      · rcases hx with hx | hx
        · exact hlevbd 1 abs_one hx
        · exact hlevbd (-1) (by norm_num) hx
      · rw [union_assoc]
        exact Or.inr hx
    · rw [union_assoc, mem_union, or_iff_left hx, mem_preimage, hbd]
      have hxW : (x : M) ∈ W := by
        rintro ⟨p, hp : |(p.2 : ℝ)| ≤ 1, hpx⟩
        have h1 := le_antisymm hp ((hcore p).1 (hpx ▸ x.2))
        rcases (abs_eq (zero_le_one' ℝ)).1 h1 with h | h
        · exact hx (Or.inl ⟨p, h, hpx⟩)
        · exact hx (Or.inr ⟨p, h, hpx⟩)
      exact (TopManifold.mem_boundary_iff_of_isOpenEmbedding hincl ⟨x, hxW⟩).trans
        (TopManifold.mem_boundary_iff_of_isOpenEmbedding hW.isOpenEmbedding_subtypeVal
          ⟨x, hxW⟩).symm

end Manifold3

end
