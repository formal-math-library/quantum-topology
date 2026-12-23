/-
The state circles of a plane diagram with boxes are Jordan curves.
-/
import Canon.Knot.StateSurface.Proofs.Model.Height
import Canon.Lemmas.Jordan.PlaneSchoenflies
import Canon.Other.Proofs.Lemmas.Topology.OneManifoldCircle

/-!
# The state circles over boxes

The all-`A` state circles over a system of boxes are the curves of the diagram off the boxes with
the two corner segments in each box. Near each of its points this compact set is an open arc, so
it falls into finitely many Jordan curves, each of which is the unit circle up to a homeomorphism
of the plane.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.stateCurves`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs`: the curves with homeomorphisms of the plane.

## Main results

* `SkeinStructure.StateSurface.exists_circles_of_hasArcs`
* `SkeinStructure.StateSurface.BoxSystem.nonempty_stateDiscs`
-/

open Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface

open Diagram Diagram.PlaneDiagram

/-- A set which near each of its points is the image of an open interval by an injective map is
made of arcs. -/
theorem hasArcs_of_local {X : Type*} [TopologicalSpace X] [T2Space X] {S : Set X}
    (h : ∀ q ∈ S, ∃ (g : ℝ → X) (a b t : ℝ), t ∈ Ioo a b ∧ ContinuousOn g (Icc a b) ∧
      InjOn g (Icc a b) ∧ MapsTo g (Icc a b) S ∧ g t = q ∧ ∃ W ∈ 𝓝 q, W ∩ S ⊆ g '' Ioo a b) :
    Canon.HasArcs ↥S := by
  rintro ⟨q, hq⟩
  obtain ⟨g, a, b, t, ht, hgc, hgi, hgS, rfl, W, hW, hWS⟩ := h q hq
  obtain ⟨V, hVW, hVo, htV⟩ := mem_nhds_iff.1 hW
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem (Ioo_mem_nhds ht.1 ht.2)
    ((hgc.continuousAt (Icc_mem_nhds ht.1 ht.2)).preimage_mem_nhds (hVo.mem_nhds htV)))
  set e := OpenPartialHomeomorph.univBall t η
  have hsrc : e.source = univ := OpenPartialHomeomorph.univBall_source t η
  have hes : ∀ s, e s ∈ Ioo a b ∧ g (e s) ∈ V := fun s => by
    have h1 := e.map_source (x := s) (by rw [hsrc]; trivial)
    rw [OpenPartialHomeomorph.univBall_target t hη] at h1
    exact hball h1
  refine ⟨fun s => ⟨g (e s), hgS (Ioo_subset_Icc_self (hes s).1)⟩, ?_, 0, ?_⟩
  · refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ fun U hU => ?_
    · refine (hgc.comp_continuous ?_ fun s => Ioo_subset_Icc_self (hes s).1).subtype_mk _
      exact OpenPartialHomeomorph.continuous_univBall t η
    · intro s s' he
      exact e.injOn (by rw [hsrc]; trivial) (by rw [hsrc]; trivial)
        (hgi (Ioo_subset_Icc_self (hes s).1) (Ioo_subset_Icc_self (hes s').1)
          (congrArg Subtype.val he))
    · have hO : IsOpen (e '' U) :=
        e.isOpen_image_of_subset_source hU (by rw [hsrc]; exact subset_univ _)
      have hK : IsClosed (g '' (Icc a b \ e '' U)) :=
        ((isCompact_Icc.diff hO).image_of_continuousOn (hgc.mono sdiff_subset)).isClosed
      refine isOpen_induced_iff.2 ⟨V ∩ (g '' (Icc a b \ e '' U))ᶜ, hVo.inter hK.isOpen_compl, ?_⟩
      ext ⟨p, hp⟩
      refine ⟨fun hpV => ?_, ?_⟩
      · obtain ⟨u, hu, hup⟩ := hWS ⟨hVW hpV.1, hp⟩
        by_cases hmem : u ∈ e '' U
        · obtain ⟨s, hs, hse⟩ := hmem
          exact ⟨s, hs, Subtype.ext (show g (e s) = p by rw [hse, hup])⟩
        · exact absurd ⟨u, ⟨Ioo_subset_Icc_self hu, hmem⟩, hup⟩ hpV.2
      · rintro ⟨s, hs, hse⟩
        have hgs : g (e s) = p := congrArg Subtype.val hse
        refine ⟨hgs ▸ (hes s).2, ?_⟩
        rintro ⟨u, ⟨hu, hun⟩, hup⟩
        exact hun ⟨s, hs, (hgi hu (Ioo_subset_Icc_self (hes s).1) (hup.trans hgs.symm)).symm⟩
  · exact Subtype.ext (by simp [e])

/-- The path through the corner segment on the side `s`, prolonged along the two axes. -/
def cornerPath (s τ : ℝ) : ℝ × ℝ := (max (1 - τ) 0 * s, -(s * max τ 0))

/-- The path through a corner is continuous. -/
theorem continuous_cornerPath (s : ℝ) : Continuous (cornerPath s) := by
  unfold cornerPath
  fun_prop

/-- Between `0` and `1` the path runs along the segment. -/
theorem cornerPath_of_mem {s τ : ℝ} (h : τ ∈ Icc (0 : ℝ) 1) :
    cornerPath s τ = ((1 - τ) * s, -(τ * s)) := by
  rw [cornerPath, max_eq_left (sub_nonneg.2 h.2), max_eq_left h.1, mul_comm s τ]

/-- The path through a corner stays in the wide square. -/
theorem cornerPath_mem_wide {s τ : ℝ} (hs : s = 1 ∨ s = -1) (h : τ ∈ Icc (-1 : ℝ) 2) :
    cornerPath s τ ∈ wide := by
  have h1 : max (1 - τ) 0 ≤ 2 := max_le (by linarith [h.1]) (by norm_num)
  have h2 : max τ 0 ≤ 2 := max_le h.2 (by norm_num)
  have h3 := le_max_right (1 - τ) 0
  have h4 := le_max_right τ 0
  rcases hs with rfl | rfl <;>
    exact ⟨⟨by simp only [cornerPath]; linarith, by simp only [cornerPath]; linarith⟩,
      by simp only [cornerPath]; linarith, by simp only [cornerPath]; linarith⟩

/-- The path through a corner is injective, and the paths of the two sides do not meet. -/
theorem cornerPath_injective {s s' τ τ' : ℝ} (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (h : cornerPath s τ = cornerPath s' τ') : s = s' ∧ τ = τ' := by
  simp only [cornerPath, Prod.ext_iff] at h
  obtain ⟨h1, h2⟩ := h
  rcases le_total τ 0 with a | a <;> rcases le_total τ' 0 with b | b <;>
    rcases le_total τ 1 with c | c <;> rcases le_total τ' 1 with d | d <;>
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;>
    simp only [max_eq_left, max_eq_right, a, b, c, d, sub_nonneg, sub_nonpos] at h1 h2 <;>
    first
      | exact ⟨rfl, by linarith⟩
      | exfalso; linarith

/-- The coordinates of a path through a corner add up to at least one. -/
theorem one_le_cornerPath {s τ : ℝ} (hs : s = 1 ∨ s = -1) :
    1 ≤ |(cornerPath s τ).1| + |(cornerPath s τ).2| := by
  have h1 : |(cornerPath s τ).1| = max (1 - τ) 0 := by
    rcases hs with rfl | rfl <;> simp [cornerPath]
  have h2 : |(cornerPath s τ).2| = max τ 0 := by
    rcases hs with rfl | rfl <;> simp [cornerPath]
  rw [h1, h2]
  linarith [le_max_left (1 - τ) 0, le_max_left τ 0]

/-- A compact set of the plane made of arcs is finitely many Jordan curves, each the unit circle up
to a homeomorphism of the plane. -/
theorem exists_circles_of_hasArcs {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C)
    (hX : Canon.HasArcs ↥C) :
    ∃ (m : ℕ) (h : Fin m → ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)),
      (Pairwise fun j k => Disjoint (h j '' sphere 0 1) (h k '' sphere 0 1)) ∧
      ⋃ j, h j '' sphere 0 1 = C := by
  classical
  have : CompactSpace ↥C := isCompact_iff_compactSpace.1 hC
  have : LocallyConnectedSpace ↥C := hX.locallyConnectedSpace
  have : Finite (ConnectedComponents ↥C) := finite_of_compact_of_discrete
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (ConnectedComponents ↥C)
  set ι : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr.toHomeomorph
  have hcomp : ∀ j : Fin m, ∃ h : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2),
      h '' sphere 0 1 = Subtype.val '' (ConnectedComponents.mk ⁻¹' {e.symm j}) := by
    intro j
    obtain ⟨z, hz⟩ := ConnectedComponents.surjective_coe (e.symm j)
    obtain ⟨f⟩ := (hX.connectedComponent_circle z).2
    have hJ : Jordan.IsJordanCurve (ι.symm '' (Subtype.val '' connectedComponent z)) := by
      refine ⟨fun ζ => ι.symm ((f.symm ζ : ↥C) : EuclideanSpace ℝ (Fin 2)),
        by fun_prop,
        fun a b hab => f.symm.injective (Subtype.ext (Subtype.ext (ι.symm.injective hab))),
        ?_⟩
      rw [← image_comp]
      ext w
      constructor
      · rintro ⟨ζ, rfl⟩
        exact ⟨(f.symm ζ : ↥C), (f.symm ζ).2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨f ⟨p, hp⟩, by simp⟩
    obtain ⟨Ψ, hΨ⟩ := hJ.exists_homeomorph_image_eq_sphere
    refine ⟨Ψ.symm.trans ι, ?_⟩
    rw [← hz, connectedComponents_preimage_singleton, ← hΨ, ← image_comp, ← image_comp]
    refine (image_congr' (g := id) fun p => ?_).trans (image_id _)
    simp
  choose h hh using hcomp
  refine ⟨m, h, fun j k hjk => ?_, ?_⟩
  · show Disjoint (h j '' sphere 0 1) (h k '' sphere 0 1)
    rw [hh, hh, disjoint_image_iff Subtype.val_injective]
    exact (disjoint_singleton.2 fun he => hjk (e.symm.injective he)).preimage _
  · simp only [hh]
    refine Subset.antisymm ?_ fun q hq => ?_
    · exact iUnion_subset fun j => Subtype.coe_image_subset _ _
    · exact mem_iUnion.2 ⟨e (ConnectedComponents.mk ⟨q, hq⟩), ⟨q, hq⟩, by simp, rfl⟩

variable {n : ℕ}

namespace BoxSystem

variable {D : PlaneDiagram n} (X : BoxSystem D)

/-- The all-`A` state circles: the curves off the boxes and the corner segments. -/
def stateCurves : Set (EuclideanSpace ℝ (Fin 2)) :=
  ((⋃ i, Set.range (D i)) \ ⋃ x, X.box x '' square) ∪ ⋃ x, X.box x '' cornerSegments

/-- The curves away from one box, with the corner segments of the other boxes. -/
def otherPart (x : D.crossings) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (⋃ i, D i '' {r | ¬ (i = X.overComp x ∧ r ∈ near (X.overParam x) (2 * X.unit)) ∧
      ¬ (i = X.underComp x ∧ r ∈ near (X.underParam x) (2 * X.unit))}) ∪
    ⋃ y ∈ {y : D.crossings | y ≠ x}, X.box y '' cornerSegments

/-- The corner segments are compact. -/
theorem isCompact_cornerSegments : IsCompact cornerSegments := by
  have : cornerSegments = (fun p : ℝ × ℝ => ((1 - p.2) * p.1, -(p.2 * p.1))) ''
      (({1, -1} : Set ℝ) ×ˢ Icc (0 : ℝ) 1) := by
    ext p
    constructor
    · rintro ⟨s, u, hs, hu, rfl⟩
      exact ⟨(s, u), ⟨hs.imp id id, hu⟩, rfl⟩
    · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
      exact ⟨s, u, hs.imp id id, hu, rfl⟩
  rw [this]
  exact ((Set.toFinite _).isCompact.prod isCompact_Icc).image (by fun_prop)

/-- The part away from a box is compact. -/
theorem isCompact_otherPart (x : D.crossings) : IsCompact (X.otherPart x) := by
  refine (isCompact_iUnion fun i => isCompact_image_periodic D i ?_ ?_).union
    ((Set.toFinite _).isCompact_biUnion fun y _ =>
      isCompact_cornerSegments.image (X.continuous_box y))
  · exact ((isOpen_const.and (isOpen_near _ _)).isClosed_compl).inter
      ((isOpen_const.and (isOpen_near _ _)).isClosed_compl)
  · exact fun r k h => ⟨fun h' => h.1 ⟨h'.1, near_periodic h'.2⟩,
      fun h' => h.2 ⟨h'.1, near_periodic h'.2⟩⟩

/-- The part away from a box does not meet the interior of its wide square. -/
theorem disjoint_otherPart {x : D.crossings} {p : ℝ × ℝ}
    (hp : p ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2) : X.box x p ∉ X.otherPart x := by
  have hpw : p ∈ wide := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self hp
  rintro (h | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    obtain ⟨r, hr, he⟩ := hi
    rcases X.axes_of_mem x hpw he with ⟨-, hsame⟩ | ⟨-, hsame⟩ <;> obtain ⟨hi, k, hk⟩ := hsame
    · refine hr.1 ⟨hi, k, ?_⟩
      rw [show r - X.overParam x - k * (2 * Real.pi) = X.unit * p.1 by linarith, abs_mul,
        abs_of_pos X.unit_pos]
      nlinarith [abs_lt.2 ⟨hp.1.1, hp.1.2⟩, X.unit_pos]
    · refine hr.2 ⟨hi, k, ?_⟩
      rw [show r - X.underParam x - k * (2 * Real.pi) = X.sgn x * (X.unit * p.2) by linarith,
        abs_mul, abs_mul, abs_of_pos X.unit_pos]
      rcases X.sgn_eq x with e | e <;> rw [e] <;>
        simp only [abs_neg, abs_one, one_mul] <;>
        nlinarith [abs_lt.2 ⟨hp.2.1, hp.2.2⟩, X.unit_pos]
  · obtain ⟨y, hy, q, hq, he⟩ := mem_iUnion₂.1 h
    refine disjoint_left.1 (X.disjoint_box hy) ⟨q, square_subset_wide ?_, rfl⟩ ⟨p, hpw, he.symm⟩
    obtain ⟨s, u, hs, hu, rfl⟩ := hq
    rcases hs with rfl | rfl <;>
      exact ⟨⟨by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩,
        by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩

/-- The state circles are the two paths through the corners of a box and the part away from it. -/
theorem stateCurves_subset (x : D.crossings) :
    X.stateCurves ⊆ (fun τ => X.box x (cornerPath 1 τ)) '' Ioo (-1) 2 ∪
      (fun τ => X.box x (cornerPath (-1) τ)) '' Ioo (-1) 2 ∪ X.otherPart x := by
  have he := X.unit_pos.ne'
  rintro q (⟨hq, hnb⟩ | hq)
  · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hq
    by_cases h1 : i = X.overComp x ∧ r ∈ near (X.overParam x) (2 * X.unit)
    · obtain ⟨rfl, k, hk⟩ := h1
      set u := (r - X.overParam x - k * (2 * Real.pi)) / X.unit with hu
      have hu2 : |u| < 2 := by
        rw [hu, abs_div, abs_of_pos X.unit_pos, div_lt_iff₀ X.unit_pos]
        exact hk
      have heq : D (X.overComp x) r = X.box x (u, 0) := by
        rw [X.box_fst]
        exact D.apply_eq_of_sameParam ⟨rfl, k, by rw [hu]; field_simp; ring⟩
      have hu1 : 1 < |u| := by
        by_contra h
        push Not at h
        exact hnb (mem_iUnion.2 ⟨x, (u, 0), ⟨⟨(abs_le.1 h).1, (abs_le.1 h).2⟩, by norm_num,
          by norm_num⟩, heq.symm⟩)
      rcases le_total 0 u with hs | hs
      · rw [abs_of_nonneg hs] at hu1 hu2
        refine Or.inl (Or.inl ⟨1 - u, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [heq]
        simp [cornerPath, hs, hu1.le]
      · rw [abs_of_nonpos hs] at hu1 hu2
        refine Or.inl (Or.inr ⟨1 + u, ⟨by linarith, by linarith⟩, ?_⟩)
        rw [heq]
        simp [cornerPath, hs, show 1 + u ≤ 0 by linarith]
    · by_cases h2 : i = X.underComp x ∧ r ∈ near (X.underParam x) (2 * X.unit)
      · obtain ⟨rfl, k, hk⟩ := h2
        set u := X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) / X.unit with hu
        have hu2 : |u| < 2 := by
          rw [hu, abs_div, abs_mul, abs_of_pos X.unit_pos, div_lt_iff₀ X.unit_pos]
          rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa using hk
        have heq : D (X.underComp x) r = X.box x (0, u) := by
          rw [X.box_snd]
          refine D.apply_eq_of_sameParam ⟨rfl, k, ?_⟩
          rw [hu, show X.sgn x * (X.unit * (X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) /
            X.unit)) = X.sgn x * X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) by field_simp,
            X.sgn_mul_sgn]
          ring
        have hu1 : 1 < |u| := by
          by_contra h
          push Not at h
          exact hnb (mem_iUnion.2 ⟨x, (0, u), ⟨⟨by norm_num, by norm_num⟩, (abs_le.1 h).1,
            (abs_le.1 h).2⟩, heq.symm⟩)
        rcases le_total 0 u with hs | hs
        · rw [abs_of_nonneg hs] at hu1 hu2
          refine Or.inl (Or.inr ⟨u, ⟨by linarith, hu2⟩, ?_⟩)
          rw [heq]
          simp [cornerPath, hs, hu1.le]
        · rw [abs_of_nonpos hs] at hu1 hu2
          refine Or.inl (Or.inl ⟨-u, ⟨by linarith, by linarith⟩, ?_⟩)
          rw [heq]
          simp [cornerPath, hs, show 1 + u ≤ 0 by linarith]
      · exact Or.inr (Or.inl (mem_iUnion.2 ⟨i, r, ⟨h1, h2⟩, rfl⟩))
  · obtain ⟨y, p, hp, rfl⟩ := mem_iUnion.1 hq
    by_cases hy : y = x
    · subst hy
      obtain ⟨s, u, hs, hu, rfl⟩ := hp
      have hu' : u ∈ Ioo (-1 : ℝ) 2 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rcases hs with rfl | rfl
      · exact Or.inl (Or.inl ⟨u, hu', by simp only [cornerPath_of_mem hu]⟩)
      · exact Or.inl (Or.inr ⟨u, hu', by simp only [cornerPath_of_mem hu]⟩)
    · exact Or.inr (Or.inr (mem_iUnion₂.2 ⟨y, hy, p, hp, rfl⟩))

/-- The paths through the corners lie in the state circles. -/
theorem box_cornerPath_mem (x : D.crossings) {s τ : ℝ} (hs : s = 1 ∨ s = -1)
    (hτ : τ ∈ Icc (-1 : ℝ) 2) : X.box x (cornerPath s τ) ∈ X.stateCurves := by
  by_cases h : τ ∈ Icc (0 : ℝ) 1
  · exact Or.inr (mem_iUnion.2 ⟨x, _, ⟨s, τ, hs, h, rfl⟩, by rw [cornerPath_of_mem h]⟩)
  have hout : cornerPath s τ ∉ square := by
    rintro ⟨⟨a, b⟩, c, d⟩
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · rcases hs with rfl | rfl <;> simp [cornerPath, h.le] at a b <;>
        linarith [le_max_left (1 - τ) 0]
    · rcases hs with rfl | rfl <;> simp [cornerPath, h.le] at c d <;>
        linarith [le_max_left τ 0]
  have hw := cornerPath_mem_wide hs hτ
  refine Or.inl ⟨?_, fun hc => ?_⟩
  · simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · rw [show cornerPath s τ = ((1 - τ) * s, 0) by simp [cornerPath, h.le, show τ ≤ 1 by linarith],
        X.box_fst]
      exact mem_iUnion.2 ⟨_, _, rfl⟩
    · rw [show cornerPath s τ = (0, -(s * τ)) by
        simp [cornerPath, h.le, show 0 ≤ τ by linarith], X.box_snd]
      exact mem_iUnion.2 ⟨_, _, rfl⟩
  · obtain ⟨y, q, hq, he⟩ := mem_iUnion.1 hc
    by_cases hy : y = x
    · subst hy
      exact hout (X.injOn_box y (square_subset_wide hq) hw he ▸ hq)
    · exact disjoint_left.1 (X.disjoint_box hy) ⟨q, square_subset_wide hq, rfl⟩
        ⟨_, hw, he.symm⟩

/-- A crossing is the middle of its box. -/
theorem crossings_subset : D.crossings ⊆ ⋃ x, X.box x '' square := fun q hq =>
  mem_iUnion.2 ⟨⟨q, hq⟩, (0, 0), ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩,
    X.box_zero _⟩

/-- The boxes are compact. -/
theorem isCompact_boxes : IsCompact (⋃ x, X.box x '' square) :=
  isCompact_iUnion fun x => (isCompact_Icc.prod isCompact_Icc).image (X.continuous_box x)

/-- The state circles are compact. -/
theorem isCompact_stateCurves : IsCompact X.stateCurves := by
  have hS : X.stateCurves = ((⋃ i, D i '' {r | ∀ x : D.crossings,
      (i = X.overComp x → r ∉ near (X.overParam x) X.unit) ∧
      (i = X.underComp x → r ∉ near (X.underParam x) X.unit)}) ∪
      ⋃ x, X.box x '' cornerSegments) := by
    refine Subset.antisymm ?_ ?_
    · rintro q (⟨hq, hnb⟩ | hq)
      · obtain ⟨i, r, rfl⟩ := mem_iUnion.1 hq
        refine Or.inl (mem_iUnion.2 ⟨i, r, fun x => ⟨?_, ?_⟩, rfl⟩)
        · rintro rfl ⟨k, hk⟩
          refine hnb (mem_iUnion.2 ⟨x, ((r - X.overParam x - k * (2 * Real.pi)) / X.unit, 0),
            ⟨abs_le.1 ?_, by norm_num, by norm_num⟩, ?_⟩)
          · rw [abs_div, abs_of_pos X.unit_pos, div_le_one X.unit_pos]
            exact hk.le
          · rw [X.box_fst]
            exact D.apply_eq_of_sameParam ⟨rfl, -k, by
              have := X.unit_pos.ne'
              field_simp
              push_cast
              ring⟩
        · rintro rfl ⟨k, hk⟩
          refine hnb (mem_iUnion.2 ⟨x,
            (0, X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) / X.unit),
            ⟨⟨by norm_num, by norm_num⟩, abs_le.1 ?_⟩, ?_⟩)
          · rw [abs_div, abs_mul, abs_of_pos X.unit_pos, div_le_one X.unit_pos]
            rcases X.sgn_eq x with e | e <;> rw [e] <;> simpa using hk.le
          · rw [X.box_snd]
            refine D.apply_eq_of_sameParam ⟨rfl, -k, ?_⟩
            rw [show X.sgn x * (X.unit * (X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) /
              X.unit)) = X.sgn x * X.sgn x * (r - X.underParam x - k * (2 * Real.pi)) by
              have := X.unit_pos.ne'
              field_simp, X.sgn_mul_sgn]
            push_cast
            ring
      · exact Or.inr hq
    · rintro q (hq | hq)
      · obtain ⟨i, r, hr, rfl⟩ := mem_iUnion.1 hq
        by_cases hc : D i r ∈ ⋃ x, X.box x '' square
        · obtain ⟨x, p, hp, he⟩ := mem_iUnion.1 hc
          have he' := X.unit_pos
          rcases X.axes_of_mem x (square_subset_wide hp) he.symm with ⟨h0, hi, k, hk⟩ |
            ⟨h0, hi, k, hk⟩
          · have h1 : ¬ |p.1| < 1 := fun h => (hr x).1 hi ⟨k, by
              rw [show r - X.overParam x - k * (2 * Real.pi) = X.unit * p.1 by linarith, abs_mul,
                abs_of_pos he']
              nlinarith⟩
            refine Or.inr (mem_iUnion.2 ⟨x, p, ⟨p.1, 0, ?_, ⟨le_rfl, zero_le_one⟩, ?_⟩, he⟩)
            · exact (eq_or_eq_neg_of_abs_eq (le_antisymm (abs_le.2 ⟨hp.1.1, hp.1.2⟩) (not_lt.1 h1)))
            · ext <;> simp [h0]
          · have h1 : ¬ |p.2| < 1 := fun h => (hr x).2 hi ⟨k, by
              rw [show r - X.underParam x - k * (2 * Real.pi) = X.sgn x * (X.unit * p.2) by
                linarith,
                abs_mul, abs_mul, abs_of_pos he']
              rcases X.sgn_eq x with e | e <;> rw [e] <;> simp only [abs_neg, abs_one, one_mul] <;>
                nlinarith⟩
            refine Or.inr (mem_iUnion.2 ⟨x, p, ⟨-p.2, 1, ?_, ⟨zero_le_one, le_rfl⟩, ?_⟩, he⟩)
            · rcases eq_or_eq_neg_of_abs_eq (le_antisymm (abs_le.2 ⟨hp.2.1, hp.2.2⟩) (not_lt.1 h1))
                with e | e <;> rw [e]
              · exact Or.inr rfl
              · exact Or.inl (neg_neg 1)
            · ext <;> simp [h0]
        · exact Or.inl ⟨mem_iUnion.2 ⟨i, r, rfl⟩, hc⟩
      · exact Or.inr hq
  rw [hS]
  refine (isCompact_iUnion fun i => isCompact_image_periodic D i ?_ ?_).union
    (isCompact_iUnion fun x => isCompact_cornerSegments.image (X.continuous_box x))
  · simp only [ofPred_forall, ofPred_and]
    refine isClosed_iInter fun x => IsClosed.inter ?_ ?_ <;> refine isClosed_iInter fun _ => ?_ <;>
      exact (isOpen_near _ _).isClosed_compl
  · exact fun r k h x => ⟨fun hi h' => (h x).1 hi (near_periodic h'),
      fun hi h' => (h x).2 hi (near_periodic h')⟩

/-- The state circles are made of arcs. -/
theorem hasArcs_stateCurves : Canon.HasArcs ↥X.stateCurves := by
  refine hasArcs_of_local fun q hq => ?_
  by_cases hin : ∃ (x : D.crossings) (p : ℝ × ℝ),
      p ∈ Ioo (-2 : ℝ) 2 ×ˢ Ioo (-2 : ℝ) 2 ∧ X.box x p = q
  · obtain ⟨x, p, hp, rfl⟩ := hin
    have hno := X.disjoint_otherPart (x := x) hp
    obtain ⟨s, hs, τ, hτ, hτq⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∃ τ ∈ Ioo (-1 : ℝ) 2, X.box x (cornerPath s τ) = X.box x p := by
      rcases X.stateCurves_subset x hq with (⟨τ, hτ, h⟩ | ⟨τ, hτ, h⟩) | h
      · exact ⟨1, Or.inl rfl, τ, hτ, h⟩
      · exact ⟨-1, Or.inr rfl, τ, hτ, h⟩
      · exact absurd h hno
    have hinj : InjOn (fun τ => X.box x (cornerPath s τ)) (Icc (-1) 2) := fun a ha b hb h =>
      (cornerPath_injective hs hs
        (X.injOn_box x (cornerPath_mem_wide hs ha) (cornerPath_mem_wide hs hb) h)).2
    have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> norm_num
    have hK : IsCompact ((fun τ => X.box x (cornerPath (-s) τ)) '' Icc (-1) 2 ∪ X.otherPart x) :=
      (isCompact_Icc.image ((X.continuous_box x).comp (continuous_cornerPath _))).union
        (X.isCompact_otherPart x)
    refine ⟨fun τ => X.box x (cornerPath s τ), -1, 2, τ, hτ,
      ((X.continuous_box x).comp (continuous_cornerPath s)).continuousOn, hinj,
      fun a ha => X.box_cornerPath_mem x hs ha, hτq, _, hK.isClosed.isOpen_compl.mem_nhds ?_,
      ?_⟩
    · rintro (⟨τ', hτ', h⟩ | h)
      · have h1 := (cornerPath_injective hs' hs (X.injOn_box x (cornerPath_mem_wide hs' hτ')
          (cornerPath_mem_wide hs (Ioo_subset_Icc_self hτ)) (h.trans hτq.symm))).1
        rcases hs with rfl | rfl <;> norm_num at h1
      · exact hno h
    · rintro z ⟨hz, hzS⟩
      have hor : ∀ s₀ : ℝ, (s₀ = 1 ∨ s₀ = -1) →
          z ∈ (fun τ => X.box x (cornerPath s₀ τ)) '' Ioo (-1) 2 →
          z ∈ (fun τ => X.box x (cornerPath s τ)) '' Ioo (-1) 2 := by
        intro s₀ hs₀ hz₀
        rcases eq_or_ne s₀ s with rfl | hne
        · exact hz₀
        · refine absurd (Or.inl (image_mono Ioo_subset_Icc_self ?_)) hz
          rwa [show -s = s₀ by rcases hs with rfl | rfl <;> rcases hs₀ with rfl | rfl <;> simp_all]
      rcases X.stateCurves_subset x hzS with (h | h) | h
      · exact hor 1 (Or.inl rfl) h
      · exact hor (-1) (Or.inr rfl) h
      · exact absurd (Or.inr h) hz
  · push Not at hin
    have hnb : q ∉ ⋃ x, X.box x '' square := by
      intro h
      obtain ⟨x, p, hp, he⟩ := mem_iUnion.1 h
      exact hin x p ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩,
        by linarith [hp.2.1], by linarith [hp.2.2]⟩ he
    obtain ⟨i, r, rfl⟩ : ∃ i r, D i r = q := by
      rcases hq with ⟨h, -⟩ | h
      · simpa using h
      · refine absurd (iUnion_mono (fun x => image_mono ?_) h) hnb
        rintro _ ⟨s, u, hs, hu, rfl⟩
        rcases hs with rfl | rfl <;>
          exact ⟨⟨by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩,
            by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩
    obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.1
      (((D.contDiff i).continuous.continuousAt).preimage_mem_nhds
      (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds hnb))
    set η' := min (η / 2) 1
    have hη' : 0 < η' := lt_min (by linarith) one_pos
    have hoff : ∀ u ∈ Icc (r - η') (r + η'), D i u ∉ ⋃ x, X.box x '' square := fun u hu => by
      refine hsub ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left (η / 2) 1
      exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨V, hV, hVp⟩ := exists_nhds_params D (D i r)
      (O := fun i' => {r' | i' = i ∧ r' ∈ near r η'})
      (fun i' => isOpen_const.and (isOpen_near r η'))
      (fun i' r' k h => ⟨h.1, near_periodic h.2⟩)
      (fun i' r' hr' => by
        by_cases hs : SameParam i' i r' r
        · obtain ⟨rfl, k, hk⟩ := hs
          exact ⟨rfl, k, by rw [hk, sub_self, abs_zero]; exact hη'⟩
        · exact absurd (X.crossings_subset ⟨i', i, r', r, hr', rfl, hs⟩) hnb)
    refine ⟨D i, r - η', r + η', r, ⟨by linarith, by linarith⟩,
      (D.contDiff i).continuous.continuousOn, fun a ha b hb h => ?_,
      fun u hu => Or.inl ⟨mem_iUnion.2 ⟨i, u, rfl⟩, hoff u hu⟩, rfl,
      V ∩ (⋃ x, X.box x '' square)ᶜ,
      Filter.inter_mem hV (X.isCompact_boxes.isClosed.isOpen_compl.mem_nhds hnb), ?_⟩
    · by_contra hab
      refine hoff a ha (X.crossings_subset ⟨i, i, a, b, rfl, h.symm, ?_⟩)
      rintro ⟨-, k, hk⟩
      have hlt : |(k : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
        rw [← hk, abs_lt]
        have := min_le_right (η / 2) 1
        have := Real.two_le_pi
        exact ⟨by linarith [ha.1, hb.2], by linarith [ha.2, hb.1]⟩
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * Real.pi by positivity)] at hlt
      have hk0 : k = 0 := Int.abs_lt_one_iff.1 (by
        exact_mod_cast (mul_lt_iff_lt_one_left (show (0 : ℝ) < 2 * Real.pi by positivity)).1 hlt)
      rw [hk0, Int.cast_zero, zero_mul] at hk
      exact hab (sub_eq_zero.1 hk)
    · rintro z ⟨⟨hzV, hznb⟩, ⟨hz, -⟩ | hz⟩
      · obtain ⟨i', r', rfl⟩ := mem_iUnion.1 hz
        obtain ⟨rfl, k, hk⟩ := hVp i' r' hzV
        refine ⟨r' - k * (2 * Real.pi),
          ⟨by linarith [(abs_lt.1 hk).1], by linarith [(abs_lt.1 hk).2]⟩,
          D.apply_eq_of_sameParam ⟨rfl, -k, by push_cast; ring⟩⟩
      · refine absurd (iUnion_mono (fun x => image_mono ?_) hz) hznb
        rintro _ ⟨s, u, hs, hu, rfl⟩
        rcases hs with rfl | rfl <;>
          exact ⟨⟨by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩,
            by simp only []; linarith [hu.1, hu.2], by simp only []; linarith [hu.1, hu.2]⟩

/-- The state circles as Jordan curves: homeomorphisms of the plane which take the unit circle
onto them. -/
structure StateDiscs where
  /-- The number of circles. -/
  count : ℕ
  /-- The homeomorphism of the plane for each circle. -/
  param : Fin count → ℂ ≃ₜ EuclideanSpace ℝ (Fin 2)
  disjoint : Pairwise fun j k => Disjoint (param j '' sphere 0 1) (param k '' sphere 0 1)
  iUnion_eq : ⋃ j, param j '' sphere 0 1 = X.stateCurves

/-- The state circles are finitely many Jordan curves. -/
theorem nonempty_stateDiscs : Nonempty X.StateDiscs :=
  let ⟨m, h, hd, hu⟩ := exists_circles_of_hasArcs X.isCompact_stateCurves X.hasArcs_stateCurves
  ⟨⟨m, h, hd, hu⟩⟩

end BoxSystem

end SkeinStructure.StateSurface
