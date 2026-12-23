/-
An S-move of the one-holed torus which no twist, braiding or fusion makes.
-/
import Canon.BordismPresentation.GenusZero
import Canon.Surface.LegoGraph.Witnesses.SMove
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Turns
import Canon.Lemmas.BordismPresentation.Markings.OneHoledTorus.Seams

/-!
# An edge of the Lego graph outside the planar moves

On the one-holed torus call a marking vertical when the loops in its curve do not turn along the
first circle.  This is kept by isotopies, by twists about the curve or about a curve parallel to
the boundary, and by braidings, which keep the curve; a fusion needs four seams and finds three.
The standard marking is vertical and the end of its S-move is not, so they are joined in the
Lego graph alone.

* `BordismPresentation.SMoveNotPlanar.exists_legoGraph_adj_not_adj`: the two vertices.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.Planar

noncomputable section

namespace BordismPresentation.SMoveNotPlanar

open BordismPresentation.OneHoledTorus

/-- The loops in the curves do not turn along the first circle. -/
def IsVertical (N : Marking eSurface) : Prop :=
  ∀ c ∈ N.curves, ∀ δ : C(Circle, Body), range δ ⊆ c → turns δ = 0

/-- The standard marking is vertical. -/
theorem isVertical_marking : IsVertical marking := by
  rintro c rfl δ hδ
  show Circle.degree _ = 0
  rw [show firstCoord.comp δ = ContinuousMap.const Circle negOne from
    ContinuousMap.ext fun z => Subtype.ext (hδ (mem_range_self z)), Circle.degree_const]

/-- Markings with one class differ by a homeomorphism homotopic to the identity. -/
theorem exists_isImage_homotopic {N N' : Marking eSurface} (h : N.toClass = N'.toClass) :
    ∃ k : Body ≃ₜ Body, Marking.IsImage k N N' ∧
      (k : C(Body, Body)).Homotopic (ContinuousMap.id Body) := by
  obtain ⟨k, hk, hi⟩ := Quotient.exact h
  obtain ⟨F, h0, h1, -⟩ := Homeomorph.isotopicThrough_iff.1 hk
  refine ⟨(k : Body ≃ₜ Body), hi, ?_⟩
  exact ⟨⟨F, fun x => (h0 x).trans rfl, fun x => (h1 x).trans rfl⟩⟩

/-- An isotopy keeps verticality. -/
theorem IsVertical.of_toClass_eq {N N' : Marking eSurface} (hN : IsVertical N)
    (h : N.toClass = N'.toClass) : IsVertical N' := by
  obtain ⟨k, hi, hk⟩ := exists_isImage_homotopic h
  intro c hc δ hδ
  rw [hi.1] at hc
  obtain ⟨c, hc, rfl⟩ := hc
  have e : (k : C(Body, Body)).comp ((k.symm : C(Body, Body)).comp δ) = δ :=
    ContinuousMap.ext fun z => k.apply_symm_apply (δ z)
  rw [← e, turns_eq_of_homotopic (hk.comp (ContinuousMap.Homotopic.refl _))]
  refine hN c hc _ ?_
  rintro _ ⟨z, rfl⟩
  obtain ⟨y, hy, hye⟩ := hδ (mem_range_self z)
  exact (k.symm_apply_eq.2 hye.symm).symm ▸ hy

/-- A twist move, in either direction, keeps verticality. -/
theorem isVertical_iff_of_isTwistMove {N N' : Marking eSurface} (h : N.IsTwistMove N') :
    IsVertical N ↔ IsVertical N' := by
  obtain ⟨c, t, hc, ht, hi⟩ := h
  have key : (IsVertical N ∨ IsVertical N') → ∀ γ : C(Circle, Body),
      turns (((t : Body ≃ₜ Body) : C(Body, Body)).comp γ) = turns γ := by
    intro hV γ
    refine turns_twist ht ?_ γ
    rcases hc with hc | ⟨d, ⟨x, -, rfl⟩, G, hG, hG0, hG1⟩
    · rcases hV with hV | hV
      · exact Or.inl (hV c hc)
      · exact Or.inr (hV _ (hi.1.symm.subset (mem_image_of_mem _ hc)))
    left
    intro δ hδ
    have hρ : ∀ z, ∃ w, G (w, 0) = δ z := fun z => by
      obtain ⟨⟨w, s⟩, hs, e⟩ := hG0.symm.subset (hδ (mem_range_self z))
      change s = 0 at hs
      exact ⟨w, hs ▸ e⟩
    choose ρ hρ using hρ
    have hρc : Continuous ρ := by
      have h' : Continuous fun z => (ρ z, (0 : unitInterval)) := by
        refine hG.isInducing.continuous_iff.2 ?_
        rw [show G ∘ (fun z => (ρ z, (0 : unitInterval))) = δ from funext hρ]
        exact δ.continuous
      exact continuous_fst.comp h'
    have hGc := hG.continuous
    have hom : δ.Homotopic ⟨fun z => G (ρ z, 1), by fun_prop⟩ :=
      ⟨⟨⟨fun q => G (ρ q.2, q.1), by fun_prop⟩, hρ, fun z => rfl⟩⟩
    rw [turns_eq_of_homotopic hom]
    exact turns_eq_zero_of_boundary fun z => connectedComponentIn_subset _ _
      (hG1.subset ⟨(ρ z, 1), rfl, rfl⟩)
  constructor
  · intro hN c' hc' δ hδ
    rw [hi.1] at hc'
    obtain ⟨a, ha, rfl⟩ := hc'
    have e : ((t : Body ≃ₜ Body) : C(Body, Body)).comp
        (((t : Body ≃ₜ Body).symm : C(Body, Body)).comp δ) = δ :=
      ContinuousMap.ext fun z => (t : Body ≃ₜ Body).apply_symm_apply (δ z)
    rw [← e, key (Or.inl hN)]
    refine hN a ha _ ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨y, hy, hye⟩ := hδ (mem_range_self z)
    exact ((t : Body ≃ₜ Body).symm_apply_eq.2 hye.symm).symm ▸ hy
  · intro hN' a ha δ hδ
    rw [← key (Or.inr hN')]
    refine hN' _ (hi.1.symm.subset (mem_image_of_mem _ ha)) _ ?_
    rintro _ ⟨z, rfl⟩
    exact mem_image_of_mem _ (hδ (mem_range_self z))

/-- A point of the disc below the holes is in the four-holed disc. -/
theorem mem_holedDisc_four {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 4)
    (hi : z.im ≤ -(1 / 2)) : z ∈ holedDisc 4 fourHoles := by
  refine ⟨hz, fun hu => ?_⟩
  simp only [mem_iUnion, Metric.mem_ball] at hu
  obtain ⟨a, ha, hd⟩ := hu
  have h := (Complex.abs_im_le_norm (z - a)).trans_lt (dist_eq_norm z a ▸ hd)
  simp only [fourHoles, Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl <;> simp at h <;> linarith [(abs_lt.1 h).1]

/-- A segment below the holes is in the four-holed disc. -/
theorem segment_subset_four {p q : ℂ} (hp : |p.re| + |p.im| ≤ 4) (hq : |q.re| + |q.im| ≤ 4)
    (hp' : p.im ≤ -(1 / 2))
    (hq' : q.im ≤ -(1 / 2)) : segment ℝ p q ⊆ holedDisc 4 fourHoles := fun z hz => by
  refine mem_holedDisc_four ((convex_closedBall 0 4).segment_subset
    (mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im p).trans hp))
    (mem_closedBall_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im q).trans hq)) hz) ?_
  exact (convex_halfSpace_le Complex.imLm.isLinear _).segment_subset hp' hq' hz

/-- A seam of the standard four-holed sphere is not mapped over an interior point off it. -/
theorem not_mem_image_of_notMem {D : Set (Set Body)} {V : Set Body} {φ : ℂ → Body}
    (hφ : IsPieceChart eSurface D V 4 fourHoles φ) {s : Set ℂ} {a : ℂ}
    (hs : s ⊆ holedDisc 4 fourHoles) (ha : a ∈ openHoledDisc 4 fourHoles) (has : a ∉ s) :
    φ a ∉ φ '' s := by
  rintro ⟨z, hz, e⟩
  by_cases hzo : z ∈ openHoledDisc 4 fourHoles
  · exact has (hφ.2.1 hzo ha e ▸ hz)
  obtain ⟨x, -, hU⟩ := hφ.2.2.1
  have hreg := connectedComponentIn_subset _ _ (hU.subset (mem_image_of_mem φ ha))
  obtain ⟨C, hC, hzC⟩ : ∃ C ∈ circles 4 fourHoles, z ∈ C := by
    have hz' := hs hz
    simp only [holedDisc, mem_sdiff, Metric.mem_closedBall, mem_iUnion, Metric.mem_ball,
      not_exists, not_lt] at hz'
    simp only [openHoledDisc, mem_sdiff, Metric.mem_ball, mem_iUnion, Metric.mem_closedBall,
      not_and, not_not] at hzo
    rcases hz'.1.eq_or_lt with h | h
    · exact ⟨_, mem_insert _ _, h⟩
    obtain ⟨c, hc, hzc⟩ := hzo h
    exact ⟨_, mem_insert_of_mem _ (mem_image_of_mem _ hc), le_antisymm hzc (hz'.2 c hc)⟩
  refine hreg ?_
  rw [← e]
  rcases (hφ.2.2.2.2.1 C hC).2 with h | ⟨y, -, h⟩
  · exact Or.inr ⟨_, h, mem_image_of_mem φ hzC⟩
  · exact Or.inl (connectedComponentIn_subset _ _ (h.subset (mem_image_of_mem φ hzC)))

/-- No fusion starts from a marking isotopic to the image of the standard one. -/
theorem not_isFusionMove {N N' : Marking eSurface} {k : Body ≃ₜ Body}
    (hk : Marking.IsImage k marking N) : ¬ N.IsFusionMove N' := by
  rintro ⟨c, -, φ, hφ, -, -, hseams, -, -, -⟩
  set s1 := segment ℝ (-2 - Complex.I / 2) (-Complex.I / 2)
  set s2 := segment ℝ (-2 - Complex.I / 2) fusionPoint
  set s3 := segment ℝ (-Complex.I / 2) fusionPoint
  set s4 := segment ℝ fusionPoint (-4 * Complex.I)
  have mem : ∀ s ∈ ({s1, s2, s3, s4} : Set (Set ℂ)),
      φ '' s = k '' seam ∨ φ '' s = k '' arc 0 ∨ φ '' s = k '' arc 1 := by
    intro s hs
    have h : φ '' s ∈ N.seams := (hseams.symm.subset (mem_image_of_mem _ (by
      simp only [mem_insert_iff, mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp [fusionSeams, s1, s2, s3, s4]))).1
    rw [hk.2.2, seams_marking] at h
    simpa [eq_comm] using h
  have sub1 : s1 ⊆ holedDisc 4 fourHoles := by
    apply segment_subset_four <;> norm_num [fusionPoint]
  have sub2 : s2 ⊆ holedDisc 4 fourHoles := by
    apply segment_subset_four <;> norm_num [fusionPoint]
  have sub3 : s3 ⊆ holedDisc 4 fourHoles := by
    apply segment_subset_four <;> norm_num [fusionPoint]
  have sub4 : s4 ⊆ holedDisc 4 fourHoles := by
    apply segment_subset_four <;> norm_num [fusionPoint]
  -- the middle of each segment is on no other
  have line : ∀ {p q : ℂ} (α β γ : ℝ), α * p.re + β * p.im = γ → α * q.re + β * q.im = γ →
      ∀ z ∈ segment ℝ p q, α * z.re + β * z.im = γ := by
    intro p q α β γ hp hq z hz
    rw [segment_eq_image] at hz
    obtain ⟨t, -, rfl⟩ := hz
    simp
    linear_combination (1 - t) * hp + t * hq
  have l1 : ∀ z ∈ s1, (0 : ℝ) * z.re + 1 * z.im = -1 / 2 := line _ _ _ (by simp; norm_num)
    (by simp)
  have l2 : ∀ z ∈ s2, (3 / 2 : ℝ) * z.re + 1 * z.im = -7 / 2 := line _ _ _ (by simp; norm_num)
    (by simp [fusionPoint]; norm_num)
  have l3 : ∀ z ∈ s3, (-3 / 2 : ℝ) * z.re + 1 * z.im = -1 / 2 := line _ _ _ (by simp)
    (by simp [fusionPoint]; norm_num)
  have l4 : ∀ z ∈ s4, (2 : ℝ) * z.re + 1 * z.im = -4 := line _ _ _
    (by simp [fusionPoint]; norm_num) (by simp)
  have mid : ∀ p q : ℂ, (p + q) / 2 ∈ segment ℝ p q := fun p q => by
    rw [segment_eq_image]
    exact ⟨1 / 2, by norm_num, by apply Complex.ext <;> simp <;> ring⟩
  have inner : ∀ z : ℂ, |z.re| + |z.im| < 4 →
      (∀ a ∈ fourHoles, 1 / 2 < |(z - a).re| ∨ 1 / 2 < |(z - a).im|) →
      z ∈ openHoledDisc 4 fourHoles := fun z h h' => by
    refine ⟨mem_ball_zero_iff.2 ((Complex.norm_le_abs_re_add_abs_im z).trans_lt h), fun hu => ?_⟩
    simp only [mem_iUnion, Metric.mem_closedBall] at hu
    obtain ⟨a, ha, hd⟩ := hu
    rw [dist_eq_norm] at hd
    rcases h' a ha with h' | h' <;>
      linarith [Complex.abs_re_le_norm (z - a), Complex.abs_im_le_norm (z - a)]
  have o1 : ((-2 - Complex.I / 2) + -Complex.I / 2) / 2 ∈ openHoledDisc 4 fourHoles := by
    refine inner _ ?_ ?_ <;> norm_num [fourHoles]
  have o2 : ((-2 - Complex.I / 2) + fusionPoint) / 2 ∈ openHoledDisc 4 fourHoles := by
    refine inner _ ?_ ?_ <;> norm_num [fourHoles, fusionPoint]
  have o3 : (-Complex.I / 2 + fusionPoint) / 2 ∈ openHoledDisc 4 fourHoles := by
    refine inner _ ?_ ?_ <;> norm_num [fourHoles, fusionPoint]
  have ne : ∀ {s s' : Set ℂ} {a : ℂ}, a ∈ s → a ∈ openHoledDisc 4 fourHoles →
      s' ⊆ holedDisc 4 fourHoles → a ∉ s' → φ '' s ≠ φ '' s' := fun ha hao hs' ha' e =>
    not_mem_image_of_notMem hφ hs' hao ha' (e ▸ mem_image_of_mem φ ha)
  have n12 : φ '' s1 ≠ φ '' s2 := ne (mid _ _) o1 sub2 fun h => by
    have := l2 _ h; simp at this; norm_num at this
  have n13 : φ '' s1 ≠ φ '' s3 := ne (mid _ _) o1 sub3 fun h => by
    have := l3 _ h; simp at this; norm_num at this
  have n14 : φ '' s1 ≠ φ '' s4 := ne (mid _ _) o1 sub4 fun h => by
    have := l4 _ h; simp at this; norm_num at this
  have n23 : φ '' s2 ≠ φ '' s3 := ne (mid _ _) o2 sub3 fun h => by
    have := l3 _ h; simp [fusionPoint] at this; norm_num at this
  have n24 : φ '' s2 ≠ φ '' s4 := ne (mid _ _) o2 sub4 fun h => by
    have := l4 _ h; simp [fusionPoint] at this; norm_num at this
  have n34 : φ '' s3 ≠ φ '' s4 := ne (mid _ _) o3 sub4 fun h => by
    have := l4 _ h; simp [fusionPoint] at this; norm_num at this
  rcases mem s1 (by simp) with a | a | a <;> rcases mem s2 (by simp) with b | b | b <;>
    rcases mem s3 (by simp) with d | d | d <;> rcases mem s4 (by simp) with f | f | f <;>
    first
      | exact n12 (a.trans b.symm) | exact n13 (a.trans d.symm) | exact n14 (a.trans f.symm)
      | exact n23 (b.trans d.symm) | exact n24 (b.trans f.symm) | exact n34 (d.trans f.symm)

/-- On the one-holed torus two vertices are joined in the Lego graph, by an S-move, and not by
the planar moves. -/
theorem exists_legoGraph_adj_not_adj :
    ∃ a b : StandardMarkingClass eSurface,
      (legoGraph eSurface).Adj a b ∧ ¬ (planarMoveGraph eSurface).Adj a b := by
  obtain ⟨M', h, hS, hi, -, hc⟩ := SMoveWitness.exists_isSMove
  have hM' : M'.IsStandard :=
    eq_imageMarking (X := eSurface) h hi ▸
      isStandard_imageMarking (X := eSurface) h isStandard_marking
  have hnv : ¬ IsVertical M' := fun hV => by
    have := hV _ (hi.1.symm.subset (mem_image_of_mem _ (show curve ∈ marking.curves from rfl)))
      (((h : Body ≃ₜ Body) : C(Body, Body)).comp ⟨curveLoop, isEmbedding_curveLoop.continuous⟩)
      (by rintro _ ⟨z, rfl⟩; exact mem_image_of_mem _ (range_curveLoop ▸ mem_range_self z))
    rw [turns_eq, hc] at this
    norm_num at this
  have himage : ∀ N : Marking eSurface, N.toClass = marking.toClass ∨ N.toClass = M'.toClass →
      ∃ k, Marking.IsImage k marking N := by
    rintro N (e | e)
    · obtain ⟨k, hk, -⟩ := exists_isImage_homotopic e.symm
      exact ⟨k, hk⟩
    · obtain ⟨k, hk, -⟩ := exists_isImage_homotopic e.symm
      exact ⟨_, hi.trans hk⟩
  have hiff : ∀ N N' : Marking eSurface, (∃ k, Marking.IsImage k marking N) →
      N.IsTwistMove N' ∨ N.IsBraidingMove N' ∨ N.IsFusionMove N' →
        (IsVertical N ↔ IsVertical N') := by
    rintro N N' ⟨k, hk⟩ (hm | ⟨φ, -, hm, -, -⟩ | hm)
    · exact isVertical_iff_of_isTwistMove hm
    · unfold IsVertical
      rw [hm]
    · exact absurd hm (not_isFusionMove hk)
  refine ⟨⟨_, marking, rfl, isStandard_marking⟩, ⟨_, M', rfl, hM'⟩, ?_, ?_⟩
  · refine (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun e => hnv ?_, Or.inl ⟨_, _, rfl, rfl,
      Or.inr (Or.inr (Or.inr hS))⟩⟩
    exact isVertical_marking.of_toClass_eq (congrArg Subtype.val e)
  · intro hadj
    simp only [planarMoveGraph] at hadj
    obtain ⟨-, ⟨N, N', hN, hN', hm⟩ | ⟨N, N', hN, hN', hm⟩⟩ := hadj
    · exact hnv (IsVertical.of_toClass_eq
        ((hiff N N' (himage N (Or.inl hN)) hm).1 (isVertical_marking.of_toClass_eq hN.symm)) hN')
    · exact hnv (IsVertical.of_toClass_eq
        ((hiff N N' (himage N (Or.inr hN)) hm).2 (isVertical_marking.of_toClass_eq hN'.symm)) hN)

end BordismPresentation.SMoveNotPlanar
