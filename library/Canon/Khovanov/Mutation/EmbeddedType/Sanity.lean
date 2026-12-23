/-
Tests for the combinatorial type of an embedded decorated cobordism.
-/
import Canon.BarNatan.CylinderCobordism.Sanity
import Canon.BarNatan.DottedCobordism.Sanity
import Canon.BarNatan.EmbeddedCob3.Sanity
import Canon.Khovanov.Mutation.Embedded.Sanity
import Canon.Khovanov.Mutation.EmbeddedType
import Canon.Lemmas.BarNatan.DottedPlanarLaws
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.BijectiveMap
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ChordSmoothing
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.CurveRim
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Existence
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.Functor
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.RecordedCurve
import Canon.Lemmas.ComparisonTheorems.WehrliEmbedded.ModelDiscs
import Canon.Lemmas.Bordism.EulerContractible
import Canon.Lemmas.Surface.CircleCap
import Canon.Lemmas.Surface.PlanarType
import Canon.Lemmas.Surface.TypeEuler
import Canon.Lemmas.Surface.TypeGenus
import Canon.TopManifold.Witnesses.ClosedSurface
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card

/-!
# Tests for the combinatorial type of an embedded decorated cobordism

Every set of `k` points of the circle has a numbering by angles.  Every smoothing records a curve,
and the smoothing that records a curve is determined up to the names of its loops; a surface with
dots has one record at most.  Examples are a diameter with a circle beside it, the product of this
curve with the interval, a round sphere with a dot, a half sphere over a circle at the bottom, and a
saddle.

If the boundary points are numbered along the circle, some functor forgets the embedding.  It is
unique up to isomorphism, and its values are the records, which make it additive: it takes connected
surfaces, such as a cap and a saddle, to the abstract connected surfaces with the same genus and the
same number of dots.  It takes decorated cobordisms with one record to one morphism: a sphere inside
another one cannot be moved out of it, but the functor does not see the difference.  As it is a
bijection on morphisms, the local relations do not see it either.  A constant functor does not
forget the embedding, and for points that are not numbered along the circle no functor does.
-/

namespace ComparisonTheorems.WehrliEmbedded.Sanity

open Set Metric BarNatan BarNatan.CylinderCobordism
open scoped ContDiff

variable {k : ℕ} {X Y : Smoothing k} {p : Fin k → ℂ}

/-! ### Boundary points -/

/-- **Every set of `k` points of the unit circle** is numbered counterclockwise by angles, as the
boundary points are in the statement. -/
theorem exists_angles {k : ℕ} {P : Set ℂ} (hP : P ⊆ sphere 0 1) (hf : P.Finite)
    (hk : P.ncard = k) : ∃ θ : Fin k → ℝ, StrictMono θ ∧ (∀ i j, θ i < θ j + 2 * Real.pi) ∧
      range (fun i => Complex.exp (θ i * Complex.I)) = P := by
  have he : ∀ z ∈ P, Complex.exp (Complex.arg z * Complex.I) = z := fun z hz => by
    simpa [mem_sphere_zero_iff_norm.1 (hP hz)] using Complex.norm_mul_exp_arg_mul_I z
  have hA : (hf.image Complex.arg).toFinset.card = k := by
    rw [← ncard_eq_toFinset_card _ (hf.image Complex.arg), ← hk]
    exact InjOn.ncard_image fun z hz w hw h => by rw [← he z hz, ← he w hw, h]
  set θ := (hf.image Complex.arg).toFinset.orderEmbOfFin hA
  have hr : range θ = Complex.arg '' P := by simp [θ]
  have hθ : ∀ i, θ i ∈ Ioc (-Real.pi) Real.pi := fun i => by
    obtain ⟨z, -, h⟩ := hr.subset (mem_range_self i)
    exact h ▸ Complex.arg_mem_Ioc z
  refine ⟨θ, θ.strictMono, fun i j => by linarith [(hθ i).2, (hθ j).1], ?_⟩
  rw [show (fun i => Complex.exp (θ i * Complex.I)) =
      (fun t : ℝ => Complex.exp (t * Complex.I)) ∘ θ from rfl, range_comp, hr, image_image]
  exact (image_congr he).trans (image_id' P)

/-! ### Curves -/

section Curves

variable {T : Set ℂ} {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ}

/-- A component is the component of each of its points. -/
theorem component_eq {K : Set ℂ} (hK : K ∈ connectedComponentIn T '' T) {z : ℂ} (hz : z ∈ K) :
    connectedComponentIn T z = K := by
  obtain ⟨x, -, rfl⟩ := hK
  exact (connectedComponentIn_eq hz).symm

/-- A curve made of the chords between the paired points and of one circle for each loop is recorded
by the smoothing. -/
theorem recordsCurve_of_components (hs : IsSmoothing (range p) T) (hγ : Function.Injective γ)
    (hball : ∀ l, γ l ⊆ ball 0 1) (hT : connectedComponentIn T '' T =
      range (fun i => segment ℝ (p i) (p (X.pair i))) ∪ range γ) : RecordsCurve p T X γ := by
  refine ⟨hs, fun i => ?_, fun l _ => ⟨hT ▸ Or.inr ⟨l, rfl⟩, hball l⟩, hγ.injOn, ?_⟩
  · rw [component_eq (hT ▸ Or.inl ⟨i, rfl⟩) (left_mem_segment ℝ (p i) (p (X.pair i)))]
    exact right_mem_segment ℝ _ _
  · rintro K ⟨hK, hKb⟩
    rw [hT] at hK
    rcases hK with ⟨i, rfl⟩ | ⟨l, rfl⟩
    · exact absurd (mem_ball_zero_iff.1 (hKb (left_mem_segment ℝ _ _)))
        (norm_eq_one_of_isSmoothing hs i).2.not_lt
    · exact ⟨l, mem_univ l, rfl⟩

/-- **Every smoothing records a curve in the disc**: the chords between the paired points together
with a round circle for each loop. -/
theorem exists_recordsCurve (hp : ∀ i, ‖p i‖ = 1) (hinj : Function.Injective p)
    (h : ∀ i j l, i < j → j < l → 0 < side (p i) (p j) (p l)) (X : Smoothing k) :
    ∃ T γ, IsSmoothing (range p) T ∧ RecordsCurve p T X γ := by
  obtain ⟨T, c, hT, hc, hc', hp'⟩ := exists_isSmoothing hp hinj h X
  exact ⟨T, c, hT, recordsCurve_of_components hT hc (fun l => (hc' l).1) hp'⟩

/-- Two smoothings that record one curve have the same loops, up to their names. -/
theorem recordsCurve_exists_equiv (h : RecordsCurve p T X γ) (h' : RecordsCurve p T Y γ') :
    ∃ e : X.Loop ≃ Y.Loop, ∀ l, γ' (e l) = γ l := by
  choose f hf using fun l => h'.2.2.surjOn (h.2.2.mapsTo (mem_univ l))
  choose g hg using fun l => h.2.2.surjOn (h'.2.2.mapsTo (mem_univ l))
  refine ⟨⟨f, g, fun l => ?_, fun l => ?_⟩, fun l => (hf l).2⟩
  · exact h.2.2.injOn (mem_univ _) (mem_univ _) ((hg _).2.trans (hf _).2)
  · exact h'.2.2.injOn (mem_univ _) (mem_univ _) ((hf _).2.trans (hg _).2)

/-- A smoothing that records a curve made of chords and circles has the pairing of the chords. -/
theorem pair_eq_of_recordsCurve (h : RecordsCurve p T Y γ') (hp : ∀ i, ‖p i‖ = 1)
    (hinj : Function.Injective p)
    (hT : ∀ i, segment ℝ (p i) (p (X.pair i)) ∈ connectedComponentIn T '' T) :
    Y.pair = X.pair := by
  funext i
  have h1 := h.2.1 i
  rw [component_eq (hT i) (left_mem_segment ℝ _ _)] at h1
  have hne : p i ≠ p (X.pair i) := fun e => X.pair_ne i (hinj e).symm
  by_contra h2
  have h3 : p (Y.pair i) ∈ ball (0 : ℂ) 1 := openSegment_subset_ball_of_ne
    (mem_closedBall_zero_iff.2 (hp _).le) (mem_closedBall_zero_iff.2 (hp _).le) hne
    (mem_openSegment_of_ne_left_right (fun e => Y.pair_ne i (hinj e).symm)
      (fun e => h2 (hinj e).symm) h1)
  exact (mem_ball_zero_iff.1 h3).ne (hp _)

/-- The smoothing with two boundary points, joined by its only arc, and with `n` loops. -/
def oneArc (n : ℕ) : Smoothing 2 where
  pair := Fin.rev
  pair_pair := Fin.rev_rev
  pair_ne := by decide
  noncrossing := by decide
  Loop := Fin n

/-- The points `1` and `-1` of the unit circle. -/
def twoPoints : Fin 2 → ℂ := ![1, -1]

/-- The diameter between `1` and `-1` and a circle above it. -/
def diameterAndCircle : Set ℂ := segment ℝ 1 (-1) ∪ sphere (Complex.I / 2) (1 / 4)

/-- The diameter and the circle are disjoint. -/
theorem disjoint_diameter_circle :
    Disjoint (segment ℝ (1 : ℂ) (-1)) (sphere (Complex.I / 2) (1 / 4)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  have h1 : z.im = 0 := by
    obtain ⟨a, b, -, -, -, rfl⟩ := hz
    simp
  have h2 : |(z - Complex.I / 2).im| ≤ 1 / 4 :=
    (Complex.abs_im_le_norm _).trans_eq (mem_sphere_iff_norm.1 hz')
  rw [Complex.sub_im, h1] at h2
  norm_num [abs_of_pos] at h2

/-- The circle is connected. -/
theorem isConnected_circle : IsConnected (sphere (Complex.I / 2) (1 / 4)) :=
  isConnected_sphere (by simp) _ (by norm_num)

/-- This curve has two components. -/
theorem components_diameterAndCircle :
    connectedComponentIn diameterAndCircle '' diameterAndCircle =
      {segment ℝ 1 (-1), sphere (Complex.I / 2) (1 / 4)} := by
  have h := FurtherNotions.pieces_union (isCompact_segment (1 : ℂ) (-1)).isClosed
    (isCompact_sphere (Complex.I / 2) (1 / 4)).isClosed disjoint_diameter_circle
  rwa [FurtherNotions.pieces_of_isConnected (isConnected_segment _ _),
    FurtherNotions.pieces_of_isConnected isConnected_circle] at h

/-- The circle lies inside the disc. -/
theorem circle_subset_ball : sphere (Complex.I / 2) (1 / 4) ⊆ ball 0 1 := fun z hz => by
  have h1 : ‖z‖ ≤ ‖z - Complex.I / 2‖ + ‖Complex.I / 2‖ := by
    simpa using norm_add_le (z - Complex.I / 2) (Complex.I / 2)
  rw [mem_sphere_iff_norm.1 hz] at h1
  rw [mem_ball_zero_iff]
  refine h1.trans_lt ?_
  norm_num

/-- The diameter and the circle are a properly embedded curve. -/
theorem isSmoothing_diameterAndCircle : IsSmoothing (range twoPoints) diameterAndCircle := by
  have hb := circle_subset_ball
  have hs : segment ℝ (1 : ℂ) (-1) ⊆ closedBall 0 1 :=
    (convex_closedBall _ _).segment_subset (by simp) (by simp)
  have hU : diameterAndCircle =
      ⋃ i : Bool, cond i (segment ℝ 1 (-1)) (sphere (Complex.I / 2) (1 / 4)) := union_eq_iUnion
  refine ⟨finite_range _, (isCompact_segment _ _).union (isCompact_sphere _ _),
    union_subset hs (hb.trans ball_subset_closedBall), hU ▸ isNeatCurve_iUnion ?_ ?_ ?_, ?_⟩
  · rintro (_ | _)
    exacts [(isCompact_sphere _ _).isClosed, (isCompact_segment _ _).isClosed]
  · exact pairwise_disjoint_on_bool.2 disjoint_diameter_circle
  · rintro (_ | _)
    exacts [isNeatCurve_sphere (by norm_num) hb,
      isNeatCurve_segment (by simp) (by simp) (by norm_num)]
  · ext z
    simp only [mem_inter_iff, mem_range, Fin.exists_fin_two, mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩ | h, hz⟩
      · have h1 : (a : ℂ) + b = 1 := by exact_mod_cast hab
        have h2 : ‖((a - b : ℝ) : ℂ)‖ = 1 := by
          rw [← hz]
          simp [sub_eq_add_neg]
        rw [Complex.norm_real, Real.norm_eq_abs] at h2
        rcases eq_or_eq_neg_of_abs_eq h2 with h2 | h2
        · refine Or.inl ?_
          obtain rfl : a = 1 := by linarith
          obtain rfl : b = 0 := by linarith
          simp [twoPoints]
        · refine Or.inr ?_
          obtain rfl : a = 0 := by linarith
          obtain rfl : b = 1 := by linarith
          simp [twoPoints]
      · exact absurd hz (mem_ball_zero_iff.1 (hb h)).ne
    · rintro (rfl | rfl)
      exacts [⟨Or.inl (left_mem_segment ℝ _ _), by simp [twoPoints]⟩,
        ⟨Or.inl (right_mem_segment ℝ _ _), by simp [twoPoints]⟩]

/-- **Example.**  The diameter and the circle are recorded by the smoothing with one arc and one
loop. -/
theorem recordsCurve_diameterAndCircle : RecordsCurve twoPoints diameterAndCircle (oneArc 1)
    fun _ => sphere (Complex.I / 2) (1 / 4) := by
  refine recordsCurve_of_components isSmoothing_diameterAndCircle
    (fun a b _ => Subsingleton.elim (α := Fin 1) a b) (fun _ => circle_subset_ball) ?_
  have h1 : range (fun i => segment ℝ (twoPoints i) (twoPoints ((oneArc 1).pair i))) =
      {segment ℝ 1 (-1)} := by
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨0, rfl⟩)
    rintro _ ⟨i, rfl⟩
    fin_cases i
    exacts [rfl, segment_symm ℝ (-1 : ℂ) 1]
  rw [components_diameterAndCircle, h1, singleton_union]
  exact congrArg _ (range_const (ι := Fin 1)).symm

/-- A curve with one circle is not recorded by a smoothing with another number of loops. -/
theorem not_recordsCurve_diameterAndCircle {n : ℕ} (hn : n ≠ 1) (γ : (oneArc n).Loop → Set ℂ) :
    ¬ RecordsCurve twoPoints diameterAndCircle (oneArc n) γ := fun h => by
  obtain ⟨e, -⟩ := recordsCurve_exists_equiv h recordsCurve_diameterAndCircle
  have h1 := Fintype.card_congr (α := Fin n) (β := Fin 1) e
  simp only [Fintype.card_fin] at h1
  exact hn h1

/-- A curve with ends other than the given boundary points is not recorded: the diameter has two
ends, but a smoothing without boundary points has no arc. -/
theorem not_recordsCurve_diameter (X : Smoothing 0) (γ : X.Loop → Set ℂ) :
    ¬ RecordsCurve ![] (segment ℝ 1 (-1)) X γ := fun h =>
  (h.1.2.2.2.2.le ⟨left_mem_segment ℝ _ _, by simp⟩).elim fun i _ => i.elim0

/-- The circles that the loops stand for are not empty. -/
theorem nonempty_of_recordsCurve (h : RecordsCurve p T X γ) (l : X.Loop) : (γ l).Nonempty := by
  obtain ⟨⟨z, hz, hl⟩, -⟩ := h.2.2.mapsTo (mem_univ l)
  exact ⟨z, hl ▸ mem_connectedComponentIn hz⟩

/-- **The smoothing of a curve is unique**: two smoothings that record one curve have the same arcs,
and their loops stand for the same circles. -/
theorem recordsCurve_exists_iso (hinj : Function.Injective p) (hT : IsSmoothing (range p) T)
    (h : RecordsCurve p T X γ) (h' : RecordsCurve p T Y γ') :
    ∃ a : X.Iso Y, ∀ l, γ' (a.loop l) = γ l := by
  obtain ⟨e, he⟩ := recordsCurve_exists_equiv h h'
  refine ⟨⟨fun i => ?_, e⟩, he⟩
  rcases ((isArc_of_pair hinj hT h.2.1 i).2.symm.trans (isArc_of_pair hinj hT h'.2.1 i).2).le
    (Or.inr rfl) with h1 | h1
  exacts [absurd (hinj h1) (X.pair_ne i), hinj h1]

end Curves

/-! ### Surfaces -/

section Surfaces

variable {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ} {S D K F : Set (ℂ × ℝ)}
  {C C' : DottedCobordism X Y} {g g' d d' n : ℕ}

/-- The genus and the number of dots of a component are determined. -/
theorem hasGenusAndDots_unique (h : HasGenusAndDots D K g d) (h' : HasGenusAndDots D K g' d') :
    g = g' ∧ d = d' := by
  obtain ⟨⟨n, hn⟩, hd⟩ := h
  obtain ⟨⟨n', hn'⟩, hd'⟩ := h'
  exact ⟨hn.genus_unique hn', ENat.natCast_inj.1 (hd.symm.trans hd')⟩

/-- The parts of the boundary are not empty. -/
theorem nonempty_portSet (hγ : ∀ l, (γ l).Nonempty) (hγ' : ∀ l, (γ' l).Nonempty) (x : Port X Y) :
    (portSet p γ γ' x).Nonempty := by
  rcases x with i | l | l
  · exact ⟨(p i, 0), rfl, by simp⟩
  · exact (hγ l).prod (singleton_nonempty _)
  · exact (hγ' l).prod (singleton_nonempty _)

/-- Records of one surface for different names of the circles differ by these names only. -/
theorem records_rename {X' Y' : Smoothing k} {δ : X'.Loop → Set ℂ} {δ' : Y'.Loop → Set ℂ}
    {E : DottedCobordism X' Y'} (hγ : ∀ l, (γ l).Nonempty) (hγ' : ∀ l, (γ' l).Nonempty)
    (e : Port X' Y' ≃ Port X Y) (he : ∀ x, portSet p γ γ' (e x) = portSet p δ δ' x)
    (h : Records p γ γ' S D C) (h' : Records p δ δ' S D E) :
    (∀ x y, E.rel.r x y ↔ C.rel.r (e x) (e y)) ∧ (∀ x, E.genus x = C.genus (e x)) ∧
      (∀ x, E.dots x = C.dots (e x)) ∧ E.closed = C.closed := by
  have key : ∀ x, (∀ y, E.rel.r x y ↔ C.rel.r (e x) (e y)) ∧ E.genus x = C.genus (e x) ∧
      E.dots x = C.dots (e x) := fun x => by
    obtain ⟨K, ⟨a, ha, rfl⟩, ht, hr⟩ := h.1 (e x)
    obtain ⟨K', ⟨a', ha', rfl⟩, ht', hr'⟩ := h'.1 x
    obtain ⟨q, hq⟩ := nonempty_portSet (p := p) hγ hγ' (e x)
    have e : connectedComponentIn S a = connectedComponentIn S a' :=
      (connectedComponentIn_eq ((hr _).1 (C.rel.refl _) hq)).trans
        (connectedComponentIn_eq ((hr' x).1 (E.rel.refl x) (he x ▸ hq))).symm
    rw [← e] at ht' hr'
    exact ⟨fun y => (hr' y).trans (by rw [hr, he]), hasGenusAndDots_unique ht' ht⟩
  exact ⟨fun x y => (key x).1 y, fun x => (key x).2.1, fun x => (key x).2.2,
    Multiset.ext.2 fun ⟨g, d⟩ => ENat.natCast_inj.1 ((h'.2 g d).trans (h.2 g d).symm)⟩

/-- The parts of the boundary do not depend on the names of the circles. -/
theorem portSet_portEquiv_symm {X' Y' : Smoothing k} {δ : X'.Loop → Set ℂ} {δ' : Y'.Loop → Set ℂ}
    {a : X.Iso X'} {b : Y.Iso Y'} (ha : ∀ l, δ (a.loop l) = γ l) (hb : ∀ l, δ' (b.loop l) = γ' l)
    (x : Port X' Y') : portSet p γ γ' ((portEquiv a b).symm x) = portSet p δ δ' x := by
  rcases x with i | l | l
  · rfl
  · exact congrArg (· ×ˢ {0}) ((ha _).symm.trans (congrArg δ (a.loop.apply_symm_apply l)))
  · exact congrArg (· ×ˢ {1}) ((hb _).symm.trans (congrArg δ' (b.loop.apply_symm_apply l)))

/-- **A surface with dots has one record at most.** -/
theorem records_unique (hγ : ∀ l, (γ l).Nonempty) (hγ' : ∀ l, (γ' l).Nonempty)
    (h : Records p γ γ' S D C) (h' : Records p γ γ' S D C') : C = C' := by
  obtain ⟨h1, h2, h3, h4⟩ := records_rename hγ hγ' (Equiv.refl _) (fun _ => rfl) h' h
  exact DottedCobordism.ext' h1 h2 h3 h4

/-- The image of a compact surface under an injective continuous map has the same type. -/
theorem isOfType_range {M E : Type*} [TopologicalSpace M] [CompactSpace M] [TopologicalSpace E]
    [T2Space E] (h : Surface.IsOfType M g n 0) {f : M → E} (hf : Continuous f)
    (hi : Function.Injective f) : Surface.IsOfType (range f) g n 0 :=
  h.of_homeomorph (hf.isClosedEmbedding hi).isEmbedding.toHomeomorph

/-- The unit square is a disc. -/
theorem isOfType_square : Surface.IsOfType (unitInterval × unitInterval) 0 1 0 := by
  let L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).trans
      (ContinuousLinearEquiv.piFinTwo ℝ fun _ => ℝ)
  refine (Surface.isOfType_of_convex (K := L ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) ?_ ?_
    ?_).of_homeomorph ((L.toHomeomorph.sets rfl).trans (Homeomorph.Set.prod _ _))
  · exact ((convex_Icc _ _).prod (convex_Icc _ _)).affine_preimage
      L.toLinearEquiv.toLinearMap.toAffineMap
  · exact L.toHomeomorph.isCompact_preimage.2 (isCompact_Icc.prod isCompact_Icc)
  · refine ⟨L.symm (1 / 2, 1 / 2), ?_⟩
    have h : L.toHomeomorph ⁻¹' interior (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =
      interior (L ⁻¹' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) := L.toHomeomorph.preimage_interior _
    rw [← h, interior_prod_eq, interior_Icc]
    show L (L.symm (1 / 2, 1 / 2)) ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
    rw [L.apply_symm_apply]
    norm_num

/-- A surface without closed components is recorded when each part of the boundary is put on the
component that contains it. -/
theorem records_of_components (hγ : ∀ l, (γ l).Nonempty) (hγ' : ∀ l, (γ' l).Nonempty)
    (f : Port X Y → Set (ℂ × ℝ)) (hf : ∀ x, f x ∈ connectedComponentIn S '' S)
    (hx : ∀ x, portSet p γ γ' x ⊆ f x) (hC : ∀ x, HasGenusAndDots D (f x) (C.genus x) (C.dots x))
    (hr : ∀ x y, C.rel.r x y ↔ f x = f y) (hc : C.closed = 0)
    (hS : ∀ K ∈ connectedComponentIn S '' S, ¬ K ⊆ ball 0 1 ×ˢ Ioo 0 1) :
    Records p γ γ' S D C := by
  refine ⟨fun x => ⟨f x, hf x, hC x, fun y => (hr x y).trans ⟨fun h => h ▸ hx y, fun h => ?_⟩⟩,
    fun a b => ?_⟩
  · obtain ⟨q, hq⟩ := nonempty_portSet (p := p) hγ hγ' y
    obtain ⟨a, -, ha⟩ := hf x
    obtain ⟨b, -, hb⟩ := hf y
    have h1 := h hq
    have h2 := hx y hq
    rw [← ha] at h1 ⊢
    rw [← hb] at h2 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm
  · rw [hc, Multiset.count_zero, eq_comm, Nat.cast_zero, encard_eq_zero]
    exact eq_empty_of_forall_notMem fun K hK => hS K hK.1 hK.2.1

/-- **A closed component more.**  A closed surface inside the cylinder, added to a surface, is
recorded by one more closed component. -/
theorem records_union (h : Records p γ γ' S D C) (hS : IsClosed S) (hF : IsClosed F)
    (hc : IsConnected F) (hd : Disjoint S F) (hF' : F ⊆ ball 0 1 ×ˢ Ioo 0 1)
    (hg : HasGenusAndDots D F g d) : Records p γ γ' (S ∪ F) D (C.addClosed g d) := by
  have hp : connectedComponentIn (S ∪ F) '' (S ∪ F) = insert F (connectedComponentIn S '' S) := by
    have := FurtherNotions.pieces_union hS hF hd
    rw [FurtherNotions.pieces_of_isConnected hc, union_singleton] at this
    exact this
  refine ⟨fun x => ?_, fun a b => ?_⟩
  · obtain ⟨K, hK, hK'⟩ := h.1 x
    exact ⟨K, hp ▸ Or.inr hK, hK'⟩
  · have hF : F ∉ connectedComponentIn S '' S := fun ⟨x, hx, hx'⟩ => by
      obtain ⟨y, hy⟩ := hc.nonempty
      exact hd.le_bot ⟨connectedComponentIn_subset S x (hx' ▸ hy), hy⟩
    have h1 : (C.addClosed g d).closed.count (a, b) =
        C.closed.count (a, b) + if (a, b) = (g, d) then 1 else 0 := Multiset.count_cons _ _ _
    rw [h1, hp]
    split_ifs with hab
    · rw [Prod.mk.injEq] at hab
      obtain ⟨rfl, rfl⟩ := hab
      rw [Nat.cast_add, h.2, Nat.cast_one, ← encard_insert_of_notMem fun h => hF h.1]
      congr 1
      ext K
      constructor
      · rintro (rfl | h)
        exacts [⟨Or.inl rfl, hF', hg⟩, ⟨Or.inr h.1, h.2⟩]
      · exact fun h => h.1.imp id fun h' => ⟨h', h.2⟩
    · rw [add_zero, h.2]
      congr 1
      ext K
      refine ⟨fun h => ⟨Or.inr h.1, h.2⟩, fun h => ⟨h.1.resolve_left ?_, h.2⟩⟩
      rintro rfl
      obtain ⟨rfl, rfl⟩ := hasGenusAndDots_unique h.2.2 hg
      exact hab rfl

/-- The curtain over the diameter and the tube over the circle. -/
def curtainAndTube : Set (ℂ × ℝ) := diameterAndCircle ×ˢ Icc 0 1

/-- The components of this surface. -/
theorem components_curtainAndTube : connectedComponentIn curtainAndTube '' curtainAndTube =
    {segment ℝ 1 (-1) ×ˢ Icc 0 1, sphere (Complex.I / 2) (1 / 4) ×ˢ Icc 0 1} := by
  have hI : IsConnected (Icc (0 : ℝ) 1) := isConnected_Icc zero_le_one
  have hc : IsClosed (Icc (0 : ℝ) 1) := isClosed_Icc
  have h := FurtherNotions.pieces_union ((isCompact_segment (1 : ℂ) (-1)).isClosed.prod hc)
    ((isCompact_sphere (Complex.I / 2) (1 / 4)).isClosed.prod hc)
    (disjoint_diameter_circle.set_prod_left _ _)
  rwa [FurtherNotions.pieces_of_isConnected ((isConnected_segment _ _).prod hI),
    FurtherNotions.pieces_of_isConnected (isConnected_circle.prod hI), ← union_prod] at h

/-- The curtain over the diameter is a disc. -/
theorem isOfType_curtain : Surface.IsOfType (segment ℝ (1 : ℂ) (-1) ×ˢ Icc (0 : ℝ) 1) 0 1 0 := by
  have h : range (fun x : unitInterval × unitInterval => ((1 - 2 * (x.1 : ℝ) : ℂ), (x.2 : ℝ))) =
      segment ℝ (1 : ℂ) (-1) ×ˢ Icc (0 : ℝ) 1 := by
    rw [segment_eq_image]
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      rw [Prod.mk.injEq] at h
      exact ⟨⟨a, a.2, by rw [← h.1]; simp; ring⟩, h.2 ▸ b.2⟩
    · rintro ⟨⟨a, ha, rfl⟩, ht⟩
      exact ⟨(⟨a, ha⟩, ⟨t, ht⟩), Prod.ext (by simp; ring) rfl⟩
  rw [← h]
  refine isOfType_range isOfType_square (by fun_prop) fun x y hxy => ?_
  rw [Prod.mk.injEq] at hxy
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hxy.2)
  exact_mod_cast mul_left_cancel₀ two_ne_zero (sub_right_injective hxy.1)

/-- The tube over a circle is an annulus. -/
theorem isOfType_tube (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Surface.IsOfType (sphere c r ×ˢ Icc (0 : ℝ) 1) 0 2 0 := by
  have h : range (fun x : Circle × unitInterval => (c + r * (x.1 : ℂ), (x.2 : ℝ))) =
      sphere c r ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨a, b⟩, h⟩
      rw [Prod.mk.injEq] at h
      exact ⟨by simp [← h.1, abs_of_pos hr, Circle.norm_coe], h.2 ▸ b.2⟩
    · rintro ⟨hz, ht⟩
      have hz' : ‖z - c‖ = r := mem_sphere_iff_norm.1 hz
      refine ⟨(⟨(z - c) / r, ?_⟩, ⟨t, ht⟩), Prod.ext ?_ rfl⟩
      · simp [Submonoid.unitSphere, hz', abs_of_pos hr, hr.ne']
      · have : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        simp only
        field_simp
        ring
  rw [← h]
  refine isOfType_range Surface.isOfType_cylinder (by fun_prop) fun x y hxy => ?_
  rw [Prod.mk.injEq] at hxy
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext hxy.2)
  exact mul_left_cancel₀ (by exact_mod_cast hr.ne') (add_right_injective c hxy.1)

/-- The identity of the smoothing with one arc and one loop, with one dot on the curtain over the
arc. -/
def dotOnCurtain : DottedCobordism (oneArc 1) (oneArc 1) :=
  { DottedCobordism.id (oneArc 1) with
    dots := Sum.elim (fun _ => 1) fun _ => 0
    dots_congr := by decide }

/-- **Example.**  The curtain over the diameter with a dot on it, and the tube over the circle, are
recorded by the identity with one dot on the component of the arc. -/
theorem records_curtainAndTube : Records twoPoints (fun _ => sphere (Complex.I / 2) (1 / 4))
    (fun _ => sphere (Complex.I / 2) (1 / 4)) curtainAndTube {(0, 1 / 2)} dotOnCurtain := by
  have hne := isConnected_circle.nonempty
  have hdis := disjoint_diameter_circle.set_prod_left (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1)
  have h0 : (0 : ℂ) ∈ segment ℝ (1 : ℂ) (-1) := ⟨1 / 2, 1 / 2, by norm_num, by norm_num,
    by norm_num, by norm_num⟩
  have hdot : ((0 : ℂ), (1 / 2 : ℝ)) ∈ segment ℝ (1 : ℂ) (-1) ×ˢ Icc (0 : ℝ) 1 :=
    ⟨h0, by norm_num, by norm_num⟩
  have hcirc : ∀ t ∈ Icc (0 : ℝ) 1, ((sphere (Complex.I / 2) (1 / 4)) ×ˢ {t} : Set (ℂ × ℝ)) ⊆
      sphere (Complex.I / 2) (1 / 4) ×ˢ Icc (0 : ℝ) 1 := fun t ht =>
    prod_mono subset_rfl (singleton_subset_iff.2 ht)
  refine records_of_components (fun _ => hne) (fun _ => hne)
    (Sum.elim (fun _ => segment ℝ 1 (-1) ×ˢ Icc 0 1)
      fun _ => sphere (Complex.I / 2) (1 / 4) ×ˢ Icc 0 1) ?_ ?_ ?_ ?_ rfl ?_
  · rw [components_curtainAndTube]
    rintro (i | l)
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (i | l | l)
    · refine prod_mono (singleton_subset_iff.2 ?_) subset_rfl
      fin_cases i
      exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]
    · exact hcirc 0 (by simp)
    · exact hcirc 1 (by simp)
  · rintro (i | l)
    · refine ⟨⟨1, isOfType_curtain⟩, ?_⟩
      show ({(0, 1 / 2)} ∩ segment ℝ (1 : ℂ) (-1) ×ˢ Icc (0 : ℝ) 1).encard = 1
      rw [inter_eq_left.2 (singleton_subset_iff.2 hdot), encard_singleton]
    · refine ⟨⟨2, isOfType_tube _ (by norm_num)⟩, ?_⟩
      show ({(0, 1 / 2)} ∩ sphere (Complex.I / 2) (1 / 4) ×ˢ Icc (0 : ℝ) 1).encard = 0
      rw [encard_eq_zero, singleton_inter_eq_empty]
      exact fun h => hdis.le_bot ⟨hdot, h⟩
  · have hd : ∀ x y, dotOnCurtain.rel.r x y ↔ x.isLeft = y.isLeft := by decide
    have hne' : segment ℝ (1 : ℂ) (-1) ×ˢ Icc (0 : ℝ) 1 ≠
        sphere (Complex.I / 2) (1 / 4) ×ˢ Icc (0 : ℝ) 1 := fun h => hdis.le_bot ⟨hdot, h ▸ hdot⟩
    intro x y
    rw [hd]
    rcases x with i | l <;> rcases y with j | m
    exacts [iff_of_true rfl rfl, iff_of_false Bool.noConfusion hne',
      iff_of_false Bool.noConfusion hne'.symm, iff_of_true rfl rfl]
  · rw [components_curtainAndTube]
    rintro K (rfl | rfl) hK
    · exact lt_irrefl (0 : ℝ) (hK (a := (0, 0)) ⟨h0, left_mem_Icc.2 zero_le_one⟩).2.1
    · obtain ⟨z, hz⟩ := hne
      exact lt_irrefl (0 : ℝ) (hK (a := (z, 0)) ⟨hz, left_mem_Icc.2 zero_le_one⟩).2.1

/-- The round sphere of radius `r` about the point `(c, 1 / 2)` of the cylinder. -/
def roundSphere (c : ℂ) (r : ℝ) : Set (ℂ × ℝ) := {q | ‖q.1 - c‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = r ^ 2}

/-- A round sphere is a sphere. -/
theorem isOfType_roundSphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    Surface.IsOfType (roundSphere c r) 0 0 0 := by
  have hmem : ∀ x : EuclideanSpace ℝ (Fin 3), x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↔
      x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
  have h : range (fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      ((c + r * ((x.1 0 : ℂ) + x.1 1 * Complex.I), r * x.1 2 + 1 / 2) : ℂ × ℝ)) =
        roundSphere c r := by
    ext ⟨z, t⟩
    simp only [roundSphere, mem_ofPred_eq, Complex.sq_norm, Complex.normSq_apply]
    constructor
    · rintro ⟨⟨x, hx⟩, h⟩
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have := (hmem x).1 hx
      simp
      linear_combination r ^ 2 * this
    · intro h
      have hr' := hr.ne'
      refine ⟨⟨!₂[(z - c).re / r, (z - c).im / r, (t - 1 / 2) / r], (hmem _).2 ?_⟩,
        Prod.ext ?_ ?_⟩
      · simp
        field_simp
        simp at h
        linear_combination 4 * h
      · refine Complex.ext ?_ ?_ <;> simp <;> field_simp <;> ring
      · simp
        field_simp
        ring
  rw [← h]
  refine isOfType_range TopManifold.isOfType_sphere (by fun_prop) fun x y hxy => ?_
  rw [Prod.mk.injEq, add_right_inj] at hxy
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have h3 := mul_left_cancel₀ hr' hxy.1
  have h0 := congrArg Complex.re h3
  have h1 := congrArg Complex.im h3
  have h2 := mul_left_cancel₀ hr.ne' (add_right_cancel hxy.2)
  simp at h0 h1
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  exacts [h0, h1, h2]

/-- A round sphere is closed and connected. -/
theorem isConnected_roundSphere (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsClosed (roundSphere c r) ∧ IsConnected (roundSphere c r) := by
  refine ⟨isClosed_eq (by fun_prop) (by fun_prop), ?_⟩
  have := (isOfType_roundSphere c hr).connectedSpace
  exact isConnected_iff_connectedSpace.2 this

/-- A round sphere that fits is inside the cylinder. -/
theorem roundSphere_subset {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2) (hc : ‖c‖ + r < 1) :
    roundSphere c r ⊆ ball 0 1 ×ˢ Ioo 0 1 := fun q hq => by
  have hq' : ‖q.1 - c‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = r ^ 2 := hq
  have h1 : ‖q.1 - c‖ ≤ r := abs_le_of_sq_le_sq' (by nlinarith) hr.le |>.2
  have h2 := abs_le_of_sq_le_sq' (a := q.2 - 1 / 2) (b := r) (by nlinarith) hr.le
  have h3 : ‖q.1‖ ≤ ‖q.1 - c‖ + ‖c‖ := by simpa using norm_add_le (q.1 - c) c
  exact ⟨mem_ball_zero_iff.2 (by linarith), by linarith, by linarith⟩

/-- Nothing is recorded by the identity of the smoothing without arcs and loops. -/
theorem records_empty (D : Set (ℂ × ℝ)) :
    Records ![] (fun l : (CobordismSanity.loops 0).Loop => l.elim0)
      (fun l : (CobordismSanity.loops 0).Loop => l.elim0) ∅ D
        (DottedCobordism.id (CobordismSanity.loops 0)) :=
  have no : IsEmpty (Port (CobordismSanity.loops 0) (CobordismSanity.loops 0)) :=
    ⟨by rintro (i | l | l) <;> exact Fin.elim0 ‹_›⟩
  records_of_components (fun l => l.elim0) (fun l => l.elim0) (fun _ => ∅) (fun x => no.elim x)
    (fun x => no.elim x) (fun x => no.elim x) (fun x => no.elim x) rfl (by simp)

/-- A round sphere with one dot, added to a surface, is recorded by one more closed component. -/
theorem records_union_roundSphere {c : ℂ} {r : ℝ} {q : ℂ × ℝ}
    (h : Records p γ γ' S D C) (hS : IsClosed S) (hr : 0 < r) (hr' : r < 1 / 2) (hc : ‖c‖ + r < 1)
    (hd : Disjoint S (roundSphere c r)) (hD : D ∩ roundSphere c r = {q}) :
    Records p γ γ' (S ∪ roundSphere c r) D (C.addClosed 0 1) :=
  records_union h hS (isConnected_roundSphere c hr).1 (isConnected_roundSphere c hr).2 hd
    (roundSphere_subset hr hr' hc)
      ⟨⟨0, isOfType_roundSphere c hr⟩, by rw [hD, encard_singleton]; rfl⟩

/-- **Example.**  The round sphere with a dot at its north pole is recorded, over a curve without
points, by the closed surface of genus `0` with one dot. -/
theorem records_roundSphere : Records ![] (fun l : (CobordismSanity.loops 0).Loop => l.elim0)
    (fun l : (CobordismSanity.loops 0).Loop => l.elim0) (roundSphere 0 (1 / 4)) {(0, 3 / 4)}
      (DottedCobordismSanity.closedSurface 0 1) := by
  have h := records_union_roundSphere (c := 0) (r := 1 / 4) (records_empty {(0, 3 / 4)})
    isClosed_empty (by norm_num) (by norm_num) (by norm_num) (empty_disjoint _)
      (inter_eq_left.2 (singleton_subset_iff.2 (by norm_num [roundSphere])))
  rwa [empty_union] at h

/-- The half sphere over a circle at the bottom of the cylinder. -/
def halfSphere : Set (ℂ × ℝ) := {q | ‖q.1‖ ^ 2 + q.2 ^ 2 = 1 / 4 ∧ 0 ≤ q.2}

/-- The half sphere is a disc. -/
theorem isOfType_halfSphere : Surface.IsOfType halfSphere 0 1 0 := by
  have h : range (fun z : closedBall (0 : ℂ) 1 =>
      ((1 / 2 * z.1, 1 / 2 * √(1 - ‖z.1‖ ^ 2)) : ℂ × ℝ)) = halfSphere := by
    ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨w, hw⟩, h⟩
      rw [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hw' : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      have h1 := Real.sq_sqrt (x := 1 - ‖w‖ ^ 2) (by nlinarith [norm_nonneg w])
      refine ⟨?_, by positivity⟩
      simp
      linear_combination (1 / 4) * h1
    · rintro ⟨h, ht : 0 ≤ t⟩
      have h' : ‖z‖ ^ 2 + t ^ 2 = 1 / 4 := h
      have h2 : ‖2 * z‖ = 2 * ‖z‖ := by simp
      refine ⟨⟨2 * z, mem_closedBall_zero_iff.2 ?_⟩, Prod.ext (by simp) ?_⟩
      · rw [h2]
        nlinarith [norm_nonneg z]
      · show 1 / 2 * √(1 - ‖2 * z‖ ^ 2) = t
        rw [h2, show 1 - (2 * ‖z‖) ^ 2 = (2 * t) ^ 2 by linear_combination -4 * h',
          Real.sqrt_sq (by linarith)]
        ring
  rw [← h]
  refine isOfType_range Surface.isOfType_closedBall_complex (by fun_prop) fun z w hzw => ?_
  rw [Prod.mk.injEq] at hzw
  exact Subtype.ext (mul_left_cancel₀ (by norm_num) hzw.1)

/-- **Example.**  The half sphere over a circle at the bottom is recorded by the disc that caps a
loop of the lower smoothing. -/
theorem records_halfSphere :
    Records ![] (fun _ : (CobordismSanity.loops 1).Loop => sphere 0 (1 / 2))
      (fun l : (CobordismSanity.loops 0).Loop => l.elim0) halfSphere ∅
        DottedCobordismSanity.plainCap := by
  have hc : IsConnected halfSphere := by
    have := isOfType_halfSphere.connectedSpace
    exact isConnected_iff_connectedSpace.2 this
  have hp : connectedComponentIn halfSphere '' halfSphere = {halfSphere} :=
    FurtherNotions.pieces_of_isConnected hc
  have hs : (sphere (0 : ℂ) (1 / 2)) ×ˢ {(0 : ℝ)} ⊆ halfSphere := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    norm_num [halfSphere, hz]
  have hne : (sphere (0 : ℂ) (1 / 2)).Nonempty := NormedSpace.sphere_nonempty.2 (by norm_num)
  refine records_of_components (fun _ => hne) (fun l => l.elim0) (fun _ => halfSphere)
    (fun _ => hp ▸ rfl) ?_ (fun x => ⟨⟨1, ?_⟩, ?_⟩) (fun x y => iff_of_true ?_ rfl) ?_ ?_
  · rintro (i | l | l)
    exacts [i.elim0, hs, l.elim0]
  · have : DottedCobordismSanity.plainCap.genus x = 0 := by revert x; decide
    rw [this]
    exact isOfType_halfSphere
  · have : DottedCobordismSanity.plainCap.dots x = 0 := by revert x; decide
    rw [this, empty_inter, encard_empty, Nat.cast_zero]
  · revert x y
    decide
  · decide
  · rintro K hK hK'
    rw [hp, mem_singleton_iff] at hK
    obtain ⟨z, hz⟩ := hne
    exact lt_irrefl (0 : ℝ) (hK' (a := (z, 0)) (hK ▸ hs ⟨hz, rfl⟩)).2.1

/-- The half sphere that hangs from a circle at the top of the cylinder. -/
def hangingHalfSphere : Set (ℂ × ℝ) := {q | (q.1, 1 - q.2) ∈ halfSphere}

/-- **Example.**  The half sphere that hangs from a circle at the top is recorded by the disc that
is bounded by a loop of the upper smoothing. -/
theorem records_hangingHalfSphere : Records ![] (fun l : (CobordismSanity.loops 0).Loop => l.elim0)
    (fun _ : (CobordismSanity.loops 1).Loop => sphere 0 (1 / 2)) hangingHalfSphere ∅
      DottedCobordismSanity.plainCup := by
  have ht : Surface.IsOfType hangingHalfSphere 0 1 0 := isOfType_halfSphere.of_homeomorph
    (((Homeomorph.refl ℂ).prodCongr (Homeomorph.subLeft (1 : ℝ))).sets
      (s := hangingHalfSphere) (t := halfSphere) rfl).symm
  have hc : IsConnected hangingHalfSphere := by
    have := ht.connectedSpace
    exact isConnected_iff_connectedSpace.2 this
  have hp : connectedComponentIn hangingHalfSphere '' hangingHalfSphere = {hangingHalfSphere} :=
    FurtherNotions.pieces_of_isConnected hc
  have hs : (sphere (0 : ℂ) (1 / 2)) ×ˢ {(1 : ℝ)} ⊆ hangingHalfSphere := by
    rintro ⟨z, t⟩ ⟨hz, rfl⟩
    rw [mem_sphere_zero_iff_norm] at hz
    norm_num [hangingHalfSphere, halfSphere, hz]
  have hne : (sphere (0 : ℂ) (1 / 2)).Nonempty := NormedSpace.sphere_nonempty.2 (by norm_num)
  refine records_of_components (fun l => l.elim0) (fun _ => hne) (fun _ => hangingHalfSphere)
    (fun _ => hp ▸ rfl) ?_ (fun x => ⟨⟨1, ?_⟩, ?_⟩) (fun x y => iff_of_true ?_ rfl) ?_ ?_
  · rintro (i | l | l)
    exacts [i.elim0, l.elim0, hs]
  · have : DottedCobordismSanity.plainCup.genus x = 0 := by revert x; decide
    rw [this]
    exact ht
  · have : DottedCobordismSanity.plainCup.dots x = 0 := by revert x; decide
    rw [this, empty_inter, encard_empty, Nat.cast_zero]
  · revert x y
    decide
  · decide
  · rintro K hK hK'
    rw [hp, mem_singleton_iff] at hK
    obtain ⟨z, hz⟩ := hne
    exact lt_irrefl (1 : ℝ) (hK' (a := (z, 1)) (hK ▸ hs ⟨hz, rfl⟩)).2.2

/-- The points at which a positively homogeneous function is at most `1` form a disc. -/
theorem isOfType_setOf_le_one {N : ℂ → ℝ} (hN : Continuous N)
    (hr : ∀ r : ℝ, 0 ≤ r → ∀ w, N (r * w) = r * N w) (h1 : ∀ w, ‖w‖ ≤ N w) :
    Surface.IsOfType {w | N w ≤ 1} 0 1 0 := by
  have h0 : ∀ w, w ≠ 0 → 0 < N w := fun w hw => (norm_pos_iff.2 hw).trans_le (h1 w)
  have hN0 : N 0 = 0 := by simpa using hr 0 le_rfl 0
  have hφ : ∀ w, ‖((‖w‖ / N w : ℝ) * w : ℂ)‖ ≤ ‖w‖ := fun w => by
    have h := (norm_nonneg w).trans (h1 w)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_left (norm_nonneg w) (div_le_one_of_le₀ (h1 w) h)
  have hc : Continuous fun w : ℂ => ((‖w‖ / N w : ℝ) * w : ℂ) := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    rcases eq_or_ne w 0 with rfl | hw
    · simpa [ContinuousAt] using squeeze_zero_norm hφ (continuous_norm.tendsto' 0 0 norm_zero)
    · exact ((Complex.continuous_ofReal.continuousAt.comp
        (continuous_norm.continuousAt.div hN.continuousAt (h0 w hw).ne')).mul continuousAt_id)
  have hNφ : ∀ w, N ((‖w‖ / N w : ℝ) * w) = ‖w‖ := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · simp [hN0]
    · rw [hr _ (div_nonneg (norm_nonneg w) (h0 w hw).le), div_mul_cancel₀ _ (h0 w hw).ne']
  have h : range (fun w : closedBall (0 : ℂ) 1 => ((‖w.1‖ / N w.1 : ℝ) * w.1 : ℂ)) =
      {w | N w ≤ 1} := by
    ext w
    constructor
    · rintro ⟨w, rfl⟩
      exact (hNφ w).trans_le (mem_closedBall_zero_iff.1 w.2)
    · intro hw
      rcases eq_or_ne w 0 with rfl | hw0
      · exact ⟨⟨0, by simp⟩, by simp⟩
      have h2 := norm_pos_iff.2 hw0
      have h3 := (h0 w hw0).ne'
      have h4 : ‖((N w / ‖w‖ : ℝ) * w : ℂ)‖ = N w := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := h0 w hw0; positivity),
          div_mul_cancel₀ _ h2.ne']
      refine ⟨⟨(N w / ‖w‖ : ℝ) * w, mem_closedBall_zero_iff.2 (h4.trans_le hw)⟩, ?_⟩
      show ((_ / N ((N w / ‖w‖ : ℝ) * w) : ℝ) * ((N w / ‖w‖ : ℝ) * w) : ℂ) = w
      rw [h4, hr _ (by have := h0 w hw0; positivity), ← mul_assoc, ← Complex.ofReal_mul]
      have : N w / (N w / ‖w‖ * N w) * (N w / ‖w‖) = 1 := by field_simp
      rw [this, Complex.ofReal_one, one_mul]
  refine h ▸ isOfType_range Surface.isOfType_closedBall_complex (hc.comp continuous_subtype_val)
    fun v w hvw => Subtype.ext ?_
  have hvw : ((‖v.1‖ / N v.1 : ℝ) * v.1 : ℂ) = (‖w.1‖ / N w.1 : ℝ) * w.1 := hvw
  have e1 : ‖v.1‖ = ‖w.1‖ := (hNφ v).symm.trans ((congrArg N hvw).trans (hNφ w))
  rcases eq_or_ne v.1 0 with hv | hv
  · rw [hv, norm_zero, eq_comm, norm_eq_zero] at e1
    rw [hv, e1]
  have hw : w.1 ≠ 0 := norm_pos_iff.1 (e1 ▸ norm_pos_iff.2 hv)
  have h2 := norm_pos_iff.2 hw
  have e2 := congrArg (‖·‖) hvw
  simp only [norm_mul, Complex.norm_real, e1, Real.norm_of_nonneg (div_nonneg h2.le (h0 _ hv).le),
    Real.norm_of_nonneg (div_nonneg h2.le (h0 _ hw).le)] at e2
  rw [e1, mul_right_cancel₀ h2.ne' e2] at hvw
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (div_pos h2 (h0 _ hw)).ne') hvw

/-- The saddle `2 x y = (t - 1 / 2) (1 - ‖z‖ ^ 2)` in the cylinder is a disc. -/
theorem isOfType_saddle : Surface.IsOfType {q : ℂ × ℝ | q ∈ solidCylinder ∧
    2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)} 0 1 0 := by
  let N : ℂ → ℝ := fun w => max ‖w‖ (√(2 * |w.re ^ 2 - w.im ^ 2|))
  have hN : ∀ w, N w ≤ 1 ↔ w.re ^ 2 + w.im ^ 2 ≤ 1 ∧ |w.re ^ 2 - w.im ^ 2| ≤ 1 / 2 := fun w => by
    rw [max_le_iff, Real.sqrt_le_one, ← sq_le_one_iff₀ (norm_nonneg w), Complex.sq_norm,
      Complex.normSq_apply, ← sq, ← sq]
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  have h := isOfType_setOf_le_one (N := N) (by fun_prop) (fun r hr w => ?_) fun w => le_max_left _ _
  · obtain ⟨s, hsc, hs⟩ : ∃ s : {w | N w ≤ 1} → ℝ, Continuous s ∧
        ∀ w, s w = w.1.re ^ 2 - w.1.im ^ 2 := ⟨_, by fun_prop, fun _ => rfl⟩
    have hs1 : ∀ w, 0 < 1 + s w ∧ 0 < 1 - s w := fun w => by
      have := abs_le.1 ((hN w).1 w.2).2
      rw [hs]
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    obtain ⟨u, hu, hu1⟩ : ∃ u : {w | N w ≤ 1} → ℝ, Continuous u ∧
        ∀ w, u w * √(1 + s w) = w.1.re := ⟨fun w => w.1.re / √(1 + s w),
      Continuous.div (by fun_prop) (by fun_prop) fun w => (Real.sqrt_pos.2 (hs1 w).1).ne',
      fun w => div_mul_cancel₀ _ (Real.sqrt_pos.2 (hs1 w).1).ne'⟩
    obtain ⟨v, hv, hv1⟩ : ∃ v : {w | N w ≤ 1} → ℝ, Continuous v ∧
        ∀ w, v w * √(1 - s w) = w.1.im := ⟨fun w => w.1.im / √(1 - s w),
      Continuous.div (by fun_prop) (by fun_prop) fun w => (Real.sqrt_pos.2 (hs1 w).2).ne',
      fun w => div_mul_cancel₀ _ (Real.sqrt_pos.2 (hs1 w).2).ne'⟩
    let f : {w | N w ≤ 1} → ℂ × ℝ := fun w =>
      (((u w + v w) / √2 : ℝ) + ((u w - v w) / √2 : ℝ) * Complex.I, 1 / 2 + s w)
    have hf : Continuous f := by fun_prop
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have h2' : √2 ≠ 0 := by positivity
    have hr : range f = {q : ℂ × ℝ | q ∈ solidCylinder ∧
        2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)} := by
      ext q
      constructor
      · rintro ⟨w, rfl⟩
        obtain ⟨hw1, hw2⟩ := (hN w).1 w.2
        have hw2 := abs_le.1 hw2
        have e1 : u w ^ 2 * (1 + s w) = w.1.re ^ 2 := by
          rw [← hu1, mul_pow, Real.sq_sqrt (hs1 w).1.le]
        have e2 : v w ^ 2 * (1 - s w) = w.1.im ^ 2 := by
          rw [← hv1, mul_pow, Real.sq_sqrt (hs1 w).2.le]
        have e3 := hs w
        have hre : (f w).1.re = (u w + v w) / √2 := by simp [f]
        have him : (f w).1.im = (u w - v w) / √2 := by simp [f]
        have ht : (f w).2 = 1 / 2 + s w := rfl
        have hn : ‖(f w).1‖ ^ 2 = u w ^ 2 + v w ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
          field_simp
          rw [h2]
          ring
        refine ⟨EmbeddedCob3.mem_solidCylinder'.2 ⟨?_, ?_, ?_⟩, ?_⟩
        · rw [← sq_le_one_iff₀ (norm_nonneg _), hn]
          by_contra! h
          nlinarith [mul_pos (mul_pos (hs1 w).1 (hs1 w).2) (sub_pos.2 h)]
        · rw [ht]; linarith
        · rw [ht]; linarith
        · rw [hn, hre, him, ht]
          field_simp
          rw [h2]
          linear_combination 4 * e1 - 4 * e2 - 4 * e3
      · rintro ⟨hq, h⟩
        obtain ⟨hq1, hq2, hq3⟩ := EmbeddedCob3.mem_solidCylinder'.1 hq
        have h3 : ‖q.1‖ ^ 2 = q.1.re ^ 2 + q.1.im ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
        have h4 : 0 ≤ 1 + (q.2 - 1 / 2) := by linarith
        have h5 : 0 ≤ 1 - (q.2 - 1 / 2) := by linarith
        let w : ℂ := ⟨√(1 + (q.2 - 1 / 2)) * ((q.1.re + q.1.im) / √2),
          √(1 - (q.2 - 1 / 2)) * ((q.1.re - q.1.im) / √2)⟩
        have hwre : w.re ^ 2 = (1 + (q.2 - 1 / 2)) * (q.1.re + q.1.im) ^ 2 / 2 := by
          rw [mul_pow, Real.sq_sqrt h4, div_pow, h2, mul_div_assoc]
        have hwim : w.im ^ 2 = (1 - (q.2 - 1 / 2)) * (q.1.re - q.1.im) ^ 2 / 2 := by
          rw [mul_pow, Real.sq_sqrt h5, div_pow, h2, mul_div_assoc]
        rw [h3] at h
        have h6 : w.re ^ 2 - w.im ^ 2 = q.2 - 1 / 2 := by
          rw [hwre, hwim]
          linear_combination h
        have h7 : w.re ^ 2 + w.im ^ 2 = 1 - (1 - (q.1.re ^ 2 + q.1.im ^ 2)) *
            ((1 + (q.2 - 1 / 2)) * (1 - (q.2 - 1 / 2))) := by
          rw [hwre, hwim]
          linear_combination (q.2 - 1 / 2) * h
        have h8 : q.1.re ^ 2 + q.1.im ^ 2 ≤ 1 := h3 ▸ pow_le_one₀ (norm_nonneg _) hq1
        have hw : N w ≤ 1 := (hN w).2
          ⟨by nlinarith [mul_nonneg (sub_nonneg.2 h8) (mul_nonneg h4 h5)],
            by rw [h6]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
        have hsw : s ⟨w, hw⟩ = q.2 - 1 / 2 := (hs _).trans h6
        have huw : u ⟨w, hw⟩ = (q.1.re + q.1.im) / √2 :=
          mul_right_cancel₀ (Real.sqrt_pos.2 (hs1 ⟨w, hw⟩).1).ne'
            ((hu1 ⟨w, hw⟩).trans (by rw [hsw, mul_comm]))
        have hvw : v ⟨w, hw⟩ = (q.1.re - q.1.im) / √2 :=
          mul_right_cancel₀ (Real.sqrt_pos.2 (hs1 ⟨w, hw⟩).2).ne'
            ((hv1 ⟨w, hw⟩).trans (by rw [hsw, mul_comm]))
        refine ⟨⟨w, hw⟩, Prod.ext (Complex.ext ?_ ?_) ?_⟩
        · simp [f, huw, hvw]
          field_simp
          rw [h2]
          ring
        · simp [f, huw, hvw]
          field_simp
          rw [h2]
          ring
        · show 1 / 2 + s ⟨w, hw⟩ = q.2
          rw [hsw]
          ring
    rw [← hr]
    have : CompactSpace {w | N w ≤ 1} := isCompact_iff_compactSpace.1
      ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (isClosed_le (by fun_prop) continuous_const)
          fun w hw => mem_closedBall_zero_iff.2 ((le_max_left _ _).trans hw))
    refine isOfType_range h hf fun w w' hw => ?_
    have e1 : (u w + v w) / √2 = (u w' + v w') / √2 := by
      simpa [f] using congrArg (fun q : ℂ × ℝ => q.1.re) hw
    have e2 : (u w - v w) / √2 = (u w' - v w') / √2 := by
      simpa [f] using congrArg (fun q : ℂ × ℝ => q.1.im) hw
    have e3 : s w = s w' := add_left_cancel (congrArg Prod.snd hw)
    rw [div_left_inj' h2'] at e1 e2
    refine Subtype.ext (Complex.ext ?_ ?_)
    · rw [← hu1, ← hu1, e3, show u w = u w' by linarith]
    · rw [← hv1, ← hv1, e3, show v w = v w' by linarith]
  · have h1 : 2 * |(r * w).re ^ 2 - (r * w).im ^ 2| = r ^ 2 * (2 * |w.re ^ 2 - w.im ^ 2|) := by
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pow, mul_pow, ← mul_sub, abs_mul,
        abs_of_nonneg (sq_nonneg r)]
      ring
    show max _ _ = r * max _ _
    rw [mul_max_of_nonneg _ _ hr, h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hr]

/-- **Example.**  The saddle between the two pairs of arcs with the ends `i`, `-1`, `-i` and `1` is
recorded by the saddle cobordism of the two smoothings of a crossing. -/
theorem records_saddle : Records ![Complex.I, -1, -Complex.I, 1]
    (fun l : CobordismSanity.sideways.Loop => l.elim0)
    (fun l : CobordismSanity.upright.Loop => l.elim0) {q : ℂ × ℝ | q ∈ solidCylinder ∧
      2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)} ∅
        (DottedCobordism.ofCobordism CobordismSanity.saddle) := by
  set S : Set (ℂ × ℝ) := {q | q ∈ solidCylinder ∧
    2 * q.1.re * q.1.im = (q.2 - 1 / 2) * (1 - ‖q.1‖ ^ 2)}
  have hc : IsConnected S := by
    have := isOfType_saddle.connectedSpace
    exact isConnected_iff_connectedSpace.2 this
  have hp := FurtherNotions.pieces_of_isConnected hc
  have h1 : ∀ (i : Fin 4) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ((![Complex.I, -1, -Complex.I, 1] : Fin 4 → ℂ) i, t) ∈ S := fun i t ht => by
    fin_cases i <;> exact ⟨EmbeddedCob3.mem_solidCylinder'.2 ⟨by simp, ht⟩, by simp⟩
  refine records_of_components (fun l => l.elim0) (fun l => l.elim0) (fun _ => S)
    (fun _ => hp.ge rfl) (fun x => ?_) (fun x => ⟨⟨1, isOfType_saddle⟩, by simp; rfl⟩)
    (fun _ _ => iff_of_true trivial rfl) rfl fun K hK h => ?_
  · rcases x with i | l | l
    · rintro ⟨z, t⟩ ⟨rfl, ht⟩
      exact h1 i t ht
    · exact l.elim0
    · exact l.elim0
  · have h2 := h ((hp.le hK).ge (h1 0 0 (by simp)))
    exact lt_irrefl _ h2.2.1

/-- The dot on the curtain has to be recorded, and on the right component. -/
theorem not_records_curtainAndTube {C : DottedCobordism (oneArc 1) (oneArc 1)}
    (hC : C.dots (Sum.inl 0) ≠ 1 ∨ C.dots (Sum.inr (Sum.inl (0 : Fin 1))) ≠ 0) :
    ¬ Records twoPoints (fun _ => sphere (Complex.I / 2) (1 / 4))
      (fun _ => sphere (Complex.I / 2) (1 / 4)) curtainAndTube {(0, 1 / 2)} C := fun h => by
  have hne := isConnected_circle.nonempty
  obtain rfl := records_unique (fun _ => hne) (fun _ => hne) h records_curtainAndTube
  revert hC
  decide

end Surfaces

/-! ### Functors -/

section Functors

open CategoryTheory KhovanovB.Wehrli

/-- **The embedding can be forgotten.**  When the boundary points are numbered along the circle,
there is a functor that forgets the embedding. -/
theorem exists_forgetsEmbedding_exp {θ : Fin k → ℝ} (hθ : StrictMono θ)
    (hθ' : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ F : EmbeddedCobEll (range fun i => Complex.exp (θ i * Complex.I)) ⥤ CobEll k,
      ForgetsEmbedding (fun i => Complex.exp (θ i * Complex.I)) F := by
  obtain ⟨-, hinj, hside⟩ := injective_exp_angles hθ hθ'
  obtain ⟨F, hF, -⟩ := exists_forgetsEmbedding_linear hinj hside
  exact ⟨F, hF⟩

/-- There is room for a small circle beside a curve. -/
theorem exists_room {B T : Set ℂ} (hT : IsSmoothing B T) :
    ∃ (c : ℂ) (r : ℝ), 0 < r ∧ ‖c‖ + r ≤ 1 ∧ ∀ z ∈ T, r ≤ ‖z - c‖ := by
  obtain ⟨-, hc, -, hn, -⟩ := hT
  obtain ⟨z, hz, hzT⟩ : ∃ z ∈ ball (0 : ℂ) 1, z ∉ T := by
    by_contra! h
    obtain ⟨U, g, hU, h0, -, hv, hTU⟩ := hn 0 (h 0 (mem_ball_self one_pos))
    obtain ⟨v, -, hv⟩ := hv 0 h0
    have hg : g =ᶠ[nhds 0] fun _ => 0 := Filter.eventually_of_mem
      ((hU.inter isOpen_ball).mem_nhds ⟨h0, mem_ball_self one_pos⟩)
      fun q hq => (hTU.le ⟨h q hq.2, hq.1⟩).2.2
    exact hv (by rw [hg.fderiv_eq, fderiv_fun_const]; rfl)
  obtain ⟨r, hr, h⟩ := nhds_basis_closedBall.mem_iff.1 (hc.isClosed.isOpen_compl.mem_nhds hzT)
  refine ⟨z, min r (1 - ‖z‖), lt_min hr (sub_pos.2 (mem_ball_zero_iff.1 hz)),
    by linarith [min_le_right r (1 - ‖z‖)], fun w hw => le_of_not_gt fun hwz => ?_⟩
  exact h (mem_closedBall_iff_norm.2 (hwz.le.trans (min_le_left _ _))) hw

/-- A functor between preadditive categories is additive if, for every object `O`, it takes some
direct sum of two copies of `O` to a direct sum. -/
theorem additive_of_bicone {A B : Type*} [Category* A] [Preadditive A] [Category* B]
    [Preadditive B] (F : A ⥤ B) (h : ∀ O : A, ∃ b : Limits.BinaryBicone O O,
      F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 _) : F.Additive where
  map_add {O O' f g} := by
    obtain ⟨b, hb⟩ := h O'
    have h1 : f + g = (f ≫ b.inl + g ≫ b.inr) ≫ (b.fst + b.snd) := by simp
    rw [h1, F.map_comp, ← Category.id_comp (F.map (b.fst + b.snd)), ← hb]
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, ← F.map_comp]
    simp

open EmbeddedSanity in
/-- **Additivity is automatic**: a functor forgets the embedding as soon as it takes every curve and
every decorated cobordism to its record.  Indeed a curve with a small circle beside it is the direct
sum of two copies of the curve, with decorated cobordisms as projections and inclusions. -/
theorem forgetsEmbedding_iff {F : EmbeddedCobEll (range p) ⥤ CobEll k}
    (hinj : Function.Injective p) :
    ForgetsEmbedding p F ↔ ∃ γ : ∀ O, (smoothing (F.obj O)).Loop → Set ℂ,
      (∀ O, RecordsCurve p O.curve (smoothing (F.obj O)) (γ O)) ∧
      ∀ (O O' : EmbeddedCobEll (range p)) (S : DecoratedCobordism (range p) O.curve O'.curve),
        ∃ C, Records p (γ O) (γ O') S.surface S.dots C ∧
          F.map (EmbeddedCobEll.homMk S) = CobEll.homMk C := by
  refine ⟨fun h => h.2, fun ⟨γ, hγ, hF⟩ => ⟨additive_of_bicone F fun O => ?_, γ, hγ, hF⟩⟩
  let G := (recordEvaluation hinj hγ).functor
  have e : ∀ {O O' : EmbeddedCobEll (range p)} (S : DecoratedCobordism (range p) O.curve O'.curve),
      F.map (EmbeddedCobEll.homMk S) = G.map (EmbeddedCobEll.homMk S) := fun {O O'} S => by
    obtain ⟨C, hC, h⟩ := hF O O' S
    refine h.trans (.trans ?_ ((recordEvaluation hinj hγ).functor_map_homMk S).symm)
    exact congrArg CobEll.homMk
      (hC.unique (hγ O) (hγ O') (exists_records (hγ O) (hγ O') S).choose_spec)
  obtain ⟨c, r, hr, hc, h⟩ := exists_room O.isSmoothing_curve
  have hO : besideCurve O hr hc h emptyCurve = O := eq_of_curve_eq (by
    show O.curve ∪ shrinkCurve c r ∅ = O.curve
    simp [shrinkCurve])
  have key : ∃ b : Limits.BinaryBicone (besideCurve O hr hc h emptyCurve)
      (besideCurve O hr hc h emptyCurve),
      F.map b.fst ≫ F.map b.inl + F.map b.snd ≫ F.map b.inr = 𝟙 _ := by
    let B := besideFunctor O hr hc h
    have e' {Q Q' : EmbeddedCobEll ∅} (Y : DecoratedCobordism ∅ Q.curve Q'.curve) :
        F.map (B.map (EmbeddedCobEll.homMk Y)) = G.map (B.map (EmbeddedCobEll.homMk Y)) := by
      rw [besideFunctor_map_homMk]
      exact e _
    refine ⟨B.mapBinaryBicone deloop, (congrArg₂ (· + ·) (congrArg₂ (· ≫ ·) (e' _) (e' _))
      (congrArg₂ (· ≫ ·) (e' _) (e' _))).trans (.trans ?_ (congrArg (fun f => (B ⋙ G).map f)
        homMk_cap_cup |>.trans ((B ⋙ G).map_id _)))⟩
    exact ((B ⋙ G).map_add.trans (congrArg₂ (· + ·) ((B ⋙ G).map_comp _ _)
      ((B ⋙ G).map_comp _ _))).symm
  rwa [hO] at key

/-- A functor that takes every curve to one smoothing does not forget the embedding, since curves
may have different numbers of circles. -/
theorem not_forgetsEmbedding_const (X : Smoothing 0) : ¬ ForgetsEmbedding ![]
    ((Functor.const (EmbeddedCobEll (range ![]))).obj (CobEll.of X)) := by
  rintro ⟨-, γ, hγ, -⟩
  obtain ⟨T, c, hT, hc⟩ := exists_recordsCurve (p := ![]) (fun i => i.elim0) (fun i => i.elim0)
    (fun i => i.elim0) (CobordismSanity.loops (Fintype.card X.Loop + 1))
  obtain ⟨e, -⟩ := recordsCurve_exists_equiv hc (hγ (.of T hT))
  have h := Fintype.card_congr e
  rw [show Fintype.card (CobordismSanity.loops (Fintype.card X.Loop + 1)).Loop =
    Fintype.card X.Loop + 1 from Fintype.card_fin _] at h
  exact Nat.succ_ne_self _ h

/-- **The points have to be numbered along the circle.**  For the points `1`, `-1`, `i`, `-i`, in
this order, no functor forgets the embedding: there is a curve with the chords from `1` to `i` and
from `-1` to `-i`, and no smoothing has the two arcs that these numbers ask for. -/
theorem not_forgetsEmbedding_of_crossed
    (F : EmbeddedCobEll (range ![1, -1, Complex.I, -Complex.I]) ⥤ CobEll 4) :
    ¬ ForgetsEmbedding ![1, -1, Complex.I, -Complex.I] F := by
  rintro ⟨-, γ, hγ, -⟩
  obtain ⟨T, c, hT, -, -, hp⟩ := exists_isSmoothing (p := ![1, Complex.I, -1, -Complex.I])
    (by simp [Fin.forall_fin_succ]) (by
      intro i j h
      fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff] at h ⊢ <;> norm_num at h) (by
      intro i j l hij hjl
      fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [side_eq] at hij hjl ⊢)
    CobordismSanity.sideways
  have hr : range ![1, Complex.I, -1, -Complex.I] = range ![1, -1, Complex.I, -Complex.I] := by
    ext z
    simp only [mem_range, Fin.exists_fin_succ]
    simp
    tauto
  obtain ⟨-, h, -⟩ := hγ (.of T (hr ▸ hT))
  set Z := smoothing (F.obj (.of T (hr ▸ hT)))
  have hs : ∀ i j : Fin 4, CobordismSanity.sideways.pair i = j → connectedComponentIn T
      (![1, Complex.I, -1, -Complex.I] i) = segment ℝ (![1, Complex.I, -1, -Complex.I] i)
        (![1, Complex.I, -1, -Complex.I] j) := fun i j hij =>
    component_eq (hp.ge (Or.inl ⟨i, hij ▸ rfl⟩)) (left_mem_segment ℝ _ _)
  have h0 : Z.pair 0 = 2 := by
    obtain ⟨a, b, ha, hb, hab, h1⟩ := (hs 0 1 rfl).le (h 0)
    have h2 := Z.pair_ne 0
    generalize Z.pair 0 = j at h1 h2
    fin_cases j <;> simp [Complex.ext_iff] at h1 h2 ⊢ <;> linarith
  have h1 : Z.pair 1 = 3 := by
    obtain ⟨a, b, ha, hb, hab, h1⟩ := (hs 2 3 rfl).le (h 1)
    have h2 := Z.pair_ne 1
    generalize Z.pair 1 = j at h1 h2
    fin_cases j <;> simp [Complex.ext_iff] at h1 h2 ⊢ <;> linarith
  have h2 := Z.noncrossing 0 1 (by decide) (by rw [h0]; decide)
  rw [h0, h1] at h2
  exact absurd h2 (by decide)

variable {F G : EmbeddedCobEll (range p) ⥤ CobEll k}

/-- **The values of the functor.**  However the circles of some curves are named, a functor that
forgets the embedding takes every decorated cobordism between them to its record, up to the renaming
of loops. -/
theorem exists_iso_map_homMk (hinj : Function.Injective p) (hF : ForgetsEmbedding p F) {ι : Type*}
    {O : ι → EmbeddedCobEll (range p)} {Z : ι → Smoothing k} {δ : ∀ i, (Z i).Loop → Set ℂ}
    (hZ : ∀ i, RecordsCurve p (O i).curve (Z i) (δ i)) : ∃ a : ∀ i, F.obj (O i) ≅ CobEll.of (Z i),
      ∀ (i j : ι) (A : DecoratedCobordism (range p) (O i).curve (O j).curve) C,
        Records p (δ i) (δ j) A.surface A.dots C →
          F.map (EmbeddedCobEll.homMk A) ≫ (a j).hom = (a i).hom ≫ CobEll.homMk C := by
  obtain ⟨-, γ, hγ, hF⟩ := hF
  choose a ha using fun i => recordsCurve_exists_iso hinj (O i).isSmoothing_curve (hγ _) (hZ i)
  have h1 : ∀ {X Y : Smoothing k} (e : X.Iso Y), CobEll.homMk (.ofCobordism (.ofIso e)) ≫
      CobEll.homMk (.ofCobordism (.ofIso e.symm)) = 𝟙 (CobEll.of X) := fun e => by
    rw [CobEll.homMk_comp, ← DottedCobordism.ofCobordism_comp, Cobordism.ofIso_comp_ofIso_symm]
    exact CobEll.homMk_id _
  refine ⟨fun i => ⟨CobEll.homMk (.ofCobordism (.ofIso (a i))),
    CobEll.homMk (.ofCobordism (.ofIso (a i).symm)), h1 _, h1 (a i).symm⟩, fun i j A D hD => ?_⟩
  obtain ⟨C, hC, h⟩ := hF _ _ A
  rw [h]
  refine (CobEll.homMk_comp _ _).trans (.trans (congrArg _ ?_) (CobEll.homMk_comp _ _).symm)
  obtain ⟨h2, h3, h4, h5⟩ := records_rename (nonempty_of_recordsCurve (hγ _))
    (nonempty_of_recordsCurve (hγ _)) _ (portSet_portEquiv_symm (ha i) (ha j)) hC hD
  refine (DottedCobordism.ofIso_comp_eq_comp_ofIso (a i) (a j) C D fun N =>
    (Cobordism.eq_transport_iff _ _ _ _).2 ⟨h2, fun x => ?_, congrArg (Multiset.map _) h5⟩).symm
  exact congrArg₂ (fun g d => g + N * d) (h3 x) (h4 x)

/-- **The embedding is forgotten**: decorated cobordisms with one record have one image. -/
theorem map_eq_of_records (hinj : Function.Injective p) (hF : ForgetsEmbedding p F)
    {O O' : EmbeddedCobEll (range p)} {A B : DecoratedCobordism (range p) O.curve O'.curve}
    {γ : X.Loop → Set ℂ} {γ' : Y.Loop → Set ℂ} {C : DottedCobordism X Y}
    (hX : RecordsCurve p O.curve X γ) (hY : RecordsCurve p O'.curve Y γ')
    (hA : Records p γ γ' A.surface A.dots C) (hB : Records p γ γ' B.surface B.dots C) :
    F.map (EmbeddedCobEll.homMk A) = F.map (EmbeddedCobEll.homMk B) := by
  obtain ⟨-, δ, hδ, hF⟩ := hF
  obtain ⟨a, ha⟩ := recordsCurve_exists_iso hinj O.isSmoothing_curve hX (hδ O)
  obtain ⟨b, hb⟩ := recordsCurve_exists_iso hinj O'.isSmoothing_curve hY (hδ O')
  obtain ⟨C₁, h₁, e₁⟩ := hF O O' A
  obtain ⟨C₂, h₂, e₂⟩ := hF O O' B
  have key := fun {S D E} => records_rename (p := p) (S := S) (D := D) (C := C) (E := E)
    (nonempty_of_recordsCurve hX) (nonempty_of_recordsCurve hY) _ (portSet_portEquiv_symm ha hb)
  obtain ⟨r₁, g₁, d₁, c₁⟩ := key hA h₁
  obtain ⟨r₂, g₂, d₂, c₂⟩ := key hB h₂
  rw [e₁, e₂, DottedCobordism.ext' (fun x y => (r₁ x y).trans (r₂ x y).symm)
    (fun x => (g₁ x).trans (g₂ x).symm) (fun x => (d₁ x).trans (d₂ x).symm) (c₁.trans c₂.symm)]

/-- **The functor is unique**: two functors that forget the embedding are isomorphic. -/
theorem nonempty_iso_of_forgetsEmbedding (hinj : Function.Injective p)
    (hF : ForgetsEmbedding p F) (hG : ForgetsEmbedding p G) : Nonempty (F ≅ G) := by
  have := hF.1
  obtain ⟨_, δ, hδ, hG⟩ := hG
  obtain ⟨a, ha⟩ := exists_iso_map_homMk (O := fun O => O) hinj hF hδ
  refine ⟨NatIso.ofComponents (F := F) (G := G) a fun {O O'} f => ?_⟩
  have hf := EmbeddedCobEll.mem_span_homMk f
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨A, rfl⟩ := hf
    obtain ⟨C, hC, h⟩ := hG O O' A
    exact (ha O O' A C hC).trans (congrArg _ h.symm)
  | zero =>
    rw [F.map_zero, G.map_zero]
    exact Limits.zero_comp.trans Limits.comp_zero.symm
  | add f g _ _ hf hg =>
    rw [F.map_add, G.map_add]
    exact (Preadditive.add_comp _ _ _ _ _ _).trans
      ((congrArg₂ (· + ·) hf hg).trans (Preadditive.comp_add _ _ _ _ _ _).symm)
  | smul c f _ hf =>
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · rw [zero_smul, F.map_zero, G.map_zero]
      exact Limits.zero_comp.trans Limits.comp_zero.symm
    · rwa [one_smul]

/-- **Nothing is lost.**  A functor that forgets the embedding is a bijection on morphisms: with the
dots, necks can be cut over `𝔽₂`, so in this category an embedded surface is known by the abstract
one. -/
theorem bijective_map_of_forgetsEmbedding (hinj : Function.Injective p) (hF : ForgetsEmbedding p F)
    (O O' : EmbeddedCobEll (range p)) :
    Function.Bijective (F.map : (O ⟶ O') → (F.obj O ⟶ F.obj O')) := by
  have := hF.1
  have : F.Linear (ZMod 2) := ⟨fun f c => by
    obtain rfl | rfl := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) c
    · rw [zero_smul, zero_smul, F.map_zero]
    · rw [one_smul, one_smul]⟩
  exact hF.bijective_map_of_injective hinj O O'

/-- **Connected surfaces.**  A functor that forgets the embedding takes a connected decorated
cobordism of genus `g`, between curves that are not both empty, to the connected abstract surface of
genus `g` between the two smoothings with the same number of dots. -/
theorem map_homMk_of_isConnected (hF : ForgetsEmbedding p F) {O O' : EmbeddedCobEll (range p)}
    (hO : (O.curve ∪ O'.curve).Nonempty) (A : DecoratedCobordism (range p) O.curve O'.curve)
    (hA : IsConnected A.surface) {g : ℕ} (hg : ∀ a n, Surface.IsOfType A.surface a n 0 → a = g) :
    F.map (EmbeddedCobEll.homMk A) = CobEll.homMk (DottedCobordismSanity.wholeDot
      (smoothing (F.obj O)) (smoothing (F.obj O')) g A.dots.ncard) := by
  obtain ⟨-, γ, hγ, hF⟩ := hF
  obtain ⟨C, ⟨hC, hC'⟩, e⟩ := hF O O' A
  obtain ⟨hs, -, -, -, -, hb, ht, hw⟩ := A.isCobordism
  have hp : connectedComponentIn A.surface '' A.surface = {A.surface} :=
    FurtherNotions.pieces_of_isConnected hA
  rw [hp] at hC hC'
  have hd : (A.dots ∩ A.surface).encard = A.dots.ncard := by
    rw [inter_eq_left.2 A.dots_subset_surface, A.finite_dots.cast_ncard_eq]
  have hsub : ∀ x, portSet p (γ O) (γ O') x ⊆ A.surface := by
    rintro (i | l | l) ⟨z, t⟩ ⟨hz, h⟩
    · obtain rfl : z = p i := hz
      exact (hw _ t (mem_sphere_zero_iff_norm.1 (hs.2.2.2.2.ge (mem_range_self i)).2)).2
        ⟨mem_range_self i, h⟩
    · obtain rfl : t = 0 := h
      obtain ⟨⟨w, -, h⟩, -⟩ := (hγ O).2.2.mapsTo (mem_univ l)
      exact (hb z).2 (connectedComponentIn_subset _ w (h ▸ hz))
    · obtain rfl : t = 1 := h
      obtain ⟨⟨w, -, h⟩, -⟩ := (hγ O').2.2.mapsTo (mem_univ l)
      exact (ht z).2 (connectedComponentIn_subset _ w (h ▸ hz))
  have key : ∀ x, C.genus x = g ∧ C.dots x = A.dots.ncard ∧ ∀ y, C.rel.r x y := fun x => by
    obtain ⟨_, rfl, ⟨⟨m, hm⟩, hx⟩, hr⟩ := hC x
    exact ⟨hg _ _ hm, ENat.natCast_inj.1 (hx.symm.trans hd), fun y => (hr y).2 (hsub y)⟩
  rw [e]
  refine congrArg CobEll.homMk (DottedCobordism.ext' (fun x y => iff_of_true ((key x).2.2 y) ⟨⟩)
    (fun x => (key x).1) (fun x => (key x).2.1) (Multiset.ext.2 fun ⟨a, b⟩ => ENat.natCast_inj.1
      ((hC' a b).trans (encard_eq_zero.2 (eq_empty_of_forall_notMem ?_)))))
  rintro _ ⟨rfl, h, -⟩
  obtain ⟨z, hz | hz⟩ := hO
  exacts [lt_irrefl (0 : ℝ) (h ((hb z).2 hz)).2.1, lt_irrefl (1 : ℝ) (h ((ht z).2 hz)).2.2]

/-- **Discs.**  A functor that forgets the embedding takes a contractible surface to the abstract
disc with the same number of dots. -/
theorem map_homMk_of_contractibleSpace (hF : ForgetsEmbedding p F)
    {O O' : EmbeddedCobEll (range p)} (hO : (O.curve ∪ O'.curve).Nonempty)
    (A : DecoratedCobordism (range p) O.curve O'.curve) (hA : ContractibleSpace A.surface) :
    F.map (EmbeddedCobEll.homMk A) = CobEll.homMk (DottedCobordismSanity.wholeDot
      (smoothing (F.obj O)) (smoothing (F.obj O')) 0 A.dots.ncard) := by
  refine map_homMk_of_isConnected hF hO A (isConnected_iff_connectedSpace.2 inferInstance)
    fun a n h => ?_
  have h1 := h.eulerCharacteristic_eq_of_compact.2
  rw [BordismB.eulerCharacteristic_eq_one_of_contractibleSpace] at h1
  omega

/-- **Closed surfaces.**  A functor that forgets the embedding takes a closed connected surface of
genus `g` with dots, a morphism from the empty curve to itself, to the closed abstract surface of
genus `g` with the same number of dots. -/
theorem map_homMk_of_closed (hF : ForgetsEmbedding p F) {O : EmbeddedCobEll (range p)}
    (hO : O.curve = ∅) (A : DecoratedCobordism (range p) O.curve O.curve) {g : ℕ}
    (h : Surface.IsOfType A.surface g 0 0) : F.map (EmbeddedCobEll.homMk A) =
      CobEll.homMk ((DottedCobordism.id (smoothing (F.obj O))).addClosed g A.dots.ncard) := by
  obtain ⟨-, γ, hγ, hF⟩ := hF
  obtain ⟨C, ⟨-, hC'⟩, e⟩ := hF O O A
  have hc := h.connectedSpace
  have hp : connectedComponentIn A.surface '' A.surface = {A.surface} :=
    FurtherNotions.pieces_of_isConnected (isConnected_iff_connectedSpace.2 hc)
  rw [hp] at hC'
  have hd : (A.dots ∩ A.surface).encard = A.dots.ncard := by
    rw [inter_eq_left.2 A.dots_subset_surface, A.finite_dots.cast_ncard_eq]
  have hB : range p = ∅ := by
    rw [← O.isSmoothing_curve.2.2.2.2, hO, empty_inter]
  have no : ∀ x : Port (smoothing (F.obj O)) (smoothing (F.obj O)), False := by
    have hl : ∀ l, False := fun l => by
      obtain ⟨z, hz⟩ := nonempty_of_recordsCurve (hγ O) l
      obtain ⟨⟨w, hw, -⟩, -⟩ := (hγ O).2.2.mapsTo (mem_univ l)
      exact (hO ▸ hw : w ∈ (∅ : Set ℂ))
    rintro (i | l | l)
    exacts [(hB ▸ mem_range_self i : p i ∈ (∅ : Set ℂ)), hl l, hl l]
  have hin : A.surface ⊆ ball 0 1 ×ˢ Ioo 0 1 := fun q hq => by
    obtain ⟨h1, h2⟩ := EmbeddedCob3.mem_solidCylinder'.1 (A.surface_subset hq)
    obtain ⟨-, -, -, -, -, hb, ht, hs⟩ := A.isCobordism
    refine ⟨mem_ball_zero_iff.2 (h1.lt_of_ne fun h => ?_), h2.1.lt_of_ne fun h => ?_,
      h2.2.lt_of_ne fun h => ?_⟩
    · exact (hB ▸ ((hs q.1 q.2 h).1 hq).1 : q.1 ∈ (∅ : Set ℂ))
    · exact (hO ▸ (hb q.1).1 (h ▸ hq) : q.1 ∈ (∅ : Set ℂ))
    · exact (hO ▸ (ht q.1).1 (h ▸ hq) : q.1 ∈ (∅ : Set ℂ))
  rw [e]
  refine congrArg CobEll.homMk (DottedCobordism.ext' (fun x => (no x).elim) (fun x => (no x).elim)
    (fun x => (no x).elim) (Multiset.ext.2 fun ⟨a, b⟩ => ?_))
  have hcount : ((DottedCobordism.id (smoothing (F.obj O))).addClosed g A.dots.ncard).closed.count
      (a, b) = (0 : Multiset (ℕ × ℕ)).count (a, b) + if (a, b) = (g, A.dots.ncard) then 1 else 0 :=
    Multiset.count_cons (a, b) (g, A.dots.ncard) 0
  refine ENat.natCast_inj.1 ((hC' a b).trans ?_)
  rw [hcount, Multiset.count_zero, zero_add]
  split_ifs with hab
  · rw [Prod.mk.injEq] at hab
    obtain ⟨rfl, rfl⟩ := hab
    rw [Nat.cast_one, encard_eq_one]
    exact ⟨A.surface, Subset.antisymm (fun K hK => hK.1)
      (singleton_subset_iff.2 ⟨rfl, hin, ⟨0, h⟩, hd⟩)⟩
  · rw [Nat.cast_zero, encard_eq_zero]
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨rfl, -, ⟨m, hm⟩, hb⟩
    exact hab (Prod.ext (hm.genus_unique h) (ENat.natCast_inj.1 (hb.symm.trans hd)))

/-- The cap, a disc from the circle of radius `1 / 2` to the empty curve. -/
def cap : DecoratedCobordism (range ![]) (sphere (0 : ℂ) (1 / 2)) ∅ where
  surface := LevelSurface.surface LevelSurface.capProfile
  dots := ∅
  isCobordism := by
    rw [range_eq_empty]
    exact LevelSurface.isCobordism_cap
  isVertical := EmbeddedCob3.isVertical_cap
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- **Example.**  A functor that forgets the embedding takes the cap to the abstract disc. -/
theorem map_cap {F : EmbeddedCobEll (range ![]) ⥤ CobEll 0} (hF : ForgetsEmbedding ![] F) :
    F.map (EmbeddedCobEll.homMk (O := .of _ cap.isCobordism.1) (O' := .of _ cap.isCobordism.2.1)
      cap) = CobEll.homMk (DottedCobordismSanity.wholeDot (smoothing (F.obj _))
        (smoothing (F.obj _)) 0 0) := by
  refine (map_homMk_of_contractibleSpace hF ⟨1 / 2, Or.inl ?_⟩ _ contractibleSpace_cap).trans ?_
  · exact mem_sphere_zero_iff_norm.2 (by norm_num)
  · exact congrArg (fun n => CobEll.homMk (DottedCobordismSanity.wholeDot _ _ 0 n)) (ncard_empty _)

/-- The saddle between the two smoothings of the crossing of the axes. -/
def saddle : DecoratedCobordism (range ![Complex.I, -1, -Complex.I, 1])
    {z | z ∈ closedBall 0 1 ∧ 2 * z.re * z.im = -(1 / 4) * (1 - ‖z‖ ^ 2)}
    {z | z ∈ closedBall 0 1 ∧ 2 * z.re * z.im = 1 / 4 * (1 - ‖z‖ ^ 2)} where
  surface := SaddleSurface.surface SaddleSurface.saddleProfile
  dots := ∅
  isCobordism := by
    have h : range ![Complex.I, -1, -Complex.I, 1] = {1, -1, Complex.I, -Complex.I} := by
      ext z
      simp only [mem_range, Fin.exists_fin_succ]
      simp
      tauto
    rw [h]
    exact SaddleSurface.isCobordism_saddle (isSmoothing_saddleLevel (by norm_num) (by norm_num))
      (isSmoothing_saddleLevel (by norm_num) (by norm_num))
  isVertical := SaddleSurface.exists_collar_saddle
  finite_dots := finite_empty
  dots_subset := empty_subset _

/-- **Example.**  A functor that forgets the embedding takes the saddle to the connected surface of
genus zero between the two smoothings of the crossing. -/
theorem map_saddle {F : EmbeddedCobEll (range ![Complex.I, -1, -Complex.I, 1]) ⥤ CobEll 4}
    (hF : ForgetsEmbedding ![Complex.I, -1, -Complex.I, 1] F) :
    F.map (EmbeddedCobEll.homMk (O := .of _ saddle.isCobordism.1)
      (O' := .of _ saddle.isCobordism.2.1) saddle) =
        CobEll.homMk (DottedCobordismSanity.wholeDot (smoothing (F.obj _)) (smoothing (F.obj _))
          0 0) := by
  refine (map_homMk_of_contractibleSpace hF ⟨1, Or.inl ?_⟩ _ contractibleSpace_saddle).trans ?_
  · exact ⟨mem_closedBall_zero_iff.2 (by simp), by simp⟩
  · exact congrArg (fun n => CobEll.homMk (DottedCobordismSanity.wholeDot _ _ 0 n)) (ncard_empty _)

/-- This curve as an object of the category. -/
def arcAndLoop : EmbeddedCobEll (range twoPoints) :=
  .of diameterAndCircle isSmoothing_diameterAndCircle

/-- The curtain over the diameter, with a dot in the middle, and the tube over the circle. -/
def dottedCurtain : DecoratedCobordism (range twoPoints) arcAndLoop.curve arcAndLoop.curve where
  __ := DecoratedCobordism.id isSmoothing_diameterAndCircle
  dots := {(0, 1 / 2)}
  finite_dots := finite_singleton _
  dots_subset := by
    rw [interior_solidCylinder]
    refine singleton_subset_iff.2 ⟨⟨Or.inl ⟨1 / 2, 1 / 2, ?_⟩, ?_⟩, mem_ball_self one_pos, ?_⟩ <;>
      norm_num

/-- **Example.**  A functor that forgets the embedding takes the curve made of a diameter and a
circle to the smoothing with one arc and one loop, and the dotted curtain with the tube beside it to
the identity of this smoothing with one dot on the component of the arc. -/
theorem map_dottedCurtain {F : EmbeddedCobEll (range twoPoints) ⥤ CobEll 2}
    (hF : ForgetsEmbedding twoPoints F) : ∃ a : F.obj arcAndLoop ≅ CobEll.of (oneArc 1),
      F.map (EmbeddedCobEll.homMk dottedCurtain) ≫ a.hom = a.hom ≫ CobEll.homMk dotOnCurtain := by
  have hinj : Function.Injective twoPoints := fun i j h => by
    fin_cases i <;> fin_cases j <;> simp [twoPoints, Complex.ext_iff] at h ⊢ <;> norm_num at h
  obtain ⟨a, ha⟩ := exists_iso_map_homMk hinj hF (ι := Unit) (O := fun _ => arcAndLoop)
    fun _ => recordsCurve_diameterAndCircle
  exact ⟨a (), ha () () _ _ records_curtainAndTube⟩

/-- A round sphere inside the cylinder is a cobordism between empty curves. -/
theorem isCobordism_roundSphere {c : ℂ} {r : ℝ} (hr : 0 < r) (hr' : r < 1 / 2)
    (hc : ‖c‖ + r < 1) : IsCobordism ∅ ∅ ∅ (roundSphere c r) := by
  have hsub := roundSphere_subset hr hr' hc
  rw [← interior_solidCylinder] at hsub
  have hF : ContDiff ℝ ∞ fun q : ℂ × ℝ => ‖q.1 - c‖ ^ 2 + (q.2 - 1 / 2) ^ 2 - r ^ 2 :=
    (((contDiff_fst.sub contDiff_const).norm_sq ℝ).add
      ((contDiff_snd.sub contDiff_const).pow 2)).sub contDiff_const
  have hcyl : roundSphere c r ⊆ solidCylinder := hsub.trans interior_subset
  have hcl := (isConnected_roundSphere c hr).1
  have hin : ∀ q ∈ roundSphere c r, ‖q.1‖ ≠ 1 ∧ q.2 ≠ 0 ∧ q.2 ≠ 1 := fun q hq => by
    have h1 := interior_solidCylinder ▸ hsub hq
    exact ⟨(mem_ball_zero_iff.1 h1.1).ne, h1.2.1.ne', h1.2.2.ne⟩
  have key : IsNeatSurface (roundSphere c r) := by
    have h : {p | p ∈ solidCylinder ∧ ‖p.1 - c‖ ^ 2 + (p.2 - 1 / 2) ^ 2 - r ^ 2 = 0} =
        roundSphere c r :=
      Subset.antisymm (fun q hq => sub_eq_zero.1 hq.2) fun q hq => ⟨hcyl hq, sub_eq_zero.2 hq⟩
    refine h ▸ isNeatSurface_of_regular hF fun p hp h0 => ⟨fun q => (q.1 - c, q.2 - 1 / 2),
      by fun_prop, ?_, ?_⟩
    · filter_upwards [isOpen_interior.mem_nhds (hsub (sub_eq_zero.1 h0))] with q hq
      rw [interior_solidCylinder] at hq
      exact ⟨fun h => absurd h (mem_ball_zero_iff.1 hq.1).ne, fun h => h.elim
        (fun h => absurd h hq.2.1.ne') fun h => absurd h hq.2.2.ne⟩
    · have hd : HasFDerivAt (fun q : ℂ × ℝ => ‖q.1 - c‖ ^ 2 + (q.2 - 1 / 2) ^ 2 - r ^ 2) _ p :=
        (((hasFDerivAt_fst.sub_const c).norm_sq).add
          ((hasFDerivAt_snd.sub_const (1 / 2)).pow 2)).sub_const _
      rw [hd.fderiv]
      rw [Complex.sq_norm, Complex.normSq_apply] at h0
      simp at h0 ⊢
      exact fun h => (pow_pos hr 2).ne' (by linear_combination h / 2 - h0)
  exact ⟨isSmoothing_empty, isSmoothing_empty, isCompact_solidCylinder.of_isClosed_subset hcl hcyl,
    hcyl, key, fun z => iff_of_false (fun h => (hin _ h).2.1 rfl) (notMem_empty z),
    fun z => iff_of_false (fun h => (hin _ h).2.2 rfl) (notMem_empty z),
    fun z t hz => iff_of_false (fun h => (hin _ h).1 hz) fun h => h.1⟩

/-- The sphere of radius `1 / 4` about the middle of the cylinder is disjoint from the smaller
sphere about the same point, and from the one beside it. -/
theorem disjoint_roundSphere {c : ℂ} (hc : c = 0 ∨ c = Complex.I / 2) :
    Disjoint (roundSphere 0 (1 / 4)) (roundSphere c (1 / 8)) := by
  refine disjoint_left.2 fun q hq hq' => ?_
  have h1 : ‖q.1 - 0‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = (1 / 4) ^ 2 := hq
  have h2 : ‖q.1 - c‖ ^ 2 + (q.2 - 1 / 2) ^ 2 = (1 / 8) ^ 2 := hq'
  rw [Complex.sq_norm, Complex.normSq_apply] at h1 h2
  rcases hc with rfl | rfl
  · linarith
  · simp at h1 h2
    nlinarith [sq_nonneg q.1.re, sq_nonneg (q.2 - 1 / 2), sq_nonneg (q.1.im - 1 / 4)]

/-- Two round spheres with one dot each: the smaller one is inside the other one for `c = 0` and
beside it for `c = i / 2`. -/
def twoSpheres (c : ℂ) (hc : c = 0 ∨ c = Complex.I / 2) :
    DecoratedCobordism (range ![]) ∅ ∅ where
  surface := roundSphere 0 (1 / 4) ∪ roundSphere c (1 / 8)
  dots := {(0, 3 / 4), (c, 5 / 8)}
  isCobordism := by
    have h : ‖c‖ ≤ 1 / 2 := by rcases hc with rfl | rfl <;> norm_num
    rw [range_eq_empty]
    exact (isCobordism_roundSphere (by norm_num) (by norm_num) (by norm_num)).union
      (isCobordism_roundSphere (by norm_num) (by norm_num) (by linarith)) (disjoint_roundSphere hc)
  isVertical := by
    have key : ∀ (z : ℂ) (t : ℝ), (z, t) ∈ roundSphere 0 (1 / 4) ∪ roundSphere c (1 / 8) →
        1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
      rintro z t (h | h)
      · have h : ‖z - 0‖ ^ 2 + (t - 1 / 2) ^ 2 = (1 / 4) ^ 2 := h
        constructor <;> nlinarith [sq_nonneg ‖z - 0‖]
      · have h : ‖z - c‖ ^ 2 + (t - 1 / 2) ^ 2 = (1 / 8) ^ 2 := h
        constructor <;> nlinarith [sq_nonneg ‖z - c‖]
    refine ⟨1 / 4, by norm_num, fun z t => ⟨fun _ h => iff_of_false (fun h' => ?_) fun h' => ?_,
      fun h _ => iff_of_false (fun h' => ?_) fun h' => ?_⟩⟩ <;>
    · have := key _ _ h'
      linarith [this.1, this.2]
  finite_dots := toFinite _
  dots_subset := by
    have h : ‖c‖ ≤ 1 / 2 := by rcases hc with rfl | rfl <;> norm_num
    rw [interior_solidCylinder]
    rintro q (rfl | rfl)
    · refine ⟨Or.inl ?_, mem_ball_self one_pos, ?_⟩ <;> norm_num [roundSphere]
    · refine ⟨Or.inr ?_, mem_ball_zero_iff.2 ?_, ?_⟩
      · norm_num [roundSphere]
      · linarith
      · norm_num

/-- **Example.**  The two spheres are recorded by two closed surfaces of genus `0` with one dot
each, whether the smaller one is inside the other one or not. -/
theorem records_twoSpheres {c : ℂ} (hc : c = 0 ∨ c = Complex.I / 2) :
    Records ![] (fun l : (CobordismSanity.loops 0).Loop => l.elim0)
      (fun l : (CobordismSanity.loops 0).Loop => l.elim0) (twoSpheres c hc).surface
        (twoSpheres c hc).dots ((DottedCobordismSanity.closedSurface 0 1).addClosed 0 1) := by
  have h : ‖c‖ ≤ 1 / 2 := by rcases hc with rfl | rfl <;> norm_num
  have hd := disjoint_left.1 (disjoint_roundSphere hc)
  have h1 : ((0, 3 / 4) : ℂ × ℝ) ∈ roundSphere 0 (1 / 4) := by norm_num [roundSphere]
  have h2 : ((c, 5 / 8) : ℂ × ℝ) ∈ roundSphere c (1 / 8) := by norm_num [roundSphere]
  have h3 := records_union_roundSphere (c := 0) (r := 1 / 4) (q := (0, 3 / 4))
    (records_empty (twoSpheres c hc).dots) isClosed_empty (by norm_num) (by norm_num) (by norm_num)
    (empty_disjoint _) (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inl rfl, h1⟩))
  · rw [empty_union] at h3
    refine records_union_roundSphere (q := (c, 5 / 8)) h3
      (isConnected_roundSphere 0 (by norm_num)).1 (by norm_num) (by norm_num) (by linarith)
      (disjoint_roundSphere hc) (Subset.antisymm ?_ (singleton_subset_iff.2 ⟨Or.inr rfl, h2⟩))
    rintro q ⟨rfl | rfl, hq⟩
    exacts [absurd hq (hd h1), rfl]
  · rintro q ⟨rfl | rfl, hq⟩
    exacts [rfl, absurd h2 (hd hq)]

/-- **The embedding matters**: a sphere inside another one cannot be moved out of it. -/
theorem not_isotopic_twoSpheres :
    ¬ (twoSpheres 0 (Or.inl rfl)).Isotopic (twoSpheres (Complex.I / 2) (Or.inr rfl)) := by
  rintro ⟨H, hH, hb, -, hs, -⟩
  have one : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨hbij, hfix⟩ := hb 1 one
  have hc : ContinuousOn (H 1) solidCylinder :=
    hH.comp (f := fun q : ℂ × ℝ => ((1 : ℝ), q)) (by fun_prop) fun q hq => ⟨one, hq⟩
  set G := Function.invFunOn (H 1) solidCylinder
  have hinv : InvOn G (H 1) solidCylinder solidCylinder := hbij.invOn_invFunOn
  have hG : ContinuousOn G solidCylinder := by
    have := Jordan.continuousOn_invFunOn isCompact_solidCylinder hc hbij.injOn
    rwa [hbij.image_eq] at this
  -- the image of the outer sphere separates the image of the inner one from the boundary
  have key : ∀ {a b : ℝ}, Icc a b ⊆ Icc (-1) 1 → ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |t| = 1 →
      ((s * Complex.I, 1 / 2) : ℂ × ℝ) ∈ H 1 '' roundSphere 0 (1 / 8) → ∃ u ∈ Icc a b,
        ((u * Complex.I, 1 / 2) : ℂ × ℝ) ∈ H 1 '' roundSphere 0 (1 / 4) := by
    intro a b hab s hs t ht ht1 hq
    have hL : ∀ u ∈ Icc a b, ((u * Complex.I, 1 / 2) : ℂ × ℝ) ∈ solidCylinder := fun u hu =>
      EmbeddedCob3.mem_solidCylinder.2
        ⟨by simpa using abs_le.2 (hab hu), by norm_num, by norm_num⟩
    have hpre := (isPreconnected_Icc (a := a) (b := b)).image
      (fun u : ℝ => G (u * Complex.I, 1 / 2)) (hG.comp (by fun_prop) hL)
    obtain ⟨x, hx, hxq⟩ := hq
    have hx1 : G (s * Complex.I, 1 / 2) = x := hxq ▸ hinv.1
      ((isCobordism_roundSphere (by norm_num) (by norm_num) (by norm_num)).2.2.2.1 hx)
    have ht2 : G (t * Complex.I, 1 / 2) = (t * Complex.I, 1 / 2) := by
      conv_lhs => rw [← hfix _ (hL t ht) (Or.inl (by simpa using ht1))]
      exact hinv.1 (hL t ht)
    have hx2 : ‖x.1 - 0‖ ^ 2 + (x.2 - 1 / 2) ^ 2 = (1 / 8) ^ 2 := hx
    obtain ⟨_, ⟨u, hu, rfl⟩, h⟩ := hpre.intermediate_value ⟨s, hs, hx1⟩ ⟨t, ht, ht2⟩
      (f := fun q : ℂ × ℝ => (‖q.1 - 0‖ ^ 2 + (q.2 - 1 / 2) ^ 2 : ℝ)) (by fun_prop)
        (show (1 / 4) ^ 2 ∈ _ from ⟨by simp only [hx2]; norm_num, by simp [ht1]; norm_num⟩)
    exact ⟨u, hu, _, h, hinv.2 (hL u hu)⟩
  have hs : H 1 '' roundSphere 0 (1 / 4) ∪ H 1 '' roundSphere 0 (1 / 8) =
      roundSphere 0 (1 / 4) ∪ roundSphere (Complex.I / 2) (1 / 8) :=
    (image_union _ _ _).symm.trans hs
  have hdis := disjoint_roundSphere (Or.inr rfl)
  have hd := disjoint_left.1 hdis
  have hcon : ∀ {r : ℝ}, 0 < r → r < 1 / 2 → H 1 '' roundSphere 0 r ⊆
      roundSphere 0 (1 / 4) ∪ roundSphere (Complex.I / 2) (1 / 8) →
        H 1 '' roundSphere 0 r ⊆ roundSphere 0 (1 / 4) ∨
          H 1 '' roundSphere 0 r ⊆ roundSphere (Complex.I / 2) (1 / 8) := fun hr hr' h =>
    isPreconnected_iff_subset_of_disjoint_closed.1
      ((isConnected_roundSphere 0 hr).2.isPreconnected.image _
        (hc.mono (isCobordism_roundSphere hr hr' (by rw [norm_zero]; linarith)).2.2.2.1)) _ _
      (isConnected_roundSphere _ (by norm_num)).1 (isConnected_roundSphere _ (by norm_num)).1 h
        (by rw [hdis.inter_eq, inter_empty])
  have h0 : ∀ u : ℝ, ((u * Complex.I, 1 / 2) : ℂ × ℝ) ∈ roundSphere 0 (1 / 4) ↔ u ^ 2 = 1 / 16 :=
    fun u => by norm_num [roundSphere]
  have h0' : ∀ u : ℝ, ((u * Complex.I, 1 / 2) : ℂ × ℝ) ∈ roundSphere (Complex.I / 2) (1 / 8) ↔
      (u - 1 / 2) ^ 2 = 1 / 64 := fun u => by
    rw [roundSphere, mem_ofPred_eq, Complex.sq_norm, Complex.normSq_apply]
    norm_num [sq]
  have h1 := (h0 (-(1 / 4))).2 (by norm_num)
  have h2 := (h0' (5 / 8)).2 (by norm_num)
  rcases hcon (by norm_num) (by norm_num) (subset_union_left.trans hs.le) with hA | hA <;>
    rcases hcon (by norm_num) (by norm_num) (subset_union_right.trans hs.le) with hB | hB
  · exact hd (union_subset hA hB (hs.ge (Or.inr h2))) h2
  · have h3 := (hs.ge (Or.inr h2)).resolve_left fun h => hd (hA h) h2
    obtain ⟨u, hu, hu'⟩ := key (a := 5 / 8) (b := 1) (Icc_subset_Icc_left (by norm_num)) (5 / 8)
      (by norm_num) 1 (by norm_num) (by norm_num) h3
    nlinarith [(h0 u).1 (hA hu'), hu.1]
  · have h3 := (hs.ge (Or.inl h1)).resolve_left fun h => hd h1 (hA h)
    obtain ⟨u, hu, hu'⟩ := key (a := -1) (b := -(1 / 4)) (Icc_subset_Icc_right (by norm_num))
      (-(1 / 4)) (by norm_num) (-1) (by norm_num) (by norm_num) h3
    nlinarith [(h0' u).1 (hA hu'), hu.2]
  · exact hd h1 (union_subset hA hB (hs.ge (Or.inl h1)))

/-- The empty curve, an object of the category without boundary points. -/
def emptyCurve : EmbeddedCobEll (range (![] : Fin 0 → ℂ)) :=
  .of ∅ (by rw [range_eq_empty]; exact isSmoothing_empty)

/-- **Example.**  A functor that forgets the embedding takes the two spheres to one morphism,
whether the smaller one is inside the other one or not. -/
theorem map_twoSpheres {F : EmbeddedCobEll (range ![]) ⥤ CobEll 0} (hF : ForgetsEmbedding ![] F) :
    F.map (EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve) (twoSpheres 0 (Or.inl rfl))) =
      F.map (EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
        (twoSpheres (Complex.I / 2) (Or.inr rfl))) := by
  have hX : RecordsCurve ![] ∅ (CobordismSanity.loops 0) fun l => l.elim0 :=
    ⟨emptyCurve.isSmoothing_curve, fun i => i.elim0, fun l => l.elim0, fun l => l.elim0,
      fun _ ⟨⟨_, h, _⟩, _⟩ => h.elim⟩
  exact map_eq_of_records (fun i => i.elim0) hF hX hX (records_twoSpheres _) (records_twoSpheres _)

/-- **Example.**  So the two spheres are one morphism of the embedded category, although they are
not isotopic. -/
theorem homMk_twoSpheres :
    EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve) (twoSpheres 0 (Or.inl rfl)) =
      EmbeddedCobEll.homMk (O := emptyCurve) (O' := emptyCurve)
        (twoSpheres (Complex.I / 2) (Or.inr rfl)) := by
  obtain ⟨F, hF, -⟩ := exists_forgetsEmbedding_linear (p := ![]) (fun i => i.elim0) fun i => i.elim0
  exact (bijective_map_of_forgetsEmbedding (fun i => i.elim0) hF _ _).1 (map_twoSpheres hF)

end Functors

end ComparisonTheorems.WehrliEmbedded.Sanity
