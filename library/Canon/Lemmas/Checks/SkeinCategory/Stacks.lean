/-
Stacks of ribbon diagrams over a surface.
-/
import Canon.Lemmas.Checks.SkeinCategory.Pieces
import Canon.Lemmas.RibbonGraph.Surface.DiscValue.StackRelation

/-!
# Every two composable diagrams over a surface have a stack

Over every oriented surface two ribbon diagrams, of which the first ends where the second begins,
have a stack. Their ribbons are first made straight near their free bases, so that they fit
together smoothly at the height `1 / 2`. Over the square this is
`RibbonGraphB.Diagram.exists_isStack`.

## Main statements

* `Checks.SkeinCategory.exists_isStack`: every two composable diagrams over a surface have a stack.
-/

open CategoryTheory MonoidalCategory Set Function Bundle TopologicalSpace Filter
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace Checks.SkeinCategory

open RibbonGraphB RibbonGraphB.Chain

/-- A symmetric relation between the bases of pieces of ribbons, which relates a base to at most
one other, joins them. -/
theorem exists_matching {P : Type*} {R : P × Bool → P × Bool → Prop}
    (hs : ∀ z w, R z w → R w z) (hu : ∀ z w w', R z w → R z w' → w = w') :
    ∃ J : Matching P, (∀ z w, R z w → J.mate z = w) ∧ ∀ z, J.mate z ≠ z → R z (J.mate z) := by
  have key : ∀ z, ∃ w, (∀ w', R z w' → w = w') ∧ (w ≠ z → R z w) := fun z => by
    by_cases h : ∃ w, R z w
    · obtain ⟨w, hw⟩ := h
      exact ⟨w, fun w' => hu z w w' hw, fun _ => hw⟩
    · exact ⟨z, fun w' hw' => absurd ⟨w', hw'⟩ h, fun h => absurd rfl h⟩
  choose m h1 h2 using key
  refine ⟨⟨m, fun z => ?_⟩, h1, h2⟩
  by_cases hz : m z = z
  · rw [hz, hz]
  · exact h1 _ z (hs z _ (h2 z hz))

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### The retractions to the halves -/

/-- The differential of a retraction to a half of the heights halves the vertical component. -/
theorem spaceMapCLM_surfaceSqueeze (b : Bool) (q : M × ℝ) :
    spaceMapCLM (surfaceSqueeze b : M × ℝ → M × ℝ) q = squeezeL :=
  ContinuousLinearMap.ext fun v => by
    rw [spaceMapCLM_apply, spaceMapDeriv_surfaceSqueeze, squeezeL_apply]

/-- The retractions to the halves of the heights are smooth. -/
theorem contMDiff_surfaceSqueeze (b : Bool) :
    ContMDiff (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
      (surfaceSqueeze b : M × ℝ → M × ℝ) :=
  contMDiff_fst.prodMk (((contDiff_const.add contDiff_id).div_const 2).contMDiff.comp
    contMDiff_snd)

/-- The differential of a map into `M × ℝ` that is followed by a retraction to a half. -/
theorem spaceDeriv_surfaceSqueeze {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (b : Bool)
    {g : F → M × ℝ} (hg : ContMDiff 𝓘(ℝ, F) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ g) (x w : F) :
    spaceDeriv (fun y => surfaceSqueeze b (g y)) x w = squeezeL (spaceDeriv g x w) := by
  rw [spaceDeriv_comp_space ((contMDiff_surfaceSqueeze b).mdifferentiableAt (by simp))
    (hg.mdifferentiableAt (by simp)), spaceMapCLM_surfaceSqueeze]

/-- The heights of a diagram that is retracted to a half lie in `(0, 1)`, apart from those of the
bottom or top that it keeps. -/
theorem half_mem_Ioo {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hb : t ≠ level b) :
    (level b + t) / 2 ∈ Ioo (0 : ℝ) 1 := by
  cases b
  · have h : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hb)
    constructor <;> simp only [level, Bool.false_eq_true, if_false] <;> linarith [ht.2]
  · have h : t < 1 := lt_of_le_of_ne ht.2 hb
    constructor <;> simp only [level, if_true] <;> linarith [ht.1]

omit [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] in
/-- Points of `M × [0, 1]` whose retractions to different halves agree lie over one point of `M`,
at the heights at which the halves meet. -/
theorem surfaceSqueeze_cross {b : Bool} {p q : M × ℝ} (hp : p.2 ∈ Icc (0 : ℝ) 1)
    (hq : q.2 ∈ Icc (0 : ℝ) 1) (h : surfaceSqueeze b p = surfaceSqueeze (!b) q) :
    p.1 = q.1 ∧ p.2 = level (!b) ∧ q.2 = level b := by
  have h2 : (level b + p.2) / 2 = (level (!b) + q.2) / 2 := congrArg Prod.snd h
  refine ⟨(congrArg Prod.fst h :), ?_⟩
  cases b <;> simp only [level, Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true,
    if_false] at h2 ⊢ <;> constructor <;> linarith [hp.1, hp.2, hq.1, hq.2]

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {U : Opens M}

/-! ### The free bases of a diagram with straight ends -/

section Meets

variable {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} {X : SurfaceDiagram U A B}

/-- The base `b` is free and lies, straight, over the point `a` of the boundary at the height of
the face `top`. -/
def Meets (X : SurfaceDiagram U A B) (b : Fin X.graph.ribbons × Bool) (top : Bool)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) : Prop :=
  X.graph.IsFree b ∧ EndsAt X b.1 (X.strand b.1) (X.framing b.1) b.2 top a

/-- The end point of the ribbon lies over the point `a`, at the height of the face `top`. -/
theorem Meets.strand_level {b : Fin X.graph.ribbons × Bool} {top : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : Meets X b top a) :
    X.strand b.1 (level b.2) = (a.1.proj, level top) :=
  h.2.2.2.2.isSurfaceVerticalEnd.1

/-- A base lies over one point of the boundary. -/
theorem Meets.unique {b : Fin X.graph.ribbons × Bool} {top top' : Bool}
    {a a' : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : Meets X b top a)
    (h' : Meets X b top' a') : top = top' ∧ a = a' := by
  have h1 := h.strand_level.symm.trans h'.strand_level
  obtain rfl : top = top' := level_injective (congrArg Prod.snd h1)
  exact ⟨rfl, (if top then B else A).position_injective a h.2.1 a' h'.2.1 (congrArg Prod.fst h1)⟩

/-- One base lies over a point of the boundary. -/
theorem Meets.inj {b b' : Fin X.graph.ribbons × Bool} {top : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : Meets X b top a) (h' : Meets X b' top a) :
    b = b' := by
  obtain ⟨h1, h2 | ⟨h2, -⟩⟩ := X.strand_injective b.1 b'.1 _ _ (level_mem_Icc b.2)
    (level_mem_Icc b'.2) (h.strand_level.trans h'.strand_level.symm)
  · exact Prod.ext h1 (level_injective h2)
  · exact absurd h2 (by rw [h.1.1]; simp)

/-- The points of the ribbons at the heights `0` and `1` are free bases. -/
theorem IsStraight.exists_meets_of_height (hX : IsStraight X) (r : Fin X.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) {top : Bool} (h : (X.strand r s).2 = level top) :
    ∃ e a, s = level e ∧ Meets X (r, e) top a := by
  have hfree : ∃ e, X.graph.IsFree (r, e) ∧ s = level e := by
    by_contra hne
    push Not at hne
    exact level_notMem_openUnit top (h ▸ (X.strand_mem r s hs hne).2)
  obtain ⟨e, he, rfl⟩ := hfree
  obtain ⟨top', a, ha⟩ := hX r e he
  obtain rfl : top' = top := level_injective
    ((congrArg Prod.snd (Meets.strand_level ⟨he, ha⟩)).symm.trans h)
  exact ⟨e, a, rfl, he, ha⟩

/-- Every point of the boundary lies below or above a free base. -/
theorem IsStraight.exists_meets (hX : IsStraight X) {top : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (ha : a ∈ (if top then B else A).pts) :
    ∃ b, Meets X b top a := by
  obtain ⟨⟨r, e⟩, -, hpt⟩ := X.boundary_covered top a ha
  obtain ⟨e', a', he, h⟩ := hX.exists_meets_of_height r (level_mem_Icc e) (top := top)
    (congrArg Prod.snd hpt)
  obtain rfl := level_injective he
  obtain rfl : a' = a := (if top then B else A).position_injective a' h.2.1 a ha
    (congrArg Prod.fst (h.strand_level.symm.trans hpt))
  exact ⟨_, h⟩

/-- The heights of the points of a ribbon. -/
theorem strand_height_mem (X : SurfaceDiagram U A B) (r : Fin X.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (X.strand r s).2 ∈ Icc (0 : ℝ) 1 :=
  X.snd_mem_Icc_of_mem_support (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩))

end Meets

/-! ### The two diagrams in the halves -/

section Halves

variable {E : Bool → Bool → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  (S : ∀ b, SurfaceDiagram U (E b false) (E b true))

/-- Two bases of ribbons of the lower diagram `S false` and of the upper diagram `S true` are
joined in the stack: they are the two bases of an annulus, or free bases of different diagrams
over one point of the common boundary. -/
def Joined (z w : (Σ b, Fin (S b).graph.ribbons) × Bool) : Prop :=
  (S z.1.1).graph.annular z.1.2 = true ∧ w = (z.1, !z.2) ∨
    w.1.1 = !z.1.1 ∧ ∃ a, Meets (S z.1.1) (z.1.2, z.2) (!z.1.1) a ∧
      Meets (S w.1.1) (w.1.2, w.2) (!w.1.1) a

variable {S}

/-- If `z` is joined to `w`, then `w` is joined to `z`. -/
theorem Joined.symm {z w : (Σ b, Fin (S b).graph.ribbons) × Bool} (h : Joined S z w) :
    Joined S w z := by
  rcases h with ⟨h, rfl⟩ | ⟨h, a, h1, h2⟩
  · exact Or.inl ⟨h, by simp⟩
  · exact Or.inr ⟨by rw [h, Bool.not_not], a, h2, h1⟩

/-- A base is joined to at most one base. -/
theorem Joined.unique {z w w' : (Σ b, Fin (S b).graph.ribbons) × Bool} (h : Joined S z w)
    (h' : Joined S z w') : w = w' := by
  rcases h with ⟨h, rfl⟩ | ⟨h, a, h1, h2⟩ <;> rcases h' with ⟨h', rfl⟩ | ⟨h', a', h1', h2'⟩
  · rfl
  · exact absurd h (by rw [h1'.1.1]; simp)
  · exact absurd h' (by rw [h1.1.1]; simp)
  · obtain ⟨-, rfl⟩ := h1.unique h1'
    obtain ⟨⟨b, r⟩, e⟩ := w
    obtain ⟨⟨b', r'⟩, e'⟩ := w'
    obtain rfl : b = b' := h.trans h'.symm
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (h2.inj h2')
    rfl

/-- Joined bases have one colour, and the directions of the two ribbons agree there. -/
theorem Joined.colour {z w : (Σ b, Fin (S b).graph.ribbons) × Bool} (h : Joined S z w) :
    (S w.1.1).colouring.ribbon w.1.2 = (S z.1.1).colouring.ribbon z.1.2 ∧
      ((S w.1.1).graph.dir w.1.2 == !w.2) = ((S z.1.1).graph.dir z.1.2 == z.2) := by
  obtain ⟨⟨b, r⟩, e⟩ := z
  rcases h with ⟨-, rfl⟩ | ⟨h, a, h1, h2⟩
  · simp
  · obtain ⟨⟨b', r'⟩, e'⟩ := w
    obtain rfl : b' = !b := h
    have key : ∀ b e d e' d' : Bool, ((e == d) == !b) = ((e' == d') == !!b) →
        (d' == !e') = (d == e) := by decide
    exact ⟨h2.2.2.1.trans h1.2.2.1.symm, key _ _ _ _ _ (h1.2.2.2.1.symm.trans h2.2.2.2.1)⟩

/-- Near joined bases the two ribbons, in their halves, are parts of one framed curve. -/
theorem Joined.fits {z w : (Σ b, Fin (S b).graph.ribbons) × Bool} (h : Joined S z w) :
    ∀ᶠ t in 𝓝 (0 : ℝ), surfaceSqueeze z.1.1 ((S z.1.1).strand z.1.2 (fromEnd z.2 t)) =
        surfaceSqueeze w.1.1 ((S w.1.1).strand w.1.2 (fromEnd w.2 (-t))) ∧
      squeezeL ((S z.1.1).framing z.1.2 (fromEnd z.2 t)) =
        squeezeL ((S w.1.1).framing w.1.2 (fromEnd w.2 (-t))) := by
  obtain ⟨⟨b, r⟩, e⟩ := z
  rcases h with ⟨h, rfl⟩ | ⟨h, a, h1, h2⟩
  · obtain ⟨hp1, hp2⟩ := (S b).annular_periodic r h
    exact Eventually.of_forall fun t => ⟨congrArg (surfaceSqueeze b) (periodic_fromEnd hp1 e t),
      congrArg squeezeL (periodic_fromEnd hp2 e t)⟩
  · obtain ⟨⟨b', r'⟩, e'⟩ := w
    obtain rfl : b' = !b := h
    have hneg : Tendsto (fun t : ℝ => -t) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := ℝ)).tendsto 0
    filter_upwards [h1.2.2.2.2, hneg.eventually h2.2.2.2.2] with t ht ht'
    have hmid : surfaceSqueeze b ((a.1.proj, level (!b) + outward (!b) * t) : M × ℝ) =
        surfaceSqueeze (!b) (a.1.proj, level (!!b) + outward (!!b) * -t) :=
      Prod.ext rfl (by cases b <;> simp [surfaceSqueeze, level, outward])
    exact ⟨(congrArg (surfaceSqueeze b) ht.1).trans
      (hmid.trans (congrArg (surfaceSqueeze (!b)) ht'.1).symm),
      congrArg squeezeL (ht.2.trans ht'.2.symm)⟩

/-- The bases attached to a coupon of one of the two diagrams. -/
def halfLegs (S : ∀ b, SurfaceDiagram U (E b false) (E b true))
    (κ : Σ b, Fin (S b).graph.coupons) (top : Bool) :
    List ((Σ b, Fin (S b).graph.ribbons) × Bool) :=
  ((S κ.1).graph.legs κ.2 top).map fun x => (⟨κ.1, x.1⟩, x.2)

/-- A base attached to a coupon belongs to the same diagram as the coupon, and is attached to it
there. -/
theorem mem_halfLegs {b b' : Bool} {r : Fin (S b).graph.ribbons} {c : Fin (S b').graph.coupons}
    {e top : Bool} (h : (⟨b, r⟩, e) ∈ halfLegs S ⟨b', c⟩ top) :
    ∃ h : b' = b, (r, e) ∈ (S b).graph.legs (h ▸ c) top := by
  obtain ⟨⟨r', e'⟩, hx, hxe⟩ := List.mem_map.1 h
  cases hxe
  exact ⟨rfl, hx⟩

/-- A free base at the bottom of the lower diagram or at the top of the upper one stays free. -/
theorem Meets.outer {b e : Bool} {r : Fin (S b).graph.ribbons}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool} (h : Meets (S b) (r, e) b a) :
    (∀ w, ¬Joined S (⟨b, r⟩, e) w) ∧ ∀ κ top, (⟨b, r⟩, e) ∉ halfLegs S κ top := by
  refine ⟨?_, fun ⟨b', c⟩ top hm => ?_⟩
  · rintro w (⟨h1, -⟩ | ⟨-, a', h1, -⟩)
    · exact absurd h1 (by rw [h.1.1]; simp)
    · exact absurd (h.unique h1).1 (by simp)
  · obtain ⟨rfl, hm⟩ := mem_halfLegs hm
    exact h.1.2 _ _ hm

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]
  [IsOrientedAtlas M] in
/-- The boundary at which the two diagrams meet. -/
theorem mem_common (hE : E false true = E true false) {b : Bool}
    {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool}
    (ha : a ∈ (if !b then E b true else E b false).pts) :
    a ∈ (if b then E (!b) true else E (!b) false).pts := by
  cases b
  · exact hE ▸ ha
  · exact hE.symm ▸ ha

/-- A free base at the common boundary is joined to a free base of the other diagram. -/
theorem exists_joined (hE : E false true = E true false) (hS : ∀ b, IsStraight (S b)) {b e : Bool}
    {r : Fin (S b).graph.ribbons} {a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool}
    (h : Meets (S b) (r, e) (!b) a) : ∃ w, w ≠ (⟨b, r⟩, e) ∧ Joined S (⟨b, r⟩, e) w := by
  obtain ⟨x, hx⟩ := (hS (!b)).exists_meets (mem_common hE h.2.1)
  refine ⟨(⟨!b, x.1⟩, x.2), fun h => ?_, Or.inr ⟨rfl, a, h, ?_⟩⟩
  · exact absurd (congrArg (fun z => z.1.1) h) (by simp)
  · show Meets (S (!b)) (x.1, x.2) (!!b) a
    rw [Bool.not_not]
    exact hx

/-- The ribbons of the two diagrams, in their halves, only meet where they are joined. -/
theorem halves_injective (hE : E false true = E true false) (hS : ∀ b, IsStraight (S b))
    {p p' : Σ b, Fin (S b).graph.ribbons} {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (h : surfaceSqueeze p.1 ((S p.1).strand p.2 s) =
      surfaceSqueeze p'.1 ((S p'.1).strand p'.2 s')) :
    (p = p' ∧ s = s') ∨ ∃ e e', s = level e ∧ s' = level e' ∧ Joined S (p, e) (p', e') ∧
      (p, e) ≠ (p', e') := by
  obtain ⟨b, r⟩ := p
  obtain ⟨b', r'⟩ := p'
  rcases eq_or_ne b' b with rfl | hb
  · obtain ⟨h1, h2 | ⟨h2, h3⟩⟩ := (S b').strand_injective r r' s s' hs hs'
      (surfaceSqueeze_injective b' h)
    · exact Or.inl ⟨by rw [h1], h2⟩
    · obtain rfl : r = r' := h1
      obtain ⟨e, rfl, rfl⟩ := exists_level_of_abs_sub_eq_one hs hs' h3
      exact Or.inr ⟨e, !e, rfl, rfl, Or.inl ⟨h2, rfl⟩, by simp⟩
  · obtain rfl : b' = !b := Bool.eq_not_iff.2 hb
    obtain ⟨h1, h2, h3⟩ := surfaceSqueeze_cross (strand_height_mem _ r hs)
      (strand_height_mem _ r' hs') h
    obtain ⟨e, a, rfl, ha⟩ := (hS b).exists_meets_of_height r hs h2
    obtain ⟨e', a', rfl, ha'⟩ := (hS (!b)).exists_meets_of_height r' hs' (top := b) h3
    obtain rfl : a = a' := (if b then E (!b) true else E (!b) false).position_injective a
      (mem_common hE ha.2.1) a' ha'.2.1 (by
        rw [ha.strand_level, ha'.strand_level] at h1
        exact h1)
    refine Or.inr ⟨e, e', rfl, rfl, Or.inr ⟨rfl, a, ha, ?_⟩, by simp⟩
    show Meets (S (!b)) (r', e') (!!b) a
    rw [Bool.not_not]
    exact ha'

/-- The ribbons and coupons of two diagrams with straight ends, of which the first is retracted to
the lower half and the second to the upper half, joined at their common boundary. -/
def halves (hE : E false true = E true false) (hS : ∀ b, IsStraight (S b))
    (J : Matching (Σ b, Fin (S b).graph.ribbons)) (hJ : ∀ z w, Joined S z w → J.mate z = w)
    (hJ' : ∀ z, J.mate z ≠ z → Joined S z (J.mate z)) :
    SurfacePieces (E false false) (E true true) (Σ b, Fin (S b).graph.ribbons)
      (Σ b, Fin (S b).graph.coupons) where
  J := J
  dir p := (S p.1).graph.dir p.2
  col p := (S p.1).colouring.ribbon p.2
  legs := halfLegs S
  arrow κ := Arrow.mk ((S κ.1).colouring.coupon κ.2)
  legs_nodup κ top := ((S κ.1).graph.legs_nodup κ.2 top).map fun x y h => by
    simpa [Prod.ext_iff] using h
  legs_disjoint := fun ⟨b, c⟩ top ⟨b', c'⟩ top' hne => by
    rintro ⟨⟨b₀, r⟩, e⟩ hz hz'
    obtain ⟨rfl, hz⟩ := mem_halfLegs hz
    obtain ⟨rfl, hz'⟩ := mem_halfLegs hz'
    exact (S b').graph.legs_disjoint c top c' top' (fun h => hne (by cases h; rfl)) hz hz'
  legs_unmatched := fun ⟨b, c⟩ top ⟨⟨b', r⟩, e⟩ hz => by
    obtain ⟨rfl, hz⟩ := mem_halfLegs hz
    by_contra hne
    rcases hJ' _ hne with ⟨h, -⟩ | ⟨-, a, h, -⟩
    · exact (S b).graph.annular_not_leg r e c top h hz
    · exact h.1.2 c top hz
  mate_col z := by
    by_cases h : J.mate z = z
    · rw [h]
    · exact (hJ' z h).colour.1
  mate_dir z h := (hJ' z h).colour.2
  arrow_left κ := by
    show (S κ.1).graph.baseColour (S κ.1).colouring.ribbon κ.2 false = _
    unfold halfLegs
    rw [List.map_map]
    rfl
  arrow_right κ := by
    show (S κ.1).graph.baseColour (S κ.1).colouring.ribbon κ.2 true = _
    unfold halfLegs
    rw [List.map_map]
    rfl
  curve p s := surfaceSqueeze p.1 ((S p.1).strand p.2 s)
  frame p s := squeezeL ((S p.1).framing p.2 s)
  plaque κ q := surfaceSqueeze κ.1 ((S κ.1).plaque κ.2 q)
  smooth p := by
    have h := contMDiff_spaceMapCLM_comp (contMDiff_surfaceSqueeze (M := M) p.1)
      ((S p.1).strand_contMDiff p.2).2 ((S p.1).framing_contMDiff p.2).1
      ((S p.1).framing_contMDiff p.2).2
    simp only [spaceMapCLM_surfaceSqueeze] at h
    exact ⟨⟨((S p.1).strand_contMDiff p.2).1,
      (contDiff_const.add ((S p.1).strand_contMDiff p.2).2).div_const 2⟩, h⟩
  plaque_contMDiff κ := ⟨((S κ.1).plaque_contMDiff κ.2).1,
    (contDiff_const.add ((S κ.1).plaque_contMDiff κ.2).2).div_const 2⟩
  fits z hz := (hJ' z hz).fits
  independent p s hs := by
    rw [spaceDeriv_surfaceSqueeze _ ((S p.1).contMDiff_strand p.2)]
    exact linearIndependent_squeezeL ((S p.1).framing_independent p.2 s hs)
  curve_injective p p' s s' hs hs' h :=
    (halves_injective hE hS hs hs' h).imp_right fun ⟨e, e', h1, h2, h3, h4⟩ =>
      ⟨e, e', h1, h2, hJ _ _ h3, h4⟩
  plaque_upward κ q hq := by
    rw [spaceDeriv_surfaceSqueeze _ ((S κ.1).contMDiff_plaque κ.2), squeezeL_apply]
    exact half_pos ((S κ.1).plaque_upward κ.2 q hq)
  plaque_immersion κ q hq v w h := by
    simp only [spaceDeriv_surfaceSqueeze _ ((S κ.1).contMDiff_plaque κ.2)] at h
    exact (S κ.1).plaque_immersion κ.2 q hq (squeezeL_injective h)
  plaque_injective := fun ⟨b, c⟩ ⟨b', c'⟩ q q' hq hq' h => by
    rcases eq_or_ne b' b with rfl | hb
    · obtain ⟨h1, h2⟩ := (S b').plaque_injective c c' q q' hq hq' (surfaceSqueeze_injective b' h)
      exact ⟨by rw [h1], h2⟩
    · obtain rfl : b' = !b := Bool.eq_not_iff.2 hb
      exact absurd ((S b).plaque_mem c q hq).2 (by
        rw [(surfaceSqueeze_cross (Ioo_subset_Icc_self ((S b).plaque_mem c q hq).2)
          (Ioo_subset_Icc_self ((S (!b)).plaque_mem c' q' hq').2) h).2.1]
        exact level_notMem_openUnit _)
  plaque_mem κ q hq := by
    have h := (S κ.1).plaque_mem κ.2 q hq
    exact ⟨h.1, half_mem_Ioo (Ioo_subset_Icc_self h.2) fun he =>
      level_notMem_openUnit _ (he ▸ h.2)⟩
  curve_plaque := fun ⟨b, r⟩ ⟨b', c⟩ s q hs hq h => by
    rcases eq_or_ne b' b with rfl | hb
    · obtain ⟨e, top, h1, h2, h3⟩ := (S b').strand_plaque r c s q hs hq
        (surfaceSqueeze_injective b' h)
      exact ⟨e, top, List.mem_map_of_mem h1, h2, h3⟩
    · obtain rfl : b' = !b := Bool.eq_not_iff.2 hb
      exact absurd ((S (!b)).plaque_mem c q hq).2 (by
        rw [(surfaceSqueeze_cross (strand_height_mem _ r hs)
          (Ioo_subset_Icc_self ((S (!b)).plaque_mem c q hq).2) h).2.2]
        exact level_notMem_openUnit _)
  legs_attached κ top := by
    obtain ⟨xs, h1, h2, h3⟩ := (S κ.1).legs_attached κ.2 top
    refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 (h3.imp fun x y hxy => ?_)⟩
    have h := hxy.mapSpace (fun _ => (contMDiff_surfaceSqueeze κ.1).mdifferentiableAt (by simp))
      (by simp [spaceMapCLM_surfaceSqueeze, squeezeL_apply, det3])
      (((S κ.1).contMDiff_strand x.1).mdifferentiableAt (by simp))
      (((S κ.1).contMDiff_plaque κ.2).mdifferentiableAt (by simp))
    simp only [spaceMapCLM_surfaceSqueeze] at h
    exact h
  curve_mem := fun ⟨b, r⟩ s hs h => by
    by_cases hb : ((S b).strand r s).2 = level b
    · obtain ⟨e, a, rfl, ha⟩ := (hS b).exists_meets_of_height r hs hb
      exact absurd rfl (h e (by_contra fun hne => ha.outer.1 _ (hJ' _ hne)) ha.outer.2)
    · exact ⟨(S b).strand_fst_mem r hs, half_mem_Ioo (strand_height_mem _ r hs) hb⟩
  outer_end := fun ⟨⟨b, r⟩, e⟩ hz hlegs => by
    have hne : ∀ w, w ≠ (⟨b, r⟩, e) → ¬Joined S (⟨b, r⟩, e) w := fun w hw h =>
      hw ((hJ _ _ h).symm.trans hz)
    have hfree : (S b).graph.IsFree (r, e) := by
      refine ⟨?_, fun c top hc => hlegs ⟨b, c⟩ top (List.mem_map_of_mem hc)⟩
      by_contra h
      exact hne (⟨b, r⟩, !e) (by simp) (Or.inl ⟨by simpa using h, rfl⟩)
    obtain ⟨top, a, ha⟩ := hS b r e hfree
    obtain rfl : top = b := by
      by_contra h
      obtain ⟨w, hw, hw'⟩ := exists_joined hE hS (b := b) (r := r) (e := e) (a := a)
        (Bool.eq_not_iff.2 h ▸ ⟨hfree, ha⟩)
      exact hne w hw hw'
    have hv := ha.2.2.2.isSurfaceVerticalEnd
    refine ⟨top, a, by cases top <;> exact ha.1, ha.2.1, ha.2.2.1, ?_, ?_,
      hv.2.2.mono fun s hs => ⟨hs.1, congrArg squeezeL hs.2⟩⟩
    · exact (congrArg (surfaceSqueeze top) hv.1).trans (Prod.ext rfl (add_self_div_two _))
    · exact (congrArg squeezeL hv.2.1).trans (by simp [squeezeL_apply])
  boundary_covered top a ha := by
    obtain ⟨x, hx⟩ := (hS top).exists_meets (top := top) (a := a) (by cases top <;> exact ha)
    exact ⟨(⟨top, x.1⟩, x.2), by_contra fun hne => hx.outer.1 _ (hJ' _ hne), hx.outer.2,
      (congrArg (surfaceSqueeze top) hx.strand_level).trans (Prod.ext rfl (add_self_div_two _))⟩

end Halves

/-- The figure of a diagram that is retracted to a half. -/
theorem mapSpace_figure {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (X : SurfaceDiagram U A B)
    (i : Bool) : X.figure.mapSpace (surfaceSqueeze i) =
      ({w | ∃ r, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
          w = (surfaceSqueeze i (X.strand r s), (a * outward (X.graph.dir r)) •
              spaceDeriv (fun s => surfaceSqueeze i (X.strand r s)) s 1,
            b • squeezeL (X.framing r s) +
              c • spaceDeriv (fun s => surfaceSqueeze i (X.strand r s)) s 1,
            X.colouring.ribbon r)},
        range fun κ => (unitSquare.domRestrict fun q => surfaceSqueeze i (X.plaque κ q),
          Arrow.mk (X.colouring.coupon κ))) := by
  simp only [SurfaceFigure.mapSpace, ← spaceMapCLM_apply, spaceMapCLM_surfaceSqueeze,
    spaceDeriv_surfaceSqueeze _ (X.contMDiff_strand _)]
  refine Prod.ext (Set.ext fun w => ⟨?_, ?_⟩) (range_comp _ _).symm
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, b, hb, c, by simp only [map_add, map_smul]⟩
  · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, by simp only [map_add, map_smul]⟩

open FurtherNotions in
/-- The diagram formed by two diagrams with straight ends in the two halves. -/
theorem exists_diagram_halves {E : Bool → Bool → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    {S : ∀ b, SurfaceDiagram U (E b false) (E b true)} (hE : E false true = E true false)
    (hS : ∀ b, IsStraight (S b)) (J : Matching (Σ b, Fin (S b).graph.ribbons))
    (hJ : ∀ z w, Joined S z w → J.mate z = w) (hJ' : ∀ z, J.mate z ≠ z → Joined S z (J.mate z)) :
    ∃ H : SurfaceDiagram U (E false false) (E true true),
      H.data = ⟨(halves hE hS J hJ hJ').graph, (halves hE hS J hJ hJ').colouring,
        (halves hE hS J hJ hJ').strand, (halves hE hS J hJ hJ').framing,
        fun c => (halves hE hS J hJ hJ').plaque ((Finite.equivFin _).symm c)⟩ ∧
      H.figure = (S false).figure.mapSpace (surfaceSqueeze false) ⊔
        (S true).figure.mapSpace (surfaceSqueeze true) := by
  obtain ⟨H, hd, hH⟩ := (halves hE hS J hJ hJ').exists_diagram
  refine ⟨H, hd, hH.trans ?_⟩
  rw [mapSpace_figure, mapSpace_figure]
  refine Prod.ext (Set.ext fun w => ⟨?_, ?_⟩) (Set.ext fun w => ⟨?_, ?_⟩)
  · rintro ⟨⟨_ | _, r⟩, h⟩
    exacts [Or.inl ⟨r, h⟩, Or.inr ⟨r, h⟩]
  · rintro (⟨r, h⟩ | ⟨r, h⟩)
    exacts [⟨⟨false, r⟩, h⟩, ⟨⟨true, r⟩, h⟩]
  · rintro ⟨⟨_ | _, c⟩, h⟩
    exacts [Or.inl ⟨c, h⟩, Or.inr ⟨c, h⟩]
  · rintro (⟨c, h⟩ | ⟨c, h⟩)
    exacts [⟨⟨false, c⟩, h⟩, ⟨⟨true, c⟩, h⟩]

/-- **Every two composable diagrams over a surface have a stack.** -/
theorem exists_isStack {A B D : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C} (F : SurfaceDiagram U A B)
    (G : SurfaceDiagram U B D) : ∃ H : SurfaceDiagram U A D, F.IsStack G H := by
  obtain ⟨F', hF', hFs⟩ := exists_isStraight F
  obtain ⟨G', hG', hGs⟩ := exists_isStraight G
  let E : Bool → Bool → SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C := fun b top =>
    if b then (if top then D else B) else if top then B else A
  let S : ∀ b, SurfaceDiagram U (E b false) (E b true) := fun b =>
    match b with
    | false => F'
    | true => G'
  have hS : ∀ b, IsStraight (S b) := fun b =>
    match b with
    | false => hFs
    | true => hGs
  obtain ⟨J, hJ, hJ'⟩ := exists_matching (R := Joined S) (fun _ _ h => h.symm)
    fun _ _ _ h h' => h.unique h'
  obtain ⟨H, -, hH⟩ := exists_diagram_halves rfl hS J hJ hJ'
  have hH' : H.figure = F'.figure.mapSpace (surfaceSqueeze false) ⊔
      G'.figure.mapSpace (surfaceSqueeze true) := hH
  rw [hF', hG'] at hH'
  exact ⟨H, congrArg Prod.fst hH', congrArg Prod.snd hH'⟩

end Checks.SkeinCategory

end
