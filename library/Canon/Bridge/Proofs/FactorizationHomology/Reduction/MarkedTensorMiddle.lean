/-
Two glued discs carried from east to west, and their product carried at once.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedTensorPaths
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.GapShift
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.SouthOrder
import Canon.Bridge.Proofs.FactorizationHomology.Reduction.StarPaths

/-!
# The middle of the tensor law of the shift

Two discs glued in rings, carried from east to west one after the other and joined, or joined and
then exchanged and carried at once: the isotopies are homotopic. The morphisms along either are
given by radial maps, shapes and times. Two discs stay apart when their rings are strictly nested,
and when they are carried at the same time in order along rays; the parameters of either kind form
a convex set, and the two sets share the parameters of the exchanged halves in the east.

* `FactorizationHomology.Bridge.tensorMiddle_homotopic`: the homotopy.
-/

universe w

open CategoryTheory Set Topology InfinityCat InfinityCat.OperadicNerve
open scoped unitInterval ContDiff Real

noncomputable section

namespace FactorizationHomology.Bridge

open FactorizationHomology.Surface MarkedPointSurface IncreasingMap DiskFunctor

/-! ### Discs on the way through the south -/

theorem planeTurned_planeProd_id (θ : ℝ) :
    planeTurned.{w} (planeProd IncreasingMap.id IncreasingMap.id) θ = 𝟙 _ := by
  rw [planeTurned, planeProd_id, Category.id_comp, planeRot_comp, neg_add_cancel, planeRot_zero]

theorem planeTurned_zero_angle (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) :
    planeTurned f 0 = f := by
  simp [planeTurned, planeRot_zero]

theorem planeTurned_planeTurned (f : Surface.plane.{w + 1} false ⟶ Surface.plane false)
    (a b : ℝ) : planeTurned (planeTurned f a) b = planeTurned f (a + b) := by
  simp only [planeTurned, Category.assoc, planeRot_comp]
  rw [← Category.assoc, planeRot_comp, neg_add, add_comm (-b)]

theorem planeTurned_two_pi (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) :
    planeTurned f (2 * π) = f := by
  have h : planeRot.{w + 1} (-(2 * π)) = 𝟙 _ := by
    have e := planeRot_comp.{w + 1} (2 * π) (-(2 * π))
    rwa [planeRot_two_pi, Category.id_comp, add_neg_cancel, planeRot_zero] at e
  rw [planeTurned, h, planeRot_two_pi, Category.id_comp, Category.comp_id]

theorem planeTurned_neg_pi_mix_exp (t : I) :
    planeTurned.{w} (planeProd (IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp)
      IncreasingMap.id) (-π) =
      planeProd (IncreasingMap.mix t IncreasingMap.id negExp) IncreasingMap.id := by
  refine planeComplexMap_injective (funext fun z => ?_)
  simp only [planeTurned, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeProd, Function.comp_apply]
  push_cast
  simp only [neg_mul, Complex.exp_neg, neg_neg, Complex.exp_pi_mul_I]
  refine Complex.ext ?_ ?_
  · simp
    ring
  · simp

theorem planeTurned_neg_pi_mix_negExp (t : I) :
    planeTurned.{w} (planeProd (IncreasingMap.mix t IncreasingMap.id negExp)
      IncreasingMap.id) (-π) =
      planeProd (IncreasingMap.mix t IncreasingMap.id IncreasingMap.exp) IncreasingMap.id := by
  rw [← planeTurned_neg_pi_mix_exp, planeTurned_planeTurned, ← neg_add, ← two_mul,
    show -(2 * π) = 0 + -(2 * π) from (zero_add _).symm, ← planeTurned_planeTurned,
    planeTurned_zero_angle]
  conv_lhs => rw [← planeTurned_two_pi (planeProd _ IncreasingMap.id), planeTurned_planeTurned,
    add_neg_cancel, planeTurned_zero_angle]

theorem planeTurned_periodic (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (a b : ℝ)
    (h : a = b + 2 * π) : planeTurned f a = planeTurned f b := by
  rw [h, ← planeTurned_planeTurned, planeTurned_two_pi]

theorem planeTurned_neg_pi_exp :
    planeTurned.{w} (planeProd IncreasingMap.exp IncreasingMap.id) (-π) =
      planeProd negExp IncreasingMap.id := by
  rw [← planeTurned_exp]
  exact (planeTurned_periodic _ _ _ (by ring)).symm

theorem planeTurned_neg_pi_negExp :
    planeTurned.{w} (planeProd negExp IncreasingMap.id) (-π) =
      planeProd IncreasingMap.exp IncreasingMap.id := by
  rw [← planeTurned_negExp]
  exact (planeTurned_periodic _ _ _ (by ring)).symm

/-- A disc at a place of the way from east to west through the south, turned by an angle. -/
abbrev southDisc (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) (θ τ : ℝ) :
    Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  planeTurned f θ ≫ southShift.symm.extend τ

theorem southDisc_zero (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) :
    southDisc f (southAngle.extend 0) 0 = f ≫ attachSector := by
  rw [southDisc, Path.extend_zero, Path.extend_zero, planeTurned_zero_angle]

theorem southDisc_one (f : Surface.plane.{w + 1} false ⟶ Surface.plane false) :
    southDisc f (southAngle.extend 1) 1 = planeTurned f (-π) ≫ westAttach := by
  rw [southDisc, Path.extend_one, Path.extend_one]

theorem southDisc_id (θ τ : ℝ) :
    southDisc.{w} (planeProd IncreasingMap.id IncreasingMap.id) θ τ =
      southShift.symm.extend τ := by
  rw [southDisc, planeTurned_planeProd_id, Category.id_comp]

theorem orderedAt_extend (τ : ℝ) :
    OrderedAt (southAngle.extend τ) (southShift.{w + 1}.symm.extend τ) :=
  orderedAt_southShift (projIcc 0 1 zero_le_one τ)

/-- Two layers turned to the angle of the order of a disc are in order along rays in it. -/
theorem OrderedAt.rayBelow_planeTurned {θ : ℝ} {g : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (hg : OrderedAt θ g) {a b : IncreasingMap} (h : ∀ x y, b y < a x) :
    RayBelow (discCoord (planeTurned (planeProd a IncreasingMap.id) θ ≫ g))
      (discCoord (planeTurned (planeProd b IncreasingMap.id) θ ≫ g)) := by
  intro x y k hk e
  rw [discCoord, discCoord, puncturedCoord_comp, puncturedCoord_comp, Category.assoc,
    Category.assoc,
    planeComplexMap_comp, planeComplexMap_comp, Function.comp_apply, Function.comp_apply] at e
  refine hg _ _ ?_ k hk e
  simp only [planeTurned, planeComplexMap_comp, planeComplexMap_planeRot,
    planeComplexMap_planeProd, Function.comp_apply]
  rw [← mul_sub, mul_comm (Complex.exp _) (_ - _), mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, mul_one, Complex.sub_re]
  exact sub_pos.2 (h _ _)

theorem rayBelow_southDisc {a b : IncreasingMap} (h : ∀ x y, b y < a x) (τ : ℝ) :
    RayBelow (discCoord (southDisc.{w} (planeProd a IncreasingMap.id) (southAngle.extend τ) τ))
      (discCoord (southDisc.{w} (planeProd b IncreasingMap.id) (southAngle.extend τ) τ)) :=
  (orderedAt_extend.{w} τ).rayBelow_planeTurned h

theorem continuous_southDisc {T : Type*} [TopologicalSpace T] {a : T → C(ℝ, ℝ)}
    (ha : Continuous a) (hi : ∀ t, IsIncreasing (a t)) {θ τ : T → ℝ} (hθ : Continuous θ)
    (hτ : Continuous τ) :
    Continuous fun t => southDisc.{w} (planeProd (hi t).map IncreasingMap.id) (θ t) (τ t) :=
  (Surface.continuous_comp false _ _ _).comp
    (((Surface.continuous_comp false _ _ _).comp ((continuous_planeRot.comp hθ.neg).prodMk
      ((Surface.continuous_comp false _ _ _).comp
        ((continuous_planeProd _ _ (continuous_eval_map ha) continuous_snd).prodMk
          (continuous_planeRot.comp hθ))))).prodMk
      (southShift.symm.continuous_extend.comp hτ))

/-! ### Two discs and their parameters -/

/-- The radial maps, the shapes and the times of two discs carried between a punctured surface and
the marked plane. -/
abbrev TurnParameters : Type :=
  ((C(ℝ, ℝ) × C(ℂ, ℝ)) × (C(ℝ, ℝ) × (C(ℝ, ℝ) × C(ℝ, ℝ)))) ×
    ((C(ℝ, ℝ) × C(ℝ, ℝ)) × (ℝ × ℝ))

/-- Both discs are layers between the punctured surface and the marked plane. -/
def turnBase : Set TurnParameters :=
  {p | (p.1.1, (p.1.2.1, p.1.2.2.1)) ∈ muTriples ∧ (p.1.1, (p.1.2.1, p.1.2.2.2)) ∈ muTriples ∧
    IsIncreasing p.2.1.1 ∧ IsIncreasing p.2.1.2}

theorem convex_turnBase : Convex ℝ turnBase := fun _ hp _ hq _ _ ha hb hab =>
  ⟨convex_muTriples hp.1 hq.1 ha hb hab, convex_muTriples hp.2.1 hq.2.1 ha hb hab,
    hp.2.2.1.combo hq.2.2.1 ha hb hab, hp.2.2.2.combo hq.2.2.2 ha hb hab⟩

/-- The rings of the two discs are strictly nested. -/
def turnApart : Set TurnParameters :=
  {p | p ∈ turnBase ∧ IsBelow p.1.2.2.1 p.1.2.2.2}

theorem convex_turnApart : Convex ℝ turnApart := fun _ hp _ hq _ _ ha hb hab =>
  ⟨convex_turnBase hp.1 hq.1 ha hb hab, hp.2.combo hq.2 ha hb hab⟩

/-- The two discs are carried at the same time, in order along rays. -/
def turnInLine : Set TurnParameters :=
  {p | p ∈ turnBase ∧ IsBelow p.2.1.2 p.2.1.1 ∧ (∀ x, p.1.2.2.1 x ≤ p.1.2.2.2 x) ∧
    p.2.2.1 = p.2.2.2}

theorem convex_turnInLine : Convex ℝ turnInLine := fun p hp q hq a b ha hb hab =>
  ⟨convex_turnBase hp.1 hq.1 ha hb hab, hp.2.1.combo hq.2.1 ha hb hab,
    fun x => add_le_add (mul_le_mul_of_nonneg_left (hp.2.2.1 x) ha)
      (mul_le_mul_of_nonneg_left (hq.2.2.1 x) hb),
    show a * p.2.2.1 + b * q.2.2.1 = a * p.2.2.2 + b * q.2.2.2 by rw [hp.2.2.2, hq.2.2.2]⟩

/-- Two discs kept apart in either way. -/
def turnSet : Set TurnParameters :=
  turnApart ∪ turnInLine

theorem turnBase_of (p : turnSet) : p.1 ∈ turnBase :=
  p.2.elim And.left And.left

variable {S' : Surface.{w + 1} false} {S : Surface.{w + 1} false}
  {e : Surface.plane.{w + 1} false ⟶ S} {j : S' ⟶ S}
  (hr : range ((Surface.forget false).map j) =
    {(Surface.forget false).map e (ModelDisk.ofPlane 0)}ᶜ)

/-- The earlier disc of given parameters. -/
abbrev turnFirst (p : turnSet) : Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  southDisc (planeProd (turnBase_of p).2.2.1.map IncreasingMap.id) (southAngle.extend p.1.2.2.1)
      p.1.2.2.1 ≫ radialPunctured (turnBase_of p).1.2.1.1.2.1.map

/-- The later disc of given parameters. -/
abbrev turnSecond (p : turnSet) : Surface.plane.{w + 1} false ⟶ puncturedPlane :=
  southDisc (planeProd (turnBase_of p).2.2.2.map IncreasingMap.id) (southAngle.extend p.1.2.2.2)
      p.1.2.2.2 ≫ radialPunctured (turnBase_of p).2.1.2.1.1.2.1.map

theorem quadSeparated_turn (p : turnSet) :
    QuadSeparated
      (RadialDepth.ofRadial (turnBase_of p).1.2.1.1.1.map (turnBase_of p).1.2.1.2)
      (turnFirst.{w} p) (turnSecond p)
      (planeRadial (turnBase_of p).1.1.1.map
        ((turnBase_of p).1.1.2.extendsToOrigin (turnBase_of p).1.1.1)) := by
  refine quadSeparated_rings _ _ _ _ (turnBase_of p).1.2.1.1.2.2 (turnBase_of p).2.1.2.1.1.2.2
    (turnBase_of p).1.2.2 (turnBase_of p).2.1.2.2 ?_
  rcases p.2 with h | h
  · exact discsApart_radial h.2
  · refine discsApart_radial_of_rayBelow ?_ h.2.2.1
    rw [← h.2.2.2]
    exact rayBelow_southDisc (a := (turnBase_of p).2.2.1.map) (b := (turnBase_of p).2.2.2.map)
      (fun x y => h.2.1 x y) _

/-- The morphism of given parameters. -/
def turnHom (p : turnSet) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  muQuad hr _ _ _ _ (toContinuousMap_planeRadial_zero _) (quadSeparated_turn p)

theorem continuous_turnHom : Continuous (turnHom hr) :=
  have h₁ := continuous_fst.comp (continuous_subtype_val (p := (· ∈ turnSet)))
  have h₂ := continuous_snd.comp (continuous_subtype_val (p := (· ∈ turnSet)))
  have hr' := continuous_snd.comp h₁
  have hs := continuous_fst.comp h₂
  have ht := continuous_snd.comp h₂
  continuous_muQuad hr _
    (continuousOn_depth (continuous_fst.comp hr') (fun p => (turnBase_of p).1.2.1.1.1)
      fun p => (turnBase_of p).1.2.1.2) _ _
    ((Surface.continuous_comp false _ _ _).comp
      ((continuous_southDisc (continuous_fst.comp hs) (fun p => (turnBase_of p).2.2.1)
          (southAngle.continuous_extend.comp (continuous_fst.comp ht))
          (continuous_fst.comp ht)).prodMk
        (continuous_radialPunctured _
          (continuous_eval_map (continuous_fst.comp (continuous_snd.comp hr'))))))
    ((Surface.continuous_comp false _ _ _).comp
      ((continuous_southDisc (continuous_snd.comp hs) (fun p => (turnBase_of p).2.2.2)
          (southAngle.continuous_extend.comp (continuous_snd.comp ht))
          (continuous_snd.comp ht)).prodMk
        (continuous_radialPunctured _
          (continuous_eval_map (continuous_snd.comp (continuous_snd.comp hr'))))))
    _ (continuous_extensionHom (continuous_fst.comp h₁) (fun p => (turnBase_of p).1.1.1)
      fun p => (turnBase_of p).1.1.2) _ _

/-- The parameters of given increasing maps and times. -/
def turnPoint (β a b c : IncreasingMap) (hc : ExtendsToOrigin c) (f g : IncreasingMap) (s t : ℝ) :
    TurnParameters :=
  (((⟨c, c.differentiable.continuous⟩, (exists_isExtension hc).choose),
      (⟨β, β.differentiable.continuous⟩, (⟨a, a.differentiable.continuous⟩,
        ⟨b, b.differentiable.continuous⟩))),
    ((⟨f, f.differentiable.continuous⟩, ⟨g, g.differentiable.continuous⟩), (s, t)))

theorem turnPoint_mem_turnBase {β a b c : IncreasingMap} (hβ : β.FixesNonpos)
    {hc : ExtendsToOrigin c} (h₁ : ∀ x y, β y < a x) (h₁' : ∀ x y, β y < b x)
    (h₂ : ∀ x y, a y < c x) (h₂' : ∀ x y, b y < c x) (f g : IncreasingMap) (s t : ℝ) :
    turnPoint β a b c hc f g s t ∈ turnBase :=
  ⟨(muTriple β a c hβ hc h₁ h₂).2, (muTriple β b c hβ hc h₁' h₂').2,
    isIncreasing_continuousMap f, isIncreasing_continuousMap g⟩

/-- Given maps are those of given parameters. -/
structure TurnMatch (p : turnSet) (d : RadialDepth)
    (ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane)
    (F : Surface.plane.{w + 1} false ⟶ Surface.plane false) : Prop where
  outer : ∀ z : ℂ, z ≠ 0 → d.depth z =
    (RadialDepth.ofRadial (turnBase_of p).1.2.1.1.1.map (turnBase_of p).1.2.1.2).depth z
  first : ga = turnFirst p
  second : gb = turnSecond p
  inner : F = planeRadial (turnBase_of p).1.1.1.map
    ((turnBase_of p).1.1.2.extendsToOrigin (turnBase_of p).1.1.1)

theorem TurnMatch.separated {p : turnSet} {d : RadialDepth}
    {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {F : Surface.plane.{w + 1} false ⟶ Surface.plane false} (m : TurnMatch p d ga gb F) :
    QuadSeparated d ga gb F := by
  rw [m.first, m.second, m.inner]
  exact (quadSeparated_turn p).congr_depth fun z hz => (m.outer z hz).symm

theorem TurnMatch.muQuad_eq {p : turnSet} {d : RadialDepth}
    {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {F : Surface.plane.{w + 1} false ⟶ Surface.plane false} (m : TurnMatch p d ga gb F)
    (hf0 h) : muQuad hr d ga gb F hf0 h = turnHom hr p :=
  muQuad_congr hr m.outer m.first m.second m.inner _ _ _ _

/-- The maps at a time of a straight segment of parameters. -/
theorem TurnMatch.of_combo {β β' a a' b b' c c' f f' g g' : IncreasingMap}
    {hc : ExtendsToOrigin c} {hc' : ExtendsToOrigin c'} {s s' r r' : ℝ} {t : I} {p : turnSet}
    (hp : p.1 = (1 - (t : ℝ)) • turnPoint β a b c hc f g s r +
      (t : ℝ) • turnPoint β' a' b' c' hc' f' g' s' r')
    {d : RadialDepth} {ga gb : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    {F : Surface.plane.{w + 1} false ⟶ Surface.plane false}
    (hd : ∀ z : ℂ, z ≠ 0 → d.depth z = IncreasingMap.mix t β β' (-Real.log ‖z‖))
    (ha : ga = southDisc (planeProd (IncreasingMap.mix t f f') IncreasingMap.id)
        (southAngle.extend ((1 - (t : ℝ)) * s + t * s')) ((1 - (t : ℝ)) * s + t * s') ≫
      radialPunctured (IncreasingMap.mix t a a'))
    (hb : gb = southDisc (planeProd (IncreasingMap.mix t g g') IncreasingMap.id)
        (southAngle.extend ((1 - (t : ℝ)) * r + t * r')) ((1 - (t : ℝ)) * r + t * r') ≫
      radialPunctured (IncreasingMap.mix t b b'))
    (hF : ∀ h, F = planeRadial (IncreasingMap.mix t c c') h) : TurnMatch p d ga gb F := by
  obtain ⟨p, hp'⟩ := p
  subst hp
  exact ⟨hd, ha, hb, (hF (hc.mix hc' t)).trans (planeRadial_congr' rfl _ _)⟩

theorem mix_eq_self (t : I) (a : IncreasingMap) : IncreasingMap.mix t a a = a :=
  IncreasingMap.ext fun x => by simp; ring

theorem mix_unitInterval_symm (t : I) (a b : IncreasingMap) :
    IncreasingMap.mix (unitInterval.symm t) a b = IncreasingMap.mix t b a :=
  IncreasingMap.ext fun x => by simp; ring

/-- The straight path between parameters of strictly nested rings. -/
abbrev apartSegment {v v' : TurnParameters} (h : v ∈ turnApart) (h' : v' ∈ turnApart) :
    Path (⟨v, Or.inl h⟩ : turnSet) ⟨v', Or.inl h'⟩ :=
  (straightPath convex_turnApart ⟨v, h⟩ ⟨v', h'⟩).map
    (continuous_inclusion (s := turnApart) (t := turnSet) subset_union_left)

/-- The straight path between parameters of discs carried in order. -/
abbrev inLineSegment {v v' : TurnParameters} (h : v ∈ turnInLine) (h' : v' ∈ turnInLine) :
    Path (⟨v, Or.inr h⟩ : turnSet) ⟨v', Or.inr h'⟩ :=
  (straightPath convex_turnInLine ⟨v, h⟩ ⟨v', h'⟩).map
    (continuous_inclusion (s := turnInLine) (t := turnSet) subset_union_right)

/-! ### The parameters along the isotopies -/

theorem extendsToOrigin_innerTwice : ExtendsToOrigin (innerRadial.comp innerRadial) :=
  extendsToOrigin_innerRadial.comp extendsToOrigin_innerRadial

theorem extendsToOrigin_innerThrice :
    ExtendsToOrigin (innerRadial.comp (innerRadial.comp innerRadial)) :=
  extendsToOrigin_innerRadial.comp extendsToOrigin_innerTwice

/-- Two discs glued one after the other east of the origin, of given shapes. -/
abbrev eastNested (f g : IncreasingMap) : TurnParameters :=
  turnPoint IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
    (IncreasingMap.squeeze.comp (innerRadial.comp innerRadial))
    (innerRadial.comp (innerRadial.comp innerRadial))
    extendsToOrigin_innerThrice f g 0 0

/-- The later disc glued east and the earlier one west, the earlier one at a given place. -/
abbrev splitNested (s : ℝ) : TurnParameters :=
  turnPoint (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
    (innerRadial.comp IncreasingMap.squeeze) (IncreasingMap.squeeze.comp innerRadial)
    (innerRadial.comp innerRadial)
    extendsToOrigin_innerTwice IncreasingMap.id IncreasingMap.id s 0

/-- Two discs glued one after the other west of the origin, the earlier one there and the later
one at a given place. -/
abbrev westNested (f g : IncreasingMap) (t : ℝ) : TurnParameters :=
  turnPoint (IncreasingMap.squeeze.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
    (innerRadial.comp (IncreasingMap.squeeze.comp IncreasingMap.squeeze))
    (innerRadial.comp IncreasingMap.squeeze) innerRadial extendsToOrigin_innerRadial f g 1 t

/-- The halves in one ring east of the origin. -/
abbrev eastRing : TurnParameters :=
  turnPoint IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
    (IncreasingMap.squeeze.comp innerRadial) (innerRadial.comp innerRadial)
    extendsToOrigin_innerTwice IncreasingMap.exp negExp 0 0

/-- The exchanged halves in one ring west of the origin. -/
abbrev westRing : TurnParameters :=
  turnPoint (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
    (innerRadial.comp IncreasingMap.squeeze) (innerRadial.comp IncreasingMap.squeeze) innerRadial
    extendsToOrigin_innerRadial IncreasingMap.exp negExp 1 1

theorem eastNested_mem (f g : IncreasingMap) : eastNested f g ∈ turnApart :=
  ⟨turnPoint_mem_turnBase fixesNonpos_squeeze (fun x y => (three_layers_east x y).1)
      (fun x y => (three_layers_east 0 y).1.trans (three_layers_east x 0).2.1)
      (fun x y => (three_layers_east 0 y).2.1.trans (three_layers_east x 0).2.2.1)
      (fun x y => (three_layers_east x y).2.2.1) f g 0 0,
    fun x y => (three_layers_east x y).2.1⟩

theorem splitNested_mem (s : ℝ) : splitNested s ∈ turnApart :=
  ⟨turnPoint_mem_turnBase (a := innerRadial.comp IncreasingMap.squeeze)
      (b := IncreasingMap.squeeze.comp innerRadial) (c := innerRadial.comp innerRadial)
      (fixesNonpos_squeeze.comp fixesNonpos_squeeze) squeeze_comp_lt_inner_comp
      (fun _ _ => squeeze_lt_innerRadial _ _) (fun _ _ => squeeze_lt_innerRadial _ _)
      (fun x y => (three_layers_east x y).2.2.2) _ _ s 0,
    fun _ _ => squeeze_lt_innerRadial _ _⟩

theorem westNested_mem (f g : IncreasingMap) (t : ℝ) : westNested f g t ∈ turnApart :=
  ⟨turnPoint_mem_turnBase
      (fixesNonpos_squeeze.comp (fixesNonpos_squeeze.comp fixesNonpos_squeeze))
      (fun x y => (three_layers_west x y).1)
      (fun x y => (three_layers_west 0 y).1.trans (three_layers_west x 0).2.1)
      (fun x y => (three_layers_west 0 y).2.1.trans (three_layers_west x 0).2.2.1)
      (fun x y => (three_layers_west x y).2.2.1) f g 1 t,
    fun x y => (three_layers_west x y).2.1⟩

theorem eastNested_mem_inLine : eastNested IncreasingMap.exp negExp ∈ turnInLine :=
  ⟨(eastNested_mem _ _).1, fun _ _ => negExp_lt_exp _ _,
    fun x => ((three_layers_east x x).2.1).le, rfl⟩

theorem westNested_mem_inLine : westNested IncreasingMap.exp negExp 1 ∈ turnInLine :=
  ⟨(westNested_mem _ _ _).1, fun _ _ => negExp_lt_exp _ _,
    fun x => ((three_layers_west x x).2.1).le, rfl⟩

theorem eastRing_mem : eastRing ∈ turnInLine :=
  ⟨turnPoint_mem_turnBase fixesNonpos_squeeze (fun x y => (three_layers_east x y).1)
      (fun x y => (three_layers_east x y).1) (fun x y => (three_layers_east x y).2.2.2)
      (fun x y => (three_layers_east x y).2.2.2) _ _ 0 0,
    fun _ _ => negExp_lt_exp _ _, fun _ => le_rfl, rfl⟩

theorem westRing_mem : westRing ∈ turnInLine :=
  ⟨turnPoint_mem_turnBase (fixesNonpos_squeeze.comp fixesNonpos_squeeze)
      (fun x y => (three_layers_west x y).2.2.2) (fun x y => (three_layers_west x y).2.2.2)
      (fun x y => (three_layers_west x y).2.2.1) (fun x y => (three_layers_west x y).2.2.1) _ _ 1 1,
    fun _ _ => negExp_lt_exp _ _, fun _ => le_rfl, rfl⟩

theorem starConvex_turnSet :
    StarConvex ℝ (eastNested IncreasingMap.exp negExp) turnSet :=
  (convex_turnApart.starConvex (eastNested_mem _ _)).union
    (convex_turnInLine.starConvex eastNested_mem_inLine)

/-! ### The isotopies as images -/

theorem quadFirstGlued_interchangeAt (t : I) :
    quadFirstGlued S' ≫ interchangeAt hr attachSector t =
      turnHom hr (apartSegment (eastNested_mem IncreasingMap.id IncreasingMap.id)
        (splitNested_mem 0) t) := by
  refine (quadFirstDisc_layersMu hr _ _
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner (unitInterval.symm t))
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp
      (unitInterval.symm t)) _ _ _ _ _ (TurnMatch.separated ?m)).trans
        (TurnMatch.muQuad_eq hr ?m _ _)
  refine TurnMatch.of_combo (hc := extendsToOrigin_innerThrice)
    (hc' := extendsToOrigin_innerTwice) (t := t) rfl ?_ ?_ ?_ ?_
  · intro z _
    simp only [RadialDepth.ofRadial]
    rw [mix_unitInterval_symm]
  · rw [mix_unitInterval_symm, mul_zero, mul_zero, add_zero, mix_eq_self, southDisc_id,
      Path.extend_zero]
  · rw [mix_unitInterval_symm, mul_zero, mul_zero, add_zero, mix_eq_self, southDisc_id,
      Path.extend_zero, Category.assoc, ← radialPunctured_comp]
    exact congrArg (fun r => attachSector ≫ radialPunctured r)
      (IncreasingMap.ext fun x => by simp)
  · intro h
    rw [← planeRadial_comp]
    exact planeRadial_congr' (IncreasingMap.ext fun x => by simp; ring) _ _

theorem muGlue_outDiscGlue (g : Surface.plane.{w + 1} false ⟶ puncturedPlane) :
    muGlue hr (outDiscGlue hr g) = discBeside (unmarked S') markedPlane g ≫
      layersMu hr (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
        (innerRadial.comp IncreasingMap.squeeze) innerRadial
        (fixesNonpos_squeeze.comp fixesNonpos_squeeze) extendsToOrigin_innerRadial
        squeeze_comp_lt_inner_comp inner_comp_squeeze_lt_innerRadial :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (glueOut_glueMu hr))

theorem quadFirstGlued_southShift (t : I) :
    quadFirstGlued S' ≫ muGlue hr (outDiscGlue hr (southShift.symm t)) =
      turnHom hr (apartSegment (splitNested_mem 0) (splitNested_mem 1) t) := by
  refine ((congrArg (quadFirstGlued S' ≫ ·) (muGlue_outDiscGlue hr _)).trans
    (quadFirstDisc_layersMu hr _ _ _ _ _ _ _ _ _ (TurnMatch.separated ?m))).trans
      (TurnMatch.muQuad_eq hr ?m _ _)
  refine TurnMatch.of_combo (hc := extendsToOrigin_innerTwice)
    (hc' := extendsToOrigin_innerTwice) (t := t) rfl ?_ ?_ ?_ ?_
  · intro z _
    rw [mix_eq_self]
    rfl
  · rw [mix_eq_self, mix_eq_self, southDisc_id, mul_zero, zero_add, mul_one,
      Path.extend_extends']
  · rw [mix_eq_self, mix_eq_self, southDisc_id, mul_zero, mul_zero, add_zero, Path.extend_zero,
      Category.assoc, ← radialPunctured_comp]
  · intro h
    rw [← planeRadial_comp]
    exact planeRadial_congr' (mix_eq_self _ _).symm _ _

theorem quadSecondGlued_interchangeAt (t : I) :
    quadSecondGlued hr ≫ interchangeAt hr attachSector t =
      turnHom hr (apartSegment (splitNested_mem 1)
        (westNested_mem IncreasingMap.id IncreasingMap.id 0) t) := by
  refine (quadSecondDisc_layersMu hr _ _
    (mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner (unitInterval.symm t))
    (mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp
      (unitInterval.symm t)) _ _ _ _ (TurnMatch.separated ?m)).trans
        (TurnMatch.muQuad_eq hr ?m _ _)
  refine TurnMatch.of_combo (hc := extendsToOrigin_innerTwice)
    (hc' := extendsToOrigin_innerRadial) (t := t) rfl ?_ ?_ ?_ ?_
  · intro z _
    simp [RadialDepth.postcomp, RadialDepth.ofRadial]
    ring
  · rw [mix_unitInterval_symm, mix_eq_self, southDisc_id, mul_one, mul_one, sub_add_cancel,
      Path.extend_one, Category.assoc, ← radialPunctured_comp]
    exact congrArg (fun r => westAttach ≫ radialPunctured r)
      (IncreasingMap.ext fun x => by simp)
  · rw [mix_unitInterval_symm, mix_eq_self, southDisc_id, mul_zero, mul_zero, add_zero,
      Path.extend_zero]
  · intro h
    exact planeRadial_congr' (mix_unitInterval_symm _ _ _) _ _

theorem quadSecondGlued_southShift (t : I) :
    quadSecondGlued hr ≫ muGlue hr (outDiscGlue hr (southShift.symm t)) =
      turnHom hr (apartSegment (westNested_mem IncreasingMap.id IncreasingMap.id 0)
        (westNested_mem IncreasingMap.id IncreasingMap.id 1) t) := by
  refine ((congrArg (quadSecondGlued hr ≫ ·) (muGlue_outDiscGlue hr _)).trans
    (quadSecondDisc_layersMu hr _ _ _ _ _ _ _ _ (TurnMatch.separated ?m))).trans
      (TurnMatch.muQuad_eq hr ?m _ _)
  refine TurnMatch.of_combo (hc := extendsToOrigin_innerRadial)
    (hc' := extendsToOrigin_innerRadial) (t := t) rfl ?_ ?_ ?_ ?_
  · intro z _
    rw [mix_eq_self]
    rfl
  · rw [mix_eq_self, mix_eq_self, southDisc_id, mul_one, mul_one, sub_add_cancel,
      Path.extend_one, Category.assoc, ← radialPunctured_comp]
  · rw [mix_eq_self, mix_eq_self, southDisc_id, mul_zero, zero_add, mul_one,
      Path.extend_extends']
  · intro h
    exact planeRadial_congr' (mix_eq_self _ _).symm _ _

theorem westHalves_eq_turnHom (t : I) :
    westHalves hr t = turnHom hr (apartSegment
      (westNested_mem IncreasingMap.id IncreasingMap.id 1)
      (westNested_mem IncreasingMap.exp negExp 1) t) := by
  refine TurnMatch.muQuad_eq hr (TurnMatch.of_combo (hc := extendsToOrigin_innerRadial)
    (hc' := extendsToOrigin_innerRadial) (t := t) rfl ?_ ?_ ?_ ?_) _ _
  · intro z _
    rw [mix_eq_self]
    rfl
  · rw [mix_eq_self, mul_one, mul_one, sub_add_cancel, southDisc_one,
      planeTurned_neg_pi_mix_exp]
  · rw [mix_eq_self, mul_one, mul_one, sub_add_cancel, southDisc_one,
      planeTurned_neg_pi_mix_negExp]
  · intro h
    exact planeRadial_congr' (mix_eq_self _ _).symm _ _

theorem westRings_eq_turnHom (t : I) :
    westRings hr t = turnHom hr (inLineSegment westNested_mem_inLine westRing_mem t) := by
  refine TurnMatch.muQuad_eq hr (TurnMatch.of_combo (hc := extendsToOrigin_innerRadial)
    (hc' := extendsToOrigin_innerRadial) (t := t) rfl ?_ ?_ ?_ ?_) _ _
  · intro z _
    rfl
  · rw [mix_eq_self, mul_one, mul_one, sub_add_cancel, southDisc_one,
      ← mix_one IncreasingMap.id IncreasingMap.exp, planeTurned_neg_pi_mix_exp, mix_one]
  · rw [mix_eq_self, mix_eq_self, mul_one, mul_one, sub_add_cancel, southDisc_one,
      ← mix_one IncreasingMap.id negExp, planeTurned_neg_pi_mix_negExp, mix_one]
  · intro h
    exact planeRadial_congr' (mix_eq_self _ _).symm _ _

theorem eastHalves_eq_turnHom (t : I) :
    eastHalves hr t = turnHom hr (apartSegment
      (eastNested_mem IncreasingMap.id IncreasingMap.id)
      (eastNested_mem IncreasingMap.exp negExp) t) := by
  refine TurnMatch.muQuad_eq hr (TurnMatch.of_combo (hc := extendsToOrigin_innerThrice)
    (hc' := extendsToOrigin_innerThrice) (t := t) rfl ?_ ?_ ?_ ?_) _ _
  · intro z _
    rw [mix_eq_self]
    rfl
  · rw [mix_eq_self, mul_zero, mul_zero, add_zero, southDisc_zero]
  · rw [mix_eq_self, mul_zero, mul_zero, add_zero, southDisc_zero]
  · intro h
    exact planeRadial_congr' (mix_eq_self _ _).symm _ _

theorem eastRings_eq_turnHom (t : I) :
    eastRings hr t = turnHom hr (inLineSegment eastNested_mem_inLine eastRing_mem t) := by
  refine TurnMatch.muQuad_eq hr (TurnMatch.of_combo (hc := extendsToOrigin_innerThrice)
    (hc' := extendsToOrigin_innerTwice) (t := t) rfl ?_ ?_ ?_ ?_) _ _
  · intro z _
    rw [mix_eq_self]
    rfl
  · rw [mix_eq_self, mix_eq_self, mul_zero, mul_zero, add_zero, southDisc_zero]
  · rw [mix_eq_self, mul_zero, mul_zero, add_zero, southDisc_zero]
  · intro h
    rfl

/-! ### The product -/

/-- An angle and a time of two halves, with the radial maps of their ring. -/
def middleRingSet : Set ((ℝ × ℝ) × ((C(ℝ, ℝ) × C(ℂ, ℝ)) × (C(ℝ, ℝ) × C(ℝ, ℝ)))) :=
  {p | p.2 ∈ muTriples}

theorem convex_middleRingSet : Convex ℝ middleRingSet := fun _ hp _ hq _ _ ha hb hab =>
  convex_muTriples hp hq ha hb hab

/-- The halves turned by an angle and carried at a time. -/
def middleRingHom (p : middleRingSet) :
    markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane markedPlane ⟶
      markedOne (ofChart e) :=
  quadHalfDiscs S' (planeTurned (planeProd IncreasingMap.exp IncreasingMap.id) p.1.1.1)
      (planeTurned (planeProd negExp IncreasingMap.id) p.1.1.1)
      (disjoint_planeTurned disjoint_halves.symm _) ≫
    (discBeside (unmarked S') markedPlane (southShift.symm.extend p.1.1.2) ≫
      muTripleHom hr ⟨p.1.2, p.2⟩)

theorem continuous_middleRingHom : Continuous (middleRingHom hr) :=
  have hθ := continuous_fst.comp (continuous_fst.comp
    (continuous_subtype_val (p := (· ∈ middleRingSet))))
  (coveringClass.continuous_comp _ _ _).comp
    ((continuous_quadHalfDiscs _ _ ((continuous_planeTurned _).comp hθ)
      ((continuous_planeTurned _).comp hθ) fun _ =>
        disjoint_planeTurned disjoint_halves.symm _).prodMk
    ((coveringClass.continuous_comp _ _ _).comp
      (((continuous_discBeside _ _).comp (southShift.symm.continuous_extend.comp
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
      ((continuous_muTripleHom hr).comp
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)))))

/-- The radial maps of a ring glued to the marked plane. -/
abbrev eastTriple : muTriples :=
  muTriple IncreasingMap.squeeze (IncreasingMap.squeeze.comp innerRadial)
    (innerRadial.comp innerRadial) fixesNonpos_squeeze extendsToOrigin_innerTwice
    squeeze_lt_squeeze_comp_inner squeeze_comp_inner_lt_inner_comp

/-- The radial maps of a ring glued to the punctured surface. -/
abbrev westTriple : muTriples :=
  muTriple (IncreasingMap.squeeze.comp IncreasingMap.squeeze)
    (innerRadial.comp IncreasingMap.squeeze) innerRadial
    (fixesNonpos_squeeze.comp fixesNonpos_squeeze) extendsToOrigin_innerRadial
    squeeze_comp_lt_inner_comp inner_comp_squeeze_lt_innerRadial

/-- The halves at a given angle and time in a given ring. -/
abbrev middlePoint (θ τ : ℝ) (T : muTriples) : middleRingSet :=
  ⟨((θ, τ), T.1), T.2⟩

theorem middleRingHom_eq {p : middleRingSet} {β a b : IncreasingMap} {hβ hb h₁ h₂}
    {fa fb : Surface.plane.{w + 1} false ⟶ Surface.plane false} {hd}
    {g : Surface.plane.{w + 1} false ⟶ puncturedPlane}
    (ea : fa = planeTurned (planeProd IncreasingMap.exp IncreasingMap.id) p.1.1.1)
    (eb : fb = planeTurned (planeProd negExp IncreasingMap.id) p.1.1.1)
    (eg : g = southShift.symm.extend p.1.1.2)
    (hc : p.1.2.1.1 = ⟨b, b.differentiable.continuous⟩)
    (hbeta : p.1.2.2.1 = ⟨β, β.differentiable.continuous⟩)
    (ha : p.1.2.2.2 = ⟨a, a.differentiable.continuous⟩) :
    quadHalfDiscs S' fa fb hd ≫
      (discBeside (unmarked S') markedPlane g ≫ layersMu hr β a b hβ hb h₁ h₂) =
        middleRingHom hr p := by
  obtain ⟨⟨⟨θ', τ'⟩, ⟨c, k⟩, β', a'⟩, hp⟩ := p
  subst ea eb eg hc hbeta ha
  rfl

/-- The exchange, the change of sides and the way west of the product. -/
abbrev middleProductPath : Path (middlePoint 0 0 eastTriple) (middlePoint (-π) 1 westTriple) :=
  (straightPath convex_middleRingSet (middlePoint 0 0 eastTriple)
      (middlePoint (-π) 0 eastTriple)).trans
    ((straightPath convex_middleRingSet (middlePoint (-π) 0 eastTriple)
        (middlePoint (-π) 0 westTriple)).trans
      (straightPath convex_middleRingSet (middlePoint (-π) 0 westTriple)
        (middlePoint (-π) 1 westTriple)))

/-- The product carried at once: turning as it is carried. -/
def middleDiagonal : Path (middlePoint 0 0 eastTriple) (middlePoint (-π) 1 westTriple) where
  toFun t := middlePoint (southAngle t) t (straightPath convex_muTriples eastTriple westTriple t)
  continuous_toFun := ((southAngle.continuous.prodMk continuous_subtype_val).prodMk
    (continuous_subtype_val.comp
      (straightPath convex_muTriples eastTriple westTriple).continuous)).subtype_mk _
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem straightMiddle_angle (θ θ' τ τ' : ℝ) (T T' : muTriples) (t : I) :
    (straightPath convex_middleRingSet (middlePoint θ τ T) (middlePoint θ' τ' T') t).1.1.1 =
      (1 - (t : ℝ)) * θ + t * θ' :=
  rfl

theorem straightMiddle_const_angle (θ τ τ' : ℝ) (T T' : muTriples) (t : I) :
    (straightPath convex_middleRingSet (middlePoint θ τ T) (middlePoint θ τ' T') t).1.1.1 = θ :=
  (straightMiddle_angle θ θ τ τ' T T' t).trans (by ring)

theorem tensorMiddleProduct_eq (t : I) :
    tensorMiddleProduct hr t = middleRingHom hr (middleProductPath t) := by
  let R := fun (F : markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane
    markedPlane ⟶ markedOne (ofChart e)) (p : middleRingSet) => F = middleRingHom hr p
  let R' := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
    markedOne (ofChart e)) (p : middleRingSet) => quadHalfDiscs S'
      (planeProd negExp IncreasingMap.id) (planeProd IncreasingMap.exp IncreasingMap.id)
        disjoint_halves ≫ F = middleRingHom hr p
  refine trans_rel R (fun t => ?_) (trans_rel R' (fun t => ?_) fun t => ?_) t
  · show quadTurned S' t ≫ muGlue hr (inDiscGlue attachSector) = _
    refine (congrArg (quadTurned S' t ≫ ·) ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
      (glueIn_glueMu hr)))).trans ?_
    refine middleRingHom_eq hr ?_ ?_ ?_ ?_ ?_ ?_
    · rw [straightMiddle_angle, ← planeTurned_exp, planeTurned_planeTurned]
      exact planeTurned_periodic _ _ _ (by ring)
    · rw [straightMiddle_angle, ← planeTurned_negExp, planeTurned_planeTurned]
      exact planeTurned_periodic _ _ _ (by ring)
    · simp [straightPath_apply]
    all_goals exact ContinuousMap.ext fun x =>
      (show (1 - (t : ℝ)) * _ + t * _ = _ by simp [muTriple]; ring)
  · show quadHalfDiscs S' _ _ _ ≫ interchangeAt hr attachSector t = _
    refine middleRingHom_eq hr
      (h₁ := mix_lt_mix squeeze_comp_lt_inner_comp squeeze_lt_squeeze_comp_inner _)
      (h₂ := mix_lt_mix inner_comp_squeeze_lt_innerRadial squeeze_comp_inner_lt_inner_comp _)
      ?_ ?_ ?_ ?_ ?_ ?_
    · rw [straightMiddle_const_angle, planeTurned_neg_pi_exp]
    · rw [straightMiddle_const_angle, planeTurned_neg_pi_negExp]
    · simp [straightPath_apply]
    all_goals exact ContinuousMap.ext fun x =>
      (show (1 - (t : ℝ)) * _ + t * _ = _ by simp [muTriple]; ring)
  · show quadHalfDiscs S' _ _ _ ≫ muGlue hr (outDiscGlue hr (southShift.symm t)) = _
    refine (congrArg (_ ≫ ·) (muGlue_outDiscGlue hr _)).trans ?_
    refine middleRingHom_eq hr ?_ ?_ ?_ ?_ ?_ ?_
    · rw [straightMiddle_const_angle, planeTurned_neg_pi_exp]
    · rw [straightMiddle_const_angle, planeTurned_neg_pi_negExp]
    · simp [straightPath_apply]
    all_goals exact ContinuousMap.ext fun x =>
      (show (1 - (t : ℝ)) * _ + t * _ = _ by simp [muTriple]; ring)

theorem tensorMiddleTurns_eq (t : I) :
    tensorMiddleTurns hr t = turnHom hr
      ((((apartSegment (eastNested_mem IncreasingMap.id IncreasingMap.id) (splitNested_mem 0)).trans
          (apartSegment (splitNested_mem 0) (splitNested_mem 1))).trans
        ((apartSegment (splitNested_mem 1)
            (westNested_mem IncreasingMap.id IncreasingMap.id 0)).trans
          (apartSegment (westNested_mem IncreasingMap.id IncreasingMap.id 0)
            (westNested_mem IncreasingMap.id IncreasingMap.id 1)))) t) := by
  let R := fun (F : markedQuad (unmarked S') MarkedPointSurface.plane MarkedPointSurface.plane
    markedPlane ⟶ markedOne (ofChart e)) (p : turnSet) => F = turnHom hr p
  let R₁ := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
    markedOne (ofChart e)) (p : turnSet) => quadFirstGlued S' ≫ F = turnHom hr p
  let R₂ := fun (F : markedTriple (unmarked S') MarkedPointSurface.plane markedPlane ⟶
    markedOne (ofChart e)) (p : turnSet) => quadSecondGlued hr ≫ F = turnHom hr p
  exact trans_rel R
    (fun t => trans_rel R₁ (quadFirstGlued_interchangeAt hr)
      (fun s => quadFirstGlued_southShift hr s) t)
    (fun t => trans_rel R₂ (quadSecondGlued_interchangeAt hr)
      (fun s => quadSecondGlued_southShift hr s) t) t

theorem westJoin_eq (t : I) :
    westJoin hr t = turnHom hr
      (((apartSegment (westNested_mem IncreasingMap.id IncreasingMap.id 1)
          (westNested_mem IncreasingMap.exp negExp 1)).trans
        (inLineSegment westNested_mem_inLine westRing_mem)) t) :=
  trans_rel (fun F p => F = turnHom hr p) (westHalves_eq_turnHom hr) (westRings_eq_turnHom hr) t

theorem eastJoin_eq (t : I) :
    eastJoin hr t = turnHom hr
      (((apartSegment (eastNested_mem IncreasingMap.id IncreasingMap.id)
          (eastNested_mem IncreasingMap.exp negExp)).trans
        (inLineSegment eastNested_mem_inLine eastRing_mem)) t) :=
  trans_rel (fun F p => F = turnHom hr p) (eastHalves_eq_turnHom hr) (eastRings_eq_turnHom hr) t

theorem middleDiagonal_eq (t : I) :
    middleRingHom hr (middleDiagonal t) =
      turnHom hr (inLineSegment eastRing_mem westRing_mem t) := by
  refine (quadHalfDiscs_layersMu hr _ _ _ _ _ _ _ _ (TurnMatch.separated ?m)).trans
    (TurnMatch.muQuad_eq hr ?m _ _)
  refine TurnMatch.of_combo (hc := extendsToOrigin_innerTwice)
    (hc' := extendsToOrigin_innerRadial) (t := t) rfl ?_ ?_ ?_ ?_
  · intro z _
    rfl
  · rw [mix_eq_self, mul_zero, zero_add, mul_one, southDisc, Path.extend_extends']
    rfl
  · rw [mix_eq_self, mul_zero, zero_add, mul_one, southDisc, Path.extend_extends']
    rfl
  · intro h
    rfl

/-- **The middle square of the tensor law**: two discs carried one after the other and joined are
two discs joined, exchanged and carried at once. -/
theorem tensorMiddle_homotopic :
    ((tensorMiddleTurns hr).trans (westJoin hr)).Homotopic
      ((eastJoin hr).trans (tensorMiddleProduct hr)) := by
  have h₀ := (tensorMiddleProduct hr).source.symm.trans ((tensorMiddleProduct_eq hr 0).trans
    (congrArg (middleRingHom hr) middleProductPath.source))
  have h₁ := (tensorMiddleProduct hr).target.symm.trans ((tensorMiddleProduct_eq hr 1).trans
    (congrArg (middleRingHom hr) middleProductPath.target))
  let D := (middleDiagonal.map (continuous_middleRingHom hr)).cast h₀ h₁
  have hD : (tensorMiddleProduct hr).Homotopic D :=
    homotopic_image_of_convex convex_middleRingSet (continuous_middleRingHom hr) _ middleDiagonal
      (tensorMiddleProduct_eq hr) fun _ => rfl
  refine Path.Homotopic.trans ?_ (Path.Homotopic.hcomp (Path.Homotopic.refl _) hD.symm)
  exact homotopic_image_of_starConvex starConvex_turnSet (continuous_turnHom hr) _ _
    (trans_rel (fun F p => F = turnHom hr p) (tensorMiddleTurns_eq hr) (westJoin_eq hr))
    (trans_rel (fun F p => F = turnHom hr p) (eastJoin_eq hr) (middleDiagonal_eq hr))

end FactorizationHomology.Bridge

end
