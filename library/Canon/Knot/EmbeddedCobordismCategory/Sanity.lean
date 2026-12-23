import Canon.Knot.EmbeddedCobordismCategory
import Canon.Knot.DiagramCobordismCategory
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneLiftNear
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Knot.Cobordism.GenericBirth
import Canon.Lemmas.Knot.Cobordism.GenericExamples
import Canon.Lemmas.Knot.Cobordism.TimeChangeNormal

/-!
# Tests for the category of link diagrams and generic embedded cobordisms

* The objects of `Knot.EmbeddedCob R` are the based link diagrams alone: the number of
  components, the plane diagram and the starred crossing determine an object, whatever the links
  `R` above the diagrams are; a diagram with crossings has a star and a diagram without
  crossings has none.  Links above all diagrams can be chosen, as near the plane as one likes,
  and over the round circle the flat round circle of `ℝ³` can be taken.
* The morphisms of `Knot.EmbeddedCob R` are the classes of generic link cobordisms between the
  links fixed above the diagrams; identities and composites are computed on representatives, by the
  product cobordism and by stacking, and two generic cobordisms give the same morphism exactly
  when they differ by a change of time.  Every increasing diffeomorphism of the time that
  carries one surface to the other is such a change: the reparametrizations need not be the
  identity near the times `0` and `1`.
* A morphism remembers the slices of its representatives and their order: a retimed surface has
  the same slices at the retimed times.  So a representative of an identity is the cylinder over
  the link, and for the empty diagram the identity is the class of the empty surface.
* Isotopy is not divided out.  Equal morphisms are represented by isotopic surfaces, and this
  gives a functor to `Knot.DiagramCob`, the category of the same diagrams and cobordisms up to
  isotopy, that fixes the objects; but over every diagram with at least one component the sheared
  cylinder is a morphism different from the identity that is isotopic to the product cobordism.
* A disc is a morphism from the empty diagram to the round circle, the birth of a circle, and
  the disc upside down is a morphism back, its death; neither composite is an identity.
* Genericity is a condition: the torus whose slices are two circles, one above the other, is a
  link cobordism that represents no morphism.
-/

namespace Knot

open scoped Manifold ContDiff
open CategoryTheory Diagram

namespace EmbeddedCob

variable {R : ∀ D : BasedDiagram,
  {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
    D.diagram.IsProjectionOf L}}

/-! ### Objects -/

/-- The empty diagram: no component, no crossing and no star. -/
def emptyDiagram : BasedDiagram :=
  ⟨0,
    { toFun := fun i => i.elim0
      contDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      deriv_ne_zero' := fun i => i.elim0
      transversal' := fun i => i.elim0
      no_triple' := fun i => i.elim0
      IsOver := fun _ _ => False
      isOver_periodic' := fun _ _ => Iff.rfl
      isOver_crossing' := fun _ _ h => h.elim
      isOver_xor' := fun i => i.elim0 },
    none, fun _ => Set.eq_empty_of_forall_notMem fun _ hp => by
      obtain ⟨i, -⟩ := hp
      exact i.elim0⟩

/-- The round circle, a diagram with one component and no crossing, and so with no star. -/
noncomputable def roundDiagram : BasedDiagram :=
  ⟨1, Example.roundPlane, none, fun _ => Example.roundPlane_crossings⟩

/-- The circle with one kink, a diagram with one component and one crossing, the origin of the
plane, which is starred. -/
noncomputable def kinkDiagram : BasedDiagram :=
  ⟨1, Example.kinkPlane, some ⟨0, by rw [Example.kinkPlane_crossings]; exact rfl⟩,
    fun h => (Option.some_ne_none _ h).elim⟩

/-- Value. The number of components, the plane diagram and the star of the circle with one kink:
one component, the kink, and the origin of the plane. -/
theorem kinkDiagram_n_diagram_star :
    kinkDiagram.n = 1 ∧ kinkDiagram.diagram = Example.kinkPlane ∧
      ∃ c : kinkDiagram.diagram.crossings, kinkDiagram.star = some c ∧
        (c : EuclideanSpace ℝ (Fin 2)) = 0 :=
  ⟨rfl, rfl, _, rfl, rfl⟩

/-- Value. The empty diagram and the round circle have no star. -/
theorem star_emptyDiagram_roundDiagram :
    emptyDiagram.n = 0 ∧ emptyDiagram.star = none ∧ roundDiagram.n = 1 ∧
      roundDiagram.diagram = Example.roundPlane ∧ roundDiagram.star = none :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Property. A based diagram is determined by its number of components, its plane diagram and
its star: the links above the diagrams are not part of an object. -/
theorem ext {D D' : BasedDiagram} (hn : D.n = D'.n) (hd : HEq D.diagram D'.diagram)
    (hs : HEq D.star D'.star) : D = D' := by
  obtain ⟨n, E, s, h⟩ := D
  obtain ⟨n', E', s', h'⟩ := D'
  obtain rfl : n = n' := hn
  obtain rfl : E = E' := eq_of_heq hd
  obtain rfl : s = s' := eq_of_heq hs
  rfl

/-- Property. The objects of the category are the based diagrams, whatever links are fixed
above them. -/
theorem obj_eq : (EmbeddedCob R : Type) = BasedDiagram :=
  rfl

/-- Property. A diagram with a crossing is starred at one of its crossings. -/
theorem exists_star_of_mem_crossings (D : BasedDiagram) {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ D.diagram.crossings) : ∃ c : D.diagram.crossings, D.star = some c := by
  rcases h : D.star with _ | c
  · have h0 : D.diagram.crossings = ∅ := D.2.2.2 h
    exact ((Set.eq_empty_iff_forall_notMem.1 h0) p hp).elim
  · exact ⟨c, rfl⟩

/-- Property. A diagram without crossings has no star. -/
theorem star_eq_none_of_crossings_eq_empty (D : BasedDiagram) (h : D.diagram.crossings = ∅) :
    D.star = none := by
  rcases hs : D.star with _ | c
  · rfl
  · exact ((Set.eq_empty_iff_forall_notMem.1 h) c c.2).elim

/-- Non-example. The circle with one kink cannot be left without a star: no based diagram has
its plane diagram and no starred crossing. -/
theorem star_ne_none_of_kinkPlane (D : BasedDiagram) (h1 : D.n = 1)
    (hD : HEq D.diagram Example.kinkPlane) : D.star ≠ none := by
  obtain ⟨n, E, s, hs⟩ := D
  obtain rfl : n = 1 := h1
  obtain rfl : E = Example.kinkPlane := eq_of_heq hD
  intro h
  have h0 := hs h
  rw [Example.kinkPlane_crossings] at h0
  exact Set.singleton_ne_empty _ h0

/-- Example. Links can be fixed above all the diagrams, since every plane diagram is the
vertical projection of a link; and they can be so fixed that the link above the round circle is
the flat round circle of `ℝ³`. -/
theorem exists_realization :
    ∃ R : ∀ D : BasedDiagram,
        {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
          D.diagram.IsProjectionOf L},
      (R roundDiagram).1 = unknot := by
  classical
  let R₀ : ∀ D : BasedDiagram,
      {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
        D.diagram.IsProjectionOf L} :=
    fun D => ⟨D.diagram.exists_isProjectionOf.choose, D.diagram.exists_isProjectionOf.choose_spec⟩
  refine ⟨Function.update R₀ roundDiagram
    ⟨unknot, Example.roundPlane_isProjectionOf_unknot⟩, ?_⟩
  rw [Function.update_self]

/-- Example. The links above the diagrams can be fixed as near the plane as one likes: for every
`ε > 0` there are links above all the diagrams whose points all have a height of absolute value
less than `ε`. -/
theorem exists_realization_abs_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ∀ D : BasedDiagram,
        {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n //
          D.diagram.IsProjectionOf L},
      ∀ (D : BasedDiagram) (i : Fin D.n) (t : ℝ), |(R D).1 i t 2| < ε :=
  ⟨fun D => ⟨(D.diagram.exists_isProjectionOf_abs_lt hε).choose,
      (D.diagram.exists_isProjectionOf_abs_lt hε).choose_spec.1⟩,
    fun D => (D.diagram.exists_isProjectionOf_abs_lt hε).choose_spec.2⟩

/-- Property. The link above a diagram is drawn by the diagram: its components are the curves
of the diagram lifted to `ℝ³`, and at every crossing the branch that the diagram shows above is
the higher one. -/
theorem realization_spec (D : BasedDiagram) :
    (∀ i t, D.diagram i t = Diagram.vertProj ((R D).1 i t)) ∧
      ∀ i j s t, D.diagram i s = D.diagram j t → ¬ SameParam i j s t →
        (D.diagram.IsOver i s ↔ (R D).1 j t 2 < (R D).1 i s 2) :=
  (R D).2

/-- Property. The link above the empty diagram is the empty link, whatever links are fixed. -/
theorem realization_emptyDiagram :
    (R emptyDiagram).1 = unlink 0 :=
  Link.ext fun i => i.elim0

/-! ### Morphisms -/

/-- Property. On the generic link cobordisms between the links of two diagrams, to differ by a
change of time is an equivalence relation. -/
theorem equivalence_isTimeChange (D D' : EmbeddedCob R) :
    Equivalence fun S S' : {S : LinkCobordism (R D).1 (R D').1 // S.IsGeneric} =>
      S.1.IsTimeChange S'.1 :=
  ⟨fun S => LinkCobordism.IsTimeChange.refl S.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- Property. Every morphism is the class of a generic link cobordism from the link of its source
to the link of its target. -/
theorem exists_eq_homMk {D D' : EmbeddedCob R} (f : D ⟶ D') :
    ∃ (S : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric), f = homMk S hS := by
  obtain ⟨⟨S, hS⟩, rfl⟩ := Quot.exists_rep f
  exact ⟨S, hS, rfl⟩

/-- Property. Two generic link cobordisms are the same morphism exactly when one is the other
with its time reparametrized. -/
theorem homMk_eq_homMk_iff {D D' : EmbeddedCob R} (S S' : LinkCobordism (R D).1 (R D').1)
    (hS : S.IsGeneric) (hS' : S'.IsGeneric) :
    homMk S hS = homMk S' hS' ↔ S.IsTimeChange S' :=
  ⟨fun h => (equivalence_isTimeChange D D').eqvGen_iff.1 (Quot.eqvGen_exact h),
    fun h => Quot.sound h⟩

/-- Property. Two generic surfaces are the same morphism exactly when the second one is the image
of the first one under `(x, t) ↦ (x, θ t)` for an increasing diffeomorphism of the time: a smooth
map `θ` of the line with positive derivative, `θ 0 = 0` and `θ 1 = 1`, that carries the surface in
`ℝ³ × [0, 1]` of the first onto that of the second and the positive parametrized pieces of the
first surface strictly between the times `0` and `1` to positive parametrized pieces of the
second.  Nothing is asked of `θ` outside `[0, 1]` or near its ends. -/
theorem homMk_eq_homMk_iff_exists_timeMap {D D' : EmbeddedCob R}
    (S S' : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric) (hS' : S'.IsGeneric) :
    homMk S hS = homMk S' hS' ↔
      ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, 0 < deriv θ t) ∧ θ 0 = 0 ∧ θ 1 = 1 ∧
        (fun p : EuclideanSpace ℝ (Fin 3) × ℝ => (p.1, θ p.2)) '' S.surface = S'.surface ∧
        ∀ V φ, IsPositiveChart S.carrier S.coframe V φ →
          (∀ q ∈ V, 0 < (φ q).2 ∧ (φ q).2 < 1) →
            IsPositiveChart S'.carrier S'.coframe V (fun q => ((φ q).1, θ (φ q).2)) := by
  rw [homMk_eq_homMk_iff]
  constructor
  · rintro ⟨θ, hθ, hpos, hid, himg, hch⟩
    have h0 : θ 0 = 0 := hid 0 (Or.inl le_rfl)
    have h1 : θ 1 = 1 := hid 1 (Or.inr le_rfl)
    have hmono : Monotone θ := (strictMono_of_deriv_pos hpos).monotone
    refine ⟨θ, hθ, hpos, h0, h1, ?_, fun V φ hφ _ => hch V φ hφ⟩
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp0, hp1⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← himg]
        exact ⟨p, hp, rfl⟩
      · show 0 ≤ θ p.2
        rw [← h0]
        exact hmono hp0
      · show θ p.2 ≤ 1
        rw [← h1]
        exact hmono hp1
    · rintro ⟨hq, hq0, hq1⟩
      rw [← himg] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      refine ⟨p, ⟨hp, ?_, ?_⟩, rfl⟩
      · by_contra hcon
        have hq0' : 0 ≤ θ p.2 := hq0
        rw [hid p.2 (Or.inl (not_le.1 hcon).le)] at hq0'
        exact hcon hq0'
      · by_contra hcon
        have hq1' : θ p.2 ≤ 1 := hq1
        rw [hid p.2 (Or.inr (not_le.1 hcon).le)] at hq1'
        exact hcon hq1'
  · rintro ⟨θ, hθ, hpos, h0, h1, hsurf, hor⟩
    exact LinkCobordism.isTimeChange_of_timeMap θ hθ hpos h0 h1 hsurf hor

/-- Value. The identity of a based link diagram is the class of the product cobordism of its
link. -/
theorem id_eq_homMk (D : EmbeddedCob R) :
    ∃ h : (LinkCobordism.cylinder (R D).1).IsGeneric,
      𝟙 D = homMk (LinkCobordism.cylinder (R D).1) h :=
  ⟨_, rfl⟩

/-- Value. The composite of two morphisms is the class of the stack of their representatives:
the first surface below, the second one above. -/
theorem homMk_comp_homMk {D D' D'' : EmbeddedCob R} (S : LinkCobordism (R D).1 (R D').1)
    (T : LinkCobordism (R D').1 (R D'').1) (hS : S.IsGeneric) (hT : T.IsGeneric) :
    ∃ h : (S.stack T).IsGeneric, homMk S hS ≫ homMk T hT = homMk (S.stack T) h :=
  ⟨hS.stack hT, rfl⟩

/-! ### What a morphism remembers -/

/-- Property. Two representatives of one morphism have the same slices, in the same order: the
slice of the second surface at the time `θ t` is the slice of the first one at the time `t`, for a
strictly increasing bijection `θ` of the line that fixes the times outside `[0, 1]`. -/
theorem exists_strictMono_of_homMk_eq {D D' : EmbeddedCob R} (S S' : LinkCobordism (R D).1 (R D').1)
    (hS : S.IsGeneric) (hS' : S'.IsGeneric) (h : homMk S hS = homMk S' hS') :
    ∃ θ : ℝ → ℝ, StrictMono θ ∧ Function.Surjective θ ∧ (∀ t, t ≤ 0 ∨ 1 ≤ t → θ t = t) ∧
      ∀ t, {x | (x, θ t) ∈ S'.carrier} = {x | (x, t) ∈ S.carrier} :=
  ((homMk_eq_homMk_iff S S' hS hS').1 h).exists_strictMono

/-- Value. A representative of the identity of `D` is the cylinder over the link of `D`: its
points are the points `(x, t)` with `x` on the link. -/
theorem carrier_eq_of_homMk_eq_id {D : EmbeddedCob R} (S : LinkCobordism (R D).1 (R D).1)
    (hS : S.IsGeneric) (h : homMk S hS = 𝟙 D) : S.carrier = {p | p.1 ∈ (R D).1.carrier} := by
  obtain ⟨θ, -, hsurj, -, hsl⟩ :=
    exists_strictMono_of_homMk_eq S _ hS (LinkCobordism.isGeneric_cylinder (R D).2) h
  ext p
  obtain ⟨t, ht⟩ := hsurj p.2
  have h1 : p.1 ∈ {x | (x, θ t) ∈ (LinkCobordism.cylinder (R D).1).carrier} ↔
      p.1 ∈ {x | (x, t) ∈ S.carrier} := by rw [hsl t]
  have h2 : (p.1, t) ∈ S.carrier ↔ p.1 ∈ (R D).1.carrier := h1.symm
  obtain ⟨θ', -, hsurj', -, hsl'⟩ := exists_strictMono_of_homMk_eq _ S
    (LinkCobordism.isGeneric_cylinder (R D).2) hS h.symm
  obtain ⟨t', ht'⟩ := hsurj' p.2
  have h3 : p.1 ∈ {x | (x, θ' t') ∈ S.carrier} ↔
      p.1 ∈ {x | (x, t') ∈ (LinkCobordism.cylinder (R D).1).carrier} := by rw [hsl' t']
  have h4 : (p.1, θ' t') ∈ S.carrier ↔ p.1 ∈ (R D).1.carrier := h3
  rw [ht'] at h4
  exact h4

/-- Example. For the empty diagram, a generic surface is the identity exactly when it is the
empty surface. -/
theorem homMk_eq_id_iff_of_n_eq_zero {D : EmbeddedCob R} (hD : BasedDiagram.n D = 0)
    (S : LinkCobordism (R D).1 (R D).1) (hS : S.IsGeneric) :
    homMk S hS = 𝟙 D ↔ S.carrier = ∅ := by
  have hempty : ∀ x, x ∉ (R D).1.carrier := by
    intro x hx
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact (hD ▸ i).elim0
  constructor
  · intro h
    rw [carrier_eq_of_homMk_eq_id S hS h]
    exact Set.eq_empty_of_forall_notMem fun p hp => hempty p.1 hp
  · intro h
    have hcyl : (LinkCobordism.cylinder (R D).1).carrier = ∅ :=
      Set.eq_empty_of_forall_notMem fun p hp => hempty p.1 hp
    refine (homMk_eq_homMk_iff S _ hS (LinkCobordism.isGeneric_cylinder (R D).2)).2
      ⟨id, contDiff_id, fun t => ?_, fun t _ => rfl, ?_, fun V φ hφ => ?_⟩
    · rw [deriv_id]
      exact one_pos
    · rw [h, hcyl, Set.image_empty]
    · have hV : V = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun q hq => ?_
        have := hφ.mapsTo hq
        rw [h] at this
        exact this
      subst hV
      exact ⟨isOpen_empty, contDiffOn_empty, Set.injOn_empty _,
        fun V' hV' _ => ⟨∅, isOpen_empty, by rw [Set.subset_empty_iff.1 hV']; simp⟩,
        fun q hq => hq.elim⟩

/-! ### Isotopy is not divided out -/

/-- Property. Two representatives of one morphism are isotopic relative to the boundary. -/
theorem isotopicB_of_homMk_eq {D D' : EmbeddedCob R} (S S' : LinkCobordism (R D).1 (R D').1)
    (hS : S.IsGeneric) (hS' : S'.IsGeneric) (h : homMk S hS = homMk S' hS') : S.IsotopicB S' :=
  ((homMk_eq_homMk_iff S S' hS hS').1 h).isotopicB

/-- The based link diagram, with a link above it, that a based diagram is with the link fixed
above it. -/
def toBasedLinkDiagram (D : EmbeddedCob R) : BasedLinkDiagram :=
  ⟨BasedDiagram.n D, (R D).1, BasedDiagram.diagram D, (R D).2, BasedDiagram.star D, D.2.2.2⟩

/-- Property. Forgetting that the surfaces are generic and taking them up to isotopy is a functor
to the category of link diagrams and cobordisms up to isotopy: it keeps every diagram, with the
link fixed above it, and it takes the class of a generic surface up to changes of time to its
class up to isotopy. -/
theorem exists_functor_diagramCob :
    ∃ F : EmbeddedCob R ⥤ DiagramCob, (∀ D : EmbeddedCob R, F.obj D = toBasedLinkDiagram D) ∧
      ∀ (D D' : EmbeddedCob R) (S : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric),
        HEq (F.map (homMk S hS)).hom
          (Quot.mk _ S : Quot (LinkCobordism.IsotopicB (L₀ := (R D).1) (L₁ := (R D').1))) := by
  refine ⟨{ obj := fun D => toBasedLinkDiagram D
            map := fun {D D'} f => InducedCategory.homMk
              (Quot.map (fun S => S.1) (fun _ _ h => h.isotopicB) f)
            map_id := fun D => rfl
            map_comp := ?_ }, fun D => rfl, fun D D' S hS => HEq.rfl⟩
  rintro D D' D'' ⟨S⟩ ⟨T⟩
  rfl

/-- Non-example. Isotopic surfaces are different morphisms in general: over a diagram with at
least one component there is a generic surface, the cylinder pushed aside at the middle times,
that is isotopic to the product cobordism and is not the identity. -/
theorem exists_homMk_ne_id_isotopicB (D : EmbeddedCob R) (hD : BasedDiagram.n D ≠ 0) :
    ∃ (S : LinkCobordism (R D).1 (R D).1) (hS : S.IsGeneric),
      homMk S hS ≠ 𝟙 D ∧ S.IsotopicB (LinkCobordism.cylinder (R D).1) := by
  have he : (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ≠ 0 := by
    intro h
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    simp at this
  have key : ∀ {n : ℕ} (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n),
      n ≠ 0 → ¬ (LinkCobordism.cylinder L).IsTimeChange
        (shearedCylinder L (EuclideanSpace.single 0 1)) := by
    intro n L hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact not_isTimeChange_cylinder_shearedCylinder L he
  refine ⟨shearedCylinder (R D).1 (EuclideanSpace.single 0 1),
    isGeneric_shearedCylinder ⟨_, (R D).2⟩ _, fun h => ?_,
    (isotopic_cylinder_shearedCylinder (R D).1 _).symm⟩
  exact key (R D).1 hD
    ((homMk_eq_homMk_iff _ _ (LinkCobordism.isGeneric_cylinder (R D).2) _).1 h.symm)

/-! ### The birth and the death of a circle -/

/-- The birth and the death of a circle between a link without components and a link that is the
flat round circle: a generic disc from the first to the second and a generic disc back, such that
the first followed by the second is not empty and the second followed by the first is not the
cylinder over the circle. -/
theorem exists_cap_cup {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0}
    {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h₀ : L₀ = unlink 0) (h₁ : L₁ = unknot) :
    ∃ (S : LinkCobordism L₀ L₁) (T : LinkCobordism L₁ L₀), S.IsGeneric ∧ T.IsGeneric ∧
      (S.stack T).carrier ≠ ∅ ∧ (T.stack S).carrier ≠ {p | p.1 ∈ L₁.carrier} := by
  subst h₀ h₁
  refine ⟨capCobordism, cupCobordism, isGeneric_capCobordism, isGeneric_cupCobordism,
    fun hempty => ?_, fun hcyl => ?_⟩
  · obtain ⟨ε, hε, htop⟩ := capCobordism.top'
    have h1 : (unknot 0 0, (1 : ℝ)) ∈ capCobordism.carrier :=
      ((htop 1 (by linarith)).1 _).2 (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
    have h2 : unknot 0 0 ∈ {x | (x, (1 / 2 : ℝ)) ∈ (capCobordism.stack cupCobordism).carrier} := by
      rw [LinkCobordism.stack_slice_of_le _ _ le_rfl]
      show (unknot 0 0, 2 * (1 / 2 : ℝ)) ∈ capCobordism.carrier
      rw [mul_one_div_cancel two_ne_zero]
      exact h1
    have h3 : (unknot 0 0, (1 / 2 : ℝ)) ∈ (capCobordism.stack cupCobordism).carrier := h2
    rw [hempty] at h3
    exact h3
  · have h1 : (unknot 0 0, (1 / 2 : ℝ)) ∈ (cupCobordism.stack capCobordism).carrier := by
      rw [hcyl]
      exact Set.mem_iUnion.2 ⟨0, 0, rfl⟩
    have h2 : unknot 0 0 ∈ {x | (x, (1 / 2 : ℝ)) ∈ (cupCobordism.stack capCobordism).carrier} :=
      h1
    rw [LinkCobordism.stack_slice_of_le _ _ le_rfl] at h2
    have h3 : (unknot 0 0, 2 * (1 / 2 : ℝ)) ∈ capFlip '' capCarrier := h2
    rw [mem_image_capFlip_iff] at h3
    have hneg := capProfile_neg (show 1 - 2 * (1 / 2 : ℝ) < 1 / 2 by norm_num)
    nlinarith [h3.2, sq_nonneg (unknot 0 0 0), sq_nonneg (unknot 0 0 1)]

/-- Example. With the flat round circle of `ℝ³` fixed above the round circle, the disc whose
slices are empty before the time `1 / 2`, a point at that time and round circles after it is a
generic surface from the empty diagram to the round circle: the birth of a circle.  The disc
upside down is a morphism back, the death of the circle.  Neither composite is an identity: the
first one is the class of a sphere, not of the empty surface, and the second one has an empty
slice at the time `1 / 2`. -/
theorem exists_hom_birth_death (hR : (R roundDiagram).1 = unknot) :
    ∃ D D' : EmbeddedCob R, D = emptyDiagram ∧ D' = roundDiagram ∧
      ∃ (f : D ⟶ D') (g : D' ⟶ D), f ≫ g ≠ 𝟙 D ∧ g ≫ f ≠ 𝟙 D' := by
  obtain ⟨S, T, hS, hT, h1, h2⟩ := exists_cap_cup (realization_emptyDiagram (R := R)) hR
  refine ⟨emptyDiagram, roundDiagram, rfl, rfl, homMk S hS, homMk T hT, fun h => h1 ?_,
    fun h => h2 ?_⟩
  · exact (homMk_eq_id_iff_of_n_eq_zero (D := emptyDiagram) rfl (S.stack T) (hS.stack hT)).1 h
  · exact carrier_eq_of_homMk_eq_id (D := roundDiagram) (T.stack S) (hT.stack hS) h

/-! ### Genericity -/

/-- Property. Every morphism is shown by a movie of link diagrams: it has a representative and
finitely many times such that the slice of the representative at every other time of `[0, 1]` is
the set of points of a link that is drawn by a link diagram, a frame of the movie. -/
theorem exists_finset_forall_isProjectionOf {D D' : EmbeddedCob R} (f : D ⟶ D') :
    ∃ (S : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric) (T : Finset ℝ), f = homMk S hS ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ T →
        ∃ (n : ℕ) (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
          (E : PlaneDiagram n), E.IsProjectionOf L ∧ L.carrier = {x | (x, t) ∈ S.carrier} := by
  obtain ⟨S, hS, rfl⟩ := exists_eq_homMk f
  refine ⟨S, hS, hS.toFinset, rfl, fun t ht htT => ?_⟩
  by_contra hcon
  exact htT (hS.mem_toFinset.2 ⟨ht, hcon⟩)

/-- Non-example. The torus in `ℝ³ × (0, 1)` whose slices at the times between `1 / 4` and `3 / 4`
are two circles, one above the other, is a link cobordism that is not generic: no representative
of a morphism has its points. -/
theorem carrier_ne_torusCarrier {D D' : EmbeddedCob R} (f : D ⟶ D')
    (S : LinkCobordism (R D).1 (R D').1) (hS : S.IsGeneric) (_hf : f = homMk S hS) :
    S.carrier ≠ torusCobordism.carrier := by
  intro h
  refine not_isGeneric_torusCobordism ?_
  unfold LinkCobordism.IsGeneric at hS ⊢
  rw [← h]
  exact hS

end EmbeddedCob

end Knot
