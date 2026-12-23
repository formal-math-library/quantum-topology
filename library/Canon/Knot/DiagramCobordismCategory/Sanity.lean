import Canon.Knot.DiagramCobordismCategory
import Canon.Knot.CobordismCategory.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Diagram.ExistsDiagram
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.Diagram.PlaneLift
import Canon.Lemmas.Diagram.PlaneProjectionEq
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.Diagram.PlaneUnique
import Canon.Lemmas.Knot.BlackboardSelfLinking
import Canon.Lemmas.Knot.Cobordism.Cap
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.Cobordism.KinkRegular
import Canon.Lemmas.Knot.Translate

/-!
# Tests for the category of link diagrams and embedded cobordisms up to isotopy

* A based link diagram has a star exactly when it has a crossing, and the star is a crossing.
  Its diagram is the shadow of its link, the higher branch passing over at each crossing; so the
  diagram is determined by the link, and the link by the diagram up to isotopy.
* Every plane diagram is the diagram of a based link diagram, with any one of its crossings
  starred, or with no star if it has no crossing.  The empty diagram and the round circle are
  objects without star; the diagram of the trefoil has three crossings, and there are exactly
  three based link diagrams above the left trefoil, each of them starred and of writhe `-3`.  A
  knot with a cusp in its shadow is the link of no based link diagram.
* The morphisms of `Knot.DiagramCob` are the classes of link cobordisms between the links of the
  diagrams; identities and composites are computed on representatives, by the product cobordism
  and by stacking, and two cobordisms give the same morphism exactly when they are isotopic
  relative to the boundary.  The forgetful functor to `Knot.LinkCob` is fully faithful.
* The endomorphisms of the empty diagram are the classes of closed surfaces in the open slab,
  and a torus is one that is not the identity.  A disc is a morphism from the empty diagram to
  the round circle, and its composite with the disc upside down is not the identity.
* The star plays no role in the morphisms: based link diagrams with the same link are
  isomorphic, as the three based diagrams above the left trefoil.  The link may be raised above
  its diagram: the object with the same diagram and the raised link is isomorphic.
-/

namespace Knot

open scoped Manifold ContDiff
open CategoryTheory Diagram

namespace BasedLinkDiagram

/-! ### Objects: properties -/

/-- Property. A based link diagram has no star exactly when it has no crossing: a diagram with
crossings is starred, and a diagram without crossings is an object with no mark. -/
theorem star_eq_none_iff (D : BasedLinkDiagram) : D.star = none ↔ D.diagram.crossings = ∅ := by
  refine ⟨D.crossings_eq_empty, fun h => ?_⟩
  cases hs : D.star with
  | none => rfl
  | some p => exact absurd p.2 (Set.eq_empty_iff_forall_notMem.1 h p)

/-- Property. The star of a based link diagram is one of its crossings, a point of the plane
through which the curves pass twice. -/
theorem coe_mem_crossings_of_star_eq_some (D : BasedLinkDiagram) :
    ∀ p, D.star = some p → (p : EuclideanSpace ℝ (Fin 2)) ∈ D.diagram.crossings :=
  fun p _ => p.2

/-- Property. The diagram of a based link diagram is the shadow of its link: each curve is the
vertical projection of the component of the link with the same number, parameter by parameter. -/
theorem diagram_apply (D : BasedLinkDiagram) (i : Fin D.n) (t : ℝ) :
    D.diagram i t = vertProj (D.link i t) :=
  D.isProjectionOf.1 i t

/-- Property. At a crossing of a based link diagram the branch that passes over is the one whose
point on the link is higher. -/
theorem isOver_iff (D : BasedLinkDiagram) {i j : Fin D.n} {s t : ℝ}
    (h : D.diagram i s = D.diagram j t) (hne : ¬ SameParam i j s t) :
    D.diagram.IsOver i s ↔ D.link j t 2 < D.link i s 2 :=
  D.isProjectionOf.2 i j s t h hne

/-- Property. The diagram of a based link diagram is determined by its link: it is the only
plane diagram that is the vertical projection of the link. -/
theorem diagram_eq (D : BasedLinkDiagram) {E : PlaneDiagram D.n}
    (hE : E.IsProjectionOf D.link) : D.diagram = E :=
  D.isProjectionOf.diagram_eq hE

/-- Property. The link kept above the diagram is determined by the diagram up to isotopy: any
link of which the diagram is the vertical projection is isotopic to it. -/
theorem isotopic_link (D : BasedLinkDiagram)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) D.n}
    (hL : D.diagram.IsProjectionOf L) : D.link.IsotopicB L :=
  D.isProjectionOf.isotopic hL

/-! ### Objects: examples -/

/-- Example. Every plane diagram with one of its crossings starred is a based link diagram. -/
theorem exists_star_eq_some {n : ℕ} (E : PlaneDiagram n) (p : EuclideanSpace ℝ (Fin 2))
    (hp : p ∈ E.crossings) :
    ∃ D : BasedLinkDiagram, (⟨D.n, D.diagram⟩ : Σ n, PlaneDiagram n) = ⟨n, E⟩ ∧
      ∃ q, D.star = some q ∧ (q : EuclideanSpace ℝ (Fin 2)) = p := by
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  exact ⟨⟨n, L, E, hL, some ⟨p, hp⟩, fun h => (Option.some_ne_none _ h).elim⟩, rfl, _, rfl, rfl⟩

/-- Example. Every plane diagram without crossings is a based link diagram with no star. -/
theorem exists_star_eq_none {n : ℕ} (E : PlaneDiagram n) (hE : E.crossings = ∅) :
    ∃ D : BasedLinkDiagram, (⟨D.n, D.diagram⟩ : Σ n, PlaneDiagram n) = ⟨n, E⟩ ∧
      D.star = none := by
  obtain ⟨L, hL⟩ := E.exists_isProjectionOf
  exact ⟨⟨n, L, E, hL, none, fun _ => hE⟩, rfl, rfl⟩

/-- Example. The empty diagram is a based link diagram, and it has no star. -/
theorem exists_n_eq_zero :
    (∃ D : BasedLinkDiagram, D.n = 0) ∧ ∀ D : BasedLinkDiagram, D.n = 0 → D.star = none := by
  refine ⟨?_, fun D hD => ?_⟩
  · obtain ⟨E, hE⟩ := Diagram.exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
      (fun i => i.elim0) |>.2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    exact ⟨⟨0, unlink 0, E, hE, none, fun _ => Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨i, -⟩ := hp
      exact i.elim0⟩, rfl⟩
  · refine D.star_eq_none_iff.2 (Set.eq_empty_of_forall_notMem fun p hp => ?_)
    obtain ⟨i, -⟩ := hp
    exact (hD ▸ i).elim0

/-- Example. The round circle is a based link diagram above the unknot, and every based link
diagram above the unknot has no star. -/
theorem exists_toLinkCob_eq_unknot :
    (∃ D : BasedLinkDiagram, D.toLinkCob = ⟨1, unknot⟩) ∧
      ∀ D : BasedLinkDiagram, D.toLinkCob = ⟨1, unknot⟩ → D.star = none := by
  refine ⟨⟨⟨1, unknot, Example.roundPlane, Example.roundPlane_isProjectionOf_unknot, none,
    fun _ => Example.roundPlane_crossings⟩, rfl⟩, ?_⟩
  rintro ⟨n, L, E, hE, s, hs⟩ h
  obtain ⟨rfl, hL⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hL
  obtain rfl := hE.diagram_eq Example.roundPlane_isProjectionOf_unknot
  exact (star_eq_none_iff ⟨1, unknot, Example.roundPlane, hE, s, hs⟩).2
    Example.roundPlane_crossings

/-- Example. The diagram of the trefoil has three crossings, each of which may be starred: there
are exactly three based link diagrams above the left trefoil. -/
theorem ncard_toLinkCob_eq_leftTrefoil :
    {D : BasedLinkDiagram | D.toLinkCob = ⟨1, leftTrefoil⟩}.ncard = 3 := by
  have hproj := Example.trefoilPlane_isProjectionOf
  have hne : Example.trefoilPlane.crossings.Nonempty :=
    ⟨_, Example.trefoilPlane_trefoilParam_mem 0 0⟩
  let f : Example.trefoilPlane.crossings → BasedLinkDiagram := fun p =>
    ⟨1, leftTrefoil, Example.trefoilPlane, hproj, some p, fun h => (Option.some_ne_none _ h).elim⟩
  have hf : Function.Injective f := by
    intro p q hpq
    have h1 : (f p).star = some p := rfl
    have h2 : (f q).star = some q := rfl
    have h3 : HEq (f p).star (f q).star := by rw [hpq]
    exact Option.some_injective _ (eq_of_heq h3)
  have hset : {D : BasedLinkDiagram | D.toLinkCob = ⟨1, leftTrefoil⟩} = Set.range f := by
    ext D
    constructor
    · obtain ⟨n, L, E, hE, s, hs⟩ := D
      intro h
      obtain ⟨rfl, hL⟩ := Sigma.mk.inj h
      obtain rfl := eq_of_heq hL
      obtain rfl := hE.diagram_eq hproj
      cases s with
      | none => exact absurd (hs rfl) hne.ne_empty
      | some p => exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩
      rfl
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hf, Set.ncard_univ,
    ← Example.trefoilPlane_crossingNumber]
  rfl

/-- Non-example. The diagram of the trefoil with none of its crossings starred is not a based
link diagram: every based link diagram above the left trefoil has a star. -/
theorem star_ne_none_of_toLinkCob_eq_leftTrefoil :
    ∀ D : BasedLinkDiagram, D.toLinkCob = ⟨1, leftTrefoil⟩ → D.star ≠ none := by
  rintro ⟨n, L, E, hE, s, hs⟩ h hnone
  obtain ⟨rfl, hL⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hL
  obtain rfl := hE.diagram_eq Example.trefoilPlane_isProjectionOf
  exact Set.eq_empty_iff_forall_notMem.1 (hs hnone) _ (Example.trefoilPlane_trefoilParam_mem 0 0)

/-- Value. A based link diagram above the left trefoil has three crossings, all of them negative:
its writhe is `-3`. -/
theorem writhe_eq_of_toLinkCob_eq_leftTrefoil :
    ∀ D : BasedLinkDiagram, D.toLinkCob = ⟨1, leftTrefoil⟩ →
      D.diagram.crossingNumber = 3 ∧ D.diagram.writhe = -3 := by
  rintro ⟨n, L, E, hE, s, hs⟩ h
  obtain ⟨rfl, hL⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hL
  obtain rfl := hE.diagram_eq Example.trefoilPlane_isProjectionOf
  exact ⟨Example.trefoilPlane_crossingNumber, Example.writhe_trefoilPlane_eq⟩

/-- Non-example. A knot whose shadow has a cusp is the link of no based link diagram: the knot
at the time `1 / 2` of the family in which the round circle gets a kink. -/
theorem not_exists_toLinkCob_eq_kinkFamily_half :
    ¬ ∃ D : BasedLinkDiagram, D.toLinkCob = ⟨1, kinkFamily (1 / 2)⟩ := by
  rintro ⟨⟨n, L, E, hE, s, hs⟩, h⟩
  obtain ⟨rfl, hL⟩ := Sigma.mk.inj h
  obtain rfl := eq_of_heq hL
  exact (exists_isProjectionOf_kinkFamily_iff (1 / 2)).1 ⟨E, hE⟩ rfl

/-- Property. A link is the link of a based link diagram exactly when it is in general position
with respect to the vertical direction, that is when some plane diagram is its projection. -/
theorem exists_toLinkCob_eq_iff (X : LinkCob) :
    (∃ D : BasedLinkDiagram, D.toLinkCob = X) ↔ ∃ E : PlaneDiagram X.1, E.IsProjectionOf X.2 := by
  constructor
  · rintro ⟨D, rfl⟩
    exact ⟨D.diagram, D.isProjectionOf⟩
  · rintro ⟨E, hE⟩
    by_cases hc : E.crossings = ∅
    · exact ⟨⟨X.1, X.2, E, hE, none, fun _ => hc⟩, rfl⟩
    · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.2 hc
      exact ⟨⟨X.1, X.2, E, hE, some ⟨p, hp⟩, fun h => (Option.some_ne_none _ h).elim⟩, rfl⟩

end BasedLinkDiagram

namespace DiagramCob

/-! ### Morphisms -/

/-- Property. Every morphism is the class of a link cobordism from the link of its source to the
link of its target. -/
theorem exists_hom_eq_mk (D D' : DiagramCob) (f : D ⟶ D') :
    ∃ S : LinkCobordism D.link D'.link, f.hom = Quot.mk _ S :=
  LinkCob.exists_eq_mk D.toLinkCob D'.toLinkCob f.hom

/-- Property. Every link cobordism from the link of `D` to the link of `D'` is a morphism from
`D` to `D'`, and two of them are the same morphism exactly when they are isotopic relative to the
boundary. -/
theorem exists_hom_eq_mk_iff (D D' : DiagramCob) (S S' : LinkCobordism D.link D'.link) :
    ∃ f g : D ⟶ D', f.hom = Quot.mk _ S ∧ g.hom = Quot.mk _ S' ∧ (f = g ↔ S.IsotopicB S') := by
  refine ⟨InducedCategory.homMk (Quot.mk _ S), InducedCategory.homMk (Quot.mk _ S'), rfl, rfl,
    fun h => ?_, fun h => ?_⟩
  · exact (LinkCob.mk_eq_mk_iff D.toLinkCob D'.toLinkCob).1 (congrArg InducedCategory.Hom.hom h)
  · exact InducedCategory.hom_ext ((LinkCob.mk_eq_mk_iff D.toLinkCob D'.toLinkCob).2 h)

/-- Value. The identity of a based link diagram is the class of the product cobordism of its
link. -/
theorem id_hom (D : DiagramCob) : (𝟙 D : D ⟶ D).hom = Quot.mk _ (LinkCobordism.cylinder D.link) :=
  rfl

/-- Value. The composite of two morphisms is the class of the stack of their representatives:
the first cobordism below, the second one above. -/
theorem comp_hom (D D' D'' : DiagramCob) (f : D ⟶ D') (g : D' ⟶ D'')
    (S : LinkCobordism D.link D'.link) (S' : LinkCobordism D'.link D''.link)
    (hf : f.hom = Quot.mk _ S) (hg : g.hom = Quot.mk _ S') :
    (f ≫ g).hom = Quot.mk _ (S.stack S') :=
  LinkCob.comp_eq_mk_stack D.toLinkCob D'.toLinkCob D''.toLinkCob S S' f.hom g.hom hf hg

/-- Property. Forgetting the diagrams is a fully faithful functor to the category of oriented
links and link cobordisms: it takes a based link diagram to its link, and it is a bijection from
the morphisms between two diagrams to the morphisms between their links. -/
theorem exists_functor_full_faithful :
    ∃ F : DiagramCob ⥤ LinkCob, F.obj = BasedLinkDiagram.toLinkCob ∧ F.Full ∧ F.Faithful :=
  ⟨inducedFunctor BasedLinkDiagram.toLinkCob, rfl, InducedCategory.full _,
    InducedCategory.faithful _⟩

/-! ### Closed surfaces, discs -/

/-- Property. The endomorphisms of the empty diagram are the classes of closed surfaces in
`ℝ³ × (0, 1)`: every one of them is the class of a link cobordism that is compact and lies
between the heights `0` and `1`, apart from both. -/
theorem exists_isCompact_carrier_of_n_eq_zero (D : DiagramCob) (hD : D.n = 0) (f : D ⟶ D) :
    ∃ S : LinkCobordism D.link D.link, f.hom = Quot.mk _ S ∧ IsCompact S.carrier ∧
      S.carrier ⊆ {p | 0 < p.2 ∧ p.2 < 1} := by
  obtain ⟨S, hS⟩ := exists_hom_eq_mk D D f
  have hempty : ∀ x : EuclideanSpace ℝ (Fin 3), x ∉ D.link.carrier := by
    intro x hx
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hx
    exact (hD ▸ i).elim0
  obtain ⟨ε, hε, hbot⟩ := S.bottom'
  obtain ⟨ε', hε', htop⟩ := S.top'
  have hsub : S.carrier ⊆ {p | 0 < p.2 ∧ p.2 < 1} := by
    rintro ⟨x, t⟩ hp
    refine ⟨?_, ?_⟩
    · by_contra ht
      exact hempty x (((hbot t (by simp only at ht; linarith)).1 x).1 hp)
    · by_contra ht
      exact hempty x (((htop t (by simp only at ht; linarith)).1 x).1 hp)
  refine ⟨S, hS, ?_, hsub⟩
  have hcar : S.carrier ∩ {p | 0 ≤ p.2 ∧ p.2 ≤ 1} = S.carrier :=
    Set.inter_eq_left.2 fun p hp => ⟨(hsub hp).1.le, (hsub hp).2.le⟩
  have h := S.isCompact'
  rwa [hcar] at h

/-- Example. The empty diagram has an endomorphism that is not its identity: the class of a
torus, a closed surface knotted or not in `ℝ³ × (0, 1)`. -/
theorem exists_ne_id_of_n_eq_zero : ∃ D : DiagramCob, D.n = 0 ∧ ∃ f : D ⟶ D, f ≠ 𝟙 D := by
  obtain ⟨E, hE⟩ := Diagram.exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
    (fun i => i.elim0) |>.2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨⟨0, unlink 0, E, hE, none, fun _ => Set.eq_empty_of_forall_notMem fun p hp => by
    obtain ⟨i, -⟩ := hp
    exact i.elim0⟩, rfl, InducedCategory.homMk (Quot.mk _ torusCobordism), fun h => ?_⟩
  refine LinkCob.mk_ne_mk_of_carrier_eq_empty ⟨0, unlink 0⟩ ⟨0, unlink 0⟩
    (S := LinkCobordism.cylinder (unlink 0)) (S' := torusCobordism) ?_ ?_
    (congrArg InducedCategory.Hom.hom h).symm
  · exact Set.eq_empty_of_forall_notMem fun p hp => notMem_carrier_of_fin_zero _ p.1 hp
  · exact ⟨_, (torusCobordism_surface ▸ torusMap_mem (0, 0) :
      torusMap (0, 0) ∈ torusCobordism.surface).1⟩

/-- Example. A disc is a morphism from the empty diagram to the round circle, the disc upside
down is a morphism back, and their composite, the class of a sphere, is not the identity of the
empty diagram. -/
theorem exists_hom_birth_death :
    ∃ D D' : DiagramCob, D.n = 0 ∧ D'.toLinkCob = ⟨1, unknot⟩ ∧
      ∃ (f : D ⟶ D') (g : D' ⟶ D), f ≫ g ≠ 𝟙 D := by
  obtain ⟨E, hE⟩ := Diagram.exists_isProjectionOf_iff (n := 0) (unlink 0) (fun i => i.elim0)
    (fun i => i.elim0) |>.2 ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨⟨0, unlink 0, E, hE, none, fun _ => Set.eq_empty_of_forall_notMem fun p hp => by
      obtain ⟨i, -⟩ := hp
      exact i.elim0⟩,
    ⟨1, unknot, Example.roundPlane, Example.roundPlane_isProjectionOf_unknot, none,
      fun _ => Example.roundPlane_crossings⟩, rfl, rfl,
    InducedCategory.homMk (Quot.mk _ capCobordism),
    InducedCategory.homMk (Quot.mk _ cupCobordism), fun h => ?_⟩
  refine LinkCob.mk_ne_mk_of_carrier_eq_empty ⟨0, unlink 0⟩ ⟨0, unlink 0⟩
    (S := LinkCobordism.cylinder (unlink 0)) (S' := capCobordism.stack cupCobordism) ?_ ?_
    (congrArg InducedCategory.Hom.hom h).symm
  · exact Set.eq_empty_of_forall_notMem fun p hp => notMem_carrier_of_fin_zero _ p.1 hp
  · obtain ⟨ε, hε, htop⟩ := capCobordism.top'
    have h1 : (unknot 0 0, (1 : ℝ)) ∈ capCobordism.carrier :=
      ((htop 1 (by linarith)).1 _).2 (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
    refine ⟨(unknot 0 0, 1 / 2), Or.inl ⟨le_rfl, ?_⟩⟩
    show (unknot 0 0, 2 * (1 / 2 : ℝ)) ∈ capCobordism.carrier
    rw [mul_one_div_cancel two_ne_zero]
    exact h1

/-! ### The star -/

/-- Property. The star plays no role in the morphisms: two based link diagrams with the same
link are isomorphic. -/
theorem nonempty_iso_of_toLinkCob_eq (D D' : DiagramCob) (h : D.toLinkCob = D'.toLinkCob) :
    Nonempty (D ≅ D') :=
  ⟨InducedCategory.isoMk (eqToIso h)⟩

/-- Example. The link may be raised above its diagram: for a based link diagram `D` and a height
`c`, the diagram of `D` with the same star, kept with the link of `D` moved up by `c`, is a based
link diagram, and it is isomorphic to `D`, by the class of the track of the translation. -/
theorem exists_iso_raise (D : DiagramCob) (c : ℝ) :
    ∃ D' : DiagramCob,
      D'.toLinkCob = ⟨D.n, D.link.translate (c • EuclideanSpace.single 2 1)⟩ ∧
      (⟨D'.n, D'.diagram⟩ : Σ n, PlaneDiagram n) = ⟨D.n, D.diagram⟩ ∧ Nonempty (D ≅ D') := by
  set e : EuclideanSpace ℝ (Fin 3) := c • EuclideanSpace.single 2 1 with he
  have hproj : ∀ x : EuclideanSpace ℝ (Fin 3), vertProj (x + e) = vertProj x := by
    intro x
    simp [vertProj, he]
  have hD : D.diagram.IsProjectionOf (D.link.translate e) := by
    refine ⟨fun i t => ?_, fun i j s t h hs => ?_⟩
    · rw [Link.translate_apply, hproj]
      exact D.isProjectionOf.1 i t
    · rw [D.isProjectionOf.2 i j s t h hs, Link.translate_apply, Link.translate_apply]
      simp
  obtain ⟨f, -⟩ := LinkCob.exists_iso_translate D.toLinkCob e
  exact ⟨⟨D.n, D.link.translate e, D.diagram, hD, D.star, D.crossings_eq_empty⟩, rfl, rfl,
    ⟨InducedCategory.isoMk f⟩⟩

end DiagramCob

end Knot
