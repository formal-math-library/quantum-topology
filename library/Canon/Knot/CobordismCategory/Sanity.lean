import Canon.Knot.CobordismCategory
import Canon.Knot.Cobordism.Sanity
import Canon.Knot.Standard
import Canon.Lemmas.Knot.Cobordism.Examples
import Canon.Lemmas.Knot.Cobordism.Cup
import Canon.Lemmas.Knot.Cobordism.SaddleCobordism
import Canon.Lemmas.Knot.Cobordism.Trace
import Canon.Lemmas.Knot.Cobordism.Relabel
import Canon.Lemmas.Knot.Cobordism.TranslationTrack
import Canon.Lemmas.Knot.Cobordism.PathTrack
import Canon.Lemmas.Knot.Cobordism.LinkedTorus

/-!
# Tests for the category of link cobordisms

* Identities and composites of `Knot.LinkCob` are computed on representatives, and two
  cobordisms give the same morphism exactly when they are isotopic.
* A morphism remembers the surface of its representatives up to homeomorphism; the empty link
  is an object, and its endomorphisms given by the empty cobordism, which is its identity, and
  by a torus are different.
* The two ends of a morphism may have different numbers of components: a disc is a morphism
  from the empty link to the unknot, the disc upside down is a morphism back, their composite
  is not the identity of the empty link, and a saddle is a morphism from a knot to a link with
  two components.
* Time reversal is an involution of the category that fixes the objects and the identities and
  reverses the composition.
* The parametrization of the objects is harmless: two links with the same points and the same
  velocities, for instance a link and the same link with its components renumbered, are
  isomorphic by the class of the cylinder.
* The track of an isotopy is an isomorphism: the surface swept out by a family of links that
  does not move is the identity, and the surface swept out by a link that is translated is an
  isomorphism from the link to its translate, whose inverse is the same surface seen backwards
  in time.
* Tracks of arbitrary isotopies send a constant isotopy to the identity and one isotopy after
  another to the composite, depend only on the homotopy class of the isotopy relative to its
  ends, and are isomorphisms; so isotopic links, with or without numbered components, are
  isomorphic objects.
* A morphism remembers how its surface is embedded: a cylinder with a torus that links it and
  the same cylinder with the torus far away have homeomorphic surfaces and are different
  morphisms.
-/

namespace Knot

namespace LinkCob

open scoped Manifold ContDiff
open CategoryTheory

/-- Value. The identity of a link is the class of its product cobordism. -/
theorem id_eq_mk_cylinder (X : LinkCob) : 𝟙 X = homMk (LinkCobordism.cylinder X.2) :=
  rfl

/-- Value. The identity of a link is represented by a cobordism whose surface is the product of
the link with the unit interval. -/
theorem exists_mk_eq_id (X : LinkCob) :
    ∃ S : LinkCobordism X.2 X.2, S.surface = X.2.carrier ×ˢ Set.Icc (0 : ℝ) 1 ∧
      (homMk S : X ⟶ X) = 𝟙 X :=
  ⟨LinkCobordism.cylinder X.2, Set.ext fun _ => Iff.rfl, rfl⟩

/-- Value. The composite of two classes is the class of the stack of their representatives. -/
theorem comp_eq_mk_stack (X Y Z : LinkCob) (S : LinkCobordism X.2 Y.2)
    (S' : LinkCobordism Y.2 Z.2) (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f = homMk S)
    (hg : g = homMk S') : f ≫ g = homMk (S.stack S') := by
  rw [hf, hg]
  rfl

/-- Value. A composite is represented by a cobordism that is the first representative, with all
heights halved, below the height `1 / 2`, and the second one, moved to the heights from `1 / 2`
to `1`, above it. -/
theorem exists_comp_eq_mk (X Y Z : LinkCob) (S : LinkCobordism X.2 Y.2)
    (S' : LinkCobordism Y.2 Z.2) (f : X ⟶ Y) (g : Y ⟶ Z) (hf : f = homMk S)
    (hg : g = homMk S') :
    ∃ T : LinkCobordism X.2 Z.2,
      (∀ x t, t ≤ 1 / 2 → ((x, t) ∈ T.carrier ↔ (x, 2 * t) ∈ S.carrier)) ∧
      (∀ x t, 1 / 2 ≤ t → ((x, t) ∈ T.carrier ↔ (x, 2 * t - 1) ∈ S'.carrier)) ∧
      f ≫ g = homMk T := by
  refine ⟨S.stack S', fun x t ht => ?_, fun x t ht => ?_, by rw [hf, hg]; rfl⟩
  · exact ((LinkCobordism.stack_isPieceOn_left S S') t ht x).1.trans (by rw [add_zero])
  · exact ((LinkCobordism.stack_isPieceOn_right S S') t ht x).1.trans (by rw [← sub_eq_add_neg])

/-- Property. Isotopic link cobordisms are the same morphism. -/
theorem mk_eq_mk_of_isotopic (X Y : LinkCob) {S S' : LinkCobordism X.2 Y.2}
    (h : S.IsotopicB S') : (homMk S : X ⟶ Y) = homMk S' :=
  Quot.sound h

/-- Property. The morphisms are the isotopy classes of link cobordisms: two link cobordisms are
the same morphism exactly when they are isotopic. -/
theorem mk_eq_mk_iff (X Y : LinkCob) {S S' : LinkCobordism X.2 Y.2} :
    (homMk S : X ⟶ Y) = homMk S' ↔ S.IsotopicB S' :=
  LinkCobordism.isotopic_equivalence.quot_mk_eq_iff S S'

/-- Property. Every morphism is the class of a link cobordism. -/
theorem exists_eq_mk (X Y : LinkCob) (f : X ⟶ Y) :
    ∃ S : LinkCobordism X.2 Y.2, f = homMk S :=
  let ⟨S, hS⟩ := Quot.exists_rep f
  ⟨S, hS.symm⟩

/-- Example. The identity of a link with at least one component is also the class of a
cobordism that is not its product cobordism: the product pushed sideways in the middle. -/
theorem exists_mk_eq_id_carrier_ne (X : LinkCob) (hX : 0 < X.1) :
    ∃ S : LinkCobordism X.2 X.2, S.carrier ≠ {p | p.1 ∈ X.2.carrier} ∧
      (homMk S : X ⟶ X) = 𝟙 X := by
  obtain ⟨n, L⟩ := X
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hX; omega⟩
  have he : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h
    simp at this
  exact ⟨shearedCylinder L _, fun h => shearedCylinder_carrier_ne L he h.symm,
    (Quot.sound (isotopic_cylinder_shearedCylinder L _)).symm⟩

/-- Property. The morphisms of a cobordism without points and of a cobordism with a point are
different. -/
theorem mk_ne_mk_of_carrier_eq_empty (X Y : LinkCob) {S S' : LinkCobordism X.2 Y.2}
    (h : S.carrier = ∅) (h' : S'.carrier.Nonempty) : (homMk S : X ⟶ Y) ≠ homMk S' := by
  intro heq
  have hgen := Quot.eqvGen_exact heq
  have key : ∀ T T' : LinkCobordism X.2 Y.2, Relation.EqvGen LinkCobordism.IsotopicB T T' →
      (T.carrier = ∅ ↔ T'.carrier = ∅) := by
    intro T T' hTT
    induction hTT with
    | rel a b hab =>
      obtain ⟨ψ, -, -, -, him, -⟩ := hab
      rw [← him, Set.image_eq_empty]
    | refl a => exact Iff.rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2
  exact h'.ne_empty ((key S S' hgen).1 h)

/-- Non-example. Not all morphisms between two given links are equal: the empty link has two
different endomorphisms, the classes of the empty cobordism and of a torus. -/
theorem exists_ne : ∃ (X : LinkCob) (f g : X ⟶ X), f ≠ g :=
  ⟨⟨0, unlink 0⟩, homMk emptyCobordism, homMk torusCobordism,
    mk_ne_mk_of_carrier_eq_empty _ _ rfl torusCarrier_nonempty⟩

/-- Property. A morphism remembers the surface of its representatives up to homeomorphism: two
link cobordisms that are the same morphism have homeomorphic surfaces.  So the Euler
characteristic of the surface is a function of the morphism. -/
theorem nonempty_homeomorph_surface_of_mk_eq (X Y : LinkCob) {S S' : LinkCobordism X.2 Y.2}
    (h : (homMk S : X ⟶ Y) = homMk S') : Nonempty (S.surface ≃ₜ S'.surface) := by
  obtain ⟨ψ, -, -, hfix, him, -⟩ := (mk_eq_mk_iff X Y).1 h
  have hslab : ∀ p : EuclideanSpace ℝ (Fin 3) × ℝ,
      (0 ≤ (ψ 1 p).2 ∧ (ψ 1 p).2 ≤ 1) ↔ (0 ≤ p.2 ∧ p.2 ≤ 1) := by
    intro p
    constructor
    · intro hq
      by_contra hp
      have hp' : p.2 ≤ 0 ∨ 1 ≤ p.2 := by
        rcases not_and_or.1 hp with h0 | h1
        · exact Or.inl (not_le.1 h0).le
        · exact Or.inr (not_le.1 h1).le
      rw [hfix 1 p hp'] at hq
      exact hp hq
    · intro hp
      by_contra hq
      have hq' : (ψ 1 p).2 ≤ 0 ∨ 1 ≤ (ψ 1 p).2 := by
        rcases not_and_or.1 hq with h0 | h1
        · exact Or.inl (not_le.1 h0).le
        · exact Or.inr (not_le.1 h1).le
      have h3 : ψ 1 p = p := (ψ 1).injective (hfix 1 (ψ 1 p) hq')
      rw [h3] at hq
      exact hq hp
  have him' : (ψ 1).toHomeomorph '' S.surface = S'.surface := by
    ext q
    constructor
    · rintro ⟨p, ⟨hp, hp2⟩, rfl⟩
      exact ⟨him ▸ Set.mem_image_of_mem _ hp, (hslab p).2 hp2⟩
    · rintro ⟨hq, hq2⟩
      rw [← him] at hq
      obtain ⟨p, hp, rfl⟩ := hq
      exact ⟨p, ⟨hp, (hslab p).1 hq2⟩, rfl⟩
  exact ⟨((ψ 1).toHomeomorph.image S.surface).trans (Homeomorph.setCongr him')⟩

/-- Example. The empty link is an object, and it has an endomorphism that is not its identity:
the identity of the empty link is the class of the cobordism without points, and the class of a
torus is another endomorphism. -/
theorem exists_ne_id_of_zero : ∃ X : LinkCob, X.1 = 0 ∧ ∃ f : X ⟶ X, f ≠ 𝟙 X := by
  refine ⟨⟨0, unlink 0⟩, rfl, homMk torusCobordism, fun h => ?_⟩
  refine mk_ne_mk_of_carrier_eq_empty ⟨0, unlink 0⟩ ⟨0, unlink 0⟩
    (S := LinkCobordism.cylinder (unlink 0)) (S' := torusCobordism) ?_ ?_ h.symm
  · exact Set.eq_empty_of_forall_notMem fun p hp => notMem_carrier_of_fin_zero _ p.1 hp
  · exact ⟨_, (torusCobordism_surface ▸ torusMap_mem (0, 0) :
      torusMap (0, 0) ∈ torusCobordism.surface).1⟩

/-- Example. The two ends of a morphism may have different numbers of components.  A disc is a
morphism from the empty link to the unknot, the disc upside down is a morphism from the unknot
to the empty link, and their composite, the class of a sphere, is not the identity of the empty
link. -/
theorem exists_hom_birth_death :
    ∃ X Y : LinkCob, X = ⟨0, unlink 0⟩ ∧ Y = ⟨1, unknot⟩ ∧
      ∃ (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g ≠ 𝟙 X := by
  refine ⟨⟨0, unlink 0⟩, ⟨1, unknot⟩, rfl, rfl, homMk capCobordism, homMk cupCobordism,
    fun h => ?_⟩
  refine mk_ne_mk_of_carrier_eq_empty ⟨0, unlink 0⟩ ⟨0, unlink 0⟩
    (S := LinkCobordism.cylinder (unlink 0)) (S' := capCobordism.stack cupCobordism) ?_ ?_ h.symm
  · exact Set.eq_empty_of_forall_notMem fun p hp => notMem_carrier_of_fin_zero _ p.1 hp
  · obtain ⟨ε, hε, htop⟩ := capCobordism.top'
    have h1 : (unknot 0 0, (1 : ℝ)) ∈ capCobordism.carrier :=
      ((htop 1 (by linarith)).1 _).2 (Set.mem_iUnion.2 ⟨0, 0, rfl⟩)
    refine ⟨(unknot 0 0, 1 / 2), Or.inl ⟨le_rfl, ?_⟩⟩
    show (unknot 0 0, 2 * (1 / 2 : ℝ)) ∈ capCobordism.carrier
    rw [mul_one_div_cancel two_ne_zero]
    exact h1

/-- Example. A saddle is a morphism from a knot to a link with two components. -/
theorem exists_hom_saddle :
    ∃ X Y : LinkCob, X = ⟨1, saddleBottom⟩ ∧ Y = ⟨2, saddleTop⟩ ∧ Nonempty (X ⟶ Y) :=
  ⟨⟨1, saddleBottom⟩, ⟨2, saddleTop⟩, rfl, rfl, ⟨homMk saddleCobordism⟩⟩

/-- Property. Time reversal is an involution of the category of link cobordisms: sending the
class of every cobordism to the class of the same surface seen backwards in time,
`Knot.LinkCobordism.reverse`, is well defined on morphisms, fixes the identities, reverses the
order of composition, and gives the morphism back when it is applied twice. -/
theorem exists_reverse :
    ∃ R : ∀ X Y : LinkCob, (X ⟶ Y) → (Y ⟶ X),
      (∀ (X Y : LinkCob) (S : LinkCobordism X.2 Y.2),
        R X Y (homMk S) = homMk S.reverse) ∧
      (∀ X : LinkCob, R X X (𝟙 X) = 𝟙 X) ∧
      (∀ (X Y Z : LinkCob) (f : X ⟶ Y) (g : Y ⟶ Z), R X Z (f ≫ g) = R Y Z g ≫ R X Y f) ∧
      ∀ (X Y : LinkCob) (f : X ⟶ Y), R Y X (R X Y f) = f := by
  refine ⟨fun X Y => Quot.map LinkCobordism.reverse fun _ _ h => h.reverse, fun _ _ _ => rfl,
    fun X => congrArg (Quot.mk _) (LinkCobordism.reverse_cylinder X.2), ?_, ?_⟩
  · rintro X Y Z ⟨S⟩ ⟨S'⟩
    exact Quot.sound (LinkCobordism.isotopic_reverse_stack S S')
  · rintro X Y ⟨S⟩
    exact congrArg (Quot.mk _) (LinkCobordism.reverse_reverse S)

/-- Property. The parametrization of an object is harmless: two links with the same points and
the same velocity at each of them are isomorphic objects, by the class of a cobordism whose
points are those of the cylinder over the link. -/
theorem exists_iso_of_carrier_eq (X Y : LinkCob) (hc : X.2.carrier = Y.2.carrier)
    (hv : ∀ x, X.2.velocityAt x = Y.2.velocityAt x) :
    ∃ (e : X ≅ Y) (S : LinkCobordism X.2 Y.2),
      S.carrier = {p | p.1 ∈ X.2.carrier} ∧ e.hom = homMk S :=
  ⟨⟨homMk (LinkCobordism.cylinderTo X.2 Y.2 hc hv),
      homMk (LinkCobordism.cylinderTo Y.2 X.2 hc.symm fun x => (hv x).symm),
      congrArg (Quot.mk _) (LinkCobordism.stack_cylinderTo X.2 Y.2 hc hv),
      congrArg (Quot.mk _) (LinkCobordism.stack_cylinderTo Y.2 X.2 hc.symm _)⟩, _, rfl, rfl⟩

/-- Property. The numbering of the components is harmless: a link and the same link with its
components renumbered are isomorphic objects. -/
theorem nonempty_iso_reindex (X : LinkCob) (σ : Equiv.Perm (Fin X.1)) :
    Nonempty (X ≅ (⟨X.1, X.2.reindex σ⟩ : LinkCob)) :=
  let ⟨e, _⟩ := exists_iso_of_carrier_eq X ⟨X.1, X.2.reindex σ⟩
    (Link.carrier_reindex X.2 σ).symm fun x => (Link.velocityAt_reindex X.2 σ x).symm
  ⟨e⟩

/-- Value. The surface swept out by a family of links that does not move,
`Knot.LinkCobordism.ofFamily` of a constant family, is the identity. -/
theorem mk_ofFamily_const (X : LinkCob)
    (hΦ : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => X.2 i p.2) :
    (homMk (LinkCobordism.ofFamily (fun _ => X.2) hΦ one_pos (fun _ _ => rfl)
      fun _ _ => rfl) : X ⟶ X) = 𝟙 X :=
  rfl

/-- Example. The track of a translation is an isomorphism.  For a link `L` and a vector `e`,
the surface whose level at every time `t` is the translate of `L` by `θ t • e`, for a function
`θ` with `θ 0 = 0` and `θ 1 = 1`, is a link cobordism from `L` to its translate by `e`; its
class is an isomorphism, and the inverse is the class of the same surface seen backwards in
time. -/
theorem exists_iso_translate (X : LinkCob) (e : EuclideanSpace ℝ (Fin 3)) :
    ∃ (f : X ≅ (⟨X.1, X.2.translate e⟩ : LinkCob)) (S : LinkCobordism X.2 (X.2.translate e))
      (θ : ℝ → ℝ), θ 0 = 0 ∧ θ 1 = 1 ∧
        (∀ x t, (x, t) ∈ S.carrier ↔ x ∈ (X.2.translate (θ t • e)).carrier) ∧
        f.hom = homMk S ∧ f.inv = homMk S.reverse :=
  ⟨⟨homMk (LinkCobordism.translationTrack X.2 e),
      homMk (LinkCobordism.translationTrack X.2 e).reverse,
      (Quot.sound (LinkCobordism.isotopic_cylinder_translationTrack_stack_reverse X.2 e)).symm,
      (Quot.sound (LinkCobordism.isotopic_cylinder_reverse_stack_translationTrack X.2 e)).symm⟩,
    _, LinkCobordism.trackProfile, LinkCobordism.trackProfile_of_le (by norm_num),
    LinkCobordism.trackProfile_of_ge (by norm_num), fun _ _ => Iff.rfl, rfl, rfl⟩

/-- Value. The track of a link that does not move, `Knot.LinkCobordism.track` of a constant
isotopy, is the identity. -/
theorem mk_track_const (X : LinkCob) :
    (homMk (LinkCobordism.track (fun _ => X.2) (isIsotopyPath_const X.2)) : X ⟶ X) = 𝟙 X :=
  congrArg (Quot.mk _) (LinkCobordism.track_const X.2 _)

/-- Property. Tracks are compatible with composition: the track of an isotopy followed by a
second one is the composite of the two tracks, the first isotopy first. -/
theorem mk_track_comp (X : LinkCob)
    {L M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    {Φ Ψ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    (h : IsIsotopyPath X.2 L Φ) (h' : IsIsotopyPath L M Ψ)
    (f : X ⟶ (⟨X.1, L⟩ : LinkCob)) (g : Quiver.Hom (V := LinkCob) ⟨X.1, L⟩ ⟨X.1, M⟩)
    (hf : f = homMk (X := X) (Y := ⟨X.1, L⟩) (LinkCobordism.track Φ h))
    (hg : g = homMk (X := ⟨X.1, L⟩) (Y := ⟨X.1, M⟩) (LinkCobordism.track Ψ h')) :
    f ≫ g = homMk (X := X) (Y := ⟨X.1, M⟩)
      (LinkCobordism.track (IsotopyPath.comp Φ Ψ) (h.comp h')) := by
  rw [hf, hg]
  exact congrArg (Quot.mk _) (LinkCobordism.stack_track h h')

/-- Property. The track depends only on the isotopy class of the isotopy: two members of a
smooth family of isotopies between the same two links, which does not move the ends, have tracks
that are the same morphism.  With the two properties above, tracks form a functor from links and
classes of isotopies to link cobordisms. -/
theorem mk_track_eq_of_homotopic (X : LinkCob)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    {H : ℝ → ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    (hH : ∀ i, ContDiff ℝ ∞ fun q : (ℝ × ℝ) × ℝ => H q.1.1 q.1.2 i q.2) {ε : ℝ} (hε : 0 < ε)
    (hend : ∀ r r' t, t < ε ∨ 1 - ε < t → H r t = H r' t) (a b : ℝ)
    (ha : IsIsotopyPath X.2 L (H a)) (hb : IsIsotopyPath X.2 L (H b)) :
    homMk (X := X) (Y := ⟨X.1, L⟩) (LinkCobordism.track (H a) ha) =
      homMk (X := X) (Y := ⟨X.1, L⟩) (LinkCobordism.track (H b) hb) :=
  Quot.sound (LinkCobordism.isotopic_track_of_homotopic hH hε hend a b ha hb)

/-- Property. The track of every isotopy is an isomorphism, and the inverse is the same track
seen backwards in time. -/
theorem exists_iso_track (X : LinkCob)
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1}
    (h : IsIsotopyPath X.2 L Φ) :
    ∃ e : X ≅ (⟨X.1, L⟩ : LinkCob),
      e.hom = homMk (X := X) (Y := ⟨X.1, L⟩) (LinkCobordism.track Φ h) ∧
      e.inv = homMk (X := ⟨X.1, L⟩) (Y := X) (LinkCobordism.track Φ h).reverse := by
  refine ⟨⟨homMk (X := X) (Y := ⟨X.1, L⟩) (LinkCobordism.track Φ h),
    homMk (X := ⟨X.1, L⟩) (Y := X) (LinkCobordism.track Φ h).reverse, ?_, ?_⟩, rfl, rfl⟩
  · rw [← LinkCobordism.track_back]
    exact (Quot.sound (LinkCobordism.isotopic_cylinder_track_stack_back h)).symm
  · rw [← LinkCobordism.track_back]
    have := LinkCobordism.isotopic_cylinder_track_stack_back h.back
    simp only [IsotopyPath.back_back] at this
    exact (Quot.sound this).symm

/-- Property. Isotopic links are isomorphic objects, also when the numbering of the components
is forgotten. -/
theorem nonempty_iso_of_equivalent (X : LinkCob)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) X.1)
    (h : X.2.Equivalent L) : Nonempty (X ≅ (⟨X.1, L⟩ : LinkCob)) := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨e⟩ := nonempty_iso_reindex X σ
  obtain ⟨Φ, hΦ⟩ := hσ.exists_isIsotopyPath
  obtain ⟨f, -⟩ := exists_iso_track ⟨X.1, X.2.reindex σ⟩ hΦ
  exact ⟨e ≪≫ f⟩

/-- Non-example. Morphisms are embedded surfaces up to isotopy, no less: a knot has two
endomorphisms given by homeomorphic surfaces that agree near both ends, the cylinder with a
torus linking it and the cylinder with the torus far away, and they are different. -/
theorem linkedTorus_ne
    (f g : Quiver.Hom (V := LinkCob) ⟨1, LinkedTorus.circle⟩ ⟨1, LinkedTorus.circle⟩)
    (hf : f = homMk LinkedTorus.near) (hg : g = homMk LinkedTorus.far) :
    Nonempty (LinkedTorus.near.surface ≃ₜ LinkedTorus.far.surface) ∧ f ≠ g := by
  rw [hf, hg]
  exact ⟨LinkedTorus.nonempty_homeomorph_surface,
    fun h => LinkedTorus.not_isotopicB ((mk_eq_mk_iff _ _).1 h)⟩

end LinkCob

end Knot
