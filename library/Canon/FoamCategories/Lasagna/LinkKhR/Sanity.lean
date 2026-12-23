/-
Tests for the homology of links and the maps of cobordisms.
-/
import Canon.FoamCategories.Lasagna.LinkKhR
import Canon.FoamCategories.Lasagna.LinkHomology.Sanity
import Canon.FoamCategories.Lasagna.MovieMap.Sanity
import Canon.Lemmas.FurtherTheory.FoamHomology.EmptyDiagram
import Canon.Lemmas.FloerLinks.Core.PictureAlgebra
import Canon.Lemmas.FloerLinks.MovieDegree.Movie
import Canon.Lemmas.FoamCategories.Lasagna.DrawnExamples
import Canon.Lemmas.FoamCategories.Lasagna.EmptyMovie
import Canon.Lemmas.FoamCategories.Lasagna.EulerCharacteristic
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent
import Canon.Lemmas.FoamCategories.Lasagna.PictureEvents
import Canon.Lemmas.FoamCategories.Lasagna.SphereEvent
import Canon.Lemmas.Knot.CarrierComponents
import Canon.Lemmas.Knot.Cobordism.Symm
import Canon.Models.FurtherTheory.FoamHomology.FramedWrithe

/-!
# Tests for the homology of links

* The framed grading of the source is given back: a framed link has blackboard diagrams, all of one
  writhe `w`, and at each of them the classes of bidegree `(i, j + (N - 1) w)` have as values the
  classes of cycles of foams of framed bidegree `(i, j)`.
* With the blackboard framing of a picture of writhe `w` the homology is the same with the part
  `(i, j)` in place of `(i, j + (N - 1) w)`; granted functoriality, evaluation at a blackboard diagram
  of a framed link carries the classes of each bidegree onto those of cycles of foams of it.
* The parts of the round unknot with a framing `w` are those in `(0, (1 - N) (w + 1) + 2 i)`, `i < N`.
* The round unknot has a picture; where it is read bijectively at it, as functoriality says,
  its graded pieces lie in the `N` bidegrees `(0, 1 - N + 2 i)` and are none of them zero.
* A family that tells two pictures with isotopic tracks apart is no class of the link.
* Every picture of the empty link is without components and has an empty track, and the homology
  of the empty link is that of the empty diagram by evaluation at any picture, free of rank one.
* The identity is the one map of the product cobordism of any link.
* A round sphere over the empty link has no map but zero for `N ≥ 2`, so the identity is none.
* The pictures of the oval include the figure eight made by a kink: the values of a class at both
  correspond, in one bidegree, though the writhes differ.
* Any map of the birth of a circle moves the bidegree by `(0, 1 - N)`, any map of a kink by nothing.
* Where evaluation at the target by itself is injective, any map of a cobordism that has a movie
  carries the part `(i, j)` into the part `(i, j + (1 - N) χ)`, with `χ` the Euler characteristic of
  the cobordism.
* Where one picture is read bijectively over `ℚ`, the graded Euler characteristic of the homology is
  the invariant of Murakami, Ohtsuki and Yamada.
* A picture reads a link as the map of its track does, and maps respect stacking where movies
  present the cobordisms.
* The classes of a bidegree are those with all values in it; two bidegrees share only zero and all
  of them span the homology.
-/

namespace FoamCat.LinkKhRSanity

open GlFoam GlFoam.Witness Knot FurtherTheory.FoamHomology
open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ} {k : Type} [CommRing k]

/-- The round unknot has a picture. -/
theorem nonempty_picture_unknot : Nonempty (LinkPicture DrawnExamples.circle.link) :=
  (exists_linkPicture DrawnExamples.circle).nonempty

/-- The identity is the map of the product cobordism, and it is the only one. -/
theorem isKhRMap_cylinder_iff (g : LinkKhR N k L →ₗ[k] LinkKhR N k L) :
    IsKhRMap N k (LinkCobordism.cylinder L) g ↔ g = LinearMap.id := by
  refine ⟨fun h => LinearMap.ext fun x => LinkKhR.ext_eval fun P => ?_,
    fun h => h ▸ isKhRMap_cylinder N k⟩
  exact (h x P P (LinkCobordism.cylinder P.target.link) LinearMap.id
    (isMovieMap_cylinder k P.target)
    (isotopicB_trans (LinkCobordism.isotopic_stack_cylinder P.track).symm
      (LinkCobordism.isotopic_cylinder_stack P.track))).symm

/-- The product over the empty link with its orientation data changed, where there are no points. -/
noncomputable def emptyTrack :
    LinkCobordism DrawnExamples.empty.link DrawnExamples.empty.link where
  carrier := (LinkCobordism.cylinder DrawnExamples.empty.link).carrier
  coframe _ := 0
  exists_chart' p hp := by
    obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
    exact i.elim0
  isCompact' := (LinkCobordism.cylinder DrawnExamples.empty.link).isCompact'
  bottom' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i => i.elim0⟩⟩
  top' := ⟨1, one_pos, fun _ _ => ⟨fun _ => Iff.rfl, fun i => i.elim0⟩⟩

/-- The picture of the empty link by itself. -/
noncomputable def emptyPicture : LinkPicture DrawnExamples.empty.link :=
  ⟨DrawnExamples.empty, LinkCobordism.cylinder _, DrawnExamples.empty.link,
    DrawnExamples.empty.link, Link.Isotopy.refl _, ⟨Equiv.refl _, fun _ _ => rfl⟩,
    fun _ _ => Iff.rfl⟩

/-- The same with the other orientation data. -/
noncomputable def emptyPicture' : LinkPicture DrawnExamples.empty.link :=
  ⟨DrawnExamples.empty, emptyTrack, DrawnExamples.empty.link, DrawnExamples.empty.link,
    Link.Isotopy.refl _, ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

theorem emptyPicture_ne : emptyPicture ≠ emptyPicture' := by
  intro h
  have h1 : HEq emptyPicture.track emptyPicture'.track := by rw [h]
  have h2 := congrArg (fun S : LinkCobordism DrawnExamples.empty.link DrawnExamples.empty.link =>
    (S.coframe (0, 0)).2 (0, 1)) (eq_of_heq h1)
  change (collarCoframe _).2 (0, 1) = (0 : ℝ) at h2
  simp [collarCoframe] at h2

/-- A class at a drawn link without points that is that of the empty diagram, bidegree by
bidegree. -/
theorem exists_partClass (X : DrawnLink) (h : X.link.carrier = ∅) {p : ℤ × ℤ}
    (v : (emptyDiagram.specialHomology N ℤ k p.1 p.2 : Type)) :
    ∃ w : (X.diagram.specialHomology N ℤ k p.1 p.2 : Type), HEq w v := by
  rw [(EmptyMovie.facts_of_carrier_eq_empty X h).2]
  exact ⟨v, HEq.rfl⟩

/-- The same class of two equal diagrams. -/
theorem lof_heq {D D' : DrawnDiagram} (e : D = D') {p : ℤ × ℤ}
    {a : (D.specialHomology N ℤ k p.1 p.2 : Type)} {b : (D'.specialHomology N ℤ k p.1 p.2 : Type)}
    (h : HEq a b) :
    HEq (KhR.of N k D p.1 p.2 a) (KhR.of N k D' p.1 p.2 b) := by
  subst e
  rw [eq_of_heq h]

/-- A family that is not zero at one of these pictures and zero at all others is no class of the
empty link: not every family is compatible. -/
theorem exists_not_mem : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    ∃ x, x ∉ LinkKhR.family N k DrawnExamples.empty.link (0, 0) := by
  classical
  intro N k _ _
  obtain ⟨v, hv⟩ : ∃ v : (emptyDiagram.specialHomology N ℤ k 0 0 : Type), v ≠ 0 := by
    obtain ⟨e⟩ := LinkHomologyTest.nonempty_part_equiv N k emptyDiagram (0, 0)
    obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
    exact ⟨e a - e b, sub_ne_zero.2 fun h => hab (e.injective h)⟩
  let M := fun P : LinkPicture DrawnExamples.empty.link =>
    (P.target.diagram.specialHomology N ℤ k 0 0 : Type)
  refine ⟨Pi.single (M := M) emptyPicture v, fun hmem => hv ?_⟩
  have key : (emptyPicture.track.stack (LinkCobordism.cylinder DrawnExamples.empty.link)).IsotopicB
      emptyPicture'.track := by
    have hnone : ∀ p, p ∉ (LinkCobordism.cylinder DrawnExamples.empty.link).carrier :=
      fun p hp => by
        obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
        exact i.elim0
    refine EmptyMovie.isotopicB_of_empty (Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_)
      (Set.eq_empty_iff_forall_notMem.2 hnone)
    rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩ <;> exact hnone _ hp
  have h := hmem emptyPicture emptyPicture' _ _
    (isMovieMap_cylinder k DrawnExamples.empty) key
  have h1 : Pi.single (M := M) emptyPicture v emptyPicture = v := Pi.single_eq_same _ _
  have h2 : Pi.single (M := M) emptyPicture v emptyPicture' = 0 :=
    Pi.single_eq_of_ne emptyPicture_ne.symm _
  change KhR.of N k emptyDiagram 0 0 (Pi.single (M := M) emptyPicture v emptyPicture) =
    KhR.of N k emptyDiagram 0 0 (Pi.single (M := M) emptyPicture v emptyPicture') at h
  rw [h1, h2] at h
  exact KhR.of_injective 0 0 h

/-- Two bidegrees share only zero. -/
theorem part_disjoint (x : LinkKhR N k L) {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hp : x ∈ LinkKhR.part L p) (hq : x ∈ LinkKhR.part L q) : x = 0 := by
  classical
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  have h0 : a = 0 := by
    refine Eq.trans ?_ ((congrArg (DirectSum.component k (ℤ × ℤ)
      (fun r => ↥(LinkKhR.family N k L r)) p) (ha.trans hb.symm)).trans ?_)
    · exact (DirectSum.component.lof_self k (M := fun r => ↥(LinkKhR.family N k L r)) p a).symm
    · exact (DirectSum.component.of k (M := fun r => ↥(LinkKhR.family N k L r)) p q b).trans
        (dif_neg hpq.symm)
  rw [← ha, h0]
  exact map_zero _

/-- A class of one bidegree has its value at every picture in that bidegree. -/
theorem eval_mem_part {x : LinkKhR N k L} {p : ℤ × ℤ} (hx : x ∈ LinkKhR.part L p)
    (P : LinkPicture L) : LinkKhR.eval P x ∈ KhR.part N k P.target.diagram p := by
  obtain ⟨a, rfl⟩ := hx
  exact ⟨a.1 P, (LinkKhR.eval_lof a P).symm⟩

/-- Conversely a class whose values all have the bidegree `p` has it. -/
theorem mem_part_iff (x : LinkKhR N k L) (p : ℤ × ℤ) :
    x ∈ LinkKhR.part L p ↔ ∀ P, LinkKhR.eval P x ∈ KhR.part N k P.target.diagram p := by
  classical
  refine ⟨fun hx P => eval_mem_part hx P, fun h => ⟨DirectSum.component k (ℤ × ℤ)
    (fun r => ↥(LinkKhR.family N k L r)) p x, LinkKhR.ext_eval fun P => ?_⟩⟩
  obtain ⟨c, hc⟩ := h P
  rw [← hc]
  refine (LinkKhR.eval_lof _ P).trans (congrArg _ ?_)
  show (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x).1 P = c
  rw [← LinkKhR.component_eval, ← hc, KhR.proj_of_self]

/-- The bidegrees span the homology. -/
theorem iSup_part : ⨆ p, LinkKhR.part (N := N) (k := k) L p = ⊤ := by
  classical
  refine eq_top_iff.2 fun x _ => ?_
  induction x using LinkKhR.induction_on with
  | zero => exact zero_mem _
  | lof p v => exact Submodule.mem_iSup_of_mem p ⟨v, rfl⟩
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- The drawn link of a picture has as many components as the link. -/
theorem picture_numComponents (P : LinkPicture L) : P.target.numComponents = n := by
  obtain ⟨L₀, L₁, φ, -, hφ⟩ := P.isTrack
  obtain ⟨ε, hε, htop⟩ := P.track.top'
  have e : P.target.link.carrier = (φ.toFun 1).carrier := Set.ext fun x =>
    ((htop 1 (by linarith)).1 x).symm.trans (hφ 1 x)
  rw [← Link.card_connectedComponents_carrier P.target.link, e,
    Link.card_connectedComponents_carrier]

/-- Every picture of the empty link is a drawn link without components. -/
theorem picture_empty (P : LinkPicture DrawnExamples.empty.link) :
    P.target.numComponents = 0 := by
  obtain ⟨L₀, L₁, φ, hφ⟩ := P.isTrack
  exact (EmptyMovie.facts_of_carrier_eq_empty P.target (EmptyMovie.track_eq_empty hφ).2).1

/-- The track in a picture of the empty link has no points. -/
theorem picture_track_empty (P : LinkPicture DrawnExamples.empty.link) :
    P.track.carrier = ∅ := by
  obtain ⟨L₀, L₁, φ, hφ⟩ := P.isTrack
  exact (EmptyMovie.track_eq_empty hφ).1

/-- **The homology of the empty link.**  Evaluation at any picture is bijective. -/
theorem eval_bijective_empty : ∀ (N : ℕ) (k : Type) [CommRing k]
    (P : LinkPicture DrawnExamples.empty.link),
    Function.Bijective (LinkKhR.eval (N := N) (k := k) P) := by
  intro N k _ P
  have hcar : ∀ Q : LinkPicture DrawnExamples.empty.link,
      Q.track.carrier = ∅ ∧ Q.target.link.carrier = ∅ := fun Q => by
    obtain ⟨L₀, L₁, φ, hφ⟩ := Q.isTrack
    exact EmptyMovie.track_eq_empty hφ
  have hempty : DrawnExamples.empty.link.carrier = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun p hp => by
      obtain ⟨i, -⟩ := Set.mem_iUnion.1 hp
      exact i.elim0
  constructor
  · intro x y hxy
    refine LinkKhR.ext_eval fun Q => ?_
    obtain ⟨S, f, hS, hf⟩ := EmptyMovie.exists_movie (N := N) (k := k) P.target Q.target
      (hcar P).2 (hcar Q).2
    have hiso : (P.track.stack S).IsotopicB Q.track := by
      have hst : (P.track.stack S).carrier = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => by
        rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
        · rw [(hcar P).1] at hp
          exact hp
        · rw [hS] at hp
          exact hp
      exact EmptyMovie.isotopicB_of_empty hst (hcar Q).1
    rw [← LinkKhR.map_eval_eq x hf hiso, ← LinkKhR.map_eval_eq y hf hiso]
    exact congrArg f hxy
  · intro w
    have hD : ∀ Q : LinkPicture DrawnExamples.empty.link, Q.target.diagram = emptyDiagram :=
      fun Q => (EmptyMovie.facts_of_carrier_eq_empty Q.target (hcar Q).2).2
    induction w using KhR.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
    | of i j u =>
      obtain ⟨v, hv⟩ : ∃ v : (emptyDiagram.specialHomology N ℤ k i j : Type), HEq u v := by
        revert u
        rw [hD P]
        exact fun u => ⟨u, HEq.rfl⟩
      choose xs hxs using fun Q : LinkPicture DrawnExamples.empty.link =>
        exists_partClass (N := N) (k := k) Q.target (hcar Q).2 (p := (i, j)) v
      refine ⟨DirectSum.lof k (ℤ × ℤ) _ (i, j) ⟨xs, fun Q R S f hf hiso => eq_of_heq ?_⟩, ?_⟩
      · have hS := (EmptyMovie.of_stack_empty Q.track S
          ((EmptyMovie.carrier_eq_empty_iff hiso).2 (hcar R).1)).2.2
        exact (EmptyMovie.eq_id hf (hcar Q).2 (hcar R).2 hS _).trans
          ((lof_heq (hD Q) (hxs Q)).trans (lof_heq (hD R) (hxs R)).symm)
      · rw [LinkKhR.eval_lof]
        exact congrArg _ (eq_of_heq ((hxs P).trans hv.symm))

/-- The values of a class of the empty link at two pictures are the same class of the empty
diagram. -/
theorem eval_heq_empty (x : LinkKhR N k DrawnExamples.empty.link)
    (P Q : LinkPicture DrawnExamples.empty.link) :
    HEq (LinkKhR.eval Q x) (LinkKhR.eval P x) := by
  have hcar : ∀ R : LinkPicture DrawnExamples.empty.link,
      R.track.carrier = ∅ ∧ R.target.link.carrier = ∅ := fun R => by
    obtain ⟨L₀, L₁, φ, hφ⟩ := R.isTrack
    exact EmptyMovie.track_eq_empty hφ
  obtain ⟨S, f, hS, hf⟩ := EmptyMovie.exists_movie (N := N) (k := k) P.target Q.target
    (hcar P).2 (hcar Q).2
  have hiso : (P.track.stack S).IsotopicB Q.track := by
    have hst : (P.track.stack S).carrier = ∅ := Set.eq_empty_iff_forall_notMem.2 fun p hp => by
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩
      · rw [(hcar P).1] at hp
        exact hp
      · rw [hS] at hp
        exact hp
    exact EmptyMovie.isotopicB_of_empty hst (hcar Q).1
  exact (heq_of_eq (LinkKhR.map_eval_eq x hf hiso).symm).trans
    (EmptyMovie.eq_id hf (hcar P).2 (hcar Q).2 hS _)

/-- The empty link has a class of bidegree `(0, 0)` that is not zero and none outside the
homological degree `0`. -/
theorem part_empty : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    Nontrivial (LinkKhR.part (N := N) (k := k) DrawnExamples.empty.link (0, 0)) ∧
      ∀ p : ℤ × ℤ, p.1 ≠ 0 →
        LinkKhR.part (N := N) (k := k) DrawnExamples.empty.link p = ⊥ := by
  intro N k _ _
  refine ⟨?_, fun p hp => (Submodule.eq_bot_iff _).2 fun x hx => ?_⟩
  · obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
    obtain ⟨x, hx⟩ := (eval_bijective_empty N k emptyPicture).2 (a.1 - b.1)
    refine nontrivial_of_ne ⟨x, (mem_part_iff x _).2 fun P => ?_⟩ 0 fun h => hab ?_
    · have hP : P.target.diagram = emptyDiagram := by
        obtain ⟨L₀, L₁, φ, hφ⟩ := P.isTrack
        exact (EmptyMovie.facts_of_carrier_eq_empty P.target
          (EmptyMovie.track_eq_empty hφ).2).2
      have h1 : HEq (LinkKhR.eval P x) (a.1 - b.1) :=
        (eval_heq_empty x emptyPicture P).trans (heq_of_eq hx)
      show LinkKhR.eval P x ∈ KhR.part N k P.target.diagram (0, 0)
      revert h1
      generalize LinkKhR.eval P x = y
      revert y
      rw [hP]
      intro y h1
      rw [eq_of_heq h1]
      exact sub_mem a.2 b.2
    · have h0 : a.1 - b.1 = 0 := by
        rw [← hx, show x = 0 from congrArg Subtype.val h]
        exact map_zero _
      exact Subtype.ext (sub_eq_zero.1 h0)
  · have h1 : LinkKhR.eval emptyPicture x ∈ KhR.part N k emptyDiagram p :=
      eval_mem_part hx emptyPicture
    have := LinkHomologyTest.empty_part_eq_bot N k hp
    refine (eval_bijective_empty N k emptyPicture).1 ?_
    rw [map_zero]
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, h1⟩ : KhR.part N k emptyDiagram p) 0)

/-- The homology of the empty link has a class that is not zero. -/
theorem exists_class_ne_zero [Nontrivial k] :
    ∃ x : LinkKhR N k DrawnExamples.empty.link, x ≠ 0 := by
  obtain ⟨a, b, hab⟩ := (LinkHomologyTest.empty_part_nontrivial N k).exists_pair_ne
  obtain ⟨x, hx⟩ := (eval_bijective_empty N k emptyPicture).2 a.1
  obtain ⟨y, hy⟩ := (eval_bijective_empty N k emptyPicture).2 b.1
  by_contra h
  push Not at h
  exact hab (Subtype.ext (hx.symm.trans ((congrArg _ ((h x).trans (h y).symm)).trans hy)))

/-- **The homology of the empty link** is free of rank one, in the bidegree `(0, 0)`. -/
theorem nonempty_equiv_empty : ∀ (N : ℕ) (k : Type) [CommRing k],
    Nonempty (LinkKhR N k DrawnExamples.empty.link ≃ₗ[k] k) ∧
      ∀ p : ℤ × ℤ, p ≠ (0, 0) →
        LinkKhR.part (N := N) (k := k) DrawnExamples.empty.link p = ⊥ := by
  classical
  intro N k _
  have hb := eval_bijective_empty N k emptyPicture
  have h0 : ∀ p : ℤ × ℤ, p ≠ (0, 0) →
      Subsingleton (emptyDiagram.specialHomology N ℤ k p.1 p.2 : Type) := fun p =>
    specialHomology_empty_subsingleton N k
  obtain ⟨e⟩ := specialHomology_empty_equiv N k
  have hc : Function.Bijective (KhR.proj N k emptyDiagram 0 0) := by
    refine ⟨fun x y h => KhR.ext_proj fun i j => ?_,
      fun y => ⟨KhR.of N k emptyDiagram 0 0 y, KhR.proj_of_self 0 0 y⟩⟩
    by_cases hp : (i, j) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
      exact h
    · exact (h0 (i, j) hp).elim _ _
  refine ⟨⟨(LinearEquiv.ofBijective _ hb).trans ((LinearEquiv.ofBijective _ hc).trans e)⟩,
    fun p hp => (Submodule.eq_bot_iff _).2 fun x hx => hb.1 ?_⟩
  obtain ⟨y, hy⟩ := eval_mem_part hx emptyPicture
  rw [← hy, map_zero, show y = 0 from (h0 p hp).elim _ _, map_zero]

/-- A cobordism that a movie presents with zero as its map, between two pictures of which the
second is evaluated injectively, has no map but zero. -/
theorem eq_zero_of_movie {n' : ℕ}
    {L' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n'}
    {S : LinkCobordism L L'} {g : LinkKhR N k L →ₗ[k] LinkKhR N k L'} (hg : IsKhRMap N k S g)
    {P : LinkPicture L} (Q : LinkPicture L')
    (hQ : Function.Injective (LinkKhR.eval (N := N) (k := k) Q))
    {S₁ : LinkCobordism P.target.link Q.target.link}
    (hm : IsMovieMap N k P.target Q.target S₁ 0)
    (hiso : (P.track.stack S₁).IsotopicB (S.stack Q.track)) : g = 0 :=
  LinearMap.ext fun x => hQ <| by
    rw [LinearMap.zero_apply, map_zero, ← hg x P Q S₁ 0 hm hiso, LinearMap.zero_apply]

/-- The cobordism matters: for `N ≥ 2` a round sphere over the empty link has no map but zero,
and over a nontrivial ring the identity, the map of the product, is none. -/
theorem isKhRMap_sphere : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k], 2 ≤ N →
    (∀ g, IsKhRMap N k (L := DrawnExamples.empty.link) (L' := DrawnExamples.empty.link)
        RoundSphere.sphere g → g = 0) ∧
      ¬ IsKhRMap N k (L := DrawnExamples.empty.link) (L' := DrawnExamples.empty.link)
        RoundSphere.sphere LinearMap.id := by
  intro N k _ _ hN
  let P₀ : LinkPicture DrawnExamples.empty.link :=
    ⟨RoundCircle.source, LinkCobordism.cylinder RoundCircle.source.link,
      DrawnExamples.empty.link, DrawnExamples.empty.link, Link.Isotopy.refl _,
      ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩
  have key : ∀ g, IsKhRMap N k (L := DrawnExamples.empty.link) (L' := DrawnExamples.empty.link)
      RoundSphere.sphere g → g = 0 := fun g hg =>
    eq_zero_of_movie hg (P := P₀) P₀ (eval_bijective_empty N k P₀).1
      (S₁ := RoundSphere.sphere)
      (.event (.inr (.inr (exists_flatPiece_sphere hN k))) (EmptyMovie.isotopicB_refl _))
      (isotopicB_trans (LinkCobordism.isotopic_cylinder_stack RoundSphere.sphere).symm
        (LinkCobordism.isotopic_stack_cylinder RoundSphere.sphere))
  refine ⟨key, fun h => ?_⟩
  obtain ⟨x, hx⟩ := exists_class_ne_zero (N := N) (k := k)
  exact hx (LinearMap.congr_fun (key _ h) x)

/-- The picture of a drawn link by itself. -/
noncomputable def selfPicture (X : DrawnLink) : LinkPicture X.link :=
  ⟨X, LinkCobordism.cylinder X.link, X.link, X.link, Link.Isotopy.refl X.link,
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

/-- The figure eight as a picture of the oval: the track is the kink. -/
noncomputable def kinkPicture : LinkPicture FirstMove.source.link where
  target := FirstMove.target
  track := FirstMove.kinkMovie
  isTrack := ⟨FirstMove.source.link, FirstMove.target.link,
    { toFun := fun τ => KinkFamily.knot (FirstMove.stage τ)
      contMDiff' := fun i => by
        have h := contMDiff_iff_contDiff.2 (FirstMove.contDiff_family i)
        rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
        exact h
      start' := ⟨1 / 3, by norm_num, fun t ht => by
        show _ = KinkFamily.knot (FirstMove.stage 0)
        rw [FirstMove.stage_of_le ht.le, FirstMove.stage_of_le (by norm_num)]⟩
      finish' := ⟨1 / 3, by norm_num, fun t ht => by
        rw [FirstMove.stage_of_ge (by linarith), FirstMove.stage_of_ge (by norm_num)]⟩
      isReparametrization' := ⟨1, fun _ => id, fun _ => ⟨contDiff_id, fun t => by simp,
        fun _ => rfl, fun _ => rfl⟩⟩ },
    ⟨Equiv.refl _, fun _ _ => rfl⟩, fun _ _ => Iff.rfl⟩

/-- Pictures with different diagrams: the values of a class at the oval and at the figure eight
correspond under a bijection that keeps each bidegree, with the writhe changed by one. -/
theorem eval_kink : ∀ (N : ℕ) (k : Type) [CommRing k], 2 ≤ N →
    ∃ f : KhR N k FirstMove.source.diagram →ₗ[k] KhR N k FirstMove.target.diagram,
      Function.Bijective f ∧
        (∀ p y, y ∈ KhR.part N k FirstMove.source.diagram p →
          f y ∈ KhR.part N k FirstMove.target.diagram p) ∧
        ∀ x : LinkKhR N k FirstMove.source.link,
          f (LinkKhR.eval (selfPicture FirstMove.source) x) = LinkKhR.eval kinkPicture x := by
  intro N k _ hN
  obtain ⟨f, hf⟩ := MovieMapSanity.exists_moveEvent N k hN
  obtain ⟨hm, hb, hp⟩ := MovieMapSanity.isMovieMap_move N k _ _ _ f hf
  exact ⟨f, hb, fun p y hy => hp p ▸ Submodule.mem_map_of_mem hy, fun x =>
    LinkKhR.map_eval_eq x (P := selfPicture FirstMove.source) (Q := kinkPicture)
      (S := FirstMove.kinkMovie) hm
      (LinkCobordism.isotopic_cylinder_stack FirstMove.kinkMovie).symm⟩

/-- A movie with a known shift of bidegree fixes that of any map of its cobordism, at the pictures
of the two ends by themselves. -/
theorem eval_map_mem_part {X Y : DrawnLink} {S : LinkCobordism X.link Y.link} {d : ℤ}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f)
    (hd : ∀ p y, y ∈ KhR.part N k X.diagram p → f y ∈ KhR.part N k Y.diagram (p.1, p.2 + d))
    {g : LinkKhR N k X.link →ₗ[k] LinkKhR N k Y.link} (hg : IsKhRMap N k S g) {p : ℤ × ℤ}
    {x : LinkKhR N k X.link} (hx : x ∈ LinkKhR.part X.link p) :
    LinkKhR.eval (selfPicture Y) (g x) ∈ KhR.part N k Y.diagram (p.1, p.2 + d) := by
  have h := hg x (selfPicture X) (selfPicture Y) S f hf
    (isotopicB_trans (LinkCobordism.isotopic_cylinder_stack S).symm
      (LinkCobordism.isotopic_stack_cylinder S))
  rw [← h]
  exact hd p _ (eval_mem_part hx (selfPicture X))

/-- A picture reads a link as the map of its track does: carried along the track and then read
at the drawn link by itself. -/
theorem eval_track (P : LinkPicture L) {g : LinkKhR N k L →ₗ[k] LinkKhR N k P.target.link}
    (hg : IsKhRMap N k P.track g) (x : LinkKhR N k L) :
    LinkKhR.eval (selfPicture P.target) (g x) = LinkKhR.eval P x :=
  (hg x P (selfPicture P.target) (LinkCobordism.cylinder P.target.link) LinearMap.id
    (isMovieMap_cylinder k P.target) (EmptyMovie.isotopicB_refl _)).symm

/-- Maps respect stacking where movies present the two cobordisms between pictures: the movies
one after the other carry the value of a class to that of its image under the two maps. -/
theorem eval_comp {n₁ n₂ : ℕ}
    {M : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}
    {M' : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₂}
    {S : LinkCobordism L M} {T : LinkCobordism M M'}
    {g : LinkKhR N k L →ₗ[k] LinkKhR N k M} {h : LinkKhR N k M →ₗ[k] LinkKhR N k M'}
    (hg : IsKhRMap N k S g) (hh : IsKhRMap N k T h)
    {P : LinkPicture L} {Q : LinkPicture M} {R : LinkPicture M'}
    {S₁ : LinkCobordism P.target.link Q.target.link}
    {T₁ : LinkCobordism Q.target.link R.target.link}
    {f₁ : KhR N k P.target.diagram →ₗ[k] KhR N k Q.target.diagram}
    {f₂ : KhR N k Q.target.diagram →ₗ[k] KhR N k R.target.diagram}
    (h₁ : IsMovieMap N k P.target Q.target S₁ f₁) (h₂ : IsMovieMap N k Q.target R.target T₁ f₂)
    (e₁ : (P.track.stack S₁).IsotopicB (S.stack Q.track))
    (e₂ : (Q.track.stack T₁).IsotopicB (T.stack R.track)) (x : LinkKhR N k L) :
    IsMovieMap N k P.target R.target (S₁.stack T₁) (f₂.comp f₁) ∧
      f₂.comp f₁ (LinkKhR.eval P x) = LinkKhR.eval R (h.comp g x) :=
  ⟨.comp h₁ h₂ (EmptyMovie.isotopicB_refl _), by
    rw [LinearMap.comp_apply, hg x P Q S₁ f₁ h₁ e₁, hh (g x) Q R T₁ f₂ h₂ e₂,
      LinearMap.comp_apply]⟩

/-- Where evaluation at one picture is injective, the value there fixes the bidegree of a class. -/
theorem mem_part_of_eval (Q : LinkPicture L)
    (hQ : Function.Injective (LinkKhR.eval (N := N) (k := k) Q)) {x : LinkKhR N k L} {p : ℤ × ℤ}
    (hx : LinkKhR.eval Q x ∈ KhR.part N k Q.target.diagram p) : x ∈ LinkKhR.part L p := by
  classical
  refine ⟨DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x, hQ ?_⟩
  obtain ⟨c, hc⟩ := hx
  rw [← hc]
  refine (LinkKhR.eval_lof _ Q).trans (congrArg _ ?_)
  show (DirectSum.component k (ℤ × ℤ) (fun r => ↥(LinkKhR.family N k L r)) p x).1 Q = c
  rw [← LinkKhR.component_eval, ← hc, KhR.proj_of_self]

/-- The graded pieces of the unknot, where evaluation at the round circle by itself is bijective,
as functoriality asserts: over every nontrivial ring each of the `N` bidegrees `(0, 1 - N + 2 i)`,
`i < N`, has a class that is not zero, and no other bidegree has one. -/
theorem part_circle : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    Function.Bijective (LinkKhR.eval (N := N) (k := k) (selfPicture DrawnExamples.circle)) →
      (∀ i : ℕ, i < N → Nontrivial
        (LinkKhR.part (N := N) (k := k) DrawnExamples.circle.link (0, 1 - (N : ℤ) + 2 * i))) ∧
      ∀ p : ℤ × ℤ, (∀ i : ℕ, i < N → p ≠ (0, 1 - (N : ℤ) + 2 * i)) →
        LinkKhR.part (N := N) (k := k) DrawnExamples.circle.link p = ⊥ := by
  intro N k _ _ hb
  refine ⟨fun i hi => ?_, fun p hp => (Submodule.eq_bot_iff _).2 fun x hx => hb.1 ?_⟩
  · obtain ⟨a, b, hab⟩ := (LinkHomologyTest.diamond_part_nontrivial N k i hi).exists_pair_ne
    obtain ⟨x, hx⟩ := hb.2 a.1
    obtain ⟨y, hy⟩ := hb.2 b.1
    exact nontrivial_of_ne ⟨x, mem_part_of_eval (selfPicture DrawnExamples.circle) hb.1 (hx ▸ a.2)⟩
      ⟨y, mem_part_of_eval (selfPicture DrawnExamples.circle) hb.1 (hy ▸ b.2)⟩
      fun e => hab (Subtype.ext (hx.symm.trans ((congrArg _ (congrArg Subtype.val e)).trans hy)))
  · rw [map_zero]
    have : Subsingleton (KhR.part N k DrawnExamples.circle.diagram p) :=
      LinkHomologyTest.diamond_part_eq_bot N k hp
    exact congrArg Subtype.val (Subsingleton.elim
      (⟨_, eval_mem_part hx (selfPicture DrawnExamples.circle)⟩ :
        KhR.part N k DrawnExamples.circle.diagram p) 0)

/-- Without that hypothesis: the value at the round circle of a class of any other bidegree is
zero. -/
theorem eval_circle_eq_zero {p : ℤ × ℤ} (hp : ∀ i : ℕ, i < N → p ≠ (0, 1 - (N : ℤ) + 2 * i))
    {x : LinkKhR N k DrawnExamples.circle.link}
    (hx : x ∈ LinkKhR.part DrawnExamples.circle.link p) :
    LinkKhR.eval (selfPicture DrawnExamples.circle) x = 0 := by
  have : Subsingleton (KhR.part N k DrawnExamples.circle.diagram p) :=
    LinkHomologyTest.diamond_part_eq_bot N k hp
  exact congrArg Subtype.val (Subsingleton.elim
    (⟨_, eval_mem_part hx (selfPicture DrawnExamples.circle)⟩ :
      KhR.part N k DrawnExamples.circle.diagram p) 0)

/-- A map of a cobordism that a movie presents keeps the homological degree and moves the quantum
degree by `1 - N` times the Euler characteristic, where evaluation at the target by itself is
injective. -/
theorem isKhRMap_mem_part {X Y : DrawnLink} {S : LinkCobordism X.link Y.link}
    {f : KhR N k X.diagram →ₗ[k] KhR N k Y.diagram} (hf : IsMovieMap N k X Y S f)
    (hY : Function.Injective (LinkKhR.eval (N := N) (k := k) (selfPicture Y)))
    {g : LinkKhR N k X.link →ₗ[k] LinkKhR N k Y.link} (hg : IsKhRMap N k S g) (p : ℤ × ℤ)
    (x : LinkKhR N k X.link) (hx : x ∈ LinkKhR.part X.link p) :
    g x ∈ LinkKhR.part Y.link
      (p.1, p.2 + (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) := by
  refine mem_part_of_eval _ hY (eval_map_mem_part hf (fun q y hy => ?_) hg hx)
  have e : q + (0, (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) =
    (q.1, q.2 + (1 - (N : ℤ)) * AlgebraicTopology.eulerCharacteristic S.surface) :=
    Prod.ext (add_zero q.1) rfl
  exact e ▸ MovieMapSanity.map_mem_part hf hy

end FoamCat.LinkKhRSanity

namespace Supplements.LinkKhRSanity

open FoamCat FoamCat.LinkKhRSanity GlFoam Knot
open scoped Manifold ContDiff

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ} {k : Type} [CommRing k]

/-- Where evaluation at a picture is bijective, as functoriality asserts, it carries the classes of
each bidegree onto those of the diagram. -/
theorem map_eval_part (P : LinkPicture L)
    (hP : Function.Bijective (LinkKhR.eval (N := N) (k := k) P)) (p : ℤ × ℤ) :
    (LinkKhR.part L p).map (LinkKhR.eval P) = KhR.part N k P.target.diagram p := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun x hx => eval_mem_part hx P)
    fun y hy => ?_
  obtain ⟨x, rfl⟩ := hP.2 y
  exact ⟨x, mem_part_of_eval P hP.1 hy, rfl⟩

/-- So the two have one rank. -/
theorem finrank_part (P : LinkPicture L)
    (hP : Function.Bijective (LinkKhR.eval (N := N) (k := k) P)) (p : ℤ × ℤ) :
    Module.finrank k (LinkKhR.part (N := N) (k := k) L p) =
      Module.finrank k (KhR.part N k P.target.diagram p) :=
  (Submodule.equivMapOfInjective (LinkKhR.eval P) hP.1 (LinkKhR.part L p) ≪≫ₗ
    LinearEquiv.ofEq _ _ (map_eval_part P hP p)).finrank_eq

/-- **The Euler characteristic.**  Where one picture is read bijectively over `ℚ`, the alternating
sum of the dimensions of the graded pieces, with the powers of `q`, is the invariant of Murakami,
Ohtsuki and Yamada. -/
theorem finsum_finrank_part (P : LinkPicture L)
    (hP : Function.Bijective (LinkKhR.eval (N := N) (k := ℚ) P)) :
    ∑ᶠ p : ℤ × ℤ, LaurentPolynomial.C (((p.1.negOnePow : ℤˣ) : ℤ) *
        (Module.finrank ℚ (LinkKhR.part (N := N) (k := ℚ) L p) : ℤ)) * LaurentPolynomial.T p.2 =
      P.target.diagram.colouredMOYInvariant N :=
  (finsum_congr fun p => by rw [finrank_part P hP p]).trans
    (EulerCharacteristic.finsum_finrank_part N P.target.diagram)

end Supplements.LinkKhRSanity

namespace FoamCat.LinkKhRSanity

open GlFoam GlFoam.Witness Knot FurtherTheory.FoamHomology
open scoped Manifold ContDiff DirectSum

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ} {k : Type} [CommRing k]

/-- The degree of a birth: any map of the cap takes a class of bidegree `(i, j)` to one whose value
at the round circle has bidegree `(i, j + 1 - N)`. -/
theorem isKhRMap_birth_degree : ∀ (N : ℕ) (k : Type) [CommRing k]
    (g : LinkKhR N k RoundCircle.source.link →ₗ[k] LinkKhR N k RoundCircle.target.link),
    IsKhRMap N k RoundCircle.cap g → ∀ (p : ℤ × ℤ) (x : LinkKhR N k RoundCircle.source.link),
      x ∈ LinkKhR.part RoundCircle.source.link p →
        LinkKhR.eval (selfPicture RoundCircle.target) (g x) ∈
          KhR.part N k RoundCircle.target.diagram (p.1, p.2 + (1 - (N : ℤ))) := by
  intro N k _ g hg p x hx
  obtain ⟨f, hf, hd⟩ := MovieMapSanity.exists_movie_birth_degree N k
  exact eval_map_mem_part hf hd hg hx

/-- The degree of a kink is zero: an isotopy of unframed links keeps both degrees. -/
theorem isKhRMap_kink_degree : ∀ (N : ℕ) (k : Type) [CommRing k], 2 ≤ N →
    ∀ (g : LinkKhR N k FirstMove.source.link →ₗ[k] LinkKhR N k FirstMove.target.link),
    IsKhRMap N k FirstMove.kinkMovie g → ∀ (p : ℤ × ℤ) (x : LinkKhR N k FirstMove.source.link),
      x ∈ LinkKhR.part FirstMove.source.link p →
        LinkKhR.eval (selfPicture FirstMove.target) (g x) ∈
          KhR.part N k FirstMove.target.diagram p := by
  intro N k _ hN g hg p x hx
  obtain ⟨f, hf⟩ := MovieMapSanity.exists_moveEvent N k hN
  have hd : ∀ p y, y ∈ KhR.part N k FirstMove.source.diagram p →
      f y ∈ KhR.part N k FirstMove.target.diagram (p.1, p.2 + 0) := fun q y hy => by
    obtain ⟨U, F, Φ, t₀, -, rfl, -⟩ := hf
    exact LinkHomologyTest.homologyMap_mem_part F q hy
  simpa using eval_map_mem_part (.event (.inr (.inl hf)) (EmptyMovie.isotopicB_refl _)) hd hg hx

/-- **The source's degree at a picture.**  A class has bidegree `(i, j)` exactly when at every
picture its value is a class of cycles of foams of framed bidegree `(i, j - (N - 1) w)`, with `w`
the writhe of the diagram. -/
theorem mem_part_iff_framedPart (x : LinkKhR N k L) (i j : ℤ) :
    x ∈ LinkKhR.part L (i, j) ↔ ∀ P : LinkPicture L, LinkKhR.eval P x ∈
      framedPart N k P.target.diagram (i, j - ((N : ℤ) - 1) * writhe P.target.diagram) := by
  rw [mem_part_iff]
  refine forall_congr' fun P => ?_
  rw [framedPart_eq N k P.target.uncoloured, sub_add_cancel]

/-- The value of a class of bidegree `(i, j + (N - 1) w)` at a picture of writhe `w`. -/
theorem eval_mem_framedPart {i j w : ℤ} {x : LinkKhR N k L}
    (hx : x ∈ LinkKhR.part L (i, j + ((N : ℤ) - 1) * w)) (P : LinkPicture L)
    (hw : writhe P.target.diagram = w) :
    LinkKhR.eval P x ∈ framedPart N k P.target.diagram (i, j) := by
  rw [framedPart_eq N k P.target.uncoloured, hw]
  exact eval_mem_part hx P

/-- **The source's degree of a framed link.**  The blackboard diagrams of a framed link `K` have
one writhe `w`, there are such, and at each of them a class of bidegree `(i, j + (N - 1) w)` has a
value of framed bidegree `(i, j)`. -/
theorem exists_framing (N : ℕ) (k : Type) [CommRing k]
    (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) :
    ∃ w : ℤ, (∃ P : LinkPicture K.toLink, IsBlackboardDiagram K P.target) ∧
      ∀ P : LinkPicture K.toLink, IsBlackboardDiagram K P.target → writhe P.target.diagram = w ∧
        ∀ i j : ℤ, ∀ x ∈ LinkKhR.part (N := N) (k := k) K.toLink (i, j + ((N : ℤ) - 1) * w),
          LinkKhR.eval P x ∈ framedPart N k P.target.diagram (i, j) := by
  obtain ⟨P₀, hP₀⟩ := exists_isBlackboardDiagram K
  exact ⟨_, ⟨P₀, hP₀⟩, fun P hP => ⟨writhe_eq_of_isBlackboardDiagram hP hP₀, fun i j x hx =>
    eval_mem_framedPart hx P (writhe_eq_of_isBlackboardDiagram hP hP₀)⟩⟩

/-- **The source's homology of a framed link.**  Granted functoriality, evaluation at a blackboard
diagram of a framed link `K` is an isomorphism that carries the part of bidegree
`(i, j + (N - 1) w)` onto the classes of framed bidegree `(i, j)`. -/
theorem framedLink_of_functorial : ∀ (N : ℕ) (k : Type) [CommRing k],
    (∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), ∃! f, IsMovieMap N k X Y S f) →
      ∀ (n : ℕ) (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n), ∃ w : ℤ,
        (∃ P : LinkPicture K.toLink, IsBlackboardDiagram K P.target) ∧
        ∀ P : LinkPicture K.toLink, IsBlackboardDiagram K P.target →
          Function.Bijective (LinkKhR.eval (N := N) (k := k) P) ∧
            ∀ i j : ℤ, (LinkKhR.part K.toLink (i, j + ((N : ℤ) - 1) * w)).map (LinkKhR.eval P) =
              framedPart N k P.target.diagram (i, j) := by
  intro N k _ h n K
  obtain ⟨P₀, hP₀⟩ := exists_isBlackboardDiagram K
  refine ⟨writhe P₀.target.diagram, ⟨P₀, hP₀⟩, fun P hP => ?_⟩
  have hb : Function.Bijective (LinkKhR.eval (N := N) (k := k) P) :=
    FloerLinks.Ball.eval_bijective h (FloerLinks.Ball.hasMovieDegree N k) P
  refine ⟨hb, fun i j => ?_⟩
  rw [← writhe_eq_of_isBlackboardDiagram hP hP₀, framedPart_eq N k P.target.uncoloured]
  exact Supplements.LinkKhRSanity.map_eval_part P hb _

/-- One link with two framings: the value of a class at the figure eight has framed degree less by
`N - 1` than at the oval. -/
theorem eval_kink_framedPart {i j : ℤ} {x : LinkKhR N k FirstMove.source.link}
    (hx : x ∈ LinkKhR.part FirstMove.source.link (i, j)) :
    LinkKhR.eval (selfPicture FirstMove.source) x ∈
        framedPart N k FirstMove.source.diagram (i, j) ∧
      LinkKhR.eval kinkPicture x ∈
        framedPart N k FirstMove.target.diagram (i, j - ((N : ℤ) - 1)) :=
  ⟨eval_mem_framedPart (w := 0) (by rwa [mul_zero, add_zero]) (selfPicture FirstMove.source)
      (Finset.sum_eq_zero fun c _ => c.elim0),
    eval_mem_framedPart (w := 1) (by rwa [mul_one, sub_add_cancel]) kinkPicture
      ((Fin.sum_univ_one _).trans (if_pos ((StandardCurl.isPositive_curl true 0).2 rfl)))⟩

/-- The blackboard framing of a diagram of writhe one moves the quantum degree by `N - 1`. -/
theorem degree_of_writhe_one :
    ∀ {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
      (F : LinkPicture L), ∑ c, F.target.diagram.crossingSign c = 1 →
        ∀ (N : ℕ) (i j : ℤ), LinkKhR.degree N (some F) (i, j) = (i, j + ((N : ℤ) - 1)) := by
  intro _ _ F h N i j
  show (i, j + ((N : ℤ) - 1) * ∑ c, F.target.diagram.crossingSign c) = _
  rw [h, mul_one]

/-- Direct sums whose summands agree after a change of the index. -/
theorem exists_reindex {ι R : Type*} [DecidableEq ι] [Ring R] {M M' : ι → Type*}
    [∀ p, AddCommGroup (M p)] [∀ p, Module R (M p)] [∀ p, AddCommGroup (M' p)]
    [∀ p, Module R (M' p)] (h : ι ≃ ι) (r : ∀ p, M' p ≃ₗ[R] M (h p)) :
    ∃ e : (⨁ p, M' p) ≃ₗ[R] ⨁ p, M p,
      ∀ p x, e (DirectSum.lof R ι M' p x) = DirectSum.lof R ι M (h p) (r p x) :=
  ⟨(DFinsupp.mapRange.linearEquiv r).trans (DirectSum.lequivCongrLeft R h.symm).symm, fun _ _ =>
    (congrArg (DirectSum.lequivCongrLeft R h.symm).symm
      (DFinsupp.mapRange_single (hf := fun i => (r i).map_zero))).trans
      (DirectSum.lequivCongrLeft_symm_lof R)⟩

/-- The value at the picture `P` of a class of the link with the blackboard framing of `F`. -/
noncomputable def framedEval (F P : LinkPicture L) :
    LinkKhR N k L F →ₗ[k] KhR N k P.target.diagram :=
  DirectSum.toModule k (ℤ × ℤ) _ fun p =>
    (KhR.of N k _ _ _).comp ((LinearMap.proj P).comp (LinkKhR.family N k L p F).subtype)

theorem framedEval_lof (F P : LinkPicture L) (p : ℤ × ℤ) (x : ↥(LinkKhR.family N k L p F)) :
    framedEval F P (DirectSum.lof k (ℤ × ℤ) (fun p => ↥(LinkKhR.family N k L p F)) p x) =
      KhR.of N k _ _ _ (x.1 P) :=
  DirectSum.toModule_lof k (M := fun p => ↥(LinkKhR.family N k L p F)) p x

set_option maxHeartbeats 400000 in
/-- **A framing moves the quantum degree.**  The homology of a link with the blackboard framing of a
picture of writhe `w` is that of the link without framing, with the same values: its part of
bidegree `(i, j)` is the part of bidegree `(i, j + (N - 1) w)` there. -/
theorem exists_reframing (F : LinkPicture L) :
    ∃ e : LinkKhR N k L F ≃ₗ[k] LinkKhR N k L,
      (∀ P x, LinkKhR.eval P (e x) = framedEval F P x) ∧
      ∀ i j : ℤ, (LinkKhR.part L (i, j) F).map e.toLinearMap =
        LinkKhR.part L (i, j + ((N : ℤ) - 1) * writhe F.target.diagram) := by
  classical
  let r (p : ℤ × ℤ) : ↥(LinkKhR.family N k L p F) ≃ₗ[k]
      ↥(LinkKhR.family N k L (p.1, p.2 + KhR.shift N F.target.diagram)) :=
    LinearEquiv.refl k _
  obtain ⟨e, he⟩ := exists_reindex (R := k) (M := fun p => ↥(LinkKhR.family N k L p))
    (M' := fun p => ↥(LinkKhR.family N k L p F))
    ⟨fun p => (p.1, p.2 + KhR.shift N F.target.diagram),
      fun p => (p.1, p.2 - KhR.shift N F.target.diagram), fun p => by simp, fun p => by simp⟩ r
  refine ⟨e, fun P => LinearMap.congr_fun
    (DirectSum.linearMap_ext k fun p => LinearMap.ext fun y => ?_ :
      (LinkKhR.eval P).comp e.toLinearMap = framedEval F P), fun i j => ?_⟩
  · exact (congrArg (LinkKhR.eval P) (he p y)).trans ((LinkKhR.eval_lof _ P).trans
      (framedEval_lof F P p y).symm)
  · ext x
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨_, (he (i, j) y).symm⟩
    · rintro ⟨y, rfl⟩
      exact ⟨_, ⟨y, rfl⟩, he (i, j) _⟩

/-- The value at a picture `P` of a class of bidegree `p` of the link with the blackboard framing of
`F` is a class of cycles of foams of bidegree `p` where both diagrams have one writhe. -/
theorem framedEval_mem {F P : LinkPicture L} (h : writhe P.target.diagram = writhe F.target.diagram)
    {p : ℤ × ℤ} {x : LinkKhR N k L F} (hx : x ∈ LinkKhR.part L p F) :
    framedEval F P x ∈ framedPart N k P.target.diagram p := by
  obtain ⟨e, he, hp⟩ := exists_reframing (N := N) (k := k) F
  rw [← he P x]
  exact eval_mem_framedPart (hp p.1 p.2 ▸ Submodule.mem_map_of_mem hx) P h

/-- **The homology of a framed link.**  Granted functoriality, let `F` and `P` be blackboard diagrams
of a framed link `K`.  With the framing of `F`, evaluation at `P` is an isomorphism that carries the
classes of each bidegree onto the classes of cycles of foams of that bidegree. -/
theorem framedLink_part : ∀ (N : ℕ) (k : Type) [CommRing k],
    (∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), ∃! f, IsMovieMap N k X Y S f) →
      ∀ (n : ℕ) (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (F P : LinkPicture K.toLink),
        IsBlackboardDiagram K F.target → IsBlackboardDiagram K P.target →
          Function.Bijective (framedEval (N := N) (k := k) F P) ∧
            ∀ p, (LinkKhR.part K.toLink p F).map (framedEval F P) =
              framedPart N k P.target.diagram p := by
  intro N k _ h n K F P hF hP
  obtain ⟨e, he, hp⟩ := exists_reframing (N := N) (k := k) F
  have hb : Function.Bijective (LinkKhR.eval (N := N) (k := k) P) :=
    FloerLinks.Ball.eval_bijective h (FloerLinks.Ball.hasMovieDegree N k) P
  have hc : framedEval F P = (LinkKhR.eval P).comp e.toLinearMap :=
    LinearMap.ext fun x => (he P x).symm
  refine ⟨hc ▸ hb.comp e.bijective, fun p => ?_⟩
  rw [hc, Submodule.map_comp, hp p.1 p.2, Supplements.LinkKhRSanity.map_eval_part P hb,
    writhe_eq_of_isBlackboardDiagram hF hP, ← framedPart_eq N k P.target.uncoloured]

/-- **The unknot with framing `w`.**  Where evaluation at the round circle by itself is bijective, as
functoriality asserts, the homology of the round circle with the blackboard framing of a picture of
writhe `w` lies in the `N` bidegrees `(0, (1 - N) (w + 1) + 2 i)`, `i < N`, and no such part is
zero. -/
theorem part_circle_framed : ∀ (N : ℕ) (k : Type) [CommRing k] [Nontrivial k],
    Function.Bijective (LinkKhR.eval (N := N) (k := k) (selfPicture DrawnExamples.circle)) →
      ∀ F : LinkPicture DrawnExamples.circle.link,
        (∀ i : ℕ, i < N → Nontrivial (LinkKhR.part (N := N) (k := k) DrawnExamples.circle.link
          (0, (1 - (N : ℤ)) * (writhe F.target.diagram + 1) + 2 * i) F)) ∧
        ∀ p : ℤ × ℤ,
          (∀ i : ℕ, i < N → p ≠ (0, (1 - (N : ℤ)) * (writhe F.target.diagram + 1) + 2 * i)) →
            LinkKhR.part (N := N) (k := k) DrawnExamples.circle.link p F = ⊥ := by
  intro N k _ _ hb F
  obtain ⟨e, -, hp⟩ := exists_reframing (N := N) (k := k) F
  obtain ⟨h₁, h₂⟩ := part_circle N k hb
  refine ⟨fun i hi => ?_, fun p h => ?_⟩
  · have := h₁ i hi
    rw [show (1 - (N : ℤ) + 2 * i) = (1 - (N : ℤ)) * (writhe F.target.diagram + 1) + 2 * i +
      ((N : ℤ) - 1) * writhe F.target.diagram by ring, ← hp] at this
    exact (e.submoduleMap _).toEquiv.nontrivial
  · have h0 := hp p.1 p.2
    rw [h₂ _ fun i hi he => h i hi (Prod.ext (Prod.mk.inj he).1 ?_)] at h0
    · exact Submodule.map_injective_of_injective e.injective (h0.trans (Submodule.map_bot _).symm)
    · show p.2 = _
      have := (Prod.mk.inj he).2
      linarith

end FoamCat.LinkKhRSanity

namespace AdditionalLemmas.LinkKhRSanity

open FoamCat FoamCat.LinkKhRSanity GlFoam Knot FurtherTheory.FoamHomology
open scoped Manifold ContDiff DirectSum

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
  {N : ℕ} {k : Type} [CommRing k]

/-- A framing by the figure eight, of writhe one, moves the quantum degree of the oval by
`N - 1`. -/
theorem degree_kink : ∀ (N : ℕ) (F : LinkPicture FirstMove.source.link),
    F.target = FirstMove.target → ∀ p : ℤ × ℤ,
      LinkKhR.degree N (some F) p = (p.1, p.2 + ((N : ℤ) - 1)) := by
  intro N F hF p
  have h : KhR.shift N F.target.diagram = (N : ℤ) - 1 := by
    rw [hF]
    exact (congrArg (((N : ℤ) - 1) * ·) ((Fin.sum_univ_one _).trans
      (if_pos ((StandardCurl.isPositive_curl true 0).2 rfl)))).trans (mul_one _)
  exact Prod.ext rfl (congrArg (p.2 + ·) h)

section regrade

variable {M M' : ℤ × ℤ → Type} [∀ p, AddCommGroup (M p)] [∀ p, Module k (M p)]
  [∀ p, AddCommGroup (M' p)] [∀ p, Module k (M' p)] (h : ℤ × ℤ ≃ ℤ × ℤ)
  (e : ∀ p, M' p ≃ₗ[k] M (h.symm p))

/-- A direct sum over the bidegrees with its summands in other places. -/
noncomputable def regrade : (⨁ p, M' p) ≃ₗ[k] ⨁ p, M p :=
  (DFinsupp.mapRange.linearEquiv e).trans (DirectSum.lequivCongrLeft k h).symm

theorem regrade_lof (p : ℤ × ℤ) (x : M' p) :
    regrade h e (DirectSum.lof k _ M' p x) = DirectSum.lof k _ M (h.symm p) (e p x) :=
  (congrArg (DirectSum.lequivCongrLeft k h).symm (DFinsupp.mapRange_single
    (f := fun p => e p) (hf := fun p => map_zero (e p)))).trans
      (DirectSum.lequivCongrLeft_symm_lof (R := k) (x := e p x))

theorem map_regrade (p : ℤ × ℤ) :
    (LinearMap.range (DirectSum.lof k _ M' p)).map (regrade h e).toLinearMap =
      LinearMap.range (DirectSum.lof k _ M (h.symm p)) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨e p x, (regrade_lof h e p x).symm⟩
  · rintro _ ⟨y, rfl⟩
    exact ⟨_, ⟨(e p).symm y, rfl⟩, (regrade_lof h e p _).trans
      (congrArg _ ((e p).apply_symm_apply y))⟩

end regrade

/-- The bidegrees of a link with the blackboard framing of a picture, and without. -/
noncomputable def unframedDegree (N : ℕ) (F : LinkPicture L) : ℤ × ℤ ≃ ℤ × ℤ where
  toFun p := (p.1, p.2 - KhR.shift N F.target.diagram)
  invFun p := (p.1, p.2 + KhR.shift N F.target.diagram)
  left_inv _ := Prod.ext rfl (sub_add_cancel _ _)
  right_inv _ := Prod.ext rfl (add_sub_cancel_right _ _)

/-- The families of classes of a link do not depend on its framing. -/
noncomputable def unframeFamily (F : LinkPicture L) (p : ℤ × ℤ) :
    ↥(LinkKhR.family N k L p (some F)) ≃ₗ[k]
      ↥(LinkKhR.family N k L ((unframedDegree N F).symm p)) :=
  LinearEquiv.refl k _

/-- The homology of a link with the blackboard framing of a picture is that without framing, with
the same families of classes in other quantum degrees. -/
noncomputable def unframe (F : LinkPicture L) : LinkKhR N k L (some F) ≃ₗ[k] LinkKhR N k L :=
  regrade (M := fun p => ↥(LinkKhR.family N k L p))
    (M' := fun p => ↥(LinkKhR.family N k L p (some F))) (unframedDegree N F) (unframeFamily F)

/-- Without the framing the quantum degree is larger by `N - 1` times its writhe. -/
theorem map_unframe_part (F : LinkPicture L) (p : ℤ × ℤ) :
    (LinkKhR.part (N := N) (k := k) L p (some F)).map (unframe F).toLinearMap =
      LinkKhR.part L (p.1, p.2 + ((N : ℤ) - 1) * writhe F.target.diagram) :=
  map_regrade (M := fun p => ↥(LinkKhR.family N k L p))
    (M' := fun p => ↥(LinkKhR.family N k L p (some F))) (unframedDegree N F) (unframeFamily F) p

/-- **The source's homology of a framed link.**  The blackboard diagrams of a framed link `K` give
one grading, and a class of bidegree `(i, j)` has at each of them a value that is made of cycles of
foams of framed bidegree `(i, j)`. -/
theorem eval_unframe_mem_framedPart {K : FramedLink (EuclideanSpace ℝ (Fin 3)) n}
    {F P : LinkPicture K.toLink} (hF : IsBlackboardDiagram K F.target)
    (hP : IsBlackboardDiagram K P.target) {p : ℤ × ℤ} {x : LinkKhR N k K.toLink (some F)}
    (hx : x ∈ LinkKhR.part (N := N) (k := k) K.toLink p (some F)) :
    LinkKhR.eval P (unframe F x) ∈ framedPart N k P.target.diagram p := by
  have h := map_unframe_part (N := N) (k := k) F p
  exact eval_mem_framedPart (h ▸ Submodule.mem_map_of_mem hx) P
    (writhe_eq_of_isBlackboardDiagram hP hF)

/-- Granted functoriality, these values are all classes of framed bidegree `(i, j)`, each once. -/
theorem eval_unframe_bijective : ∀ (N : ℕ) (k : Type) [CommRing k],
    (∀ (X Y : DrawnLink) (S : LinkCobordism X.link Y.link), ∃! f, IsMovieMap N k X Y S f) →
      ∀ (n : ℕ) (K : FramedLink (EuclideanSpace ℝ (Fin 3)) n) (F P : LinkPicture K.toLink),
        IsBlackboardDiagram K F.target → IsBlackboardDiagram K P.target →
          Function.Bijective (fun x => LinkKhR.eval (N := N) (k := k) P (unframe F x)) ∧
            ∀ p, ((LinkKhR.part K.toLink p (some F)).map (unframe F).toLinearMap).map
              (LinkKhR.eval P) = framedPart N k P.target.diagram p := by
  intro N k _ h n K F P hF hP
  have hb : Function.Bijective (LinkKhR.eval (N := N) (k := k) P) :=
    FloerLinks.Ball.eval_bijective h (FloerLinks.Ball.hasMovieDegree N k) P
  refine ⟨hb.comp (unframe F).bijective, fun p => ?_⟩
  rw [map_unframe_part, ← writhe_eq_of_isBlackboardDiagram hP hF,
    Supplements.LinkKhRSanity.map_eval_part P hb]
  exact (framedPart_eq N k P.target.uncoloured p.1 p.2).symm

end AdditionalLemmas.LinkKhRSanity

namespace FoamCat.LinkKhRSanity

open GlFoam Knot
open scoped Manifold ContDiff

/-- The figure eight has one crossing, a positive one: with its blackboard framing the classes of
bidegree `(i, j)` are those of bidegree `(i, j + N - 1)` of the link without framing. -/
theorem degree_figureEight (N : ℕ) {n : ℕ}
    {L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n} (F : LinkPicture L)
    (hF : F.target = FirstMove.target) (i j : ℤ) :
    LinkKhR.degree N (some F) (i, j) = (i, j + ((N : ℤ) - 1)) := by
  obtain ⟨_, _, _⟩ := F
  subst hF
  have h : ∑ c, FirstMove.target.diagram.crossingSign c = 1 :=
    (Fin.sum_univ_one _).trans (if_pos ((StandardCurl.isPositive_curl true 0).2 rfl))
  simp [KhR.shift, h]

end FoamCat.LinkKhRSanity
