import Canon.InfinityCat.ClassifyingDiagram.Sanity
import Canon.InfinityCat.PrL
import Canon.InfinityCat.PresentableCategory.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.FoundationalLemmas.PrL.Automorphisms
import Canon.Lemmas.FoundationalLemmas.PrL.Components
import Canon.Lemmas.FoundationalLemmas.PrL.Equivalences
import Canon.Lemmas.InfinityCat.NerveMapping
import Canon.Lemmas.InfinityCat.TruthValuesPresentable

/-!
# Tests for the infinity-category of presentable infinity-categories

`PrL` is a quasicategory, and a map is the value of an edge exactly when it has a right adjoint.

The vertices of `PrL` are the presentable infinity-categories: the point and, one universe up,
the nerve of `ℕ∞` are vertices, and the nerve of `ℕ` is not.  Its edges are the maps that
preserve small colimits: a map is the value of an edge exactly when it does, and the constant map
at `⊤` of the nerve of `ℕ∞` is not one.

Two parallel maps are joined by a `2`-simplex whose third face is an identity exactly when an
invertible edge of the simplicial set of maps joins them.  Two different maps of the nerve of a
preorder in which every element lies under every other are so joined, and `PrL` is not the nerve
of a category.  In the nerve of `ℕ∞` joined maps are equal, though the infinity-category of maps
has edges between different cocontinuous maps: only the core is kept.  A map that preserves the
least element and directed suprema but not all joins is the value of no edge, and the mapping
spaces are not homotopy discrete: in the case of the source they hold automorphisms of functors.

In the case of the source the nerve of the category of small types is an object, and its constant
map at the point is the value of no edge; the map of every edge preserves small colimits and
every edge of a mapping space is invertible.  An edge is invertible exactly when its map is an
equivalence of infinity-categories.  The truth values receive the value of only one
edge from the point, the choice of falsity, and two endomaps of the truth values that a
`2`-simplex joins are equal.
-/

namespace InfinityCat.PrLSanity

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet PresentableObj
open SSet.FoundationsSanity (preservesSmallColimits_nerve_iff)
open InfinityCat.PropFam (Fibre)

/-! ### Objects -/

/-- The vertex of `PrL` given by a presentable infinity-category. -/
noncomputable def vertex (X : PresentableObj.{w, u}) : PrL.{w, u} _⦋0⦌ :=
  (CoherentNerve.ofNerve _).app _ (nerveEquiv.symm X)

/-- The vertices of `PrL` are exactly the presentable infinity-categories. -/
theorem vertex_bijective : Function.Bijective (vertex.{w, u}) := by
  refine ⟨fun X Y h => ?_, fun S => ⟨S.obj ⟨⟨0⟩⟩, ?_⟩⟩
  · exact nerveEquiv.symm.injective (CoherentNerve.ofNerve_app_injective _ _ h)
  · refine (EnrichedFunctor.ext _ (fun i => ?_) fun i j => ?_).symm
    · obtain ⟨⟨i⟩⟩ := i
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    · obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (Category.comp_id _).trans ?_
      ext d σ
      refine (CoherentNerve.map_app_eq_constSimplex S
        (𝟙 (SimplicialThickening.mk (⟨0⟩ : ULift.{u} (Fin 1)))) (fun p => ?_) d σ).trans
        (congrArg (fun f => CoherentNerve.constSimplex f d)
          ((CoherentNerve.underlying S).map_id _))
      ext t
      have h : t = ⟨0⟩ := Subsingleton.elim _ _
      subst h
      exact iff_of_true (SimplicialThickening.Path.left p) (by simp [SimplicialThickening.id_I])

/-- Example: the point is an object of `PrL`, in every universe. -/
def pointObj : PresentableObj.{w, u} :=
  ⟨Δ[0], inferInstance, PresentableCategorySanity.isPresentable_stdSimplex_zero⟩

/-- Example: the nerve of `ℕ∞` is an object of `PrL`, relative to the universe above its own. -/
def enatObj : PresentableObj.{1, 0} :=
  ⟨nerve ℕ∞, inferInstance,
    PresentableCategorySanity.isPresentable_succ_nerve_enat_and_set_nat.1⟩

/-- The infinity-category that a vertex of `PrL` is. -/
noncomputable def carrierOf (v : PrL.{w, u} _⦋0⦌) : SSet.{u} :=
  (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : PresentableObj.{w, u}).carrier

/-- Characterisation: a quasicategory is the infinity-category of a vertex of `PrL` exactly when
it is presentable. -/
theorem exists_carrierOf_eq_iff (C : SSet.{u}) [C.Quasicategory] :
    (∃ v : PrL.{w, u} _⦋0⦌, carrierOf v = C) ↔ IsPresentable.{w} C := by
  refine ⟨?_, fun h => ⟨vertex ⟨C, ‹_›, h⟩, rfl⟩⟩
  rintro ⟨v, rfl⟩
  exact (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : PresentableObj.{w, u}).isPresentable

/-- The nerve of `ℕ∞` is the infinity-category of a vertex of `PrL`, and so is the point. -/
theorem exists_carrierOf_eq_enat_and_point :
    (∃ v : PrL.{1, 0} _⦋0⦌, carrierOf v = nerve ℕ∞) ∧
      ∃ v : PrL.{w, u} _⦋0⦌, carrierOf v = Δ[0] :=
  ⟨⟨vertex enatObj, rfl⟩, ⟨vertex pointObj, rfl⟩⟩

/-- Non-example: no vertex of `PrL` is the nerve of `ℕ`, which lacks a least upper bound. -/
theorem not_exists_carrierOf_eq_nat : ¬ ∃ v : PrL.{1, 0} _⦋0⦌, carrierOf v = nerve ℕ :=
  fun h => PresentableCategorySanity.not_isPresentable_succ_nerve_nat
    ((exists_carrierOf_eq_iff (nerve ℕ)).1 h)

/-! ### Edges -/

/-- The edge of `PrL` given by a cocontinuous map. -/
noncomputable def edge {X Y : PresentableObj.{w, u}} (f : X ⟶ Y) : PrL.{w, u} _⦋1⦌ :=
  (CoherentNerve.ofNerve _).app _ (ComposableArrows.mk₁ f)

/-- The edge of a map starts at the vertex of its source. -/
theorem δ_one_edge {X Y : PresentableObj.{w, u}} (f : X ⟶ Y) :
    PrL.{w, u}.δ 1 (edge f) = vertex X :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 0) 1
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The edge of a map ends at the vertex of its target. -/
theorem δ_zero_edge {X Y : PresentableObj.{w, u}} (f : X ⟶ Y) :
    PrL.{w, u}.δ 0 (edge f) = vertex Y :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 0) 0
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Every edge of `PrL` is the edge of a cocontinuous map between presentable
infinity-categories. -/
theorem exists_eq_edge (s : PrL.{w, u} _⦋1⦌) :
    ∃ (X Y : PresentableObj.{w, u}) (f : X ⟶ Y), s = edge f :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ s⟩

/-- The map of simplicial sets that an edge of `PrL` is. -/
noncomputable def mapOf (s : PrL.{w, u} _⦋1⦌) :
    (EnrichedFunctor.obj s ⟨⟨0⟩⟩ : PresentableObj.{w, u}).carrier ⟶
      (EnrichedFunctor.obj s ⟨⟨1⟩⟩ : PresentableObj.{w, u}).carrier :=
  ((CoherentNerve.underlying s).map
    (CoherentNerve.edgePath (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1

/-- Characterisation: a map of simplicial sets between two presentable infinity-categories is
that of an edge of `PrL` between their vertices exactly when it preserves small colimits. -/
theorem exists_edge_iff {X Y : PresentableObj.{w, u}} (f : X.carrier ⟶ Y.carrier) :
    (∃ s : PrL.{w, u} _⦋1⦌, PrL.{w, u}.δ 1 s = vertex X ∧ PrL.{w, u}.δ 0 s = vertex Y ∧
      HEq (mapOf s) f) ↔ PreservesSmallColimits.{w} f := by
  constructor
  · rintro ⟨s, h1, h0, hm⟩
    have hX : (EnrichedFunctor.obj s ⟨⟨0⟩⟩ : PresentableObj.{w, u}) = X :=
      congrArg (fun S : PrL.{w, u} _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) h1
    have hY : (EnrichedFunctor.obj s ⟨⟨1⟩⟩ : PresentableObj.{w, u}) = Y :=
      congrArg (fun S : PrL.{w, u} _⦋0⦌ => EnrichedFunctor.obj S ⟨⟨0⟩⟩) h0
    subst hX hY
    rw [← eq_of_heq hm]
    exact ((CoherentNerve.underlying s).map _).2
  · intro h
    refine ⟨edge ⟨f, h⟩, ?_, ?_, ?_⟩
    · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 0) 1
        (ComposableArrows.mk₁ (⟨f, h⟩ : X ⟶ Y))).symm.trans
          (congrArg _ (ComposableArrows.ext₀ rfl))
    · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 0) 0
        (ComposableArrows.mk₁ (⟨f, h⟩ : X ⟶ Y))).symm.trans
          (congrArg _ (ComposableArrows.ext₀ rfl))
    · unfold mapOf
      have k := CoherentNerve.underlying_ofOrderFunctor_map_edgePath
        (C := PresentableObj.{w, u})
        (CoherentNerve.down.{u} 1 ⋙ ComposableArrows.mk₁ (⟨f, h⟩ : X ⟶ Y))
        (⟨0⟩ : ULift.{u} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2))
      exact heq_of_eq (congrArg Subtype.val k)

/-- The endomap of the nerve of `ℕ∞` constant at `⊤`. -/
def constTop : enatObj.carrier ⟶ enatObj.carrier :=
  nerveMap (Monotone.functor (f := fun _ : ℕ∞ => (⊤ : ℕ∞)) monotone_const)

/-- Non-example: the constant map at `⊤` does not carry the least element to the least element,
so no edge of `PrL` has it for value. -/
theorem not_exists_edge_constTop :
    ¬ ∃ s : PrL.{1, 0} _⦋1⦌, PrL.{1, 0}.δ 1 s = vertex enatObj ∧
      PrL.{1, 0}.δ 0 s = vertex enatObj ∧ HEq (mapOf s) constTop := by
  rw [exists_edge_iff]
  intro h
  have h0 := (preservesSmallColimits_nerve_iff constTop).1 h ∅ 0 inferInstance
    (isLUB_empty (α := ℕ∞))
  rw [Set.image_empty, isLUB_empty_iff] at h0
  have h2 : (⊤ : ℕ∞) ≤ 0 := h0 (0 : ℕ∞)
  exact absurd h2 (by simp)

/-- The endomap of the nerve of `ℕ∞` that sends `⊤` to `⊤` and every natural number to `0`. -/
noncomputable def finitelyCocontinuous : enatObj.carrier ⟶ enatObj.carrier :=
  nerveMap (Monotone.functor (f := fun x : ℕ∞ => if x = ⊤ then (⊤ : ℕ∞) else 0) fun x y h => by
    by_cases hy : y = ⊤
    · simp [hy]
    · have hx : x ≠ ⊤ := fun hx => hy (top_le_iff.1 (hx ▸ h))
      simp [hx, hy])

/-- Non-example: the map that sends `⊤` to `⊤` and every natural number to `0` carries least
upper bounds of finite sets to least upper bounds, but not that of the natural numbers, so no
edge of `PrL` has it for value: preserving finite colimits is not enough. -/
theorem isLUB_finite_and_not_exists_edge_finitelyCocontinuous :
    (∀ (S : Set ℕ∞) (a : ℕ∞), S.Finite → IsLUB S a →
      IsLUB ((fun x => if x = ⊤ then (⊤ : ℕ∞) else 0) '' S) (if a = ⊤ then (⊤ : ℕ∞) else 0)) ∧
    ¬ ∃ s : PrL.{1, 0} _⦋1⦌, PrL.{1, 0}.δ 1 s = vertex enatObj ∧
      PrL.{1, 0}.δ 0 s = vertex enatObj ∧ HEq (mapOf s) finitelyCocontinuous := by
  refine ⟨fun S a hS ha => ?_, ?_⟩
  · rcases S.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : a = 0 := le_antisymm (ha.2 fun _ h => h.elim) zero_le
      simp
    · have hm : a ∈ S := by
        obtain ⟨b, hb, hmax⟩ := hS.exists_maximalFor (fun x => x) S hne
        have hub : b ∈ upperBounds S := fun x hx => (le_total x b).elim id (hmax hx)
        exact le_antisymm (ha.2 hub) (ha.1 hb) ▸ hb
      refine ⟨?_, fun c hc => hc ⟨a, hm, rfl⟩⟩
      rintro _ ⟨x, hx, rfl⟩
      by_cases hx' : x = ⊤
      · have : a = ⊤ := top_le_iff.1 (hx' ▸ ha.1 hx)
        simp [hx', this]
      · simp [hx']
  · rw [exists_edge_iff]
    intro h
    have h0 := (preservesSmallColimits_nerve_iff finitelyCocontinuous).1 h {x | x ≠ ⊤} ⊤
      inferInstance ⟨fun _ _ => le_top, fun b hb => by
        rw [top_le_iff]
        exact ENat.eq_top_iff_forall_ge.2 fun n => hb (ENat.natCast_ne_top n)⟩
    have h2 := h0.2 (show (0 : ℕ∞) ∈ upperBounds _ from fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (if_neg hx).le)
    have h3 : (if (⊤ : ℕ∞) = ⊤ then (⊤ : ℕ∞) else 0) ≤ 0 := h2
    simp at h3

/-- Example: the nerve of the sets of natural numbers is an object of `PrL`, relative to the
universe above its own. -/
def setNatObj : PresentableObj.{1, 0} :=
  ⟨nerve (Set ℕ), inferInstance,
    PresentableCategorySanity.isPresentable_succ_nerve_enat_and_set_nat.2⟩

/-- The set `{0}` for a set that contains `0` and `1`, and the empty set otherwise. -/
def both (s : Set ℕ) : Set ℕ :=
  fun n => n = 0 ∧ 0 ∈ s ∧ 1 ∈ s

/-- The endomap of the sets of natural numbers that keeps `0` when a set contains `0` and `1`,
and is empty otherwise. -/
noncomputable def bothPoints : setNatObj.carrier ⟶ setNatObj.carrier :=
  nerveMap (Monotone.functor (f := both)
    fun _ _ h _ hn => ⟨hn.1, h hn.2.1, h hn.2.2⟩)

/-- Non-example: the map that keeps `0` when a set contains `0` and `1` carries the empty set to
the empty set and the union of a directed family to the union of the values, but not that of
`{0}` and `{1}`, so no edge of `PrL` has it for value: preserving initial objects and filtered
colimits is not enough. -/
theorem isLUB_directed_and_not_exists_edge_bothPoints :
    (both ∅ = ∅ ∧
      ∀ (S : Set (Set ℕ)) (a : Set ℕ), DirectedOn (· ≤ ·) S → IsLUB S a →
        IsLUB (both '' S)
          (both a)) ∧
    ¬ ∃ s : PrL.{1, 0} _⦋1⦌, PrL.{1, 0}.δ 1 s = vertex setNatObj ∧
      PrL.{1, 0}.δ 0 s = vertex setNatObj ∧ HEq (mapOf s) bothPoints := by
  refine ⟨⟨Set.eq_empty_iff_forall_notMem.2 fun _ hn => hn.2.1, fun S a hS ha => ?_⟩, ?_⟩
  · obtain rfl : a = ⋃₀ S := ha.unique (isLUB_sSup S)
    refine ⟨?_, fun c hc n hn => ?_⟩
    · rintro _ ⟨s, hs, rfl⟩ n ⟨hn, h₀, h₁⟩
      exact ⟨hn, ⟨s, hs, h₀⟩, ⟨s, hs, h₁⟩⟩
    · obtain ⟨rfl, ⟨s, hs, h₀⟩, ⟨t, ht, h₁⟩⟩ := hn
      obtain ⟨r, hr, hsr, htr⟩ := hS s hs t ht
      exact hc ⟨r, hr, rfl⟩ ⟨rfl, hsr h₀, htr h₁⟩
  · rw [exists_edge_iff]
    intro h
    have h0 := (preservesSmallColimits_nerve_iff bothPoints).1 h {{0}, {1}} ({0} ⊔ {1})
      inferInstance isLUB_pair
    have h2 : both ({0} ⊔ {1}) ≤
        ∅ := h0.2 (by
      rintro _ ⟨s, hs, rfl⟩ n ⟨-, h₀, h₁⟩
      rcases hs with rfl | rfl
      · exact Nat.one_ne_zero h₁
      · exact Nat.zero_ne_one h₀)
    exact h2 (show (0 : ℕ) ∈ _ from ⟨rfl, Or.inl rfl, Or.inr rfl⟩)

/-- The identity of a presentable infinity-category is the value of an edge. -/
theorem exists_edge_id (X : PresentableObj.{w, u}) :
    ∃ s : PrL.{w, u} _⦋1⦌, PrL.{w, u}.δ 1 s = vertex X ∧ PrL.{w, u}.δ 0 s = vertex X ∧
      HEq (mapOf s) (𝟙 X.carrier) :=
  (exists_edge_iff _).2 (preservesSmallColimits_id _)

/-! ### Higher simplices -/

/-- Two edges that meet are two faces of a `2`-simplex whose third face is the edge of the
composite map: an inner horn of dimension two has a filler. -/
theorem exists_two_simplex_comp {X Y Z : PresentableObj.{w, u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    ∃ S : PrL.{w, u} _⦋2⦌, PrL.{w, u}.δ 2 S = edge f ∧ PrL.{w, u}.δ 0 S = edge g ∧
      PrL.{w, u}.δ 1 S = edge (f ≫ g) := by
  refine ⟨(CoherentNerve.ofNerve _).app _ (ComposableArrows.mk₂ f g), ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 1) 2
      (ComposableArrows.mk₂ f g)).symm.trans (congrArg _ (nerve.δ₂_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 1) 0
      (ComposableArrows.mk₂ f g)).symm.trans (congrArg _ (nerve.δ₀_mk₂_eq f g))
  · exact (SSet.δ_naturality_apply (CoherentNerve.ofNerve (PresentableObj.{w, u})) (n := 1) 1
      (ComposableArrows.mk₂ f g)).symm.trans (congrArg _ (nerve.δ₁_mk₂_eq f g))

/-- Two parallel maps are joined in `PrL` when they are the faces of a `2`-simplex whose third
face is the edge of an identity. -/
def AreJoined {X Y : PresentableObj.{w, u}} (f g : X ⟶ Y) : Prop :=
  ∃ S : PrL.{w, u} _⦋2⦌, PrL.{w, u}.δ 0 S = edge (𝟙 Y) ∧ PrL.{w, u}.δ 1 S = edge f ∧
    PrL.{w, u}.δ 2 S = edge g

/-- Characterisation of the mapping spaces: two maps are joined exactly when an edge of the
simplicial set of maps between them lies in the mapping space. -/
theorem areJoined_iff {X Y : PresentableObj.{w, u}} (f g : X ⟶ Y) :
    AreJoined f g ↔ ∃ e : (sHom X.carrier Y.carrier) _⦋1⦌, e ∈ (mappingSpace X Y).obj (op ⦋1⦌) ∧
      (sHom X.carrier Y.carrier).δ 1 e = homEquiv' _ _ f.1 ∧
      (sHom X.carrier Y.carrier).δ 0 e = homEquiv' _ _ g.1 := by
  refine (CoherentNerve.exists_two_simplex_iff f g).trans ⟨?_, ?_⟩
  · rintro ⟨⟨e, he⟩, h1, h0⟩
    exact ⟨e, he, congrArg Subtype.val h1, congrArg Subtype.val h0⟩
  · rintro ⟨e, he, h1, h0⟩
    exact ⟨⟨e, he⟩, Subtype.ext h1, Subtype.ext h0⟩

/-- The map of a vertex of the simplicial set of maps is the map that gives it. -/
theorem homEquiv'_eq_mapVertex {X W : SSet.{u}} (G : X ⟶ W) :
    homEquiv' X W G = mapVertex G :=
  (homEquiv' X W).eq_symm_apply.1 (ihomVertexEquiv_mapVertex G).symm

/-- Two points, each under the other. -/
inductive Two : Type u where
  | fst
  | snd

instance : Preorder Two.{u} where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

instance : Nonempty Two.{u} := ⟨.fst⟩

/-- The nerve of two points, each under the other, as an object of `PrL`. -/
def twoObj : PresentableObj.{w, u} :=
  ⟨nerve Two.{u}, inferInstance,
    PresentableCategorySanity.isPresentable_nerve_of_forall_le fun _ _ => trivial⟩

/-- Every map into the nerve of two points, each under the other, preserves small colimits. -/
theorem preservesSmallColimits_two (F : nerve Two.{u} ⟶ nerve Two.{u}) :
    PreservesSmallColimits.{w} F :=
  (preservesSmallColimits_nerve_iff F).2 fun _ _ _ _ =>
    ⟨fun _ _ => trivial, fun _ _ => trivial⟩

/-- The exchange of the two points. -/
noncomputable def swap : Two.{u} ⥤ Two.{u} :=
  Monotone.functor (f := Two.rec Two.snd Two.fst) fun _ _ _ => trivial

/-- Example: two different cocontinuous maps joined by a `2`-simplex, so that `PrL` is not the
nerve of the category of presentable infinity-categories and cocontinuous maps. -/
theorem exists_areJoined_ne :
    ∃ f g : twoObj.{w, u} ⟶ twoObj.{w, u}, f ≠ g ∧ AreJoined f g := by
  let α : 𝟭 Two.{u} ⟶ swap :=
    { app := fun _ => homOfLE trivial, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have : IsIso α := ⟨⟨{ app := fun _ => homOfLE trivial,
                         naturality := fun _ _ _ => Subsingleton.elim _ _ },
    by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩⟩
  refine ⟨⟨nerveMap (𝟭 _), preservesSmallColimits_two _⟩,
    ⟨nerveMap swap, preservesSmallColimits_two _⟩, fun h => ?_, ?_⟩
  · have h' := congrArg (fun F : twoObj.{w, u}.carrier ⟶ twoObj.{w, u}.carrier =>
      nerveEquiv (F.app (op ⦋0⦌) (nerveEquiv.symm Two.fst))) (congrArg Subtype.val h)
    exact Two.noConfusion (show Two.fst.{u} = Two.snd from h')
  · refine (areJoined_iff _ _).2 ⟨mapSimplex (nerveHomotopy α), ⟨fun e => ?_, fun v => ?_⟩, ?_, ?_⟩
    · obtain ⟨H, hH⟩ := mapSimplex_surjective
        ((sHom (nerve Two.{u}) (nerve Two.{u})).map e.op (mapSimplex (nerveHomotopy α)))
      obtain ⟨F, F', β, rfl⟩ := exists_eq_nerveHomotopy H
      have : IsIso β := ⟨⟨{ app := fun _ => homOfLE trivial,
                             naturality := fun _ _ _ => Subsingleton.elim _ _ },
        by ext; exact Subsingleton.elim _ _, by ext; exact Subsingleton.elim _ _⟩⟩
      exact isInvertibleEdge_of_edge_eq (f := Edge.mk' (mapSimplex (nerveHomotopy β))) hH
        (isInvertibleEdge_mapSimplex_nerveHomotopy β)
    · exact preservesSmallColimits_two _
    · exact (δ_one_mapSimplex _).trans
        ((congrArg mapVertex (ι₀_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)
    · exact (δ_zero_mapSimplex _).trans
        ((congrArg mapVertex (ι₁_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)

/-- Composition in `PrL` is not unique: two `2`-simplices with the same first and the same last
edge can have different third edges, so `PrL` is not the nerve of a category. -/
theorem exists_two_simplex_ne_of_faces_eq :
    ∃ S T : PrL.{w, u} _⦋2⦌, PrL.{w, u}.δ 0 S = PrL.{w, u}.δ 0 T ∧
      PrL.{w, u}.δ 2 S = PrL.{w, u}.δ 2 T ∧ PrL.{w, u}.δ 1 S ≠ PrL.{w, u}.δ 1 T := by
  obtain ⟨f, g, hne, S, h0, h1, h2⟩ := exists_areJoined_ne.{w, u}
  obtain ⟨T, t2, t0, t1⟩ := exists_two_simplex_comp g (𝟙 twoObj.{w, u})
  refine ⟨S, T, h0.trans t0.symm, h2.trans t2.symm, fun h => hne ?_⟩
  rw [h1, t1, Category.comp_id] at h
  have h' := CoherentNerve.ofNerve_app_injective _ _ h
  have h3 := Functor.congr_hom h' (homOfLE (Fin.zero_le (1 : Fin 2)))
  exact h3.trans ((Category.id_comp _).trans (Category.comp_id _))

/-- Non-example: different cocontinuous endomaps of the nerve of `ℕ∞` are never joined. -/
theorem eq_of_areJoined_enat {f g : enatObj ⟶ enatObj} (h : AreJoined f g) : f = g := by
  obtain ⟨e, he, h1, h0⟩ := (areJoined_iff f g).1 h
  obtain ⟨H, rfl⟩ := mapSimplex_surjective e
  obtain ⟨F, F', α, rfl⟩ := exists_eq_nerveHomotopy (J := ℕ∞) (D := ℕ∞) H
  have hinv := he.1 (𝟙 _)
  have hiso : IsIso α := (isInvertibleEdge_mapSimplex_nerveHomotopy_iff α).1
    (isInvertibleEdge_of_edge_eq
      (ConcreteCategory.congr_hom ((sHom enatObj.carrier enatObj.carrier).map_id (op ⦋1⦌)) _) hinv)
  have hF : F = F' := CategoryTheory.Functor.ext
    (fun x => le_antisymm (leOfHom (α.app x)) (leOfHom (inv (α.app x))))
    (fun _ _ _ => Subsingleton.elim _ _)
  subst hF
  have hf := (δ_one_mapSimplex (nerveHomotopy α)).symm.trans h1
  have hg := (δ_zero_mapSimplex (nerveHomotopy α)).symm.trans h0
  rw [ι₀_nerveHomotopy] at hf
  rw [ι₁_nerveHomotopy] at hg
  exact Subtype.ext ((homEquiv' _ _).injective (hf.symm.trans hg))

/-- There are cocontinuous endomaps of the nerve of `ℕ∞` that an edge of the simplicial set of
maps joins and that are different: the map to `0` lies under the identity. -/
theorem exists_edge_ne_enat :
    ∃ f g : enatObj ⟶ enatObj, f ≠ g ∧ ∃ e : (sHom enatObj.carrier enatObj.carrier) _⦋1⦌,
      (sHom enatObj.carrier enatObj.carrier).δ 1 e = homEquiv' _ _ f.1 ∧
      (sHom enatObj.carrier enatObj.carrier).δ 0 e = homEquiv' _ _ g.1 := by
  let F : ℕ∞ ⥤ ℕ∞ := Monotone.functor (f := fun _ => (0 : ℕ∞)) monotone_const
  let α : F ⟶ 𝟭 ℕ∞ :=
    { app := fun _ => homOfLE zero_le, naturality := fun _ _ _ => Subsingleton.elim _ _ }
  have hF : PreservesSmallColimits.{1} (nerveMap F) :=
    (preservesSmallColimits_nerve_iff _).2 fun s a _ _ =>
      ⟨by rintro _ ⟨x, -, rfl⟩; exact le_rfl, fun b _ => zero_le⟩
  have hI : PreservesSmallColimits.{1} (nerveMap (𝟭 ℕ∞)) :=
    (preservesSmallColimits_nerve_iff _).2 fun s a _ ha => by
      change IsLUB ((fun x : ℕ∞ => x) '' s) a
      rwa [Set.image_id']
  refine ⟨⟨nerveMap F, hF⟩, ⟨nerveMap (𝟭 _), hI⟩, fun h => ?_,
    mapSimplex (nerveHomotopy α), ?_, ?_⟩
  · have h' := congrArg (fun G : enatObj.carrier ⟶ enatObj.carrier =>
      nerveEquiv (G.app (op ⦋0⦌) (nerveEquiv.symm (⊤ : ℕ∞)))) (congrArg Subtype.val h)
    exact absurd (show (0 : ℕ∞) = ⊤ from h') (by simp)
  · exact (δ_one_mapSimplex _).trans
      ((congrArg mapVertex (ι₀_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)
  · exact (δ_zero_mapSimplex _).trans
      ((congrArg mapVertex (ι₁_nerveHomotopy α)).trans (homEquiv'_eq_mapVertex _).symm)

/-- The case of the source: small means belonging to a universe and large to the next one.  The
objects are then the large presentable infinity-categories, the point among them, and there are
two different cocontinuous maps that a `2`-simplex joins. -/
theorem objects_and_two_simplices_large :
    (∀ (C : SSet.{w + 1}) [C.Quasicategory],
      (∃ v : PrL.{w, w + 1} _⦋0⦌, carrierOf v = C) ↔ IsPresentable.{w} C) ∧
    (∃ v : PrL.{w, w + 1} _⦋0⦌, carrierOf v = Δ[0]) ∧
    ∃ f g : twoObj.{w, w + 1} ⟶ twoObj.{w, w + 1}, f ≠ g ∧ AreJoined f g :=
  ⟨fun C _ => exists_carrierOf_eq_iff C, ⟨vertex pointObj, rfl⟩, exists_areJoined_ne⟩

/-- Non-example in the case of the source: the nerve of the ordinals of the small universe is a
large infinity-category with all small colimits that is no object of `PrL`, as no small set
generates it. -/
theorem not_exists_carrierOf_eq_ordinal :
    ¬ ∃ v : PrL.{0, 1} _⦋0⦌, carrierOf v = nerve Ordinal.{0} :=
  fun h => PresentableCategorySanity.not_isPresentable_nerve_ordinal
    ((exists_carrierOf_eq_iff (nerve Ordinal.{0})).1 h)

/-- The ordinals of the small universe, each element under every other. -/
structure LargePoints : Type 1 where
  /-- The index of the point. -/
  index : Ordinal.{0}

instance : Preorder LargePoints where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- Example in the case of the source: a presentable infinity-category with a set of objects that
is not small, equivalent to the point, is an object of `PrL`. -/
theorem exists_carrierOf_eq_largePoints :
    (∃ v : PrL.{0, 1} _⦋0⦌, carrierOf v = nerve LargePoints) ∧ ¬ Small.{0} LargePoints :=
  haveI : Nonempty LargePoints := ⟨⟨0⟩⟩
  ⟨(exists_carrierOf_eq_iff (nerve LargePoints)).2
      (PresentableCategorySanity.isPresentable_nerve_of_forall_le fun _ _ => trivial),
    fun _ => not_small_ordinal.{0} (small_of_injective (f := LargePoints.mk)
      fun _ _ h => congrArg LargePoints.index h)⟩

/-- Example in the case of the source: the nerve of the category of small types, with many
morphisms and a set of objects that is not small, is a large presentable infinity-category. -/
def typeObj : PresentableObj.{u, u + 1} :=
  ⟨nerve (Type u), inferInstance, PresentableCategorySanity.isPresentable_nerve_type⟩

/-- The endomap of the nerve of the category of small types constant at the point. -/
noncomputable def constPoint : typeObj.{u}.carrier ⟶ typeObj.{u}.carrier :=
  const (nerveEquiv.symm PUnit.{u + 1})

/-- In the case of the source the nerve of the category of small types is an object, its identity
is the value of an edge, and the constant map at the point is not, as it does not carry the
empty type to an initial object. -/
theorem exists_carrierOf_eq_type_and_not_exists_edge_constPoint :
    (∃ v : PrL.{u, u + 1} _⦋0⦌, carrierOf v = nerve (Type u)) ∧
      (∃ s : PrL.{u, u + 1} _⦋1⦌, PrL.{u, u + 1}.δ 1 s = vertex typeObj ∧
        PrL.{u, u + 1}.δ 0 s = vertex typeObj ∧ HEq (mapOf s) (𝟙 typeObj.{u}.carrier)) ∧
      ¬ ∃ s : PrL.{u, u + 1} _⦋1⦌, PrL.{u, u + 1}.δ 1 s = vertex typeObj ∧
        PrL.{u, u + 1}.δ 0 s = vertex typeObj ∧ HEq (mapOf s) constPoint.{u} := by
  refine ⟨⟨vertex typeObj, rfl⟩, exists_edge_id typeObj, ?_⟩
  rw [exists_edge_iff]
  intro h
  let K : SSet.{u + 1} := InfinityCat.DiscreteDiagram.sset (ULift.{u + 1} PEmpty.{u + 1})
  let p : K ⟶ typeObj.{u}.carrier := const (nerveEquiv.symm PUnit.{u + 1})
  have hK : ∀ n, Small.{u} (K.obj n) :=
    fun _ => (inferInstance : Small.{u} (ULift.{u + 1} PEmpty.{u + 1}))
  have hK0 : IsEmpty (K _⦋0⦌) := ⟨fun k => (show ULift.{u + 1} PEmpty.{u + 1} from k).down.elim⟩
  obtain ⟨c, hc⟩ := typeObj.{u}.isPresentable.1 K hK p
  obtain ⟨c', ha, -, hc'⟩ := h K hK p c hc
  have hx : SSet.coconeApex c' = nerveEquiv.symm PUnit.{u + 1} :=
    ha.trans (InitialVertex.const_app_zero _ _)
  have hu := (SSet.isColimitCocone_nerve_iff_infinityCat.{u, u + 1} c').1 hc'
  replace hu := Eq.mp (congrArg (InfinityCat.IsColimitCocone (coconeCylinder c')) hx) hu
  obtain ⟨f, -, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{u, u + 1} (coconeCylinder c')
    (ι₀_coconeCylinder c') ((ι₁_coconeCylinder c').trans (congrArg const hx))
    (α := fun k => hK0.elim k) (fun k => hK0.elim k)).1 hu PEmpty.{u + 1}
    (fun k => hK0.elim k) (fun {k} _ _ => (hK0.false k).elim)
  exact (f PUnit.unit).elim

/-- In the case of the source the map of every edge of `PrL` preserves small colimits. -/
theorem preservesSmallColimits_of_edge_large (s : PrL.{0, 1} _⦋1⦌) :
    PreservesSmallColimits.{0} ((CoherentNerve.underlying s).map
      (CoherentNerve.edgePath (⟨0⟩ : ULift.{1} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))).1 :=
  ((CoherentNerve.underlying s).map _).2

/-- In the case of the source only maps that preserve small colimits are kept: a map that is a
vertex of a mapping space preserves them. -/
theorem preservesSmallColimits_of_mem_mappingSpace_large (X Y : PresentableObj.{0, 1})
    (f : X.carrier ⟶ Y.carrier)
    (hf : homEquiv' X.carrier Y.carrier f ∈ (mappingSpace X Y).obj (op ⦋0⦌)) :
    PreservesSmallColimits.{0} f :=
  (homEquiv'_mem_mappingSpace_iff f).1 hf

/-- Only the core is kept: every edge of a mapping space is invertible in the infinity-category
of maps. -/
theorem isInvertibleEdge_of_mem_mappingSpace (X Y : PresentableObj.{1, 0})
    (e : (sHom X.carrier Y.carrier) _⦋1⦌) (he : e ∈ (mappingSpace X Y).obj (op ⦋1⦌)) :
    IsInvertibleEdge (Edge.mk' e) :=
  isInvertibleEdge_of_edge_eq
    (ConcreteCategory.congr_hom ((sHom X.carrier Y.carrier).map_id (op ⦋1⦌)) _) (he.1 (𝟙 _))

/-- In the case of the source the mapping spaces are not homotopy discrete: the product with a
two-element type has two automorphisms, which are different edges with the same ends in the
mapping space from the infinity-category of small types to itself. -/
theorem exists_two_edges_mappingSpace :
    ∃ e e' : (sHom typeObj.{u}.carrier typeObj.{u}.carrier) _⦋1⦌,
      e ∈ (mappingSpace typeObj.{u} typeObj.{u}).obj (op ⦋1⦌) ∧
      e' ∈ (mappingSpace typeObj.{u} typeObj.{u}).obj (op ⦋1⦌) ∧
      (sHom typeObj.{u}.carrier typeObj.{u}.carrier).δ 1 e =
        (sHom typeObj.{u}.carrier typeObj.{u}.carrier).δ 1 e' ∧
      (sHom typeObj.{u}.carrier typeObj.{u}.carrier).δ 0 e =
        (sHom typeObj.{u}.carrier typeObj.{u}.carrier).δ 0 e' ∧ e ≠ e' :=
  FoundationalLemmas.PrL.exists_two_edges_mappingSpace_type
    PresentableCategorySanity.isPresentable_nerve_type

/-- In the case of the source two different `2`-simplices of `PrL` can have the same three edges:
the mapping spaces are kept, not only their components. -/
theorem exists_two_simplices_same_faces :
    ∃ (f g : typeObj.{u} ⟶ typeObj.{u}) (S T : PrL.{u, u + 1} _⦋2⦌), S ≠ T ∧
      (PrL.{u, u + 1}.δ 0 S = edge (𝟙 typeObj) ∧ PrL.{u, u + 1}.δ 0 T = edge (𝟙 typeObj)) ∧
      (PrL.{u, u + 1}.δ 1 S = edge f ∧ PrL.{u, u + 1}.δ 1 T = edge f) ∧
      (PrL.{u, u + 1}.δ 2 S = edge g ∧ PrL.{u, u + 1}.δ 2 T = edge g) := by
  obtain ⟨e, e', he, he', h1, h0, hne⟩ := exists_two_edges_mappingSpace.{u}
  let a : (sHom typeObj.{u} typeObj.{u}) _⦋1⦌ := ⟨e, he⟩
  let a' : (sHom typeObj.{u} typeObj.{u}) _⦋1⦌ := ⟨e', he'⟩
  let f := (homEquiv' typeObj.{u} typeObj.{u}).symm ((sHom typeObj.{u} typeObj.{u}).δ 1 a)
  let g := (homEquiv' typeObj.{u} typeObj.{u}).symm ((sHom typeObj.{u} typeObj.{u}).δ 0 a)
  have hg : (sHom typeObj.{u} typeObj.{u}).δ 0 a =
      homEquiv' typeObj typeObj (g ≫ 𝟙 typeObj) := by simp [g]
  have hg' : (sHom typeObj.{u} typeObj.{u}).δ 0 a' =
      homEquiv' typeObj typeObj (g ≫ 𝟙 typeObj) := (Subtype.ext h0.symm).trans hg
  refine ⟨f, g, CoherentNerve.triangle g (𝟙 typeObj) a hg,
    CoherentNerve.triangle g (𝟙 typeObj) a' hg',
    fun h => hne (congrArg Subtype.val (CoherentNerve.triangle_injective _ _ hg hg' h)),
    ⟨CoherentNerve.δ_zero_triangle _ _ a hg, CoherentNerve.δ_zero_triangle _ _ a' hg'⟩,
    ⟨CoherentNerve.δ_one_triangle _ _ a hg, (CoherentNerve.δ_one_triangle _ _ a' hg').trans ?_⟩,
    ⟨CoherentNerve.δ_two_triangle _ _ a hg, CoherentNerve.δ_two_triangle _ _ a' hg'⟩⟩
  exact congrArg (fun v => edge ((homEquiv' typeObj.{u} typeObj.{u}).symm v)) (Subtype.ext h1.symm)

/-! ### Truth values -/

/-- A map that preserves small colimits from the point to the truth values takes its value at
falsity, the colimit of the empty diagram. -/
theorem functorOfNerveMap_obj_eq_false (F : nerve (Fibre.{0} 0) ⟶ nerve (Fibre.{0} 1))
    (h : PreservesSmallColimits.{1} F) (x : Fibre.{0} 0) :
    (functorOfNerveMap F).obj x = ⟨fun _ => False⟩ := by
  let K : SSet.{0} := DiscreteDiagram.sset PEmpty.{1}
  let p : K ⟶ nerve (Fibre.{0} 0) := const (nerveEquiv.symm x)
  have hK : ∀ n, Small.{1} (K.obj n) := fun _ => (inferInstance : Small.{1} PEmpty.{1})
  have hK0 : IsEmpty (K _⦋0⦌) := ⟨fun k => (show PEmpty.{1} from k).elim⟩
  obtain ⟨c, hc, -⟩ := PropFam.exists_isColimitCocone_fibre p
  obtain ⟨c', ha, -, hc'⟩ := h K hK p c hc
  have hx : SSet.coconeApex c' = nerveEquiv.symm ((functorOfNerveMap F).obj x) := by
    refine ha.trans ((congrArg (fun z => F.app (op ⦋0⦌) z) ?_).trans
      (Equiv.symm_apply_apply _ _).symm)
    exact nerveEquiv.injective (PropFam.Fibre.ext (funext fun i => i.elim0))
  have hu := (SSet.isColimitCocone_nerve_iff_infinityCat.{0, 0} c').1 hc'
  replace hu := Eq.mp (congrArg (InfinityCat.IsColimitCocone (coconeCylinder c')) hx) hu
  obtain ⟨g, -, -⟩ := (InfinityCat.isColimitCocone_nerve_iff_of_legs.{0, 0} (coconeCylinder c')
    (ι₀_coconeCylinder c') ((ι₁_coconeCylinder c').trans (congrArg const hx))
    (α := fun k => hK0.elim k) (fun k => hK0.elim k)).1 hu ⟨fun _ => False⟩
    (fun k => hK0.elim k) (fun {k} _ _ => (hK0.false k).elim)
  exact PropFam.Fibre.ext (funext fun i => propext ⟨g.down i, False.elim⟩)

/-- Only maps that preserve small colimits are edges: the truth values receive one edge from
the point. -/
theorem eq_of_edges_point_truthValues (X Y : PresentableObj.{1, 0})
    (hX : X.carrier = nerve (Fibre.{0} 0)) (hY : Y.carrier = nerve (Fibre.{0} 1))
    (s t : PrL.{1, 0} _⦋1⦌)
    (hs₁ : PrL.{1, 0}.δ 1 s = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋0⦌)
      (nerveEquiv.symm X))
    (hs₀ : PrL.{1, 0}.δ 0 s = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋0⦌)
      (nerveEquiv.symm Y))
    (ht₁ : PrL.{1, 0}.δ 1 t = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋0⦌)
      (nerveEquiv.symm X))
    (ht₀ : PrL.{1, 0}.δ 0 t = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋0⦌)
      (nerveEquiv.symm Y)) : s = t := by
  obtain ⟨X₁, Y₁, f, rfl⟩ := exists_eq_edge s
  obtain ⟨X₂, Y₂, g, rfl⟩ := exists_eq_edge t
  obtain rfl : X₁ = X := vertex_bijective.1 ((δ_one_edge f).symm.trans hs₁)
  obtain rfl : Y₁ = Y := vertex_bijective.1 ((δ_zero_edge f).symm.trans hs₀)
  obtain rfl : X₂ = X₁ := vertex_bijective.1 ((δ_one_edge g).symm.trans ht₁)
  obtain rfl : Y₂ = Y₁ := vertex_bijective.1 ((δ_zero_edge g).symm.trans ht₀)
  obtain ⟨C, hC⟩ := X₂
  obtain ⟨D, hD⟩ := Y₂
  cases hX
  cases hY
  refine congrArg edge (Subtype.ext ?_)
  refine (nerveMap_functorOfNerveMap f.1).symm.trans ((congrArg nerveMap
    (CategoryTheory.Functor.ext (fun x => ?_) fun _ _ _ => Subsingleton.elim _ _)).trans
      (nerveMap_functorOfNerveMap g.1))
  exact (functorOfNerveMap_obj_eq_false f.1 f.2 x).trans
    (functorOfNerveMap_obj_eq_false g.1 g.2 x).symm

/-- Only invertible transformations are kept: endomaps of the truth values that a `2`-simplex
joins are equal. -/
theorem eq_of_two_simplex_truthValues (X : PresentableObj.{1, 0})
    (hX : X.carrier = nerve (Fibre.{0} 1)) (f g : X ⟶ X)
    (h : ∃ S : PrL.{1, 0} _⦋2⦌,
      PrL.{1, 0}.δ 0 S = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 X)) ∧
      PrL.{1, 0}.δ 1 S = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ f) ∧
      PrL.{1, 0}.δ 2 S = (CoherentNerve.ofNerve PresentableObj.{1, 0}).app (op ⦋1⦌)
        (ComposableArrows.mk₁ g)) : f = g := by
  obtain ⟨e, he, h1, h0⟩ := (areJoined_iff f g).1 h
  obtain ⟨C, hC⟩ := X
  cases hX
  obtain ⟨H, rfl⟩ := mapSimplex_surjective e
  obtain ⟨F, F', α, rfl⟩ := exists_eq_nerveHomotopy (J := Fibre.{0} 1) (D := Fibre.{0} 1) H
  have hiso : IsIso α := (isInvertibleEdge_mapSimplex_nerveHomotopy_iff α).1
    (isInvertibleEdge_of_edge_eq (ConcreteCategory.congr_hom
      ((sHom (nerve (Fibre.{0} 1)) (nerve (Fibre.{0} 1))).map_id (op ⦋1⦌)) _) (he.1 (𝟙 _)))
  have hF : F = F' := CategoryTheory.Functor.ext
    (fun x => PropFam.Fibre.ext (funext fun i =>
      propext ⟨(α.app x).down i, ((inv α).app x).down i⟩))
    (fun _ _ _ => Subsingleton.elim _ _)
  subst hF
  have hf := (δ_one_mapSimplex (nerveHomotopy α)).symm.trans h1
  have hg := (δ_zero_mapSimplex (nerveHomotopy α)).symm.trans h0
  rw [ι₀_nerveHomotopy] at hf
  rw [ι₁_nerveHomotopy] at hg
  exact Subtype.ext ((homEquiv' _ _).injective (hf.symm.trans hg))

/-! ### The infinity-category and the adjoint functor theorem -/

/-- Every inner horn of `PrL` has a filler: it is an infinity-category. -/
theorem quasicategory : Quasicategory PrL.{w, u} :=
  FoundationalLemmas.PrL.quasicategory_prL

/-- A map of presentable infinity-categories is the value of an edge of `PrL` exactly when it has
a right adjoint, as the adjoint functor theorem says. -/
theorem exists_edge_iff_exists_adjunction {X Y : PresentableObj.{w, u}}
    (f : X.carrier ⟶ Y.carrier) :
    (∃ s : PrL.{w, u} _⦋1⦌, PrL.{w, u}.δ 1 s = vertex X ∧ PrL.{w, u}.δ 0 s = vertex Y ∧
      HEq (mapOf s) f) ↔
      ∃ g : (⟨Y.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶ ⟨X.carrier, inferInstance⟩,
        Nonempty (InfinityCat.Adjunction
          (ObjectProperty.homMk f : (⟨X.carrier, inferInstance⟩ : SSet.QCat.{u}) ⟶
            ⟨Y.carrier, inferInstance⟩) g) :=
  (exists_edge_iff f).trans (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction f)

/-- The equivalences of `PrL` are the equivalences of infinity-categories: the edge of a map is
invertible exactly when the map is an equivalence. -/
theorem isInvertibleEdge_edge_iff {X Y : PresentableObj.{w, u}} (f : X ⟶ Y) :
    IsInvertibleEdge (Edge.mk (edge f) (δ_one_edge f) (δ_zero_edge f)) ↔
      IsEquivalence (f.1 : X.carrier ⟶ Y.carrier) :=
  FoundationalLemmas.PrL.isInvertibleEdge_ofNerve_iff f

/-- The mapping space is a union of components of the core: a simplex of the core of the
infinity-category of maps lies in it as soon as one of its vertices preserves small colimits, and
then all of them do. -/
theorem mem_mappingSpace_iff_exists_vertex {X Y : PresentableObj.{w, u}}
    {Δ : SimplexCategoryᵒᵖ} {s : (sHom X.carrier Y.carrier).obj Δ} :
    s ∈ (mappingSpace X Y).obj Δ ↔ s ∈ (core (sHom X.carrier Y.carrier)).obj Δ ∧
      ∃ v : ⦋0⦌ ⟶ Δ.unop, PreservesSmallColimits.{w}
        ((homEquiv' X.carrier Y.carrier).symm ((sHom X.carrier Y.carrier).map v.op s)) :=
  FoundationalLemmas.PrL.mem_mappingSpace_iff_exists

/-- The mapping spaces of `PrL` are full on the maps in the core: two parallel maps are joined in
`PrL` exactly when an invertible edge of the infinity-category of maps runs from the one to the
other. -/
theorem areJoined_iff_exists_isInvertibleEdge {X Y : PresentableObj.{w, u}} (f g : X ⟶ Y) :
    AreJoined f g ↔ ∃ e : (sHom X.carrier Y.carrier) _⦋1⦌, IsInvertibleEdge (Edge.mk' e) ∧
      (sHom X.carrier Y.carrier).δ 1 e = homEquiv' _ _ f.1 ∧
      (sHom X.carrier Y.carrier).δ 0 e = homEquiv' _ _ g.1 := by
  refine (areJoined_iff f g).trans (exists_congr fun e => ⟨?_, ?_⟩)
  · exact fun ⟨he, h⟩ => ⟨(ClassifyingDiagramSanity.mem_core_obj_one_iff _ e).1 he.1, h⟩
  · rintro ⟨he, h1, h0⟩
    refine ⟨mem_mappingSpace_iff_exists_vertex.2
      ⟨(ClassifyingDiagramSanity.mem_core_obj_one_iff _ e).2 he,
        SimplexCategory.δ 1, ?_⟩, h1, h0⟩
    rw [show (sHom X.carrier Y.carrier).map (SimplexCategory.δ 1).op e =
      homEquiv' X.carrier Y.carrier f.1 from h1, Equiv.symm_apply_apply]
    exact f.2

/-- The edges of `PrL` are closed under equivalence of maps: a map at the end of an invertible
edge of the infinity-category of maps from the value of an edge is the value of an edge. -/
theorem exists_edge_of_isInvertibleEdge {X Y : PresentableObj.{w, u}} (f : X ⟶ Y)
    {g : X.carrier ⟶ Y.carrier} (e : (sHom X.carrier Y.carrier) _⦋1⦌)
    (he : IsInvertibleEdge (Edge.mk' e))
    (h1 : (sHom X.carrier Y.carrier).δ 1 e = homEquiv' _ _ f.1)
    (h0 : (sHom X.carrier Y.carrier).δ 0 e = homEquiv' _ _ g) :
    ∃ s : PrL.{w, u} _⦋1⦌, PrL.{w, u}.δ 1 s = vertex X ∧ PrL.{w, u}.δ 0 s = vertex Y ∧
      HEq (mapOf s) g := by
  refine (exists_edge_iff g).2 ?_
  have h : e ∈ (mappingSpace X Y).obj (op ⦋1⦌) := mem_mappingSpace_iff_exists_vertex.2
    ⟨(ClassifyingDiagramSanity.mem_core_obj_one_iff _ e).2 he, SimplexCategory.δ 1, by
      rw [show (sHom X.carrier Y.carrier).map (SimplexCategory.δ 1).op e =
        homEquiv' X.carrier Y.carrier f.1 from h1, Equiv.symm_apply_apply]
      exact f.2⟩
  have := h.2 (SimplexCategory.δ 0)
  rw [Set.mem_ofPred_eq, show (sHom X.carrier Y.carrier).map (SimplexCategory.δ 0).op e =
    homEquiv' X.carrier Y.carrier g from h0, Equiv.symm_apply_apply] at this
  exact this

end InfinityCat.PrLSanity
