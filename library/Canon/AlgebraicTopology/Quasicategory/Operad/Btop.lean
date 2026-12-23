import Canon.Geometry.Manifold.Topological.Germ
import Canon.AlgebraicTopology.Quasicategory.Operad.Basic
import Canon.AlgebraicTopology.Quasicategory.Operad.Approximation
import Canon.AlgebraicTopology.Operad.LittleCubes
import Canon.AlgebraicTopology.Quasicategory.Operad.LittleCubes
import Mathlib.CategoryTheory.Widesubcategory
import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import Canon.Topology.Stratified.VariFramed

universe u v w w'

open CategoryTheory Simplicial Topology Filter Opposite MonoidalCategory

noncomputable section

/-- Euclidean `k`-space `ℝᵏ`. -/
local notation "𝔼" k:max => EuclideanSpace ℝ (Fin k)

namespace CategoryTheory.Amalg

variable {J : Type u} [Category.{v} J]

/-- Morphisms of `J^⨿` whose components `S(f_a)` are injective with pairwise disjoint images in
each fibre of the underlying map of `Fin∗`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def disjointImages (S : J ⥤ Type w) : MorphismProperty (Amalg J) := fun I K f =>
  (∀ a j (e : I.obj a ⟶ K.obj j), f a = some ⟨j, e⟩ → Function.Injective (S.map e)) ∧
    ∀ a b j (e : I.obj a ⟶ K.obj j) (e' : I.obj b ⟶ K.obj j), a ≠ b →
      f a = some ⟨j, e⟩ → f b = some ⟨j, e'⟩ →
        Disjoint (Set.range (S.map e)) (Set.range (S.map e'))

/-- Disjoint-image morphisms contain the identities and compose.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance (S : J ⥤ Type w) : (disjointImages S).IsMultiplicative where
  id_mem I := ⟨fun a j e h => by
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 (Option.some.inj h)
      cases eq_of_heq h
      exact fun x y hxy => by simpa only [Functor.map_id, types_id_apply] using hxy,
    fun a b j _ _ hab ha hb => absurd ((Sigma.mk.inj_iff.1 (Option.some.inj ha)).1.trans
      (Sigma.mk.inj_iff.1 (Option.some.inj hb)).1.symm) hab⟩
  comp_mem {I K L} f g hf hg := by
    have key : ∀ a l (e : I.obj a ⟶ L.obj l), (f ≫ g) a = some ⟨l, e⟩ →
        ∃ (j : Fin K.len) (p : I.obj a ⟶ K.obj j) (q : K.obj j ⟶ L.obj l),
          f a = some ⟨j, p⟩ ∧ g j = some ⟨l, q⟩ ∧ e = p ≫ q := by
      intro a l e h
      change Option.bind (f a) _ = _ at h
      rcases hfa : f a with _ | ⟨j, p⟩ <;> rw [hfa] at h
      · simp only [Option.bind_none, reduceCtorEq] at h
      change Option.map _ (g j) = _ at h
      rcases hgj : g j with _ | ⟨l', q⟩ <;> rw [hgj] at h
      · simp only [Option.map_none, reduceCtorEq] at h
      cases Option.some.inj h
      exact ⟨j, p, q, rfl, hgj, rfl⟩
    refine ⟨fun a l e h => ?_, fun a b l e e' hab ha hb => ?_⟩
    · obtain ⟨j, p, q, hp, hq, rfl⟩ := key a l e h
      rw [Functor.map_comp]
      exact (hg.1 j l q hq).comp (hf.1 a j p hp)
    · obtain ⟨j, p, q, hp, hq, rfl⟩ := key a l e ha
      obtain ⟨j', p', q', hp', hq', rfl⟩ := key b l e' hb
      rw [Set.disjoint_left]
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      simp only [Functor.map_comp, types_comp_apply] at hy
      by_cases hj : j = j'
      · subst hj
        obtain rfl : q = q' :=
          eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj (hq.symm.trans hq'))).2
        exact Set.disjoint_left.1 (hf.2 a b j p p' hab hp hp') (Set.mem_range_self x)
          (Set.mem_range.2 ⟨y, hg.1 j l q hq hy⟩)
      · exact Set.disjoint_left.1 (hg.2 j j' l q q' hj hq hq') (Set.mem_range_self _)
          (Set.mem_range.2 ⟨_, hy⟩)

/-- The wide subcategory of `J^⨿` on the disjoint-image morphisms.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev DisjointImages (S : J ⥤ Type w) : Type u := WideSubcategory (disjointImages S)

/-- `Hom(I, K)` of `J^⨿` topologised inside `∏_a (⊔_j Hom(I_a, K_j) ⊔ ∗)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance [∀ X Y : J, TopologicalSpace (X ⟶ Y)] (I K : Amalg J) : TopologicalSpace (I ⟶ K) :=
  .induced (fun f a => Equiv.optionEquivSumPUnit.{0} _ (f a)) inferInstance

/-- The subspace topology on the hom-sets of `DisjointImages S`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance [∀ X Y : J, TopologicalSpace (X ⟶ Y)] (S : J ⥤ Type w) (X Y : DisjointImages S) :
    TopologicalSpace (X ⟶ Y) := .induced (fun f => f.hom) inferInstance

/-- `G^⨿ : J^⨿ → C^⨿` on disjoint-image morphisms, when `G` carries `S'`-injective maps and
`S'`-disjoint pairs to `S`-injective maps and `S`-disjoint pairs.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
def DisjointImages.map {C : Type*} [Category C] (G : J ⥤ C) {S' : J ⥤ Type w}
    {S : C ⥤ Type w'} (hinj : ∀ {X Z : J} (e : X ⟶ Z), Function.Injective (S'.map e) →
      Function.Injective (S.map (G.map e)))
    (hdisj : ∀ {X X' Z : J} (e : X ⟶ Z) (e' : X' ⟶ Z),
      Disjoint (Set.range (S'.map e)) (Set.range (S'.map e')) →
        Disjoint (Set.range (S.map (G.map e))) (Set.range (S.map (G.map e')))) :
    DisjointImages S' ⥤ DisjointImages S where
  obj I := ⟨⟨I.obj.len, G.obj ∘ I.obj.obj⟩⟩
  map f := ⟨fun a => (f.hom a).map fun p => ⟨p.1, G.map p.2⟩, by
    refine ⟨fun a j e h => ?_, fun a b j e e' hab ha hb => ?_⟩
    · change Option.map _ (f.hom a) = _ at h
      rcases hfa : f.hom a with _ | ⟨j', p⟩ <;> rw [hfa] at h
      · simp only [Option.map_none, reduceCtorEq] at h
      cases Option.some.inj h
      exact hinj p (f.2.1 a _ p hfa)
    · change Option.map _ (f.hom a) = _ at ha
      change Option.map _ (f.hom b) = _ at hb
      rcases hfa : f.hom a with _ | ⟨j₁, p⟩ <;> rw [hfa] at ha
      · simp only [Option.map_none, reduceCtorEq] at ha
      rcases hfb : f.hom b with _ | ⟨j₂, p'⟩ <;> rw [hfb] at hb
      · simp only [Option.map_none, reduceCtorEq] at hb
      cases Option.some.inj ha; cases Option.some.inj hb
      exact hdisj p p' (f.2.2 a b _ p p' hab hfa hfb)⟩
  map_id I := WideSubcategory.hom_ext _ (funext fun a =>
    congrArg some (Sigma.ext rfl (heq_of_eq (G.map_id _))))
  map_comp f g := WideSubcategory.hom_ext _ (funext fun a => by
    change Option.map _ (Option.bind (f.hom a) _) = Option.bind (Option.map _ (f.hom a)) _
    rcases f.hom a with _ | ⟨j, p⟩
    · rfl
    change Option.map _ (Option.map _ (g.hom j)) = Option.map _ (Option.map _ (g.hom j))
    rcases g.hom j with _ | ⟨l, q⟩
    · rfl
    exact congrArg some (Sigma.ext rfl (heq_of_eq (G.map_comp p q))))

end CategoryTheory.Amalg

namespace CategoryTheory

/-- A category whose hom-sets are topologised, with continuous composition, as a
`TopCat`-enriched category (a topological category); identities are constant maps, hence
continuous.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev EnrichedCategory.ofContinuousComp (C : Type u) [Category.{v} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
    (h : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    EnrichedCategory TopCat.{v} C where
  Hom X Y := TopCat.of (X ⟶ Y)
  id X := TopCat.ofHom ⟨fun _ => 𝟙 X, continuous_const⟩
  comp X Y Z := TopCat.ofHom ⟨fun p => p.1 ≫ p.2, h X Y Z⟩
  id_comp X Y := by ext x; exact Category.id_comp x
  comp_id X Y := by ext x; exact Category.comp_id x
  assoc W X Y Z := by ext x; exact Category.assoc x.1 x.2.1 x.2.2

/-- A functor of topological categories that is continuous on hom-spaces, as a
`TopCat`-enriched functor.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def EnrichedFunctor.ofContinuousMap {C : Type u} [Category.{v} C] {D : Type w}
    [Category.{v} D] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] [∀ X Y : D, TopologicalSpace (X ⟶ Y)]
    (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (hD : ∀ X Y Z : D, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (F : C ⥤ D)
    (hF : ∀ X Y : C, Continuous (F.map : (X ⟶ Y) → _)) :
    letI := EnrichedCategory.ofContinuousComp C hC
    letI := EnrichedCategory.ofContinuousComp D hD
    EnrichedFunctor TopCat.{v} C D :=
  letI := EnrichedCategory.ofContinuousComp C hC
  letI := EnrichedCategory.ofContinuousComp D hD
  { obj := F.obj
    map X Y := TopCat.ofHom ⟨F.map, hF X Y⟩
    map_id X := by ext x; exact F.map_id X
    map_comp X Y Z := by ext x; exact F.map_comp x.1 x.2 }

/-- The homotopy coherent nerve `N(C)` of a topological category `C`: `Sing` on hom-spaces
(Mathlib's `TransportEnrichment` along `TopCat.toSSet`), then Mathlib's `SimplicialNerve`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev topCoherentNerve (C : Type u) [EnrichedCategory TopCat.{v} C] : SSet.{max u v} :=
  SimplicialNerve (ForgetEnrichment SSet.{v} (TransportEnrichment TopCat.toSSet.{v} C))

/-- `N(F) : N(C) → N(D)` for a `TopCat`-enriched functor `F`: Canon's `SimplicialNerve.map` of
`Sing(F)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def topCoherentNerve.map {C D : Type u} [EnrichedCategory TopCat.{v} C]
    [EnrichedCategory TopCat.{v} D] (F : EnrichedFunctor TopCat.{v} C D) :
    topCoherentNerve C ⟶ topCoherentNerve D :=
  SimplicialNerve.map (F.transport TopCat.toSSet)

/-- A category `D` with discrete hom-spaces (a type synonym), the locally discrete topological
category through which a nerve maps to `N(D)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def LocallyDiscreteTop (D : Type u) : Type u := D
namespace LocallyDiscreteTop
variable (D : Type u) [Category.{v} D]
/-- The category structure of `D`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance : Category.{v} (LocallyDiscreteTop D) := inferInstanceAs (Category D)
/-- The discrete topology on the hom-sets.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance (X Y : LocallyDiscreteTop D) : TopologicalSpace (X ⟶ Y) := ⊥
/-- The hom-spaces are discrete.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance (X Y : LocallyDiscreteTop D) : DiscreteTopology (X ⟶ Y) := ⟨rfl⟩

/-- Composition is continuous on discrete hom-spaces.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem continuous_comp (X Y Z : LocallyDiscreteTop D) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := continuous_of_discreteTopology

/-- `D` as a locally discrete topological category.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance : EnrichedCategory TopCat.{v} (LocallyDiscreteTop D) :=
  EnrichedCategory.ofContinuousComp _ (continuous_comp D)

variable {D}

/-- The full interval `[i, j]`, a vertex of the hom-complex `i → j` of the thickening.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def fullHom {J : Type*} [LinearOrder J] (i j : J) (h : i ≤ j) :
    (⟨i⟩ : SimplicialThickening J) ⟶ ⟨j⟩ :=
  show SimplicialThickening.Path i j from
  { I := Set.Icc i j
    left := ⟨le_rfl, h⟩
    right := ⟨h, le_rfl⟩
    left_le _ hk := hk.1
    le_right _ hk := hk.2 }

/-- The full interval `[i, i]` is the identity path `{i}`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem fullHom_self {J : Type*} [LinearOrder J] (i : J) :
    fullHom i i le_rfl = 𝟙 _ :=
  SimplicialThickening.Path.ext (Set.Icc_self _)

/-- `[i, j] ∪ [j, k] = [i, k]`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem fullHom_comp {J : Type*} [LinearOrder J] {i j k : J} (hij : i ≤ j) (hjk : j ≤ k) :
    fullHom i j hij ≫ fullHom j k hjk = fullHom i k (hij.trans hjk) :=
  SimplicialThickening.Path.ext (Set.Icc_union_Icc_eq_Icc hij hjk)

variable {n : ℕ} (σ : (topCoherentNerve (LocallyDiscreteTop D)) _⦋n⦌)

/-- The vertex `σ(i)` of an `n`-simplex.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev vert (i : Fin (n + 1)) : D := σ.obj ⟨⟨i⟩⟩

/-- The edge `σ(i) → σ(j)` of an `n`-simplex, read off at the full interval.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def edge (i j : Fin (n + 1)) (h : i ≤ j) : vert σ i ⟶ vert σ j :=
  TopCat.toSSetObj₀Equiv ((σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌)
    (nerveEquiv.symm (fullHom (⟨i⟩ : ULift (Fin (n + 1))) ⟨j⟩ h)))

/-- The edge `σ(i) → σ(i)` is the identity.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem edge_id (i : Fin (n + 1)) : edge σ i i le_rfl = 𝟙 _ := by
  have h := congrArg (fun f => TopCat.toSSetObj₀Equiv ((f.app (op ⦋0⦌)) PUnit.unit))
    (σ.map_id ⟨⟨i⟩⟩)
  refine ((congrArg (fun p => TopCat.toSSetObj₀Equiv ((σ.map ⟨⟨i⟩⟩ ⟨⟨i⟩⟩).app (op ⦋0⦌)
    (nerveEquiv.symm p))) (fullHom_self _)).trans h).trans ?_
  rfl

/-- The vertex of `Sing` at a pair of vertices is the pair of their points.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem vtx_μ (X Y : TopCat.{v}) (A : (TopCat.toSSet.obj X) _⦋0⦌)
    (B : (TopCat.toSSet.obj Y) _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((Functor.LaxMonoidal.μ TopCat.toSSet X Y).app (op ⦋0⦌) (A, B)) =
      ((TopCat.toSSetObj₀Equiv A, TopCat.toSSetObj₀Equiv B) : X × Y) :=
  Prod.ext (congrArg (fun f : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj X =>
      TopCat.toSSetObj₀Equiv (f.app (op ⦋0⦌) (A, B))) (Functor.Monoidal.μ_fst TopCat.toSSet X Y))
    (congrArg (fun f : TopCat.toSSet.obj X ⊗ TopCat.toSSet.obj Y ⟶ TopCat.toSSet.obj Y =>
      TopCat.toSSetObj₀Equiv (f.app (op ⦋0⦌) (A, B))) (Functor.Monoidal.μ_snd TopCat.toSSet X Y))

/-- Composition of `Sing(D)` on vertices is composition in `D`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem vtx_eComp (X Y Z : LocallyDiscreteTop D)
    (A : (TopCat.toSSet.obj (TopCat.of (X ⟶ Y))) _⦋0⦌)
    (B : (TopCat.toSSet.obj (TopCat.of (Y ⟶ Z))) _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((eComp SSet.{v}
      (C := TransportEnrichment TopCat.toSSet.{v} (LocallyDiscreteTop D)) X Y Z).app
        (op ⦋0⦌) (A, B)) =
      (show X ⟶ Y from TopCat.toSSetObj₀Equiv A) ≫ (show Y ⟶ Z from TopCat.toSSetObj₀Equiv B) :=
  congrArg (fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (vtx_μ (TopCat.of (X ⟶ Y)) (TopCat.of (Y ⟶ Z)) A B)

/-- The edges of a simplex compose: `σ(i → j) ≫ σ(j → k) = σ(i → k)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem edge_comp (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k) :
    edge σ i j hij ≫ edge σ j k hjk = edge σ i k (hij.trans hjk) := by
  let p := fullHom (⟨i⟩ : ULift (Fin (n + 1))) ⟨j⟩ hij
  let q := fullHom (⟨j⟩ : ULift (Fin (n + 1))) ⟨k⟩ hjk
  have t : (eComp SSet.{v} (⟨⟨i⟩⟩ : SimplicialThickening (ULift (Fin (n + 1)))) ⟨⟨j⟩⟩
      ⟨⟨k⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p, nerveEquiv.symm q) = nerveEquiv.symm (p ≫ q) :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  have h : TopCat.toSSetObj₀Equiv ((σ.map ⟨⟨i⟩⟩ ⟨⟨k⟩⟩).app (op ⦋0⦌) ((eComp SSet.{v}
      (⟨⟨i⟩⟩ : SimplicialThickening (ULift (Fin (n + 1)))) ⟨⟨j⟩⟩ ⟨⟨k⟩⟩).app (op ⦋0⦌)
        (nerveEquiv.symm p, nerveEquiv.symm q))) =
      TopCat.toSSetObj₀Equiv ((eComp SSet.{v} _ _ _).app (op ⦋0⦌)
        ((σ.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm p),
          (σ.map ⟨⟨j⟩⟩ ⟨⟨k⟩⟩).app (op ⦋0⦌) (nerveEquiv.symm q))) :=
    congrArg (fun f => TopCat.toSSetObj₀Equiv ((f.app (op ⦋0⦌))
      (nerveEquiv.symm p, nerveEquiv.symm q))) (σ.map_comp ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨k⟩⟩)
  rw [t, fullHom_comp] at h
  exact (vtx_eComp (vert σ i) (vert σ j) (vert σ k) _ _).symm.trans h.symm

/-- The edges of an `n`-simplex, as a diagram `[n] → D`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def toArrows : ComposableArrows D n where
  obj i := vert σ i
  map {i j} h := edge σ i j (leOfHom h)
  map_id i := edge_id σ i
  map_comp {i j k} f g := (edge_comp σ i j k (leOfHom f) (leOfHom g)).symm

omit [Category.{v} D] in
/-- An edge of `Sing(X)` for `X` discrete has equal endpoints (`|Δ¹|` is connected).
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem vtx_δ_eq {X : TopCat.{v}} [DiscreteTopology X] (s : (TopCat.toSSet.obj X) _⦋1⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 0 s) =
      TopCat.toSSetObj₀Equiv ((TopCat.toSSet.obj X).δ 1 s) :=
  PreconnectedSpace.constant inferInstance (TopCat.toSSetObjEquiv X _ s).continuous

/-- For `D` locally discrete, a simplicial functor `C[J] → Sing(D)` takes the same value on
comparable vertices `p ⊆ q` of a hom-complex of `C[J]`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem vtx_eq_of_le {J : Type v} [LinearOrder J] {x y : SimplicialThickening J}
    (σ : EnrichedFunctor SSet.{v} (SimplicialThickening J) (ForgetEnrichment SSet.{v}
      (TransportEnrichment TopCat.toSSet.{v} (LocallyDiscreteTop D))))
    (p q : x ⟶ y) (hpq : p.I ⊆ q.I) :
    TopCat.toSSetObj₀Equiv ((σ.map x y).app (op ⦋0⦌) (nerveEquiv.symm p)) =
      TopCat.toSSetObj₀Equiv ((σ.map x y).app (op ⦋0⦌) (nerveEquiv.symm q)) := by
  let e : (nerve (x ⟶ y)) _⦋1⦌ := ComposableArrows.mk₁ (⟨⟨⟨hpq⟩⟩⟩ : p ⟶ q)
  have h0 : (nerve (x ⟶ y)).δ 0 e = nerveEquiv.symm q :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  have h1 : (nerve (x ⟶ y)).δ 1 e = nerveEquiv.symm p :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  have n0 := congrArg (fun f => TopCat.toSSetObj₀Equiv (f e))
    ((σ.map x y).naturality (SimplexCategory.δ (0 : Fin 2)).op)
  have n1 := congrArg (fun f => TopCat.toSSetObj₀Equiv (f e))
    ((σ.map x y).naturality (SimplexCategory.δ (1 : Fin 2)).op)
  have : DiscreteTopology (EnrichedCategory.Hom (V := TopCat.{v}) (C := LocallyDiscreteTop D)
    (σ.obj x) (σ.obj y)) := ⟨rfl⟩
  rw [← h0, ← h1]
  exact n1.trans ((vtx_δ_eq (X := EnrichedCategory.Hom (V := TopCat.{v})
    (C := LocallyDiscreteTop D) (σ.obj x) (σ.obj y)) _).symm.trans n0.symm)

/-- The edges of `θ^* σ` are the edges of `σ` at `θ(i) → θ(j)`: the image of `[i, j]` and
`[θ i, θ j]` are comparable.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem edge_map {m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (i j : Fin (m + 1)) (h : i ≤ j) :
    edge ((topCoherentNerve (LocallyDiscreteTop D)).map θ.op σ) i j h =
      edge σ (θ.toOrderHom i) (θ.toOrderHom j) (θ.toOrderHom.monotone h) := by
  let f : ULift.{v} (Fin (m + 1)) →o ULift.{v} (Fin (n + 1)) := θ.toOrderHom.uliftMap
  let F := SimplicialThickening.functorMap f ⟨⟨i⟩⟩ ⟨⟨j⟩⟩
  have hF : (nerveMap F).app (op ⦋0⦌) (nerveEquiv.symm (fullHom (⟨i⟩ : ULift (Fin (m + 1)))
      ⟨j⟩ h)) = nerveEquiv.symm (F.obj (fullHom _ _ h)) :=
    nerveEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
  refine (congrArg (fun x => TopCat.toSSetObj₀Equiv ((σ.map _ _).app (op ⦋0⦌) x)) hF).trans ?_
  refine vtx_eq_of_le σ _ _ ?_
  rintro _ ⟨t, ⟨h1, h2⟩, rfl⟩
  exact ⟨f.monotone h1, f.monotone h2⟩

/-- The component of `toNerve` at `m`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def toNerveApp (m : SimplexCategoryᵒᵖ) (σ : (topCoherentNerve (LocallyDiscreteTop D)).obj m) :
    (nerve D).obj m :=
  toArrows (n := m.unop.len) σ

/-- The comparison `N^coh(D) → N(D)` for `D` with discrete hom-spaces: an `n`-simplex goes to its
edges at the full intervals.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def toNerve : topCoherentNerve (LocallyDiscreteTop D) ⟶ nerve D where
  app m := ↾fun σ => toNerveApp m σ
  naturality {m m'} θ := by
    ext σ
    change toNerveApp m' ((topCoherentNerve (LocallyDiscreteTop D)).map θ σ) =
      (nerve D).map θ (toNerveApp m σ)
    exact Functor.hext (fun _ => rfl) fun i j h => heq_of_eq (edge_map σ θ.unop i j (leOfHom h))

/-- `D ⥤ D` as a functor into the locally discrete synonym.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def of (D : Type u) [Category.{v} D] : D ⥤ LocallyDiscreteTop D := 𝟭 D

/-- The comparison of the coherent nerve of the locally discrete `Fin∗` with `N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def toFinPointedNerve :
    topCoherentNerve (LocallyDiscreteTop FinPointed) ⟶ SSet.finPointedNerve.{0} :=
  toNerve ≫ { app _ := ↾fun σ => ULift.up σ, naturality _ _ _ := rfl }

end LocallyDiscreteTop

namespace Amalg

variable {J : Type u} [Category.{v} J] [∀ X Y : J, TopologicalSpace (X ⟶ Y)]

/-- The component `f ↦ f(a)` of a morphism of `J^⨿` is continuous.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem continuous_component {I K : Amalg J} (a : Fin I.len) :
    Continuous fun f : I ⟶ K => Equiv.optionEquivSumPUnit.{0} _ (f a) :=
  (continuous_apply a).comp (continuous_induced_dom :
    Continuous fun f : I ⟶ K => fun b => Equiv.optionEquivSumPUnit.{0} _ (f b))

/-- Inactivity of an input is an open condition.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem eventually_eq_none {I K : Amalg J} {f₀ : I ⟶ K} {a : Fin I.len} (h : f₀ a = none) :
    ∀ᶠ f in 𝓝 f₀, f a = none := by
  have ho : IsOpen (Set.range (Sum.inr : PUnit.{1} → (Σ j, I.obj a ⟶ K.obj j) ⊕ PUnit.{1})) :=
    isOpen_range_inr
  filter_upwards [(continuous_component a).continuousAt.preimage_mem_nhds
    (ho.mem_nhds ⟨PUnit.unit, by simp only [h]; rfl⟩)] with f ⟨_, hf⟩
  change _ = Equiv.optionEquivSumPUnit.{0} _ (f a) at hf
  rcases hfa : f a with _ | x
  · rfl
  rw [hfa] at hf
  exact absurd hf (by simp only [Equiv.optionEquivSumPUnit_some, reduceCtorEq, not_false_eq_true])

/-- Near a morphism with `f(a) = (j, p)`, the index `j` is locally constant and the component in
`Hom(I_a, K_j)` depends continuously on `f`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem exists_eventually_eq_some {I K : Amalg J} {f₀ : I ⟶ K} {a : Fin I.len}
    {j : Fin K.len} {p₀ : I.obj a ⟶ K.obj j} (h : f₀ a = some ⟨j, p₀⟩) :
    ∃ P : (I ⟶ K) → (I.obj a ⟶ K.obj j), ContinuousAt P f₀ ∧
      ∀ᶠ f in 𝓝 f₀, f a = some ⟨j, P f⟩ := by
  let e : (I.obj a ⟶ K.obj j) → (Σ j, I.obj a ⟶ K.obj j) ⊕ PUnit.{1} := fun p => .inl ⟨j, p⟩
  have he : IsOpenEmbedding e := IsOpenEmbedding.inl.comp IsOpenEmbedding.sigmaMk
  have : Nonempty (I.obj a ⟶ K.obj j) := ⟨p₀⟩
  let φ := he.toOpenPartialHomeomorph
  have hmem : Equiv.optionEquivSumPUnit.{0} _ (f₀ a) ∈ φ.target := by
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target, h]; exact ⟨p₀, rfl⟩
  refine ⟨fun f => φ.symm (Equiv.optionEquivSumPUnit.{0} _ (f a)),
    (φ.continuousAt_symm hmem).comp
      (f := fun f : I ⟶ K => Equiv.optionEquivSumPUnit.{0} _ (f a))
      (continuous_component a).continuousAt, ?_⟩
  filter_upwards [(continuous_component a).continuousAt.preimage_mem_nhds
    (φ.open_target.mem_nhds hmem)] with f hf
  have := φ.right_inv hf
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at this
  change _ = Equiv.optionEquivSumPUnit.{0} _ (f a) at this
  exact (Equiv.optionEquivSumPUnit.{0} _).injective this.symm

/-- Composition in `J^⨿` is continuous when it is in `J`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem continuous_comp
    (hJ : ∀ X Y Z : J, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (I K L : Amalg J) :
    Continuous fun p : (I ⟶ K) × (K ⟶ L) => p.1 ≫ p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun a => continuous_iff_continuousAt.2 ?_)
  rintro ⟨f₀, g₀⟩
  have c0 : ContinuousAt (fun _ : (I ⟶ K) × (K ⟶ L) =>
      (Sum.inr PUnit.unit : (Σ l, I.obj a ⟶ L.obj l) ⊕ PUnit.{1})) (f₀, g₀) := continuousAt_const
  rcases hf : f₀ a with _ | ⟨j, p₀⟩
  · refine c0.congr (EventuallyEq.symm ?_)
    filter_upwards [continuousAt_fst.eventually (eventually_eq_none hf)] with p hp
    change Equiv.optionEquivSumPUnit.{0} _ (Option.bind (p.1 a) _) = _
    rw [hp]; rfl
  rcases hg : g₀ j with _ | ⟨l, q₀⟩
  · refine c0.congr (EventuallyEq.symm ?_)
    obtain ⟨P, -, hP⟩ := exists_eventually_eq_some hf
    filter_upwards [continuousAt_fst.eventually hP,
      continuousAt_snd.eventually (eventually_eq_none hg)] with p hp hq
    change Equiv.optionEquivSumPUnit.{0} _ (Option.bind (p.1 a) _) = _
    rw [hp]
    change Equiv.optionEquivSumPUnit.{0} _ (Option.map _ (p.2 j)) = _
    rw [hq]; rfl
  obtain ⟨P, hPc, hP⟩ := exists_eventually_eq_some hf
  obtain ⟨Q, hQc, hQ⟩ := exists_eventually_eq_some hg
  have hc : ContinuousAt (fun p : (I ⟶ K) × (K ⟶ L) =>
      (Sum.inl ⟨l, P p.1 ≫ Q p.2⟩ : (Σ l, I.obj a ⟶ L.obj l) ⊕ PUnit.{1})) (f₀, g₀) :=
    (continuous_inl.comp continuous_sigmaMk).continuousAt.comp
      ((hJ _ _ _).continuousAt.comp ((hPc.comp continuousAt_fst).prodMk
        (hQc.comp continuousAt_snd)))
  refine hc.congr (EventuallyEq.symm ?_)
  filter_upwards [continuousAt_fst.eventually hP, continuousAt_snd.eventually hQ] with p hp hq
  change Equiv.optionEquivSumPUnit.{0} _ (Option.bind (p.1 a) _) = _
  rw [hp]
  change Equiv.optionEquivSumPUnit.{0} _ (Option.map _ (p.2 j)) = _
  rw [hq]; rfl

/-- Composition in `DisjointImages S` is continuous when it is in `J`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
private theorem DisjointImages.continuous_comp
    (hJ : ∀ X Y Z : J, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (S : J ⥤ Type w) (X Y Z : DisjointImages S) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have h1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.hom :=
    continuous_induced_dom.comp continuous_fst
  have h2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.hom :=
    continuous_induced_dom.comp continuous_snd
  exact continuous_induced_rng.2 ((Amalg.continuous_comp hJ X.obj Y.obj Z.obj).comp
    (h1.prodMk h2))

/-- `G^⨿` on disjoint-image morphisms is continuous on hom-spaces when `G` is.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
private theorem DisjointImages.continuous_map {C : Type*} [Category.{v} C]
    [∀ X Y : C, TopologicalSpace (X ⟶ Y)] (G : J ⥤ C) {S' : J ⥤ Type w} {S : C ⥤ Type w'}
    (hinj : ∀ {X Z : J} (e : X ⟶ Z), Function.Injective (S'.map e) →
      Function.Injective (S.map (G.map e)))
    (hdisj : ∀ {X X' Z : J} (e : X ⟶ Z) (e' : X' ⟶ Z),
      Disjoint (Set.range (S'.map e)) (Set.range (S'.map e')) →
        Disjoint (Set.range (S.map (G.map e))) (Set.range (S.map (G.map e'))))
    (hG : ∀ X Y : J, Continuous (G.map : (X ⟶ Y) → _)) (X Y : DisjointImages S') :
    Continuous ((DisjointImages.map G hinj hdisj).map : (X ⟶ Y) → _) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun a => ?_))
  have hs : Continuous (Sum.map (_root_.Sigma.map (β₂ := fun j => G.obj (X.obj.obj a) ⟶
      G.obj (Y.obj.obj j)) id fun j (p : X.obj.obj a ⟶ Y.obj.obj j) => G.map p)
      (id : PUnit.{1} → PUnit.{1})) :=
    ((continuous_sigma_map (f₁ := id) (τ := fun j => G.obj (X.obj.obj a) ⟶
      G.obj (Y.obj.obj j))).2 fun _ => hG _ _).sumMap continuous_id
  have hc : Continuous fun f : X ⟶ Y => Equiv.optionEquivSumPUnit.{0} _ (f.hom a) :=
    (continuous_component (K := Y.obj) a).comp continuous_induced_dom
  refine (hs.comp hc).congr fun f => ?_
  change Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _ (f.hom a)) =
    Equiv.optionEquivSumPUnit.{0} _ (Option.map _ (f.hom a))
  rcases f.hom a with _ | ⟨j, p⟩ <;> rfl

/-- `Amalg.proj` is locally constant on hom-spaces: continuous into the discrete hom-sets of
`Fin∗`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
private theorem continuous_proj_map (I K : Amalg J) :
    Continuous ((Amalg.proj J ⋙ LocallyDiscreteTop.of FinPointed).map : (I ⟶ K) → _) := by
  have hF : Continuous fun (f : I ⟶ K) (a : Fin I.len) =>
      Sum.map Sigma.fst (id : PUnit.{1} → PUnit.{1}) (Equiv.optionEquivSumPUnit.{0} _ (f a)) :=
    continuous_pi fun a => ((continuous_sigma fun _ => continuous_const).sumMap
      continuous_id).comp (continuous_component a)
  let P := Amalg.proj J ⋙ LocallyDiscreteTop.of FinPointed
  refine ((continuous_of_discreteTopology (f := fun φ : Fin I.len → Fin K.len ⊕ PUnit.{1} =>
    show P.obj I ⟶ P.obj K from FinPointed.ofPartial fun a => (φ a).elim some fun _ => none)).comp
      hF).congr fun f => ?_
  refine congrArg FinPointed.ofPartial (funext fun a => ?_)
  change Sum.elim some (fun _ => none) (Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _ (f a))) =
    (f a).map Sigma.fst
  rcases f a with _ | ⟨j, p⟩ <;> rfl

/-- The projection `N(J)^⨿ → N(Fin∗)` of the topological category `J^⨿` (`J` with continuous
composition): `Amalg.proj` is locally constant on hom-spaces, so it is a topological functor
into the locally discrete `Fin∗`; then the comparison with `N(Fin∗)`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
def nerveProj {J : Type} [Category.{0} J] [∀ X Y : J, TopologicalSpace (X ⟶ Y)]
    (hJ : ∀ X Y Z : J, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    letI := EnrichedCategory.ofContinuousComp (Amalg J) (Amalg.continuous_comp hJ)
    topCoherentNerve (Amalg J) ⟶ SSet.finPointedNerve.{0} :=
  letI := EnrichedCategory.ofContinuousComp (Amalg J) (Amalg.continuous_comp hJ)
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap _ (LocallyDiscreteTop.continuous_comp _)
    (Amalg.proj J ⋙ LocallyDiscreteTop.of FinPointed) (continuous_proj_map)) ≫
    LocallyDiscreteTop.toFinPointedNerve

/-- The projection `N(DisjointImages S) → N(Fin∗)`, through the inclusion into `J^⨿`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def DisjointImages.nerveProj {J : Type} [Category.{0} J] [∀ X Y : J, TopologicalSpace (X ⟶ Y)]
    (hJ : ∀ X Y Z : J, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) (S : J ⥤ Type w) :
    letI := EnrichedCategory.ofContinuousComp _ (DisjointImages.continuous_comp hJ S)
    topCoherentNerve (DisjointImages S) ⟶ SSet.finPointedNerve.{0} :=
  letI := EnrichedCategory.ofContinuousComp _ (DisjointImages.continuous_comp hJ S)
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap _ (LocallyDiscreteTop.continuous_comp _)
    (wideSubcategoryInclusion _ ⋙ Amalg.proj J ⋙ LocallyDiscreteTop.of FinPointed)
    fun _ _ => (continuous_proj_map _ _).comp continuous_induced_dom) ≫
    LocallyDiscreteTop.toFinPointedNerve

end Amalg

end CategoryTheory

namespace Topology

/-- `BTop(k)`: one object, endomorphisms the open embeddings `Emb(ℝᵏ, ℝᵏ)`,
`f ≫ g = g ∘ f`, with `ℝᵏ = EuclideanSpace ℝ (Fin k)`.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
def BTop (_k : ℕ) : Type := Unit

/-- The category structure of `BTop(k)`.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
instance (k : ℕ) : Category (BTop k) where
  Hom _ _ := EmbeddingSpace (𝔼 k) (𝔼 k)
  id _ := ⟨ContinuousMap.id _, .id⟩
  comp f g := ⟨g.1.comp f.1, g.2.comp f.2⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `Emb(ℝᵏ, ℝᵏ)` with its compact-open topology, on the hom-sets of `BTop(k)`.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
instance (k : ℕ) (X Y : BTop k) : TopologicalSpace (X ⟶ Y) :=
  inferInstanceAs (TopologicalSpace (EmbeddingSpace (𝔼 k) (𝔼 k)))

/-- `ℝᵏ` as a functor on `BTop(k)`: `∗ ↦ ℝᵏ`, `f ↦ f`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def BTop.euclidean (k : ℕ) : BTop k ⥤ Type where
  obj _ := 𝔼 k
  map f := ↾f.1
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `BTop(k)^⨿`: the morphisms `⟨m⟩ → ⟨n⟩` are `α` with
`∏_{α(a) ≠ ∗} Emb(ℝᵏ, ℝᵏ)`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
abbrev BTop.Coprod (k : ℕ) : Type := Amalg (BTop k)

/-- `tE⊗_{BTop(k)}`: morphisms `α` with `∏_{i} Emb(ℝᵏ × α⁻¹{i}, ℝᵏ)`, carrier of
`BTop(k)^⊗`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev BTop.Tensor (k : ℕ) : Type := Amalg.DisjointImages (BTop.euclidean k)

/-- The inclusion `BTop(k)^⊗ ↪ BTop(k)^⨿`,
`Emb(ℝᵏ × S, ℝᵏ) ⊆ ∏_S Emb(ℝᵏ, ℝᵏ)`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
def BTop.tensorToCoprod (k : ℕ) : BTop.Tensor k ⥤ BTop.Coprod k :=
  wideSubcategoryInclusion _

/-- The object `⟨n⟩` of `BTop(k)^⊗`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev BTop.obj (k n : ℕ) : BTop.Tensor k := ⟨⟨n, fun _ => ()⟩⟩

/-- `BTop(k) → BTop(k)^⊗`, the fibre over `⟨1⟩` and `id_⟨1⟩`: `f ↦ (id, f)`.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
def BTop.toTensor (k : ℕ) : BTop k ⥤ BTop.Tensor k where
  obj _ := BTop.obj k 1
  map e := ⟨fun _ => some ⟨0, e⟩,
    fun _ _ _ h => by cases Option.some.inj h; exact e.2.injective,
    fun a b _ _ _ hab => absurd (Subsingleton.elim a b) hab⟩
  map_id _ := WideSubcategory.hom_ext _ (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) i 0
    rfl)
  map_comp _ _ := WideSubcategory.hom_ext _ (funext fun _ => rfl)

/-- `E_B^⊗ = BTop(k)^⊗ ×_{BTop(k)^⨿} B^⨿` for `π : B ⥤ BTop(k)`: colours the objects of
`B`.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
abbrev BTop.Assembly {k : ℕ} {B : Type u} [Category.{v} B] (π : B ⥤ BTop k) : Type u :=
  Amalg.DisjointImages (π ⋙ BTop.euclidean k)

/-- The projection `E_B^⊗ → BTop(k)^⊗`.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
def BTop.Assembly.proj {k : ℕ} {B : Type u} [Category.{v} B] (π : B ⥤ BTop k) :
    BTop.Assembly π ⥤ BTop.Tensor k :=
  Amalg.DisjointImages.map π (fun _ h => h) (fun _ _ h => h)

/-- Composition of `BTop(k)` is continuous: composition of maps `ℝᵏ → ℝᵏ` in the
compact-open topology, `ℝᵏ` being locally compact.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
private theorem BTop.continuous_comp (k : ℕ) (X Y Z : BTop k) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  (ContinuousMap.continuous_comp'.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- `BTop(k)` as a topological category.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
instance (k : ℕ) : EnrichedCategory TopCat.{0} (BTop k) :=
  EnrichedCategory.ofContinuousComp _ (BTop.continuous_comp k)

/-- `BTop(k)^⨿` as a topological category.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
instance (k : ℕ) : EnrichedCategory TopCat.{0} (BTop.Coprod k) :=
  EnrichedCategory.ofContinuousComp _ (Amalg.continuous_comp (BTop.continuous_comp k))

/-- `tE⊗_{BTop(k)}` as a topological category: composition is continuous.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
instance (k : ℕ) : EnrichedCategory TopCat.{0} (BTop.Tensor k) :=
  EnrichedCategory.ofContinuousComp _
    (Amalg.DisjointImages.continuous_comp (BTop.continuous_comp k) _)

/-- `E_B^⊗` as a topological category, when composition in `B` is continuous.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
abbrev BTop.Assembly.enrichedCategory {k : ℕ} {B : Type u} [Category.{v} B]
    [∀ X Y : B, TopologicalSpace (X ⟶ Y)] (π : B ⥤ BTop k)
    (hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    EnrichedCategory TopCat.{v} (BTop.Assembly π) :=
  EnrichedCategory.ofContinuousComp _ (Amalg.DisjointImages.continuous_comp hB _)

/-- `BTop(k) = N(BTop(k))`, the coherent nerve of the one-object topological category.
See more: Lurie, Higher Algebra, Notation 5.4.2.6.
Catalogue: ht-not-the-underlying-category-btop-k. -/
abbrev BTop.coherentNerve (k : ℕ) : SSet.{0} := topCoherentNerve (BTop k)

/-- `BTop(k)^⊗ = N(tE⊗_{BTop(k)})`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
abbrev BTop.tensorNerve (k : ℕ) : SSet.{0} := topCoherentNerve (BTop.Tensor k)

/-- The structure map `BTop(k)^⊗ → N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.1.
Catalogue: ht-def-the-operad-btop-k-of-manifold-embeddings. -/
def BTop.tensorProj (k : ℕ) : BTop.tensorNerve k ⟶ SSet.finPointedNerve.{0} :=
  Amalg.DisjointImages.nerveProj (BTop.continuous_comp k) _

/-- `BTop(k)^⨿ = N(BTop(k)^⨿)`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
abbrev BTop.coprodNerve (k : ℕ) : SSet.{0} := topCoherentNerve (BTop.Coprod k)

/-- The structure map `BTop(k)^⨿ → N(Fin∗)`.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
def BTop.coprodProj (k : ℕ) : BTop.coprodNerve k ⟶ SSet.finPointedNerve.{0} :=
  Amalg.nerveProj (BTop.continuous_comp k)

/-- The map `BTop(k)^⊗ → BTop(k)^⨿` of coherent nerves.
See more: Lurie, Higher Algebra, Remark 5.4.2.7.
Catalogue: ht-con-the-product-embedding-variant-operad-btop-k-q. -/
def BTop.tensorToCoprodNerve (k : ℕ) : BTop.tensorNerve k ⟶ BTop.coprodNerve k :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap _ _ (BTop.tensorToCoprod k)
    fun _ _ => continuous_induced_dom)

/-- `E_B^⊗ = N(E_B)`, for `B` with continuous composition: the topological-category model only.
The input is a topological category `B` with a strict functor `π`, not a Kan complex; the print's
Kan fibration `B → BTop(k)` and the continuity of `π` on hom-spaces are not carried here.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
abbrev BTop.Assembly.nerve {k : ℕ} {B : Type u} [Category.{v} B]
    [∀ X Y : B, TopologicalSpace (X ⟶ Y)] (π : B ⥤ BTop k)
    (hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) : SSet.{max u v} :=
  letI := BTop.Assembly.enrichedCategory π hB
  topCoherentNerve (BTop.Assembly π)

/-- The structure map `E_B^⊗ → N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
def BTop.Assembly.finProj {k : ℕ} {B : Type} [Category.{0} B]
    [∀ X Y : B, TopologicalSpace (X ⟶ Y)] (π : B ⥤ BTop k)
    (hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2) :
    BTop.Assembly.nerve π hB ⟶ SSet.finPointedNerve.{0} :=
  Amalg.DisjointImages.nerveProj hB _

/-- `E_B^⊗ → BTop(k)^⊗` on coherent nerves, when `π` is continuous on hom-spaces.
See more: Lurie, Higher Algebra, Definition 5.4.2.10.
Catalogue: ht-def-the-operad-e-b-associated-to-a-classifying-map-b-btop-k. -/
def BTop.Assembly.projNerve {k : ℕ} {B : Type} [Category.{0} B]
    [∀ X Y : B, TopologicalSpace (X ⟶ Y)] (π : B ⥤ BTop k)
    (hB : ∀ X Y Z : B, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)
    (hπ : ∀ X Y : B, Continuous (π.map : (X ⟶ Y) → _)) :
    BTop.Assembly.nerve π hB ⟶ BTop.tensorNerve k :=
  letI := BTop.Assembly.enrichedCategory π hB
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap _ _ (BTop.Assembly.proj π)
    (Amalg.DisjointImages.continuous_map π _ _ hπ))

end Topology

namespace Operad

open Topology

variable {k : ℕ}

/-- The affine homeomorphism `t ↦ (hi - lo) t + lo` of `ℝᵏ` of a little cube.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
def LittleCube.affine (c : LittleCube k) : (Fin k → ℝ) ≃ₜ (Fin k → ℝ) where
  toFun := c.toFun
  invFun t i := (t i - c.lo i) / (c.hi i - c.lo i)
  left_inv t := funext fun i => by
    have := (sub_pos.2 (c.lo_lt_hi i)).ne'
    simp only [LittleCube.toFun, add_sub_cancel_right]; field_simp
  right_inv t := funext fun i => by
    have := (sub_pos.2 (c.lo_lt_hi i)).ne'
    simp only [LittleCube.toFun]; field_simp; ring
  continuous_toFun := continuous_pi fun i => (continuous_const.mul (continuous_apply i)).add
    continuous_const
  continuous_invFun :=
    continuous_pi fun i => ((continuous_apply i).sub continuous_const).div_const _

/-- The open unit cube `(0, 1)ᵏ`: the source's `2ᵏ` in the coordinates of `LittleCube`.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
abbrev LittleCube.unitBox (k : ℕ) : Set (Fin k → ℝ) :=
  (LittleCube.unit : LittleCube k).openBox

/-- A little cube as the open embedding `h⁻¹ ∘ c ∘ h : ℝᵏ → ℝᵏ`, for
`h : ℝᵏ ≃ (0, 1)ᵏ`.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
def LittleCube.toEmbedding (h : 𝔼 k ≃ₜ LittleCube.unitBox k) (c : LittleCube k) :
    EmbeddingSpace (𝔼 k) (𝔼 k) :=
  have hm : Set.MapsTo c.affine (LittleCube.unitBox k) (LittleCube.unitBox k) := fun t ht =>
    Set.mem_univ_pi.2 fun i => by
      have := Set.mem_univ_pi.1 ht i
      simp only [LittleCube.unit, Set.mem_Ioo, Pi.zero_apply, Pi.one_apply] at this ⊢
      have hw := sub_pos.2 (c.lo_lt_hi i)
      change 0 < (c.hi i - c.lo i) * t i + c.lo i ∧ (c.hi i - c.lo i) * t i + c.lo i < 1
      constructor <;> nlinarith [c.zero_le_lo i, c.hi_le_one i]
  ⟨⟨h.symm ∘ Set.MapsTo.restrict _ _ _ hm ∘ h,
      h.symm.continuous.comp ((Continuous.restrict hm c.affine.continuous).comp h.continuous)⟩,
    h.symm.isOpenEmbedding.comp ((c.affine.isOpenEmbedding.restrict hm
      (isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioo)).comp h.isOpenEmbedding)⟩

/-- The inclusion `tE⊗_k → BTop(k)^⊗` over `Fin∗`, for `h : ℝᵏ ≃ (0, 1)ᵏ`:
`⟨n⟩ ↦ ⟨n⟩`, and a morphism `α` with the little cube `c` of each
`a ∉ α⁻¹(∗)` goes to `α` with the open embedding `h⁻¹ ∘ c ∘ h` of each `a`
(rectilinear embeddings among open embeddings).
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
def LittleCubesTensor.toBTop (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    LittleCubesTensor k ⥤ BTop.Tensor k where
  obj n := BTop.obj k n
  map {m n} f := ⟨fun a => ((f : LittleCubesTensor.Hom k m n).1 a).map
      fun p => ⟨p.1, p.2.toEmbedding h⟩,
    fun a j e ha => by
      obtain ⟨p, -, hp⟩ := Option.map_eq_some_iff.1 ha
      cases hp
      exact (p.2.toEmbedding h).2.injective,
    fun a b j e e' hab ha hb => by
      obtain ⟨⟨j₁, c⟩, hfa, hc⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨⟨j₂, d⟩, hfb, hd⟩ := Option.map_eq_some_iff.1 hb
      cases hc
      cases hd
      have key : ∀ (d : LittleCube k) (t : LittleCube.unitBox k), d.affine t.1 ∈ d.openBox :=
        fun d t => Set.mem_univ_pi.2 fun i => by
          have := Set.mem_univ_pi.1 t.2 i
          simp only [LittleCube.unit, Set.mem_Ioo, Pi.zero_apply, Pi.one_apply] at this ⊢
          have hw := sub_pos.2 (d.lo_lt_hi i)
          change d.lo i < (d.hi i - d.lo i) * t.1 i + d.lo i ∧
            (d.hi i - d.lo i) * t.1 i + d.lo i < d.hi i
          constructor <;> nlinarith
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hv : d.affine (h y).1 = c.affine (h x).1 :=
        congrArg Subtype.val (h.symm.injective hy)
      exact Set.disjoint_left.1 (f.2 a b j₁ c d hab hfa hfb) (key _ (h x)) (hv ▸ key _ (h y))⟩
  map_id n := WideSubcategory.hom_ext _ (funext fun a => congrArg some (Sigma.ext rfl
    (heq_of_eq (Subtype.ext (ContinuousMap.ext fun x => by
      change h.symm _ = x
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext (funext fun i => by
        show (LittleCube.unit.hi i - LittleCube.unit.lo i) * (h x).1 i + LittleCube.unit.lo i =
          (h x).1 i
        simp only [LittleCube.unit, Pi.one_apply, Pi.zero_apply, sub_zero, one_mul,
          add_zero]))))))
  map_comp f g := WideSubcategory.hom_ext _ (funext fun a => by
    change Option.map _ (Option.bind (f.1 a) _) = Option.bind (Option.map _ (f.1 a)) _
    rcases f.1 a with _ | ⟨i, c⟩
    · rfl
    change Option.map _ (Option.map _ (g.1 i)) = Option.map _ (Option.map _ (g.1 i))
    rcases g.1 i with _ | ⟨l, d⟩
    · rfl
    refine congrArg some (Sigma.ext rfl (heq_of_eq (Subtype.ext (ContinuousMap.ext fun x => ?_))))
    change h.symm _ = h.symm (Set.MapsTo.restrict _ _ _ _ (h (h.symm _)))
    rw [Homeomorph.apply_symm_apply]
    refine congrArg h.symm (Subtype.ext (funext fun i => ?_))
    show ((d.comp c).hi i - (d.comp c).lo i) * (h x).1 i + (d.comp c).lo i =
      (d.hi i - d.lo i) * ((c.hi i - c.lo i) * (h x).1 i + c.lo i) + d.lo i
    simp only [LittleCube.comp]
    ring)

/-- `E_k(n) → Mul_{BTop(k)^⊗}(⟨n⟩, ⟨1⟩)`, the component of `tE⊗_k → BTop(k)^⊗` on
the operations with one output: rectilinear embeddings among open embeddings via `h`.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
def littleCubesToBTop (h : 𝔼 k ≃ₜ LittleCube.unitBox k) {n : ℕ}
    (c : (littleCubes k).ops n) : BTop.obj k n ⟶ BTop.obj k 1 :=
  (LittleCubesTensor.toBTop h).map (X := show LittleCubesTensor k from n)
    (Y := show LittleCubesTensor k from (1 : ℕ)) (show LittleCubesTensor.Hom k n 1 from
      ⟨fun a => some (0, c.1 a), fun a b _ _ _ hab ha hb => by
        cases Option.some.inj ha
        cases Option.some.inj hb
        exact c.2 hab⟩)

/-- Composition of little cubes is continuous in both cubes (corners depend polynomially).
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCube.continuous_comp :
    Continuous fun p : LittleCube k × LittleCube k => p.1.comp p.2 := by
  have h0 : Continuous fun c : LittleCube k => (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube k => c.lo := continuous_fst.comp h0
  have hhi : Continuous fun c : LittleCube k => c.hi := continuous_snd.comp h0
  exact continuous_induced_rng.2 <|
    .prodMk (continuous_pi fun i => by simp only [LittleCube.comp]; fun_prop)
      (continuous_pi fun i => by simp only [LittleCube.comp]; fun_prop)

/-- Precomposing the cube of an active input with `c` is continuous in `c` and the input.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCube.continuous_sumMap_comp (n : ℕ) :
    Continuous fun p : LittleCube k × ((Fin n × LittleCube k) ⊕ PUnit.{1}) =>
      Sum.map (fun q : Fin n × LittleCube k => (q.1, q.2.comp p.1)) id p.2 := by
  have h : Continuous (Sum.elim (fun x : LittleCube k × (Fin n × LittleCube k) =>
      (Sum.inl (x.2.1, x.2.2.comp x.1) : (Fin n × LittleCube k) ⊕ PUnit.{1}))
      fun x : LittleCube k × PUnit.{1} => Sum.inr x.2) :=
    (continuous_inl.comp ((continuous_fst.comp continuous_snd).prodMk
      (LittleCube.continuous_comp.comp ((continuous_snd.comp continuous_snd).prodMk
        continuous_fst)))).sumElim (continuous_inr.comp continuous_snd)
  refine (h.comp Homeomorph.prodSumDistrib.continuous).congr fun p => ?_
  rcases p with ⟨c, ⟨j, d⟩ | u⟩ <;> rfl

/-- Composition in `tE⊗_k` is continuous: near a morphism the index data is locally constant and
the cubes compose continuously.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCubesTensor.continuous_hom_comp (l m n : ℕ) :
    Continuous fun p : LittleCubesTensor.Hom k l m × LittleCubesTensor.Hom k m n =>
      LittleCubesTensor.Hom.comp p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun a => ?_)
  have hd : ∀ l m : ℕ, Continuous fun φ : LittleCubesTensor.Hom k l m =>
      fun b => Equiv.optionEquivSumPUnit.{0} (Fin m × LittleCube k) (φ.1 b) :=
    fun _ _ => continuous_induced_dom
  have hf : Continuous fun p : LittleCubesTensor.Hom k l m × LittleCubesTensor.Hom k m n =>
      Equiv.optionEquivSumPUnit.{0} _ (p.1.1 a) :=
    (continuous_apply a).comp ((hd l m).comp continuous_fst)
  have hg := (hd m n).comp (continuous_snd (X := LittleCubesTensor.Hom k l m))
  let Φ : ((Fin m × LittleCube k) ⊕ PUnit.{1}) × (Fin m → (Fin n × LittleCube k) ⊕ PUnit.{1}) →
      (Fin n × LittleCube k) ⊕ PUnit.{1} := fun x =>
    Sum.elim (fun q => Sum.map (fun r : Fin n × LittleCube k => (r.1, r.2.comp q.2)) id (x.2 q.1))
      (fun _ => Sum.inr PUnit.unit) x.1
  have hΦ : Continuous Φ := by
    have h1 : Continuous fun x : Fin m × (LittleCube k ×
        (Fin m → (Fin n × LittleCube k) ⊕ PUnit.{1})) =>
        Sum.map (fun r : Fin n × LittleCube k => (r.1, r.2.comp x.2.1)) id (x.2.2 x.1) :=
      continuous_prod_of_discrete_left.2 fun i => (LittleCube.continuous_sumMap_comp n).comp
        (continuous_fst.prodMk ((continuous_apply i).comp continuous_snd))
    refine (((h1.comp (Homeomorph.prodAssoc _ _ _).continuous).sumElim
      (continuous_const (y := (Sum.inr PUnit.unit : (Fin n × LittleCube k) ⊕ PUnit.{1})))).comp
        Homeomorph.sumProdDistrib.continuous).congr ?_
    rintro ⟨⟨i, c⟩ | u, y⟩ <;> rfl
  refine (hΦ.comp (hf.prodMk hg)).congr fun p => ?_
  change Φ (_, _) = Equiv.optionEquivSumPUnit.{0} _ (Option.bind (p.1.1 a) _)
  rcases p.1.1 a with _ | ⟨i, c⟩
  · rfl
  change Sum.map _ id (Equiv.optionEquivSumPUnit.{0} _ (p.2.1 i)) =
    Equiv.optionEquivSumPUnit.{0} _ (Option.map _ (p.2.1 i))
  rcases p.2.1 i with _ | ⟨j, d⟩ <;> rfl

/-- Composition in `tE⊗_k` is continuous on the hom-spaces `X ⟶ Y`.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCubesTensor.continuous_comp (X Y Z : LittleCubesTensor k) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 :=
  LittleCubesTensor.continuous_hom_comp (k := k) X Y Z

/-- `c ↦ h⁻¹ ∘ c ∘ h` is continuous into `Emb(ℝᵏ, ℝᵏ)` (compact-open): `(c, x) ↦ h⁻¹(c(h x))`
is jointly continuous.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCube.continuous_toEmbedding (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    Continuous (LittleCube.toEmbedding h) := by
  have h0 : Continuous fun c : LittleCube k => (c.lo, c.hi) := continuous_induced_dom
  have hlo : Continuous fun c : LittleCube k => c.lo := continuous_fst.comp h0
  have hhi : Continuous fun c : LittleCube k => c.hi := continuous_snd.comp h0
  have hx : Continuous fun p : LittleCube k × 𝔼 k => ((h p.2 : LittleCube.unitBox k) :
      Fin k → ℝ) := continuous_subtype_val.comp (h.continuous.comp continuous_snd)
  refine Continuous.subtype_mk (ContinuousMap.continuous_of_continuous_uncurry _ ?_) _
  refine h.symm.continuous.comp (Continuous.subtype_mk (continuous_pi fun i => ?_) _)
  exact (((continuous_apply i).comp (hhi.comp continuous_fst)).sub
    ((continuous_apply i).comp (hlo.comp continuous_fst))).mul
      ((continuous_apply i).comp hx) |>.add ((continuous_apply i).comp (hlo.comp continuous_fst))

/-- `tE⊗_k → BTop(k)^⊗` is continuous on hom-spaces: componentwise `c ↦ h⁻¹ ∘ c ∘ h`, the index
data kept.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
private theorem LittleCubesTensor.continuous_toBTop_map (h : 𝔼 k ≃ₜ LittleCube.unitBox k)
    (m n : ℕ) : Continuous ((LittleCubesTensor.toBTop h).map :
      ((show LittleCubesTensor k from m) ⟶ (show LittleCubesTensor k from n)) → _) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_pi fun a => ?_))
  have hφ : Continuous fun p : Fin n × LittleCube k =>
      (⟨p.1, p.2.toEmbedding h⟩ : Σ j, (BTop.obj k m).obj.obj a ⟶ (BTop.obj k n).obj.obj j) :=
    continuous_prod_of_discrete_left.2 fun _ =>
      continuous_sigmaMk.comp (LittleCube.continuous_toEmbedding h)
  have hd : Continuous fun φ : LittleCubesTensor.Hom k m n =>
      fun b => Equiv.optionEquivSumPUnit.{0} (Fin n × LittleCube k) (φ.1 b) :=
    continuous_induced_dom
  refine ((hφ.sumMap continuous_id).comp ((continuous_apply a).comp hd)).congr fun f => ?_
  change Sum.map _ _ (Equiv.optionEquivSumPUnit.{0} _ (f.1 a)) =
    Equiv.optionEquivSumPUnit.{0} _ (Option.map _ (f.1 a))
  rcases f.1 a with _ | ⟨j, c⟩ <;> rfl

/-- `tE⊗_k` as a topological category: composition is continuous on the hom-spaces
`⊔_α ∏_j Rect(2^k × α⁻¹{j}, 2^k)`.
See more: Lurie, Higher Algebra, Definition 5.1.0.2.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
instance (k : ℕ) : EnrichedCategory TopCat.{0} (LittleCubesTensor k) :=
  EnrichedCategory.ofContinuousComp _ LittleCubesTensor.continuous_comp

/-- The inclusion of ∞-operads `E_k^⊗ → BTop(k)^⊗`: the coherent nerve of
`LittleCubesTensor.toBTop h`, a functor of topological categories over `Fin∗`.
See more: Lurie, Higher Algebra, Remark 5.4.2.3.
Catalogue: ht-con-inclusion-of-operads-e-k-btop-k. -/
def LittleCubesTensor.toBTopNerve (h : 𝔼 k ≃ₜ LittleCube.unitBox k) :
    topCoherentNerve (LittleCubesTensor k) ⟶ BTop.tensorNerve k :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap LittleCubesTensor.continuous_comp _
    (LittleCubesTensor.toBTop h) fun X Y => LittleCubesTensor.continuous_toBTop_map h X Y)

end Operad

namespace Topology

variable {k : ℕ} {M : Type u} [TopologicalSpace M]

/-- The objects of `B_M`: the charts `j : ℝᵏ ↪ M` (open embeddings).
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
def IsotopyCharts (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u := EmbeddingSpace (𝔼 k) M

/-- A morphism `j → j'` of `B_M`: `f ∈ Emb(ℝᵏ, ℝᵏ)` and a Moore path (constant off
`[0, len]`) in `Emb(ℝᵏ, M)` from `j` to `j' ∘ f`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
@[ext]
structure IsotopyCharts.Hom (j j' : IsotopyCharts k M) where
  /-- The embedding `f : ℝᵏ → ℝᵏ`. -/
  emb : EmbeddingSpace (𝔼 k) (𝔼 k)
  /-- The length of the isotopy. -/
  len : ℝ
  /-- The isotopy from `j` to `j' ∘ f`. -/
  path : C(ℝ, EmbeddingSpace (𝔼 k) M)
  /-- The length is nonnegative. -/
  len_nonneg : 0 ≤ len
  /-- The path is constant before time `0`. -/
  path_le : ∀ t ≤ 0, path t = path 0
  /-- The path is constant after time `len`. -/
  path_ge : ∀ t, len ≤ t → path t = path len
  /-- The path starts at `j`. -/
  path_zero : path 0 = j
  /-- The path ends at `j' ∘ f`. -/
  path_len : path len = EmbeddingSpace.precomp (N := M) emb.1 emb.2 j'

/-- `B_M` as a category: `(g, δ) ∘ (f, γ) = (g ∘ f, γ ⋆ (δ ∘ f))`, Moore concatenation.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
instance : Category (IsotopyCharts k M) where
  Hom := IsotopyCharts.Hom
  id j := ⟨⟨.id _, .id⟩, 0, .const _ j, le_rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl⟩
  comp {j j' j''} p q :=
    { emb := ⟨q.emb.1.comp p.emb.1, q.emb.2.comp p.emb.2⟩
      len := p.len + q.len
      path := ⟨fun t => if t ≤ p.len then p.path t else
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (t - p.len)), by
        refine Continuous.if_le p.path.continuous ((ContinuousMap.continuous _).comp
          (q.path.continuous.comp (continuous_id.sub continuous_const))) continuous_id
          continuous_const fun t (ht : t = p.len) => ?_
        subst ht
        show p.path p.len =
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (p.len - p.len))
        rw [p.path_len, sub_self, q.path_zero]⟩
      len_nonneg := add_nonneg p.len_nonneg q.len_nonneg
      path_le := fun t ht => by
        show (if t ≤ p.len then _ else _) = (if (0 : ℝ) ≤ p.len then _ else _)
        rw [if_pos (ht.trans p.len_nonneg), if_pos p.len_nonneg]
        exact p.path_le t ht
      path_ge := fun t ht => by
        show (if t ≤ p.len then _ else _) = (if p.len + q.len ≤ p.len then _ else _)
        have := q.len_nonneg
        by_cases h1 : t ≤ p.len
        · rw [if_pos h1, if_pos (by linarith)]
          exact congrArg p.path (le_antisymm (by linarith) ht)
        · rw [if_neg h1, q.path_ge (t - p.len) (by linarith)]
          by_cases h2 : p.len + q.len ≤ p.len
          · have h0 : q.len = 0 := by linarith
            rw [if_pos h2, h0, q.path_zero, add_zero, p.path_len]
          · rw [if_neg h2, add_sub_cancel_left]
      path_zero := by
        show (if (0 : ℝ) ≤ p.len then _ else _) = _
        rw [if_pos p.len_nonneg]; exact p.path_zero
      path_len := by
        show (if p.len + q.len ≤ p.len then _ else _) = _
        by_cases h2 : p.len + q.len ≤ p.len
        · have h0 : q.len = 0 := le_antisymm (by linarith) q.len_nonneg
          have hq := q.path_len
          rw [h0, q.path_zero] at hq
          rw [if_pos h2, h0, add_zero, p.path_len]
          exact congrArg (EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2) hq
        · rw [if_neg h2, add_sub_cancel_left, q.path_len]; rfl }
  id_comp {j j'} q := IsotopyCharts.Hom.ext rfl (zero_add _) (ContinuousMap.ext fun t => by
    show (if t ≤ (0 : ℝ) then _ else _) = _
    by_cases h : t ≤ 0
    · rw [if_pos h]; exact ((q.path_le t h).trans q.path_zero).symm
    · rw [if_neg h]; exact congrArg q.path (sub_zero t))
  comp_id {j j'} p := IsotopyCharts.Hom.ext rfl (add_zero _) (ContinuousMap.ext fun t => by
    show (if t ≤ p.len then _ else _) = _
    by_cases h : t ≤ p.len
    · rw [if_pos h]
    · rw [if_neg h]; exact ((p.path_ge t (not_le.1 h).le).trans p.path_len).symm)
  assoc {j₀ j₁ j₂ j₃} p q r := IsotopyCharts.Hom.ext rfl (add_assoc _ _ _)
    (ContinuousMap.ext fun t => by
      show (if t ≤ p.len + q.len then (if t ≤ p.len then p.path t else
          EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (t - p.len))) else _) =
        (if t ≤ p.len then p.path t else EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2
          (if t - p.len ≤ q.len then q.path (t - p.len) else
            EmbeddingSpace.precomp (N := M) q.emb.1 q.emb.2 (r.path (t - p.len - q.len))))
      have := q.len_nonneg
      by_cases h1 : t ≤ p.len
      · simp only [if_pos h1, if_pos (show t ≤ p.len + q.len by linarith)]
      by_cases h2 : t ≤ p.len + q.len
      · simp only [if_pos h2, if_neg h1, if_pos (show t - p.len ≤ q.len by linarith)]
      · simp only [if_neg h2, if_neg h1, if_neg (show ¬t - p.len ≤ q.len by linarith), sub_sub]
        rfl)

/-- The hom-spaces of `B_M`, inside `Emb(ℝᵏ, ℝᵏ) × ℝ × C(ℝ, Emb(ℝᵏ, M))`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
instance (j j' : IsotopyCharts k M) : TopologicalSpace (j ⟶ j') :=
  .induced (fun p => (p.emb, p.len, p.path)) inferInstance

/-- `B_M → BTop(k)`, `(f, γ) ↦ f`, classifying the tangent microbundle of `M`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
def IsotopyCharts.toBTop (k : ℕ) (M : Type u) [TopologicalSpace M] :
    IsotopyCharts k M ⥤ BTop k where
  obj _ := ()
  map p := p.emb
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `E_M^⊗ = E_{B_M}^⊗`: the ∞-operad of little `k`-cubes in `M`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
abbrev ManifoldLittleCubes (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  BTop.Assembly (IsotopyCharts.toBTop k M)

/-- Composition of `B_M` is continuous: `(f, γ), (g, δ) ↦ (g ∘ f, γ ⋆ (δ ∘ f))`, with Moore
concatenation and precomposition continuous because `ℝᵏ` and `ℝ` are locally compact.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
private theorem IsotopyCharts.continuous_comp (k : ℕ) (M : Type u) [TopologicalSpace M]
    (X Y Z : IsotopyCharts k M) :
    Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2 := by
  have hd : Continuous fun p : X ⟶ Y => (p.emb, p.len, p.path) := continuous_induced_dom
  have hd' : Continuous fun p : Y ⟶ Z => (p.emb, p.len, p.path) := continuous_induced_dom
  have e1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.emb.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (hd.comp continuous_fst))
  have e2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.emb.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (hd'.comp continuous_snd))
  have l1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.len :=
    continuous_fst.comp (continuous_snd.comp (hd.comp continuous_fst))
  have l2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.len :=
    continuous_fst.comp (continuous_snd.comp (hd'.comp continuous_snd))
  have g1 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1.path :=
    continuous_snd.comp (continuous_snd.comp (hd.comp continuous_fst))
  have g2 : Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.2.path :=
    continuous_snd.comp (continuous_snd.comp (hd'.comp continuous_snd))
  refine continuous_induced_rng.2 (((ContinuousMap.continuous_comp'.comp
    (e1.prodMk e2)).subtype_mk _).prodMk ((l1.add l2).prodMk ?_))
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine Continuous.if_le (continuous_eval.comp ((g1.comp continuous_fst).prodMk continuous_snd))
    (((ContinuousMap.continuous_comp'.comp ((e1.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (continuous_eval.comp ((g2.comp continuous_fst).prodMk
        (continuous_snd.sub (l1.comp continuous_fst))))))).subtype_mk
          fun x => (x.1.2.path (x.2 - x.1.1.len)).2.comp x.1.1.emb.2))
    continuous_snd (l1.comp continuous_fst) fun x hx => ?_
  obtain ⟨⟨p, q⟩, t⟩ := x
  change t = p.len at hx
  subst hx
  change p.path p.len = EmbeddingSpace.precomp (N := M) p.emb.1 p.emb.2 (q.path (p.len - p.len))
  rw [p.path_len, sub_self, q.path_zero]

/-- `B_M` as a topological category.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
instance (k : ℕ) (M : Type u) [TopologicalSpace M] :
    EnrichedCategory TopCat.{u} (IsotopyCharts k M) :=
  EnrichedCategory.ofContinuousComp _ (IsotopyCharts.continuous_comp k M)

/-- `E_M` as a topological category.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
instance (k : ℕ) (M : Type u) [TopologicalSpace M] :
    EnrichedCategory TopCat.{u} (ManifoldLittleCubes k M) :=
  BTop.Assembly.enrichedCategory _ (IsotopyCharts.continuous_comp k M)

/-- `E_M^⊗ = N(E_M)`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
abbrev ManifoldLittleCubes.nerve (k : ℕ) (M : Type u) [TopologicalSpace M] : SSet.{u} :=
  topCoherentNerve (ManifoldLittleCubes k M)

/-- The structure map `E_M^⊗ → N(Fin∗)`.
See more: Lurie, Higher Algebra, Definition 5.4.5.1.
Catalogue: ht-def-the-infinity-operad-e-m-of-little-k-cubes-in-a-k-manifold-m. -/
def ManifoldLittleCubes.finProj (k : ℕ) (M : Type) [TopologicalSpace M] :
    ManifoldLittleCubes.nerve k M ⟶ SSet.finPointedNerve.{0} :=
  Amalg.DisjointImages.nerveProj (IsotopyCharts.continuous_comp k M) _

/-- `Disk(M)`: the open subsets of `M` homeomorphic to `ℝᵏ`, ordered by inclusion.
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
def OpenDisk (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  {U : Set M // IsOpen U ∧ Nonempty (U ≃ₜ 𝔼 k)}

/-- The inclusion order on `Disk(M)`.
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
instance : PartialOrder (OpenDisk k M) := Subtype.partialOrder _

/-- `U ↦ U`, `U ⊆ V ↦` the inclusion.
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
def OpenDisk.incl (k : ℕ) (M : Type u) [TopologicalSpace M] : OpenDisk k M ⥤ Type u where
  obj U := U.1
  map {U V} h := ↾(Set.inclusion (s := U.1) (t := V.1) (leOfHom h))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- `Disk(M)^⊗ ⊆ Disk(M)^⨿`: disks in one fibre are pairwise disjoint.
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
abbrev OpenDisk.Tensor (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  Amalg.DisjointImages (OpenDisk.incl k M)

/-- `N(Disk(M))^⊗ → N(Fin∗)`, the nerve of `(U₁, …, Uₙ) ↦ ⟨n⟩`.
See more: Lurie, Higher Algebra, Definition 5.4.5.6.
Catalogue: ht-def-the-poset-disk-m-of-open-disks-and-the-rigid-infinity-operad. -/
def OpenDisk.tensorProj (k : ℕ) (M : Type u) [TopologicalSpace M] :
    nerve (OpenDisk.Tensor k M) ⟶ SSet.finPointedNerve.{u} where
  app _ := ↾fun σ => ULift.up
    (((wideSubcategoryInclusion _ ⋙ Amalg.proj _).mapComposableArrows _).obj σ)
  naturality _ _ _ := rfl

/-- `Disk(M)'`: charts `j : ℝᵏ ↪ M`; a morphism `j → j'` is `f` with `j' ∘ f = j`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u := EmbeddingSpace (𝔼 k) M

/-- The category structure of `Disk(M)'`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
instance : Category (OpenChart k M) where
  Hom j j' := {f : EmbeddingSpace (𝔼 k) (𝔼 k) // j'.1.comp f.1 = j.1}
  id _ := ⟨⟨.id _, .id⟩, rfl⟩
  comp {X Y Z} f g := ⟨⟨g.1.1.comp f.1.1, g.1.2.comp f.1.2⟩, by
    show Z.1.comp (g.1.1.comp f.1.1) = X.1
    rw [← ContinuousMap.comp_assoc, g.2, f.2]⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- `φ : Disk(M)' → Disk(M)`, `j ↦ j(ℝᵏ)`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart.toOpenDisk (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenChart k M ⥤ OpenDisk k M where
  obj j := ⟨Set.range j.1, j.2.isOpenMap.isOpen_range, ⟨j.2.isEmbedding.toHomeomorph.symm⟩⟩
  map {j j'} f := homOfLE (show Set.range j.1 ⊆ Set.range j'.1 by
    rintro _ ⟨x, rfl⟩; exact ⟨f.1.1 x, DFunLike.congr_fun f.2 x⟩)

/-- `Disk(M)'^⊗`: the operad structure pulled back from `Disk(M)^⊗` along `φ`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
abbrev OpenChart.Tensor (k : ℕ) (M : Type u) [TopologicalSpace M] : Type u :=
  Amalg.DisjointImages (OpenChart.toOpenDisk k M ⋙ OpenDisk.incl k M)

/-- `φ^⊗ : Disk(M)'^⊗ → Disk(M)^⊗` (an equivalence, instance below).
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart.tensorToOpenDisk (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenChart.Tensor k M ⥤ OpenDisk.Tensor k M :=
  Amalg.DisjointImages.map (OpenChart.toOpenDisk k M) (fun _ h => h) (fun _ _ h => h)

/-- `φ^⊗` is an equivalence of categories: faithful because `Disk(M)'` is rigid (`j'` is
injective), full because `j(ℝᵏ) ⊆ j'(ℝᵏ)` makes `j'⁻¹ ∘ j` an open embedding
with `j' ∘ f = j`, and essentially surjective because every open disk is the image of a chart.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
instance OpenChart.isEquivalence_tensorToOpenDisk (k : ℕ) (M : Type u) [TopologicalSpace M] :
    (OpenChart.tensorToOpenDisk k M).IsEquivalence where
  faithful := ⟨fun {X Y} f g hfg => WideSubcategory.hom_ext _ (funext fun a => by
    refine Option.map_injective ?_ (congrFun (congrArg InducedWideCategory.Hom.hom hfg) a)
    rintro ⟨j, e⟩ ⟨j', e'⟩ hee
    obtain rfl := (Sigma.mk.inj_iff.1 hee).1
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Subtype.ext (ContinuousMap.ext fun x =>
      (Y.obj.obj j).2.injective ((DFunLike.congr_fun e.2 x).trans
        (DFunLike.congr_fun e'.2 x).symm))))))⟩
  full := ⟨fun {X Y} g => by
    have chart : ∀ (j j' : OpenChart k M), Set.range j.1 ⊆ Set.range j'.1 → (j ⟶ j') :=
      fun j j' hs =>
        let e := j'.2.isEmbedding.toHomeomorph
        let f : 𝔼 k → 𝔼 k := fun x => e.symm ⟨j.1 x, hs ⟨x, rfl⟩⟩
        have hf : j'.1 ∘ f = j.1 := funext fun x =>
          congrArg Subtype.val (e.apply_symm_apply ⟨j.1 x, hs ⟨x, rfl⟩⟩)
        ⟨⟨⟨f, e.symm.continuous.comp (j.1.continuous.subtype_mk _)⟩,
          (IsOpenEmbedding.of_comp_iff f j'.2).1 (hf ▸ j.2)⟩, ContinuousMap.ext (congrFun hf)⟩
    refine ⟨⟨fun a => (g.hom a).map fun p => ⟨p.1, chart _ _ (leOfHom p.2)⟩,
      fun _ _ e _ => Set.inclusion_injective (leOfHom ((OpenChart.toOpenDisk k M).map e)),
      fun a b j e e' hab ha hb => ?_⟩,
      WideSubcategory.hom_ext _ (funext fun a => ?_)⟩
    · obtain ⟨⟨j₁, q⟩, hga, hq⟩ := Option.map_eq_some_iff.1 ha
      obtain ⟨⟨j₂, q'⟩, hgb, hq'⟩ := Option.map_eq_some_iff.1 hb
      cases hq
      cases hq'
      exact g.2.2 a b j₁ q q' hab hga hgb
    · change Option.map _ (Option.map _ (g.hom a)) = g.hom a
      rcases g.hom a with _ | ⟨j, q⟩
      · rfl
      exact congrArg some (Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)))⟩
  essSurj := ⟨fun Y => by
    have hU : ∀ U : OpenDisk k M, ∃ j, (OpenChart.toOpenDisk k M).obj j = U := fun U => by
      obtain ⟨e⟩ := U.2.2
      refine ⟨⟨⟨Subtype.val ∘ e.symm, continuous_subtype_val.comp e.symm.continuous⟩,
        U.2.1.isOpenEmbedding_subtypeVal.comp e.symm.isOpenEmbedding⟩, Subtype.ext ?_⟩
      show Set.range (Subtype.val ∘ e.symm) = U.1
      rw [Set.range_comp, e.symm.range_coe, Set.image_univ, Subtype.range_coe]
    choose c hc using hU
    refine ⟨⟨⟨Y.obj.len, c ∘ Y.obj.obj⟩⟩, ⟨eqToIso ?_⟩⟩
    have hY : (fun i => (OpenChart.toOpenDisk k M).obj (c (Y.obj.obj i))) = Y.obj.obj :=
      funext fun i => hc _
    show (⟨⟨Y.obj.len, fun i => (OpenChart.toOpenDisk k M).obj (c (Y.obj.obj i))⟩⟩ :
      OpenDisk.Tensor k M) = ⟨⟨Y.obj.len, Y.obj.obj⟩⟩
    rw [hY]⟩

/-- `Disk(M)' → B_M`: a strictly commuting triangle, with the constant isotopy.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart.toIsotopyCharts (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenChart k M ⥤ IsotopyCharts k M where
  obj j := j
  map {j j'} f := ⟨f.1, 0, .const _ j, le_rfl, fun _ _ => rfl, fun _ _ => rfl, rfl,
    Subtype.ext f.2.symm⟩
  map_id _ := rfl
  map_comp {j j' j''} f g := IsotopyCharts.Hom.ext rfl (add_zero 0).symm
    (ContinuousMap.ext fun t => by
      by_cases h : t ≤ (0 : ℝ)
      · exact (if_pos h).symm
      · exact ((if_neg h).trans (Subtype.ext f.2)).symm)

/-- `χ : N(Disk(M)')^⊗ → E_M^⊗`; the comparison is `ψ = χ ∘ c^⊗`
(`OpenDisk.tensorToManifoldLittleCubesOperad`, below); `χ ∘ (φ^⊗)⁻¹` is auxiliary.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart.tensorToManifoldLittleCubes (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenChart.Tensor k M ⥤ ManifoldLittleCubes k M :=
  Amalg.DisjointImages.map (OpenChart.toIsotopyCharts k M) (fun e _ => e.1.2.injective)
    fun {X X' Z} e e' h => Set.disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      refine Set.disjoint_left.1 h (Set.mem_range_self (⟨X.1 x, x, rfl⟩ : Set.range X.1))
        (Set.mem_range.2 ⟨⟨X'.1 y, y, rfl⟩, Subtype.ext ?_⟩)
      exact ((DFunLike.congr_fun e'.2 y).symm.trans (congrArg Z.1 hy)).trans
        (DFunLike.congr_fun e.2 x))

/-- Auxiliary: `Disk(M)^⊗ → E_M`, the inverse `Functor.inv` of the equivalence `φ^⊗` followed by
`χ`; its choice of preimages may permute the disks, so it is not known to lie over `Fin∗`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8 (auxiliary; the printed notion is
`OpenDisk.tensorToManifoldLittleCubesOperad`).
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.tensorToManifoldLittleCubes (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenDisk.Tensor k M ⥤ ManifoldLittleCubes k M :=
  (OpenChart.tensorToOpenDisk k M).inv ⋙ OpenChart.tensorToManifoldLittleCubes k M

/-- Auxiliary: `OpenDisk.tensorToManifoldLittleCubes` on coherent nerves, `Disk(M)^⊗` taken
locally discrete (its coherent nerve maps to the ordinary nerve by `LocallyDiscreteTop.toNerve`).
See more: Lurie, Higher Algebra, Remark 5.4.5.8 (auxiliary; the printed notion is
`OpenDisk.tensorToManifoldLittleCubesOperadNerve`).
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.tensorToManifoldLittleCubesNerve (k : ℕ) (M : Type u) [TopologicalSpace M] :
    topCoherentNerve (LocallyDiscreteTop (OpenDisk.Tensor k M)) ⟶ ManifoldLittleCubes.nerve k M :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap (LocallyDiscreteTop.continuous_comp _) _
    (C := LocallyDiscreteTop (OpenDisk.Tensor k M)) (OpenDisk.tensorToManifoldLittleCubes k M)
    fun _ _ => continuous_of_discreteTopology)

/-- The chosen chart `c(U) : ℝᵏ ≃ U ↪ M` of an open disk `U`, from a chosen homeomorphism
`U ≃ ℝᵏ`; its image is `U`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.chart (U : OpenDisk k M) : OpenChart k M :=
  ⟨⟨Subtype.val ∘ (Classical.choice U.2.2).symm,
      continuous_subtype_val.comp (Classical.choice U.2.2).symm.continuous⟩,
    U.2.1.isOpenEmbedding_subtypeVal.comp (Classical.choice U.2.2).symm.isOpenEmbedding⟩

/-- The unique morphism `j → j'` of `Disk(M)'` when `j(ℝᵏ) ⊆ j'(ℝᵏ)`: `f = j'⁻¹ ∘ j`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenChart.homOfRangeSubset (j j' : OpenChart k M) (hs : Set.range j.1 ⊆ Set.range j'.1) :
    j ⟶ j' :=
  let e := j'.2.isEmbedding.toHomeomorph
  let f : 𝔼 k → 𝔼 k := fun x => e.symm ⟨j.1 x, hs ⟨x, rfl⟩⟩
  have hf : j'.1 ∘ f = j.1 := funext fun x =>
    congrArg Subtype.val (e.apply_symm_apply ⟨j.1 x, hs ⟨x, rfl⟩⟩)
  ⟨⟨⟨f, e.symm.continuous.comp (j.1.continuous.subtype_mk _)⟩,
    (IsOpenEmbedding.of_comp_iff f j'.2).1 (hf ▸ j.2)⟩, ContinuousMap.ext (congrFun hf)⟩

/-- The image of the chosen chart `c(U)` is `U`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
private theorem OpenDisk.range_chart (U : OpenDisk k M) : Set.range (OpenDisk.chart U).1 = U.1 := by
  change Set.range (Subtype.val ∘ (Classical.choice U.2.2).symm) = U.1
  rw [Set.range_comp, (Classical.choice U.2.2).symm.range_coe, Set.image_univ, Subtype.range_coe]

/-- `Disk(M)'` is rigid: two morphisms `j → j'` agree (`j'` is injective).
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
private theorem OpenChart.hom_eq {j j' : OpenChart k M} (a b : j ⟶ j') : a = b :=
  Subtype.ext (Subtype.ext (ContinuousMap.ext fun x => j'.2.injective
    ((DFunLike.congr_fun a.2 x).trans (DFunLike.congr_fun b.2 x).symm)))

/-- The chosen chart section `Disk(M) → Disk(M)'`, `U ↦ c(U)`; `U ⊆ V` goes to
`c(V)⁻¹ ∘ c(U)`. A strict section of `φ` on objects (`c(U)(ℝᵏ) = U`).
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.chartSection (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenDisk k M ⥤ OpenChart k M where
  obj U := OpenDisk.chart U
  map {U V} h := OpenChart.homOfRangeSubset _ _ (by
    rw [OpenDisk.range_chart, OpenDisk.range_chart]; exact leOfHom h)
  map_id _ := OpenChart.hom_eq _ _
  map_comp _ _ := OpenChart.hom_eq _ _

/-- `c^⊗ : Disk(M)^⊗ → Disk(M)'^⊗`, the chosen chart section colourwise: `(U₁, …, Uₙ) ↦
(c(U₁), …, c(Uₙ))`, same length, same order, the same underlying map of `Fin∗`.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.tensorChartSection (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenDisk.Tensor k M ⥤ OpenChart.Tensor k M :=
  Amalg.DisjointImages.map (OpenDisk.chartSection k M)
    (fun e _ => Set.inclusion_injective (leOfHom ((OpenChart.toOpenDisk k M).map
      ((OpenDisk.chartSection k M).map e))))
    fun {X X' Z} e e' h => by
      refine Set.disjoint_left.2 ?_
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      have hx : x.1 ∈ X.1 := OpenDisk.range_chart X ▸ x.2
      have hy' : y.1 ∈ X'.1 := OpenDisk.range_chart X' ▸ y.2
      refine Set.disjoint_left.1 h (Set.mem_range_self (⟨x.1, hx⟩ : X.1))
        (Set.mem_range.2 ⟨⟨y.1, hy'⟩, ?_⟩)
      have hv : y.1 = x.1 := congrArg Subtype.val hy
      exact Subtype.ext hv

/-- `ψ : Disk(M)^⊗ → E_M`: the chosen chart section `c^⊗` followed by `χ`; it keeps the length
and the order of the disks and the underlying map of `Fin∗` of every morphism.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.tensorToManifoldLittleCubesOperad (k : ℕ) (M : Type u) [TopologicalSpace M] :
    OpenDisk.Tensor k M ⥤ ManifoldLittleCubes k M :=
  OpenDisk.tensorChartSection k M ⋙ OpenChart.tensorToManifoldLittleCubes k M

/-- `ψ : N(Disk(M))^⊗ → E_M^⊗` on coherent nerves, built from the chosen chart section,
`Disk(M)^⊗` taken locally discrete. Not claimed here: that `LocallyDiscreteTop.toNerve` is an
isomorphism, so the domain is the coherent nerve, not `N(Disk(M))^⊗` itself.
See more: Lurie, Higher Algebra, Remark 5.4.5.8.
Catalogue: ht-con-the-category-of-charts-disk-m-and-the-comparison-map-psi-n-d. -/
def OpenDisk.tensorToManifoldLittleCubesOperadNerve (k : ℕ) (M : Type u) [TopologicalSpace M] :
    topCoherentNerve (LocallyDiscreteTop (OpenDisk.Tensor k M)) ⟶ ManifoldLittleCubes.nerve k M :=
  topCoherentNerve.map (EnrichedFunctor.ofContinuousMap (LocallyDiscreteTop.continuous_comp _) _
    (C := LocallyDiscreteTop (OpenDisk.Tensor k M)) (OpenDisk.tensorToManifoldLittleCubesOperad k M)
    fun _ _ => continuous_of_discreteTopology)

end Topology
