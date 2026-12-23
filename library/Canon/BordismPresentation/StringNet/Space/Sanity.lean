/-
Tests for string-net spaces.
-/
import Canon.BordismPresentation.StringNet.Operators
import Canon.BordismPresentation.StringNet.Space
import Canon.BordismPresentation.StringNet.Witnesses.Dot
import Canon.BordismPresentation.StringNet.Witnesses.Scalars
import Canon.BordismPresentation.StringNet.Witnesses.TriangleValue
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Absorb
import Canon.Lemmas.BordismPresentation.StringNet.Closed.FixedVectors
import Canon.Lemmas.BordismPresentation.StringNet.Closed.LoopUniv
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Resolution
import Canon.Lemmas.BordismPresentation.StringNet.Closed.KernelInclusion
import Canon.Lemmas.BordismPresentation.StringNet.Closed.Onto
import Canon.Lemmas.BordismPresentation.StringNet.Closed.PlaquetteExists
import Canon.Lemmas.BordismPresentation.StringNet.Evaluation.Exists
import Canon.Lemmas.BordismPresentation.StringNet.Forest.Central
import Canon.Lemmas.BordismPresentation.StringNet.Invariance.DiscIsotopy
import Canon.Lemmas.BordismPresentation.StringNet.Normal.Realise.SameGraph
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Evaluation
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Space
import Canon.Lemmas.BordismPresentation.StringNet.Planar.Sphere
import Canon.Lemmas.BordismPresentation.StringNet.Planar.SphereTwoPoints
import Canon.Lemmas.FurtherNotions.GroupStringNets
import Canon.Lemmas.FurtherNotions.StringNetDualVertices
import Canon.Lemmas.FurtherNotions.StringNets.FilledPuncture
import Canon.Lemmas.FurtherNotions.StringNetUnion
import Canon.Lemmas.Published5.StringNet.NoLegs
import Canon.Lemmas.Published5.StringNet.StripSpace
import Mathlib.Algebra.Field.ZMod
import Canon.Lemmas.Supplements.StringNet.OpenPart

/-!
# Tests for `NetSpace`, `netClass` and `inclusion`

* Values. In the plane a circle coloured `X` is the scalar of its trace times the empty graph, and
  an isolated vertex the scalar of its colour. The string nets of the plane, of the interior of a
  disc and of the sphere are the field, by the evaluation, when the unit is simple or the category
  is spherical fusion. Over the field with two elements the scalars have two string nets in the
  plane.
* Boundary values. Definition 3.1 with legs near the boundary gives `NetSpace` when there are no
  legs, and on a disc the morphisms from the unit to the product of the colours of the legs.
* The null combinations of Definition 3.1 are those whose parts in a disc have values with sum zero
  under the evaluation of Theorem 2.3.
* The relations do not kill the space: the empty graph is not zero, and coloured by the elements of
  a group a graph is zero only when a vertex is. A part without discs has no relations.
* An embedding of oriented surfaces carries the space of a part onto that of its image.
* Theorem 3.4 and Corollary 3.5. A class is linear in the colour of each vertex and does not see
  isotopies in a disc, isomorphisms of colourings, nor how a graph is numbered, parametrised and
  read at its vertices; a disjoint union has the tensor product; a small loop is the dimension of
  its colour, parallel strands are resolved over one simple strand and dual bases, and under the
  weighted loop round a puncture a strand moves across the puncture. Lemma 3.6 is proved for two
  discs.
* `inclusion` carries classes to classes, keeps values, is functorial, and is onto when finitely
  many punctures are filled in. Its kernel is spanned by the differences of graphs with a strand on
  the two sides of a puncture. Theorem 3.9: the operators of the punctures are commuting projectors,
  and the vectors that they fix are the string nets of the closed surface. Filling one of two
  punctures of the sphere in is onto and not injective.
-/

namespace NetPicture

open CategoryTheory MonoidalCategory Set BordismPresentation.StringNet
open scoped Manifold

universe w s v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

open TensorNetwork StateSum in
/-- Dual bases of the morphisms from the strands `X` to the strands `I` and of those back. -/
structure DualBases (X I : List (C × Bool)) where
  /-- The number of the vectors. -/
  size : ℕ
  /-- The vectors of the first basis. -/
  into : Fin size → (lineObj X ⟶ lineObj I)
  /-- The vectors of the second basis. -/
  back : Fin size → (lineObj I ⟶ lineObj X)
  isDualPair : IsDualPair (tracePairing (scalarTraceForm k) (lineObj I) (lineObj X)) back into

variable {X I Y : List (C × Bool)}

omit [Preadditive C] in
/-- The value of a vertex `f`, at which the strands `X` end and the strands `Y` begin. -/
noncomputable def vertex (f : lineObj X ⟶ lineObj Y) : 𝟙_ C ⟶ lineObj (oppositeLine X ++ Y) :=
  BordismPresentation.StringNets.linePairing.unbend f

omit [Preadditive C] in
/-- The value of a vertex `f`, at which the strands `X` end, that is joined by the strands `I` to a
vertex `g`, at which the strands `Y` begin. -/
noncomputable def joined (f : lineObj X ⟶ lineObj I) (g : lineObj I ⟶ lineObj Y) :
    𝟙_ C ⟶ lineObj (oppositeLine X ++ Y) :=
  glueLines (oppositeLine X) I Y (vertex f) (vertex g)

omit [Preadditive C] in
/-- The graph `G` has the value `c` in the disc `h`, on the legs `L`. -/
def Has (G : ColouredGraph C σ U) (h : ℂ → S) (L : List (Leg C)) {Z : List (C × Bool)}
    (c : 𝟙_ C ⟶ lineObj Z) : Prop :=
  ∃ hL : Z = L.map Leg.colour, HasValue G.toGraphData h unitSquare L (c ≫ castLine hL)

omit [Preadditive C] in
/-- The graph `G` is `G₀` outside the disc `h` and has the value `c` on the legs `L` in it. -/
def Fill (G₀ : ColouredGraph C σ U) (h : ℂ → S) (L : List (Leg C)) (G : ColouredGraph C σ U)
    {Z : List (C × Bool)} (c : 𝟙_ C ⟶ lineObj Z) : Prop :=
  Has G h L c ∧ G.AgreeOutside G₀.toGraphData (h '' unitSquare)

variable (C σ U) in
/-- Two disjoint discs with legs at their sides, and a graph outside them. -/
structure TwoDiscs where
  /-- The first disc. -/
  fst : ℂ → S
  /-- The second disc. -/
  snd : ℂ → S
  isEmbeddedDisc_fst : IsEmbeddedDisc σ U fst
  isEmbeddedDisc_snd : IsEmbeddedDisc σ U snd
  disjoint : Disjoint (fst '' unitSquare) (snd '' unitSquare)
  /-- The legs at the sides of the first disc. -/
  fstLegs : List (Leg C)
  /-- The legs at the sides of the second disc. -/
  sndLegs : List (Leg C)
  /-- The graph outside the discs. -/
  outside : GraphData C S

/-- The graph `G` has the values `c` and `c'` in the two discs and is the given graph outside. -/
def TwoDiscs.Fill (D : TwoDiscs C σ U) (G : ColouredGraph C σ U) {Z Z' : List (C × Bool)}
    (c : 𝟙_ C ⟶ lineObj Z) (c' : 𝟙_ C ⟶ lineObj Z') : Prop :=
  Has G D.fst D.fstLegs c ∧ Has G D.snd D.sndLegs c' ∧
    G.AgreeOutside D.outside (D.fst '' unitSquare ∪ D.snd '' unitSquare)

end NetPicture

namespace BordismPresentation.StringNet.SpaceSanity

open CategoryTheory MonoidalCategory Set
open scoped Manifold

attribute [local instance] Scalars.pivotal

universe w s v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
  {σ : SurfaceOrientation S}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A circle is the scalar of its trace times the empty graph. -/
theorem netClass_circle {U : Set ℂ} (hU : unitSquare ⊆ U) (X : C) (d : k)
    (hd : PivotalCategoryB.rightTrace (𝟙 X) = d • 𝟙 (𝟙_ C)) :
    netClass k planeOrientation (Finsupp.single (Triangle.graph X hU) 1) =
      d • netClass k planeOrientation
          (Finsupp.single (ColouredGraph.empty planeOrientation U) 1) := by
  refine StringNets.netClass_eq_smul_of_hasValue (isEmbeddedDisc_affine (AffineMap.id ℝ ℂ)
    (by simp) (fun z hz => hU hz)) _ ?_ d (Triangle.hasValue_square X) hd
  rw [AffineMap.coe_id, image_id]
  rintro x (⟨v, rfl⟩ | hx)
  · change Triangle.cornerA ∈ unitSquare
    exact ⟨⟨by norm_num [Triangle.cornerA], by norm_num [Triangle.cornerA]⟩,
      by norm_num [Triangle.cornerA], by norm_num [Triangle.cornerA]⟩
  · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
    change Triangle.loop t ∈ unitSquare
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := Triangle.loop_mem ht
    exact ⟨⟨show 0 ≤ (Triangle.loop t).re by linarith, show (Triangle.loop t).re ≤ 1 by linarith⟩,
      show 0 ≤ (Triangle.loop t).im by linarith, show (Triangle.loop t).im ≤ 1 by linarith⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- An isolated vertex coloured by a scalar is that scalar times the empty graph. -/
theorem netClass_dot {U : Set ℂ} (hU : unitSquare ⊆ U) (d : k) :
    netClass k planeOrientation (Finsupp.single (Dot.graph (d • 𝟙 (𝟙_ C)) hU) 1) =
      d • netClass k planeOrientation
          (Finsupp.single (ColouredGraph.empty planeOrientation U) 1) := by
  refine StringNets.netClass_eq_smul_of_hasValue (isEmbeddedDisc_affine (AffineMap.id ℝ ℂ)
    (by simp) (fun z hz => hU hz)) _ ?_ d
    (HasValue.vertex (G := Dot.data (d • 𝟙 (𝟙_ C))) (0 : Fin 1) Dot.centre rfl
      (Dot.isStar_data _)) ?_
  swap
  · exact Category.comp_id _
  · rw [AffineMap.coe_id, image_id]
    rintro x (⟨v, rfl⟩ | hx)
    · change Dot.centre ∈ unitSquare
      exact ⟨⟨by norm_num [Dot.centre], by norm_num [Dot.centre]⟩,
        by norm_num [Dot.centre], by norm_num [Dot.centre]⟩
    · exact (mem_iUnion.1 hx).choose.elim0

/-- In the open square the class of the empty graph is not zero, when the unit is not zero and has
only scalar endomorphisms. -/
theorem netClass_empty_ne_zero_square (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    (hne : 𝟙 (𝟙_ C) ≠ 0) :
    netClass k planeOrientation
        (Finsupp.single (ColouredGraph.empty (C := C) planeOrientation openUnitSquare) 1) ≠
      0 :=
  StringNets.netClass_empty_ne_zero (h := AffineMap.id ℝ ℂ)
    (StringNets.isUnitCentral_of_surjective k hk)
    (isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (fun _ _ => mem_univ _))
    (by simp) hne

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- A part without discs has no null combinations, so its graphs satisfy no relations. -/
theorem nullSubspace_empty :
    (∀ c, ¬ IsNullGraph k C σ (∅ : Set S) c) ∧ nullSubspace k C σ (∅ : Set S) = ⊥ := by
  have h : ∀ c, ¬ IsNullGraph k C σ (∅ : Set S) c := by
    rintro c ⟨n, x, G, L, h, y, hd, -⟩
    exact hd.mapsTo (x := 0) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
  exact ⟨h, Submodule.span_eq_bot.2 fun c hc => (h c hc).elim⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The class of a combination of graphs is the combination of their classes, and every element of
the space is one. -/
theorem netClass_eq_sum {U : Set S} (c : ColouredGraph C σ U →₀ k) :
    netClass k σ c = c.sum (fun G a => a • netClass k σ (Finsupp.single G 1)) ∧
      Submodule.span k (range fun G : ColouredGraph C σ U =>
        netClass k σ (Finsupp.single G 1)) = ⊤ := by
  refine ⟨?_, eq_top_iff.2 fun x _ => ?_⟩
  · conv_lhs => rw [← Finsupp.sum_single c]
    rw [map_finsuppSum]
    refine Finsupp.sum_congr fun G _ => ?_
    rw [← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
  · obtain ⟨c, rfl⟩ := (nullSubspace k C σ U).mkQ_surjective x
    rw [← Finsupp.sum_single c, map_finsuppSum]
    refine Submodule.sum_mem _ fun G _ => ?_
    change (nullSubspace k C σ U).mkQ (Finsupp.single G (c G)) ∈ _
    rw [← Finsupp.smul_single_one, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨G, rfl⟩)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The inclusion carries the class of a graph to the class of the same graph. -/
theorem inclusion_netClass {U U' : Set S} (hU : U ⊆ U') (G : ColouredGraph C σ U) :
    inclusion k σ hU (netClass k σ (Finsupp.single G 1)) = netClass k σ
        (Finsupp.single (G.ofSubset hU) 1) := by
  change Submodule.mapQ _ _ _ _ (Submodule.Quotient.mk (Finsupp.single G 1)) = _
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  simp [netClass, Finsupp.lmapDomain_apply]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The identical inclusion is the identity. -/
theorem inclusion_refl (U : Set S) :
    inclusion k (C := C) σ (subset_refl U) = LinearMap.id := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
  have : Finsupp.single G a = a • Finsupp.single G 1 := by simp
  rw [this, map_smul, map_smul]
  exact congrArg (a • ·) (inclusion_netClass (subset_refl U) G)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Inclusions compose. -/
theorem inclusion_comp {U U' U'' : Set S} (h : U ⊆ U') (h' : U' ⊆ U'') :
    inclusion k (C := C) σ h' ∘ₗ inclusion k σ h = inclusion k σ (h.trans h') := by
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext fun G a => ?_)
  have : Finsupp.single G a = a • Finsupp.single G 1 := by simp
  rw [this, map_smul, map_smul]
  refine congrArg (a • ·) ?_
  change inclusion k σ h' (inclusion k σ h (netClass k σ (Finsupp.single G 1))) = inclusion k σ _
      (netClass k σ (Finsupp.single G 1))
  rw [inclusion_netClass, inclusion_netClass, inclusion_netClass]
  rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Lemma 3.7: filling in finitely many points is onto. -/
theorem inclusion_surjective [T2Space S] {P : Set S} (hP : P.Finite) :
    Function.Surjective (inclusion (C := C) k σ (subset_univ Pᶜ)) :=
  StringNets.inclusion_surjective hP

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Theorem 3.4 (3): the class is linear in the colour of a vertex. -/
theorem netClass_recolour_add_smul {U : Set S} (G : ColouredGraph C σ U) (v : Fin G.numVertices)
    (r : k) (a b : 𝟙_ C ⟶ lineObj (G.ends v)) :
    netClass k σ (Finsupp.single (StringNets.recolourGraph G v (a + r • b)) 1) =
      netClass k σ (Finsupp.single (StringNets.recolourGraph G v a) 1) +
        r • netClass k σ (Finsupp.single (StringNets.recolourGraph G v b) 1) := by
  have h := StringNets.sum_smul_netClass_recolour G v ![(1 : k), -1, -r] ![a + r • b, a, b]
    (by simp [Fin.sum_univ_three])
  simp [Fin.sum_univ_three] at h
  linear_combination (norm := module) h

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- **The null graphs of Definition 3.1**, with the values of Theorem 2.3: combinations of graphs
that coincide outside a disc, for which the vectors that the evaluation of this theorem assigns to
their parts in the disc add up to zero. -/
theorem nullSubspace_eq_span_evaluation [T2Space S] (hC : StringNets.IsUnitCentral C) (U : Set S) :
    nullSubspace k C σ U = Submodule.span k {c | ∃ (n : ℕ) (x : Fin n → k)
      (G : Fin n → ColouredGraph C σ U) (L : List (Leg C)) (h : ℂ → S)
      (y : Fin n → (𝟙_ C ⟶ legsObj L)), IsEmbeddedDisc σ U h ∧
        (∀ i, (G i).HasEvaluation h (L.map Leg.point) (y i)) ∧
        (∀ i j, (G i).AgreeOutside (G j).toGraphData (h '' unitSquare)) ∧
        ∑ i, x i • y i = 0 ∧ c = ∑ i, Finsupp.single (G i) (x i)} := by
  refine congrArg (Submodule.span k) (Set.ext fun c => exists_congr fun n => exists_congr fun x =>
    exists_congr fun G => exists_congr fun L => exists_congr fun h => exists_congr fun y =>
      and_congr_right fun hd => and_congr_left' (forall_congr' fun i => ?_))
  exact (hasEvaluation_iff hC (hd.mono (subset_univ U))).symm

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The local relations: graphs with one value in a disc and one outside have one class. -/
theorem netClass_eq_of_hasValue {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    {G G' : ColouredGraph C σ U} {L : List (Leg C)} {c : 𝟙_ C ⟶ legsObj L}
    (hc : HasValue G.toGraphData h unitSquare L c) (hc' : HasValue G'.toGraphData h unitSquare L c)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) :=
  StringNets.netClass_eq_of_hasValue hd hc hc' ha

/-- The graph `G'` is `G` with its vertices and edges numbered in another order and its edges run
through at other speeds. -/
def IsRedrawn {U : Set S} (G G' : ColouredGraph C σ U) : Prop :=
  ∃ (vv : Fin G.numVertices ≃ Fin G'.numVertices) (ee : Fin G.numEdges ≃ Fin G'.numEdges)
    (φ : Fin G.numEdges → ℝ → ℝ), (∀ j, G'.colour (ee j) = G.colour j) ∧
    (∀ j, StrictMonoOn (φ j) (Icc 0 1) ∧ ContinuousOn (φ j) (Icc 0 1) ∧ φ j 0 = 0 ∧
      φ j 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, G'.edge (ee j) (φ j t) = G.edge j t) ∧
    ∀ v, G'.vertex (vv v) = G.vertex v ∧
      G'.halfEdges (vv v) = (G.halfEdges v).map (fun a => (ee a.1, a.2)) ∧
      ∃ he : G.ends v = G'.ends (vv v),
        G.vertexColour v ≫ eqToHom (congrArg lineObj he) = G'.vertexColour (vv v)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- One graph drawn with other numberings and parameters has the same class. -/
theorem netClass_eq_of_isRedrawn [T2Space S] {U : Set S} {G G' : ColouredGraph C σ U}
    (h : IsRedrawn G G') :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) := by
  obtain ⟨vv, ee, φ, hc, hφ, hv⟩ := h
  exact StringNets.netClass_eq_of_reparam G G' vv ee φ hc hφ hv

/-- The graph `G'` is `G` with the first half-edge at the vertex `v` moved to the end of the list,
and the colour of `v` carried by the cyclic isomorphism. -/
def IsTurned {U : Set S} (G G' : ColouredGraph C σ U) (v : Fin G.numVertices) : Prop :=
  ∃ (hE : Fin G.numVertices → List (Fin G.numEdges × Bool))
    (c : ∀ w, 𝟙_ C ⟶ lineObj ((hE w).map fun a => (G.colour a.1, a.2))),
    G'.toGraphData = { G.toGraphData with halfEdges := hE, vertexColour := c } ∧
    (∃ (a : Fin G.numEdges × Bool) (L : List (Fin G.numEdges × Bool))
      (hl : G.halfEdges v = a :: L) (hl' : hE v = L ++ [a]),
      c v = rotateLine (G.colour a.1, a.2) (L.map fun a => (G.colour a.1, a.2))
        (G.vertexColour v ≫ castLine (show G.ends v =
          (G.colour a.1, a.2) :: L.map (fun a => (G.colour a.1, a.2)) by
          simp [GraphData.ends, hl])) ≫
        castLine (show L.map (fun a => (G.colour a.1, a.2)) ++ [(G.colour a.1, a.2)] =
          (hE v).map (fun a => (G.colour a.1, a.2)) by simp [hl'])) ∧
    ∀ w, w ≠ v → ∃ he : G.halfEdges w = hE w,
      G.vertexColour w ≫ castLine (congrArg (List.map fun a => (G.colour a.1, a.2)) he) = c w

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Which half-edge is named first at a vertex does not matter. -/
theorem netClass_eq_of_isTurned {U : Set S} {G G' : ColouredGraph C σ U}
    {v : Fin G.numVertices} (hT : IsTurned G G' v) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) := by
  obtain ⟨hE, c, hG, ⟨a, L, hl, hl', hc⟩, ho⟩ := hT
  obtain ⟨h, hd, hs⟩ := G.star v
  obtain ⟨hm, hfr, hlen, hv, hgerm, huniq, hedge⟩ := hs
  generalize hq : (List.range (G.halfEdges v).length).map (fun i =>
    (⟨(i + 1 : ℝ) / ((G.halfEdges v).length + 1), 0⟩ : ℂ)) = q at hfr hlen hgerm hedge
  obtain ⟨z, qs, rfl⟩ : ∃ z qs, q = z :: qs := List.exists_cons_of_ne_nil (fun e => by
    simp [e, hl] at hlen)
  simp only [List.length_cons, hl] at hlen
  let M : List (Leg C) := (qs.zip L).map fun p => ⟨p.1, (G.colour p.2.1, p.2.2)⟩
  have hMp : M.map Leg.point = qs := by
    simpa [M, Function.comp_def] using List.map_fst_zip (l₁ := qs) (l₂ := L) (by omega)
  have hMc : M.map Leg.colour = L.map fun a => (G.colour a.1, a.2) := by
    simpa [M, Function.comp_def, List.map_map] using
      congrArg (List.map fun a => (G.colour a.1, a.2))
        (List.map_snd_zip (l₁ := qs) (l₂ := L) (by omega))
  have hval : HasValue G.toGraphData h unitSquare (M ++ [⟨z, (G.colour a.1, a.2)⟩]) _ :=
    HasValue.rotate (a := ⟨z, (G.colour a.1, a.2)⟩) (HasValue.vertex v (⟨1 / 2, 1 / 2⟩ : ℂ)
      (by simp [GraphData.ends, hl, hMc]) (by
        rw [List.map_cons, hMp]
        exact ⟨hm, hfr, by simp [hl, hlen], hv, hgerm, huniq, hedge⟩))
  refine StringNets.netClass_eq_of_hasValue hd hval ?_ ?_
  · obtain ⟨D', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁⟩ := G'
    subst hG
    have := HasValue.vertex (G := { G.toGraphData with halfEdges := hE, vertexColour := c })
      (h := h) (Q := unitSquare) (L := M ++ [⟨z, (G.colour a.1, a.2)⟩]) v ⟨1 / 2, 1 / 2⟩
      (by simp [GraphData.ends, hl', hMc]) ?_
    · convert this using 1
      have key : ∀ (L₁ L₂ : List (C × Bool)) (e : L₁ = L₂) (b : C × Bool)
          (e₁ : (hE v).map (fun a => (G.colour a.1, a.2)) = L₂ ++ [b])
          (e₀ : (G.halfEdges v).map (fun a => (G.colour a.1, a.2)) = b :: L₂)
          (e₁' : L₁ ++ [b] = (M ++ [(⟨z, (G.colour a.1, a.2)⟩ : Leg C)]).map Leg.colour)
          (e₁'' : (hE v).map (fun a => (G.colour a.1, a.2)) =
            (M ++ [(⟨z, (G.colour a.1, a.2)⟩ : Leg C)]).map Leg.colour),
          rotateLine b L₁ (G.vertexColour v ≫ castLine (e₀.trans (by rw [e]))) ≫ castLine e₁' =
          (rotateLine b L₂ (G.vertexColour v ≫ castLine e₀) ≫ castLine e₁.symm) ≫
            castLine e₁'' := by
        rintro L₁ L₂ rfl b e₁ e₀ e₁' e₁''
        simp [castLine]
      dsimp only
      rw [hc]
      exact key _ _ hMc _ (by simp [hl'])
        (by simp [hl]) (by simp) (by simp [hl', hMc])
    · rw [List.map_append, hMp]
      refine ⟨hm, fun x hx => hfr x (by simp at hx ⊢; tauto), by simp [hl', hlen], hv,
        fun i b x hb hx => ?_, huniq, fun e t ht hmem => ?_⟩
      · simp only [hl', List.map_cons, List.map_nil] at hb hx
        rcases lt_trichotomy i L.length with hi | rfl | hi
        · rw [List.getElem?_append_left hi] at hb
          rw [List.getElem?_append_left (by omega)] at hx
          exact hgerm (i + 1) b x (by simpa [hl] using hb) (by simpa using hx)
        · rw [List.getElem?_append_right le_rfl] at hb
          rw [List.getElem?_append_right (by omega)] at hx
          simp at hb
          simp [show L.length = qs.length by omega] at hx
          exact hgerm 0 b x (by simp [hl, hb]) (by simp [hx])
        · rw [List.getElem?_eq_none (by simp; omega)] at hb
          simp at hb
      · obtain ⟨y, hy, hy'⟩ := hedge e t ht hmem
        exact ⟨y, by simp at hy ⊢; tauto, hy'⟩
  · obtain ⟨D', p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁⟩ := G'
    subst hG
    have hne : ∀ w, G.vertex w ∉ h '' unitSquare → w ≠ v := fun w hw e => hw
      ⟨⟨1 / 2, 1 / 2⟩, ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩, e ▸ hv.symm⟩
    refine ⟨⟨fun e x hx y hy _ _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩, fun _ _ => rfl⟩, fun w hw => ?_⟩,
      fun e x hx y hy _ _ => ⟨e, id, rfl, strictMonoOn_id, continuousOn_id,
        fun t ht => ⟨hx.1.trans ht.1, ht.2.trans hy.2⟩, fun _ _ => rfl⟩, fun w hw => ?_⟩
    · obtain ⟨he, hcw⟩ := ho w (hne w hw)
      exact ⟨w, rfl, congrArg _ he, hcw, fun i b hb => ⟨b, by simpa [← he] using hb,
        1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _,
        fun _ _ => rfl⟩⟩
    · obtain ⟨he, hcw⟩ := ho w (hne w hw)
      refine ⟨w, rfl, congrArg _ he.symm, ?_, fun i b hb => ⟨b, by simpa [he] using hb,
        1, ⟨one_pos, le_rfl⟩, id, rfl, strictMonoOn_id, continuousOn_id, mapsTo_id _,
        fun _ _ => rfl⟩⟩
      simp [← hcw, castLine]

/-- Example 3.3: with a simple unit the string nets of the plane are the field, a graph going to
its value in any disc round it. -/
theorem netSpace_plane (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    ∃ e : NetSpace k C planeOrientation univ ≃ₗ[k] k,
      e (netClass k planeOrientation
          (Finsupp.single (ColouredGraph.empty planeOrientation univ) 1)) = 1 ∧
      ∀ (G : ColouredGraph C planeOrientation univ) (g : ℂ → ℂ) (c : 𝟙_ C ⟶ 𝟙_ C),
        IsEmbeddedDisc planeOrientation univ g → G.support ⊆ g '' openUnitSquare →
          HasValue G.toGraphData g unitSquare [] c →
            c = e (netClass k planeOrientation (Finsupp.single G 1)) • 𝟙 (𝟙_ C) :=
  StringNets.exists_netSpace_plane_equiv hk planeOrientation fun A hA =>
    isEmbeddedDisc_affine A hA (mapsTo_univ _ _)

/-- The string nets of the interior of a disc are the field. -/
theorem netSpace_openDisc [T2Space S] (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {h : ℂ → S} (hd : IsEmbeddedDisc σ univ h) :
    ∃ e : NetSpace k C σ (h '' openUnitSquare) ≃ₗ[k] k,
      e (netClass k σ (Finsupp.single (ColouredGraph.empty σ (h '' openUnitSquare)) 1)) = 1 := by
  obtain ⟨e, he, -⟩ := StringNets.exists_netSpace_openDisc_equiv hk hd
  exact ⟨e, he⟩

open Published5.StringNet in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Definition 3.1 for a surface with boundary has a boundary value, the legs of the graphs. Without
legs it is the string-net space of the interior, class by class. -/
theorem exists_equiv_spaceWithLegs {U : Set S} {V : LegFamily C U} (hV : V.1 = []) :
    ∃ e : SpaceWithLegs k σ U V ≃ₗ[k] NetSpace k C σ U,
      ∀ (G : GraphWithLegs σ U V) (G' : ColouredGraph C σ U), G.toGraphData = G'.toGraphData →
        e (SpaceWithLegs.mk k G) = netClass k σ (Finsupp.single G' 1) :=
  ⟨spaceNoLegsEquiv hV k, fun G G' h => by
    rw [show G = ofColouredGraph hV G' from GraphWithLegs.ext_toGraphData h, spaceNoLegsEquiv_mk]⟩

open Published5.StringNet FurtherTheorems.AnnularNets in
/-- On an open disc, here the open annulus cut along a radius, the string nets with the legs
`V₁, …, Vₙ` out of the disc are the morphisms from the unit to `V₁ ⊗ ⋯ ⊗ Vₙ`; without legs they are
the string-net space of the disc. -/
theorem nonempty_equiv_disc (hk : Function.Surjective (algebraMap k (End (𝟙_ C))))
    {V : CircleValue C} (hV : ∀ x ∈ V.points, 0 < x.1) {L : LegFamily C strip}
    (hL : L.1 = V.points.map (vertical (1 / 4) (-1))) :
    Nonempty (SpaceWithLegs k orientation strip L ≃ₗ[k]
        (𝟙_ C ⟶ Autonomous.listObj (fun X => X) V.colours)) ∧
      (V.points = [] → Nonempty (SpaceWithLegs k orientation strip L ≃ₗ[k]
        NetSpace k C orientation strip)) := by
  let O : CircleValue C := ⟨[], List.Pairwise.nil, by simp⟩
  have hO : ∀ x ∈ O.points, 0 < x.1 := by simp [O]
  obtain rfl : L = stripLegs hO hV := Subtype.ext hL
  exact ⟨⟨stripEquiv hO hV k (StringNets.isUnitCentral_of_surjective k hk)⟩,
    fun h => ⟨(exists_equiv_spaceWithLegs (hL.trans (by rw [h, List.map_nil]))).choose⟩⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Theorem 3.4 (2): a graph moved inside a disc, by a piecewise-linear positive change of the
square that fixes its sides, has the same class, whether it lies in the disc or crosses it. -/
theorem netClass_isotopy [T2Space S] (hC : StringNets.IsUnitCentral C) {U : Set S}
    (G : ColouredGraph C σ U) {h : ℂ → S} (hd : IsEmbeddedDisc σ U h) {κ : ℂ → ℂ}
    (hκ : StringNets.IsSquareChange κ) (hside : ∀ z ∈ frontier unitSquare, κ z = z) {φ : S → S}
    (hφi : Function.Injective φ) (hφ : ∀ z ∈ unitSquare, φ (h z) = h (κ z))
    (hout : ∀ x ∉ h '' unitSquare, φ x = x) (G' : ColouredGraph C σ U)
    (hG' : G'.toGraphData = StringNets.mapData φ G.toGraphData) {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hv : HasValue G.toGraphData h unitSquare L c) :
    netClass k σ (Finsupp.single G 1) = netClass k σ (Finsupp.single G' 1) :=
  StringNets.netClass_mapData_of_squareChange hC G hd hκ hside hφi hφ hout G' hG' hv

/-- The possible colours of the vertices of a graph when `col` are the colours of its edges. -/
abbrev VertexColours {U : Set S} (G : ColouredGraph C σ U) (col : Fin G.numEdges → C) : Type v :=
  ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map fun a => (col a.1, a.2))

/-- The colours `c'` of the vertices are `c` with the isomorphism `g` of two colours of the edge `e`
composed into the colours of the vertices at both ends of `e`: into `cm` at the far end, and from
there at the near end. -/
def IsCarried {U : Set S} (G : ColouredGraph C σ U) (e : Fin G.numEdges)
    {col col' : Fin G.numEdges → C} (g : col e ≅ col' e) (c : VertexColours G col)
    (c' : VertexColours G col') : Prop :=
  ∃ cm : ∀ v, 𝟙_ C ⟶ lineObj ((G.halfEdges v).map (StringNets.midEnd e col (col e) (col' e))),
    (∀ v, (e, false) ∉ G.halfEdges v → ∀ he, cm v ≫ StringNet.castLine he = c v) ∧
    (∀ v, (e, true) ∉ G.halfEdges v → ∀ he, cm v ≫ StringNet.castLine he = c' v) ∧
    (∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, false) :: L₂ → ∀ w w',
      c v = cm v ≫ StringNets.inWord (o := StringNets.lineLetter)
        (X := [(col' e, false)]) (Y := [(col e, false)])
        (L₁.map (StringNets.midEnd e col (col e) (col' e)))
        (L₂.map (StringNets.midEnd e col (col e) (col' e))) w w'
        ((ρ_ ((col' e)ᘁ : C)).hom ≫ g.homᘁ ≫ (ρ_ ((col e)ᘁ : C)).inv)) ∧
    ∀ v L₁ L₂, G.halfEdges v = L₁ ++ (e, true) :: L₂ → ∀ w w',
      c' v = cm v ≫ StringNets.inWord (o := StringNets.lineLetter)
        (X := [(col e, true)]) (Y := [(col' e, true)])
        (L₁.map (StringNets.midEnd e col (col e) (col' e)))
        (L₂.map (StringNets.midEnd e col (col e) (col' e))) w w'
        ((ρ_ (col e)).hom ≫ g.hom ≫ (ρ_ (col' e)).inv)

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Theorem 3.4 (1): an isomorphism of the colour of an edge, composed into the colours at both
its ends, keeps the class. -/
theorem netClass_isomorphic_colouring [T2Space S] {U : Set S} (G : ColouredGraph C σ U)
    {e : Fin G.numEdges}
    (hs : ∀ τ ∈ Ioo (0 : ℝ) 1, ∃ (g : ℂ → S) (a b : ℝ), IsEmbeddedDisc σ U g ∧
      StringNets.IsStraightStretch G.toGraphData g e a b ∧ τ ∈ Ioo a b)
    {col col' : Fin G.numEdges → C} (hcol : ∀ f, f ≠ e → col' f = col f) {g : col e ≅ col' e}
    {c : VertexColours G col} {c' : VertexColours G col'} (h : IsCarried G e g c c') :
    netClass k σ (Finsupp.single (StringNets.recolourAll G col c) 1) =
      netClass k σ (Finsupp.single (StringNets.recolourAll G col' c') 1) := by
  obtain ⟨cm, h₁, h₂, h₃, h₄⟩ := h
  exact StringNets.netClass_slide G hs hcol g.hom cm c c' h₁ h₂ h₃ h₄

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Relation (3.3): a graph with a value in a disc on legs whose space of morphisms is zero has
class zero. -/
theorem netClass_eq_zero {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    (G : ColouredGraph C σ U) {L : List (Leg C)} [Subsingleton (𝟙_ C ⟶ legsObj L)]
    {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c) :
    netClass k σ (Finsupp.single G 1) = 0 :=
  StringNets.netClass_eq_zero_of_subsingleton hd G hc

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Evaluations that are one at the empty graph agree on the smaller part. -/
theorem evaluation_inclusion {U U' : Set S} (hU : U ⊆ U') (e : NetSpace k C σ U ≃ₗ[k] k)
    (he : e (netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1)) = 1)
    (e' : NetSpace k C σ U' ≃ₗ[k] k)
    (he' : e' (netClass k σ (Finsupp.single (ColouredGraph.empty σ U') 1)) = 1)
    (x : NetSpace k C σ U) : e' (inclusion k σ hU x) = e x := by
  have hx : x = e x • netClass k σ (Finsupp.single (ColouredGraph.empty σ U) 1) :=
    e.injective (by rw [map_smul, he, smul_eq_mul, mul_one])
  have hi : inclusion k σ hU (netClass k σ (Finsupp.single (ColouredGraph.empty (C := C) σ U) 1)) =
      netClass k σ (Finsupp.single (ColouredGraph.empty σ U') 1) := inclusion_netClass hU _
  conv_lhs => rw [hx, map_smul, hi, map_smul, he', smul_eq_mul, mul_one]

/-- Example 3.3: the value of a graph in the open square is its value in the plane. -/
theorem inclusion_square (hk : Function.Bijective (algebraMap k (End (𝟙_ C)))) :
    ∃ (e : NetSpace k C planeOrientation openUnitSquare ≃ₗ[k] k)
      (e' : NetSpace k C planeOrientation univ ≃ₗ[k] k),
      e (netClass k planeOrientation (Finsupp.single (ColouredGraph.empty _ _) 1)) = 1 ∧
      e' (netClass k planeOrientation (Finsupp.single (ColouredGraph.empty _ _) 1)) = 1 ∧
      ∀ x, e' (inclusion k planeOrientation (subset_univ _) x) = e x := by
  have hd : IsEmbeddedDisc planeOrientation univ (AffineMap.id ℝ ℂ) :=
    isEmbeddedDisc_affine (AffineMap.id ℝ ℂ) (by simp) (mapsTo_univ _ _)
  obtain ⟨e, he, -⟩ := StringNets.exists_netSpace_equiv (k := k) (C := C)
    (σ := planeOrientation) (U := openUnitSquare) hk fun K hK hKU => by
      obtain ⟨g, hg, h⟩ := StringNets.exists_disc_inside hd hK (by simpa using hKU)
      exact ⟨g, by simpa using hg, h⟩
  obtain ⟨e', he', -⟩ := netSpace_plane (C := C) hk
  exact ⟨e, e', he, he', evaluation_inclusion _ e he e' he'⟩

/-- With a simple unit the inclusion of one part exhausted by discs in another is bijective. -/
theorem inclusion_bijective [T2Space S] (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    {U U' : Set S}
    (hex : ∀ K, IsCompact K → K ⊆ U → ∃ g, IsEmbeddedDisc σ U g ∧ K ⊆ g '' openUnitSquare)
    (hex' : ∀ K, IsCompact K → K ⊆ U' → ∃ g, IsEmbeddedDisc σ U' g ∧ K ⊆ g '' openUnitSquare)
    (hU : U ⊆ U') : Function.Bijective (inclusion k (C := C) σ hU) :=
  StringNets.inclusion_bijective hk hex hex' hU

open TensorProduct in
omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- Theorem 3.4 (4): the string nets of a disjoint union are the tensor product of those of its two
parts, which takes two graphs to the graph that consists of them. -/
theorem netSpace_union [T2Space S] {U₁ U₂ : Set S} (h₁ : IsOpen U₁) (h₂ : IsOpen U₂)
    (hU : Disjoint U₁ U₂) :
    ∃ e : NetSpace k C σ U₁ ⊗[k] NetSpace k C σ U₂ ≃ₗ[k] NetSpace k C σ (U₁ ∪ U₂),
      ∀ (G₁ : ColouredGraph C σ U₁) (G₂ : ColouredGraph C σ U₂),
        ∃ G : ColouredGraph C σ (U₁ ∪ U₂), G.AgreeOutside G₁.toGraphData U₂ ∧
          G.AgreeOutside G₂.toGraphData U₁ ∧
          e (netClass k σ (Finsupp.single G₁ 1) ⊗ₜ netClass k σ (Finsupp.single G₂ 1)) =
            netClass k σ (Finsupp.single G 1) := by
  obtain ⟨⟨e, he⟩, h⟩ := FurtherNotions.StringNetUnion.exists_tensorEquiv
    (k := k) (C := C) (σ := σ) h₁ h₂ hU
  refine ⟨e, fun G₁ G₂ => ?_⟩
  obtain ⟨G, h, h'⟩ := h G₁ G₂
  exact ⟨G, h, h', he G₁ G₂ G h h'⟩

end General

section Kernel

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C] {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S}

/-- The kernel of filling punctures in is killed by every linear function that does not see the
operators of the punctures. -/
theorem ker_inclusion_le_of_plaquettes [TensorCat.IsSphericalFusion k C] [IsAlgClosed k]
    [CharZero k] {P : Set S} (hP : P.Finite) {W : Type*} [AddCommGroup W] [Module k W]
    (B : P → Module.End k (NetSpace k C σ Pᶜ)) (hB : ∀ p : P, IsPlaquette k P (p : S) (B p))
    (E : NetSpace k C σ Pᶜ →ₗ[k] W) (hE : ∀ p, E ∘ₗ B p = E) :
    LinearMap.ker (inclusion k σ (subset_univ Pᶜ)) ≤ LinearMap.ker E := by
  have hC := StringNets.isUnitCentral_of_surjective k
    (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective
  refine StringNets.ker_inclusion_le_ker hC hP E
    fun p hp g hg hgc hgP G G' hag hgen L c hv hv' => ?_
  have := congrArg E
    (StringNets.plaquette_netClass_eq_of_hasValue hC hP (hB ⟨p, hp⟩) hg hgc hgP hag hgen hv hv')
  have e := fun x => LinearMap.congr_fun (hE ⟨p, hp⟩) x
  exact (e _).symm.trans (this.trans (e _))

/-- Lemma 3.7: the kernel of filling finitely many punctures in is spanned by the differences of two
graphs of which one strand passes a puncture on the right in one and on the left in the other. -/
theorem ker_inclusion_eq_span (hC : StringNets.IsUnitCentral C) {P : Set S} (hP : P.Finite) :
    LinearMap.ker (inclusion (C := C) k σ (subset_univ Pᶜ)) =
      Submodule.span k {x | ∃ (p : S) (G G' : ColouredGraph C σ Pᶜ),
        FurtherNotions.FilledPuncture.IsPassage P p G G' ∧
        x = netClass k σ (Finsupp.single G 1) - netClass k σ (Finsupp.single G' 1)} :=
  FurtherNotions.FilledPuncture.ker_inclusion hC hP

/-- Theorem 3.9: the operators of the punctures are projectors, commute and do not change what a
string net is on the closed surface, and the vectors that they fix are the string nets of the closed
surface, by the inclusion. -/
theorem inclusion_bijective_fixed [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] [CharZero k]
    {P : Set S} (hP : P.Finite) :
    ∃ B : P → Module.End k (NetSpace k C σ Pᶜ), (∀ p : P, IsPlaquette k P (p : S) (B p)) ∧
      (∀ p, B p * B p = B p) ∧ (∀ p q, B p * B q = B q * B p) ∧
      (∀ p ψ, inclusion k σ (subset_univ Pᶜ) (B p ψ) = inclusion k σ (subset_univ Pᶜ) ψ) ∧
      Function.Bijective
        (inclusion k σ (subset_univ Pᶜ) ∘ₗ (⨅ p : P, LinearMap.ker (B p - 1)).subtype) := by
  obtain ⟨B, h₁, h₂, h₃, h₄⟩ := StringNets.exists_projectors (k := k) (C := C) (σ := σ) hP
  have hC := StringNets.isUnitCentral_of_surjective k
    (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective
  exact ⟨B, h₁, h₂, h₃, fun p => LinearMap.congr_fun
    (StringNets.inclusion_comp_plaquette hC hP p.2 (h₁ p)), h₄⟩

/-- Example 3.3: every string net of the sphere is a multiple of the empty graph, and the space is
the field. -/
theorem netSpace_sphere [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] [CharZero k] :
    Submodule.span k {netClass k StringNets.Octahedron.orientation
        (Finsupp.single (ColouredGraph.empty (C := C) StringNets.Octahedron.orientation univ) 1)} =
            ⊤ ∧
      ∃ E : NetSpace k C StringNets.Octahedron.orientation univ ≃ₗ[k] k,
        E (netClass k StringNets.Octahedron.orientation
          (Finsupp.single (ColouredGraph.empty (C :=
              C) StringNets.Octahedron.orientation univ) 1)) = 1 :=
  ⟨StringNets.span_netClass_empty_sphere TensorCat.IsFusion.unit_end,
    StringNets.exists_netSpace_sphere_equiv⟩

open StringNets.Octahedron in
/-- Corollary 3.8: the value of a graph in the plane, which is the sphere without a point, is its
value on the sphere. -/
theorem inclusion_sphere [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] [CharZero k] :
    ∃ (e : NetSpace k C orientation {south}ᶜ ≃ₗ[k] k)
      (e' : NetSpace k C orientation univ ≃ₗ[k] k),
      e (netClass k orientation (Finsupp.single (ColouredGraph.empty _ _) 1)) = 1 ∧
      e' (netClass k orientation (Finsupp.single (ColouredGraph.empty _ _) 1)) = 1 ∧
      ∀ x, e' (inclusion k orientation (subset_univ _) x) = e x := by
  obtain ⟨e, he, -⟩ := StringNets.exists_netSpace_equiv (k := k) (C := C) (σ := orientation)
    TensorCat.IsFusion.unit_end exists_disc_compl_south
  obtain ⟨e', he'⟩ := StringNets.exists_netSpace_sphere_equiv (k := k) (C := C)
  exact ⟨e, e', he, he', evaluation_inclusion _ e he e' he'⟩

open StringNets.Octahedron in
/-- With two objects between which all morphisms are zero, filling the northern pole of the sphere
without both poles in is not injective: the inclusion forgets the colour of the equator. -/
theorem inclusion_not_injective [CharZero k]
    (hk : Function.Bijective (algebraMap k (End (𝟙_ C))))
    (hfin : ∀ Z Z' : C, Module.Finite k (Z ⟶ Z')) {a b : C} [Nontrivial (a ⟶ a)]
    [Nontrivial (b ⟶ b)] [Subsingleton (a ⟶ b)] [Subsingleton (b ⟶ a)] :
    ¬ Function.Injective (inclusion k (C := C) orientation (U := {north, south}ᶜ)
      (compl_subset_compl.2 (singleton_subset_iff.2 (Or.inr rfl) :
        ({south} : Set StringNets.Octahedron) ⊆ {north, south}))) :=
  StringNets.not_injective_inclusion_pole hk hfin (a := a) (b := b)

/-- Relation (3.2): a small loop is the dimension of its colour times the graph without it. -/
theorem netClass_small_loop [TensorCat.IsSphericalFusion k C] {p : S} {X : C}
    {G G' : ColouredGraph C σ ({p} : Set S)ᶜ} (hG' : IsLoopAround p X G G') :
    netClass k σ (Finsupp.single (G'.ofSubset (subset_univ _)) 1) =
      PivotalCategoryB.scalarDim k X •
        netClass k σ (Finsupp.single (G.ofSubset (subset_univ _)) 1) :=
  StringNets.netClass_loop_univ (StringNets.isUnitCentral_of_surjective k
    (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective) (finite_singleton p) rfl hG'

/-- Relation (3.5): small loops of all simple colours, each times its dimension, add up to the sum
of the squares of the dimensions. -/
theorem netClass_dashed_loop [TensorCat.IsSphericalFusion k C] [Fintype (TensorCat.SimpleClass C)]
    {p : S} {G : ColouredGraph C σ ({p} : Set S)ᶜ}
    {G' : TensorCat.SimpleClass C → ColouredGraph C σ ({p} : Set S)ᶜ}
    (hG' : ∀ i, IsLoopAround p i.out G (G' i)) :
    ∑ i, PivotalCategoryB.scalarDim k i.out •
        netClass k σ (Finsupp.single ((G' i).ofSubset (subset_univ _)) 1) =
      (∑ i : TensorCat.SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2) •
        netClass k σ (Finsupp.single (G.ofSubset (subset_univ _)) 1) := by
  simp_rw [netClass_small_loop (k := k) (hG' _), smul_smul, ← sq, Finset.sum_smul]

/-- Relation (3.7): under the weighted loop round a puncture a strand moves across the puncture, as
does whatever else keeps its value in a disc of the surface, the puncture filled in. -/
theorem plaquette_netClass_eq [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] [CharZero k] {p : S}
    {B : Module.End k (NetSpace k C σ ({p} : Set S)ᶜ)} (hB : IsPlaquette k {p} p B) {h : ℂ → S}
    (hd : IsEmbeddedDisc σ univ h) {G G' : ColouredGraph C σ ({p} : Set S)ᶜ} {L : List (Leg C)}
    {c : 𝟙_ C ⟶ legsObj L} (hc : HasValue G.toGraphData h unitSquare L c)
    (hc' : HasValue G'.toGraphData h unitSquare L c)
    (ha : G.AgreeOutside G'.toGraphData (h '' unitSquare)) :
    B (netClass k σ (Finsupp.single G 1)) = B (netClass k σ (Finsupp.single G' 1)) := by
  have hC := StringNets.isUnitCentral_of_surjective k
    (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective
  have hi := StringNets.isIdempotentElem_plaquette (finite_singleton p) rfl hB
  obtain ⟨hinj, -⟩ := StringNets.bijective_inclusion_comp_fixed (finite_singleton p)
    (fun _ : Unit => p) (by simp) (by simp) (fun _ => B) (fun _ => hB) (fun _ => hi)
    fun _ _ => Commute.refl _
  have hfix : ∀ x, B x ∈ ⨅ _ : Unit, LinearMap.ker (B - 1) := fun x => by
    simpa [sub_eq_zero] using LinearMap.congr_fun hi.eq x
  have hl := LinearMap.congr_fun
    (StringNets.inclusion_comp_plaquette hC (finite_singleton p) rfl hB)
  refine congrArg Subtype.val (@hinj ⟨_, hfix _⟩ ⟨_, hfix _⟩ ((hl _).trans (.trans ?_ (hl _).symm)))
  rw [inclusion_netClass, inclusion_netClass]
  exact netClass_eq_of_hasValue hd hc hc' ha

/-- Relation (3.7): under small loops of all simple colours round a puncture, each times its
dimension, a strand moves from one side of the puncture to the other. -/
theorem netClass_strand_across_loop [TensorCat.IsSphericalFusion k C] [IsAlgClosed k] [CharZero k]
    [Fintype (TensorCat.SimpleClass C)] {p : S} {G G' : ColouredGraph C σ ({p} : Set S)ᶜ}
    (h : FurtherNotions.FilledPuncture.IsPassage {p} p G G')
    {H H' : TensorCat.SimpleClass C → ColouredGraph C σ ({p} : Set S)ᶜ}
    (hH : ∀ i, IsLoopAround p i.out G (H i)) (hH' : ∀ i, IsLoopAround p i.out G' (H' i)) :
    ∑ i, PivotalCategoryB.scalarDim k i.out • netClass k σ (Finsupp.single (H i) 1) =
      ∑ i, PivotalCategoryB.scalarDim k i.out • netClass k σ (Finsupp.single (H' i) 1) := by
  have hC := StringNets.isUnitCentral_of_surjective k
    (TensorCat.IsFusion.unit_end (k := k) (C := C)).surjective
  obtain ⟨B, hB⟩ := StringNets.exists_isPlaquette (k := k) (σ := σ) hC (finite_singleton p)
    (mem_singleton p)
  obtain ⟨g, a, hd, -, -, hag, hs, hs'⟩ := h
  have key := plaquette_netClass_eq hB hd (hs.hasValue (X := a.1)) hs'.hasValue hag
  rw [(hB G).2 H hH, (hB G').2 H' hH', finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype] at key
  have hD := PivotalCategoryB.categoryDim_out_ne_zero k (C := C)
  rw [PivotalCategoryB.categoryDim, finsum_eq_sum_of_fintype] at hD
  exact smul_right_injective _ (inv_ne_zero hD) key

omit [T2Space S] in
open TensorCat in
/-- Relations (3.1) and (3.6): parallel strands in a disc are the sum, over the simple colours of
one strand and over dual bases of the vertices at its two ends, of the two vertices joined by it,
each times the dimension of that colour. -/
theorem netClass_parallel_strands [IsSphericalFusion k C] [IsAlgClosed k] [CharZero k]
    [Fintype (SimpleClass C)] {U : Set S} {h : ℂ → S} (hd : IsEmbeddedDisc σ U h)
    {L : List (Leg C)} {X : List (C × Bool)}
    (b : ∀ i : SimpleClass C, NetPicture.DualBases k X [(i.out, true)]) {G₀ : ColouredGraph C σ U}
    (h₀ : NetPicture.Has G₀ h L (StringNets.nestedTurnOn X))
    {G : ∀ i, Fin (b i).size → ColouredGraph C σ U}
    (hG : ∀ i t,
      NetPicture.Fill G₀ h L (G i t) (NetPicture.joined ((b i).into t) ((b i).back t))) :
    ∑ i, PivotalCategoryB.scalarDim k i.out • ∑ t, netClass k σ (Finsupp.single (G i t) 1) =
      netClass k σ (Finsupp.single G₀ 1) := by
  obtain ⟨hL, h₀⟩ := h₀
  classical
  let T := Option (Σ i, Fin (b i).size)
  let e := (Fintype.equivFin T).symm
  let x : T → k := fun a => a.elim (-1) fun p => PivotalCategoryB.scalarDim k p.1.out
  let H : T → ColouredGraph C σ U := fun a => a.elim G₀ fun p => G p.1 p.2
  let y : T → (𝟙_ C ⟶ legsObj L) := fun a =>
    a.elim (StringNets.nestedTurnOn X ≫ castLine hL) fun p =>
      NetPicture.joined ((b p.1).into p.2) ((b p.1).back p.2) ≫ castLine hL
  have hag : ∀ a, (H a).AgreeOutside G₀.toGraphData (h '' unitSquare) := by
    rintro (_ | p)
    exacts [StringNets.agreeOutside_self _ _, (hG p.1 p.2).2]
  have key := StringNets.sum_smul_netClass_eq_zero (k := k) hd (x ∘ e) (H ∘ e) (y ∘ e)
    (fun j => by
      rcases hj : e j with _ | p
      · simpa [H, y, hj] using h₀
      · simpa [H, y, hj] using (hG p.1 p.2).1.choose_spec)
    (fun i j => StringNets.AgreeOutside.trans (hag _) ⟨(hag _).2, (hag _).1⟩)
    ((Equiv.sum_comp e fun a => x a • y a).trans (by
      have hs : (∑ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out •
          ∑ t, NetPicture.joined ((b i).into t) ((b i).back t)) ≫ castLine hL =
            StringNets.nestedTurnOn X ≫ castLine hL := congrArg (· ≫ castLine hL)
        (StringNets.sum_glueLines_eq_nestedTurnOn k (inferInstance : IsFusion k C) true X
          (fun i => (b i).into) (fun i => (b i).back) fun i => (b i).isDualPair)
      simp only [Preadditive.sum_comp, Linear.smul_comp, Finset.smul_sum] at hs
      simp only [T, x, y, Fintype.sum_option, Fintype.sum_sigma, Option.elim, neg_smul, one_smul,
        neg_add_eq_zero]
      exact hs.symm))
  replace key :=
    (Equiv.sum_comp e fun a => x a • netClass k σ (Finsupp.single (H a) 1)).symm.trans key
  simp only [T, x, H, Fintype.sum_option, Fintype.sum_sigma, Option.elim, neg_smul, one_smul,
    neg_add_eq_zero] at key
  simp only [Finset.smul_sum]
  exact key.symm

/-- Lemma 3.6: in two disjoint discs, a vertex coloured `Φ` joined to one of two vertices with dual
bases as colours can be moved to the disc of the other and joined to that one. -/
theorem netClass_dual_vertices {U : Set S} (D : NetPicture.TwoDiscs C σ U) {X Y I : List (C × Bool)}
    (Φ : lineObj X ⟶ lineObj Y) (b : NetPicture.DualBases k Y I) (b' : NetPicture.DualBases k X I)
    {G : Fin b.size → ColouredGraph C σ U} {G' : Fin b'.size → ColouredGraph C σ U}
    (hG : ∀ t, D.Fill (G t) (NetPicture.joined Φ (b.into t)) (NetPicture.vertex (b.back t)))
    (hG' : ∀ u, D.Fill (G' u) (NetPicture.vertex (b'.into u)) (NetPicture.joined (b'.back u) Φ)) :
    ∑ t, netClass k σ (Finsupp.single (G t) 1) = ∑ u, netClass k σ (Finsupp.single (G' u) 1) := by
  have key (hL : oppositeLine X ++ I = D.fstLegs.map Leg.colour)
      (hL' : oppositeLine I ++ Y = D.sndLegs.map Leg.colour) :=
    FurtherNotions.StringNets.sum_netClass_dual_vertices D.isEmbeddedDisc_fst D.isEmbeddedDisc_snd
      D.disjoint Φ b.isDualPair b'.isDualPair hL hL' G G' (fun t => (hG t).1.choose_spec)
      (fun t => (hG t).2.1.choose_spec) (fun u => (hG' u).1.choose_spec)
      (fun u => (hG' u).2.1.choose_spec) (fun t => (hG t).2.2) fun u => (hG' u).2.2
  rcases isEmpty_or_nonempty (Fin b.size) with hb | ⟨⟨t⟩⟩
  · rcases isEmpty_or_nonempty (Fin b'.size) with hb' | ⟨⟨u⟩⟩
    · rw [Finset.univ_eq_empty, Finset.univ_eq_empty, Finset.sum_empty, Finset.sum_empty]
    · exact key (hG' u).1.choose (hG' u).2.1.choose
  · exact key (hG t).1.choose (hG t).2.1.choose

end Kernel

section Scalars

variable {k : Type w} [Field k] {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]
  [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S)

/-- Coloured by the elements of a group, with trivial pivotal isomorphisms, the class of a graph is
zero exactly when a vertex is coloured zero. -/
theorem netClass_group_eq_zero_iff {A : Type u} [Group A]
    [PivotalCategoryB (TensorCat.PointedSkel k A)]
    (hp : ∀ Z : TensorCat.PointedSkel k A, (PivotalCategoryB.pivotalIso Z).hom.1 = 1) {U : Set S}
    (G : ColouredGraph (TensorCat.PointedSkel k A) σ U) :
    netClass k σ (Finsupp.single G 1) = 0 ↔ ∃ v, G.vertexColour v = 0 := by
  constructor
  · intro h
    let T : (ColouredGraph (TensorCat.PointedSkel k A) σ U →₀ k) →ₗ[k] k :=
      Finsupp.linearCombination k fun G => FurtherNotions.GroupNets.weight G.toGraphData univ
    have hT : nullSubspace k (TensorCat.PointedSkel k A) σ U ≤ LinearMap.ker T :=
      Submodule.span_le.2 (by
        rintro c ⟨n, x, G, L, g, y, hd, hy, hag, hs, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, map_sum]
        simpa [T] using FurtherNotions.GroupNets.sum_mul_weight_eq_zero hp hd.injOn hy hag hs)
    have h0 := hT ((Submodule.Quotient.mk_eq_zero _).1 h)
    rw [LinearMap.mem_ker, Finsupp.linearCombination_single, one_smul,
      FurtherNotions.GroupNets.weight, preimage_univ, finprod_mem_univ, finprod_eq_prod_of_fintype,
      Finset.prod_eq_zero_iff] at h0
    exact h0.imp fun v hv => TensorCat.PointedSkel.hom_ext hv.2
  · rintro ⟨v, hv⟩
    have := netClass_recolour_add_smul (k := k) G v 1 0 0
    have hG : StringNets.recolourGraph G v (G.vertexColour v) = G :=
      StringNets.colouredGraph_ext (StringNets.recolour_self G.toGraphData v)
    rwa [one_smul, one_smul, add_zero, ← hv, hG, left_eq_add] at this

/-- The class of the empty graph is not zero. -/
theorem netClass_empty_ne_zero (U : Set S) :
    netClass k σ (Finsupp.single (ColouredGraph.empty (C := Scalars k) σ U) 1) ≠ 0 := by
  intro h
  have := congrArg (Scalars.productMap k σ U) h
  rw [Scalars.productMap_netClass_empty, map_zero] at this
  exact one_ne_zero this

/-- Over the field with two elements the space of string nets of the plane coloured by scalars has
two elements, while there are infinitely many coloured graphs. -/
theorem netSpace_plane_card :
    Nat.card (NetSpace (ZMod 2) (Scalars (ZMod 2)) planeOrientation univ) = 2 := by
  have hk : Function.Bijective (algebraMap (ZMod 2) (End (𝟙_ (Scalars (ZMod 2))))) := by
    have hval : ∀ c : ZMod 2,
        (algebraMap (ZMod 2) (End (𝟙_ (Scalars (ZMod 2)))) c).1 = c := fun c => by
      rw [Algebra.algebraMap_eq_smul_one]
      exact (TensorCat.PointedSkel.smul_val _ _).trans (mul_one c)
    exact ⟨fun a b h => (hval a).symm.trans ((congrArg Subtype.val h).trans (hval b)),
      fun f => ⟨f.1, TensorCat.PointedSkel.hom_ext (hval f.1)⟩⟩
  obtain ⟨e, -⟩ := netSpace_plane hk
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

/-- The classes of isolated vertices with different scalars differ. -/
theorem netClass_dot_injective {a b : k}
    (h : netClass k planeOrientation
        (Finsupp.single (Dot.graph (a • 𝟙 (𝟙_ (Scalars k))) (subset_univ _)) 1) =
      netClass k planeOrientation
          (Finsupp.single (Dot.graph (b • 𝟙 (𝟙_ (Scalars k))) (subset_univ _)) 1)) :
    a = b := by
  rw [netClass_dot, netClass_dot] at h
  exact smul_left_injective k (netClass_empty_ne_zero planeOrientation univ) h

end Scalars

end BordismPresentation.StringNet.SpaceSanity

namespace Supplements.StringNet.SpaceSanity

open CategoryTheory MonoidalCategory Set
open BordismPresentation.StringNet BordismPresentation.StringNets Published5.StringNet
open scoped Manifold

universe w s t v u

/-- The string nets of a part of a surface depend on the part alone. An embedding of oriented
surfaces that carries `U` onto `U'` gives an isomorphism of their string-net spaces, which sends the
class of a graph to the class of its image. -/
theorem exists_netSpace_equiv_of_embedding {k : Type w} [Field k] {C : Type u} [Category.{v} C]
    [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S] [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {T : Type t} [TopologicalSpace T] [ChartedSpace ℂ T] [HasGroupoid T (PL.plGroupoid 𝓘(ℝ, ℂ))]
    {τ : SurfaceOrientation T} {σ : SurfaceOrientation S} {φ : T → S} {U : Set T} {U' : Set S}
    [Nonempty T] (hφ : IsSurfaceEmbedding τ σ φ) (hU : φ '' U = U') :
    ∃ e : NetSpace k C τ U ≃ₗ[k] NetSpace k C σ U', ∀ (G : ColouredGraph C τ U)
      (G' : ColouredGraph C σ U'), G'.toGraphData = mapData φ G.toGraphData →
        e (netClass k τ (Finsupp.single G 1)) = netClass k σ (Finsupp.single G' 1) :=
  ⟨netSpaceEquiv k hφ hU, fun G _ h => (netSpaceEquiv_netClass k hφ hU G).trans
    (congrArg (fun G' => netClass k σ (Finsupp.single G' 1)) (colouredGraph_ext h.symm))⟩

end Supplements.StringNet.SpaceSanity
