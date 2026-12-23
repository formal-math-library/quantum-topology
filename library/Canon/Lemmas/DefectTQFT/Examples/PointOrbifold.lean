import Canon.DefectTQFT.Orbifold.Theory
import Canon.Lemmas.DefectTQFT.Bord.TensorEnds
import Canon.Lemmas.DefectTQFT.Examples.PointDecoration
import Canon.Lemmas.DefectTQFT.Examples.PointTheory
import Canon.Lemmas.DefectTQFT.Orbifold.DualParts

/-!
# An orbifold theory of points on lines

A triangulation of a disjoint union of two manifolds of dimension zero that restricts to
triangulations of the parts has their vertices, with their signs, so its decorated dual is the
union of theirs.  Hence the constant theory on points is the orbifold of the trivial defect
theory by the first label on lines.

## Main definitions

* `DefectTQFT.PointModel.firstDecoration`: the decoration by the first label on lines.
* `DefectTQFT.PointModel.constantClosed`: the constant closed theory.

## Main results

* `DefectTQFT.PointModel.isOrbifoldTheory_constant`: it is the orbifold.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal AlgebraicTopology Finset

noncomputable section

namespace DefectTQFT

namespace OrderedTriangulation.IsSum

variable {X Y : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation (X ⊗ Y)}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The points of the vertices of the first part. -/
theorem vertex_left (h : τ.IsSum τ₁ τ₂ f₁ f₂) (i : Fin τ₁.toTriangulation.numVertices) :
    τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex (f₁ i)) =
      Sum.inl (τ₁.toTriangulation.toHomeomorph (τ₁.toTriangulation.complex.vertex i)) := by
  classical
  obtain ⟨y, hy, he⟩ := h.exists_left (τ₁.toTriangulation.complex.vertex i)
  rw [← he]
  refine congrArg _ (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
  have h1 : (y : Fin τ.toTriangulation.numVertices → ℝ) (f₁ i) = 1 := by
    rw [hy]
    simp [AbstractSimplicialComplex.coe_vertex]
  funext v
  rcases eq_or_ne v (f₁ i) with rfl | hv
  · simp [h1]
  · have h2 := hys.1.2
    rw [← Finset.add_sum_erase _ _ (mem_univ (f₁ i)), h1, add_eq_left] at h2
    rw [Pi.single_eq_of_ne hv]
    exact ((sum_eq_zero_iff_of_nonneg fun w _ => hys.1.1 w).1 h2 v
      (mem_erase.2 ⟨hv, mem_univ v⟩)).symm

/-- The points of the vertices of the second part. -/
theorem vertex_right (h : τ.IsSum τ₁ τ₂ f₁ f₂) (i : Fin τ₂.toTriangulation.numVertices) :
    τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex (f₂ i)) =
      Sum.inr (τ₂.toTriangulation.toHomeomorph (τ₂.toTriangulation.complex.vertex i)) := by
  classical
  obtain ⟨y, hy, he⟩ := h.exists_right (τ₂.toTriangulation.complex.vertex i)
  rw [← he]
  refine congrArg _ (Subtype.ext ?_)
  rw [AbstractSimplicialComplex.coe_vertex]
  obtain ⟨s, hs, hys⟩ := Set.mem_iUnion₂.1 y.2
  have h1 : (y : Fin τ.toTriangulation.numVertices → ℝ) (f₂ i) = 1 := by
    rw [hy]
    simp [AbstractSimplicialComplex.coe_vertex]
  funext v
  rcases eq_or_ne v (f₂ i) with rfl | hv
  · simp [h1]
  · have h2 := hys.1.2
    rw [← Finset.add_sum_erase _ _ (mem_univ (f₂ i)), h1, add_eq_left] at h2
    rw [Pi.single_eq_of_ne hv]
    exact ((sum_eq_zero_iff_of_nonneg fun w _ => hys.1.1 w).1 h2 v
      (mem_erase.2 ⟨hv, mem_univ v⟩)).symm

/-- Every vertex is one of the first or of the second part. -/
theorem exists_part_vertex (h : τ.IsSum τ₁ τ₂ f₁ f₂) (v : Fin τ.toTriangulation.numVertices) :
    (∃ i, f₁ i = v) ∨ ∃ i, f₂ i = v := by
  classical
  have hv : ∀ {S : BordismB.ClosedOrientedManifold 0} (σ : OrderedTriangulation S) (x : S.carrier),
      ∃ i, σ.toTriangulation.toHomeomorph (σ.toTriangulation.complex.vertex i) = x := by
    intro S σ x
    obtain ⟨z, rfl⟩ := σ.toTriangulation.toHomeomorph.surjective x
    exact exists_vertex_eq σ z
  have hinj : ∀ {a b : Fin τ.toTriangulation.numVertices},
      τ.toTriangulation.complex.vertex a = τ.toTriangulation.complex.vertex b → a = b := by
    intro a b e
    have := congrFun (congrArg Subtype.val e) a
    by_contra hne
    simp [AbstractSimplicialComplex.coe_vertex, Pi.single_eq_of_ne hne] at this
  rcases hp : τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex v) with x | x
  · obtain ⟨i, rfl⟩ := hv τ₁ x
    exact Or.inl ⟨i, hinj (τ.toTriangulation.toHomeomorph.injective
      ((h.vertex_left i).trans hp.symm))⟩
  · obtain ⟨i, rfl⟩ := hv τ₂ x
    exact Or.inr ⟨i, hinj (τ.toTriangulation.toHomeomorph.injective
      ((h.vertex_right i).trans hp.symm))⟩

/-- The parts have no common vertex. -/
theorem part_vertex_ne (h : τ.IsSum τ₁ τ₂ f₁ f₂) (i : Fin τ₁.toTriangulation.numVertices)
    (j : Fin τ₂.toTriangulation.numVertices) : f₁ i ≠ f₂ j := fun e =>
  Sum.inl_ne_inr ((h.vertex_left i).symm.trans
    ((congrArg
      (fun a => τ.toTriangulation.toHomeomorph (τ.toTriangulation.complex.vertex a)) e).trans
      (h.vertex_right j)))

/-- The signs are those of the parts. -/
theorem sign_vertexFace (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    (∀ i, τ.sign (vertexFace τ.toTriangulation (f₁ i)) =
        τ₁.sign (vertexFace τ₁.toTriangulation i)) ∧
      ∀ i, τ.sign (vertexFace τ.toTriangulation (f₂ i)) =
        τ₂.sign (vertexFace τ₂.toTriangulation i) := by
  classical
  have hsum : Manifold.IsFundamentalCycle (X ⊗ Y : BordismB.ClosedOrientedManifold 0).orientation
      (singularChainPush 0 ContinuousMap.sumInl (τ₁.toTriangulation.signedChain τ₁.sign) +
        singularChainPush 0 ContinuousMap.sumInr (τ₂.toTriangulation.signedChain τ₂.sign)) :=
    τ₁.isFundamentalCycle.sum τ₂.isFundamentalCycle
  refine ⟨fun i => ?_, fun i => ?_⟩ <;> refine Units.ext ?_ <;>
    rw [← cycle_vertexFace τ hsum (vertexFace τ.toTriangulation _)]
  · refine (Finsupp.add_apply _ _ _).trans ((congrArg₂ (· + ·)
      (push_vertexFace_eq (M := (X ⊗ Y : BordismB.ClosedOrientedManifold 0).carrier)
        ContinuousMap.sumInl Sum.inl_injective _ (h.vertex_left i))
      (push_vertexFace_eq_zero (M := (X ⊗ Y : BordismB.ClosedOrientedManifold 0).carrier)
        ContinuousMap.sumInr _ fun ⟨x, hx⟩ => Sum.inl_ne_inr
          ((h.vertex_left i).symm.trans hx.symm))).trans ?_)
    rw [add_zero]
    exact cycle_vertexFace τ₁ τ₁.isFundamentalCycle _
  · refine (Finsupp.add_apply _ _ _).trans ((congrArg₂ (· + ·)
      (push_vertexFace_eq_zero (M := (X ⊗ Y : BordismB.ClosedOrientedManifold 0).carrier)
        ContinuousMap.sumInl _ fun ⟨x, hx⟩ => Sum.inr_ne_inl
          ((h.vertex_right i).symm.trans hx.symm))
      (push_vertexFace_eq (M := (X ⊗ Y : BordismB.ClosedOrientedManifold 0).carrier)
        ContinuousMap.sumInr Sum.inr_injective _ (h.vertex_right i))).trans ?_)
    rw [zero_add]
    exact cycle_vertexFace τ₂ τ₂.isFundamentalCycle _

end OrderedTriangulation.IsSum

namespace PointModel

open StratifiedComplex

/-- The first label on lines decorates all triangulations of dimension zero. -/
def firstDecoration : (lineTuple true).Decoration where
  obj τ := objOf ((lineTuple true).dualObjectComplex τ)
  obj_complex _ := rfl
  bordism t := (exists_bordism_firstLabel t).choose
  bordism_complex t := (exists_bordism_firstLabel t).choose_spec.1
  bordism_inMap t := (exists_bordism_firstLabel t).choose_spec.2.1
  bordism_outMap t := (exists_bordism_firstLabel t).choose_spec.2.2

variable {X Y : BordismB.ClosedOrientedManifold 0} {τ : OrderedTriangulation (X ⊗ Y)}
  {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
  {f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}
  {f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices}

/-- The decorated dual of a disjoint union is that of the parts, renumbered. -/
theorem obj_complex_sum (h : τ.IsSum τ₁ τ₂ f₁ f₂) :
    Set.InjOn (sumBarycentre f₁ f₂)
        (firstDecoration.obj τ₁ ⊗ firstDecoration.obj τ₂).complex.vertices ∧
      (firstDecoration.obj τ).complex =
        (firstDecoration.obj τ₁ ⊗ firstDecoration.obj τ₂).complex.map (sumBarycentre f₁ f₂) := by
  classical
  have hsingle : ∀ {S : BordismB.ClosedOrientedManifold 0} (σ : OrderedTriangulation S)
      {s : Finset (Fin σ.toTriangulation.numVertices)}, s ∈ σ.toTriangulation.complex.faces →
      ∃ i, s = {i} := fun σ s hs =>
    card_eq_one.1 (le_antisymm (σ.toTriangulation.card_le_of_chartedSpace (n := 0) hs)
      (σ.toTriangulation.nonempty_of_mem s hs).card_pos)
  obtain ⟨hi₁, hi₂, e⟩ := (lineTuple true).dualComplex_eq_union (c := 1)
    (K := τ.toTriangulation.complex.toPreAbstractSimplicialComplex) (σ := extendSign τ.sign)
    (K₁ := τ₁.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₁ := extendSign τ₁.sign)
    (K₂ := τ₂.toTriangulation.complex.toPreAbstractSimplicialComplex)
    (σ₂ := extendSign τ₂.sign) h.strictMono_left h.strictMono_right le_rfl
    (fun s hs => by
      obtain ⟨i, rfl⟩ := hsingle τ₁ hs
      rw [image_singleton]
      exact τ.toTriangulation.singleton_mem _)
    (fun s hs => by
      obtain ⟨i, rfl⟩ := hsingle τ₂ hs
      rw [image_singleton]
      exact τ.toTriangulation.singleton_mem _)
    (fun s hs => by
      obtain ⟨v, rfl⟩ := hsingle τ hs
      rcases h.exists_part_vertex v with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · exact Or.inl ⟨{i}, τ₁.toTriangulation.singleton_mem i, image_singleton f₁ i⟩
      · exact Or.inr ⟨{i}, τ₂.toTriangulation.singleton_mem i, image_singleton f₂ i⟩)
    (fun s hs _ => by
      obtain ⟨i, rfl⟩ := hsingle τ₁ hs
      rw [image_singleton, extendSign, extendSign,
        dif_pos ⟨τ.toTriangulation.singleton_mem _, card_singleton _⟩,
        dif_pos ⟨τ₁.toTriangulation.singleton_mem _, card_singleton _⟩]
      exact h.sign_vertexFace.1 i)
    (fun s hs _ => by
      obtain ⟨i, rfl⟩ := hsingle τ₂ hs
      rw [image_singleton, extendSign, extendSign,
        dif_pos ⟨τ.toTriangulation.singleton_mem _, card_singleton _⟩,
        dif_pos ⟨τ₂.toTriangulation.singleton_mem _, card_singleton _⟩]
      exact h.sign_vertexFace.2 i)
  have h₁ : ∀ v, sumBarycentre f₁ f₂ (2 * v) = partBarycentre f₁ v := fun v => by
    simp [sumBarycentre, OrbifoldLabels.endBarycentre, partBarycentre]
  have h₂ : ∀ v, sumBarycentre f₁ f₂ (2 * v + 1) = partBarycentre f₂ v := fun v => by
    simp [sumBarycentre, OrbifoldLabels.endBarycentre, partBarycentre,
      show (2 * v + 1) / 2 = v by omega]
  have hsep : ∀ a ∈ (firstDecoration.obj τ₁).complex.vertices,
      ∀ b ∈ (firstDecoration.obj τ₂).complex.vertices,
      partBarycentre f₁ a ≠ partBarycentre f₂ b := by
    intro a ha b hb
    obtain ⟨i, rfl⟩ := (end_vertices τ₁).1 a ha
    obtain ⟨j, rfl⟩ := (end_vertices τ₂).1 b hb
    rw [partBarycentre_barycentreNumber, partBarycentre_barycentreNumber, image_singleton,
      image_singleton]
    exact fun e => h.part_vertex_ne i j (singleton_injective (barycentreNumber_injective e))
  change Set.InjOn _ ((firstDecoration.obj τ₁).tensor (firstDecoration.obj τ₂)).complex.vertices ∧
    _ = ((firstDecoration.obj τ₁).tensor (firstDecoration.obj τ₂)).complex.map _
  have hinj : Set.InjOn (sumBarycentre f₁ f₂)
      ((firstDecoration.obj τ₁).tensor (firstDecoration.obj τ₂)).complex.vertices := by
    intro p hp q hq hpq
    rcases mem_vertices_tensor _ _ p hp with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
      rcases mem_vertices_tensor _ _ q hq with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ <;>
      simp only [h₁, h₂] at hpq
    · rw [hi₁ ha hb hpq]
    · exact absurd hpq (hsep a ha b hb)
    · exact absurd hpq.symm (hsep b hb a ha)
    · rw [hi₂ ha hb hpq]
  refine ⟨hinj, ?_⟩
  show _ = (((firstDecoration.obj τ₁).complex.map (2 * ·)).union
    ((firstDecoration.obj τ₂).complex.map (2 * · + 1))).map _
  rw [StratifiedComplex.map_two_union (hinj.mono StratifiedComplex.vertices_union.ge),
    show sumBarycentre f₁ f₂ ∘ (2 * ·) = partBarycentre f₁ from funext h₁,
    show sumBarycentre f₁ f₂ ∘ (2 * · + 1) = partBarycentre f₂ from funext h₂]
  exact e

/-- The dual of a triangulation of the empty manifold is the empty object. -/
theorem obj_unit (σ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold 0))) :
    𝟙_ (DefectObj pointData) = firstDecoration.obj σ := by
  have hn : ∀ u, ((lineTuple true).dualObjectComplex σ).label u = none := fun u =>
    Option.not_isSome_iff_eq_none.1 fun hu => by
      obtain ⟨v, hv⟩ := nonempty_of_mem_faces hu
      obtain ⟨i, -⟩ := (end_vertices σ).1 v (mem_vertices_of_mem hu hv)
      exact IsEmpty.false (α := (BordismB.ClosedOrientedManifold.empty 0).carrier)
        (σ.toTriangulation.toHomeomorph (σ.toTriangulation.complex.vertex i))
  have h : (𝟙_ (DefectObj pointData)).complex = (lineTuple true).dualObjectComplex σ := by
    refine StratifiedComplex.ext (funext fun u => (hn u).symm) (funext fun u => ?_)
    exact (((lineTuple true).dualObjectComplex σ).orient_eq_one u fun x hx =>
      absurd (hn u ▸ hx) (by simp)).symm
  have eq_of : ∀ M N : DefectObj pointData, M.complex = N.complex → M = N := by
    rintro ⟨_, _⟩ ⟨_, _⟩ rfl
    rfl
  exact eq_of _ _ h

/-- The closed theory with every value the field and every map the identity. -/
def constantClosed (k : Type) [Field k] : BordismB.TQFT 0 (ModuleCat.{0} k) :=
  BordismB.TQFT.ofBraided
    ((Functor.const (BordismB.ClosedOrientedManifold 0)).obj (𝟙_ (ModuleCat.{0} k)))
    { toMonoidal := Functor.CoreMonoidal.toMonoidal
        { εIso := Iso.refl _
          μIso := fun _ _ => λ_ (𝟙_ (ModuleCat.{0} k))
          μIso_hom_natural_left := fun _ _ => by simp
          μIso_hom_natural_right := fun _ _ => by simp
          associativity := fun _ _ _ => by simp [unitors_equal]
          left_unitality := fun _ => by simp
          right_unitality := fun _ => by simp [unitors_equal] }
      braided := fun X Y => by simp [Functor.LaxMonoidal.μ, ← unitors_equal] }

/-- The constant closed theory is the orbifold of the trivial defect theory. -/
theorem isOrbifoldTheory_constant (k : Type) [Field k]
    (h : (𝟙_ (DefectObj pointData)).complex.vertices = ∅) :
    IsOrbifoldTheory (datum k h) (constantClosed k) :=
  ⟨firstDecoration, fun _ => 𝟙 _,
    fun _ _ _ => ⟨fun _ _ h => h, rfl⟩,
    fun _ _ _ => Category.id_comp _,
    fun _ => rfl,
    fun σ => ⟨obj_unit σ, rfl⟩,
    fun f₁ f₂ h => ⟨(obj_complex_sum h).1, (obj_complex_sum h).2, by
      simp [constantClosed, trivialTheory, Functor.LaxMonoidal.μ]
      rfl⟩⟩

end PointModel

end DefectTQFT

end
