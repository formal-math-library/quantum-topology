import Canon.DefectTQFT.HQFT.StateSumTheory
import Canon.DefectTQFT.HQFT.TuraevViro.Sanity
import Canon.Lemmas.DefectTQFT.HQFT.TrivialTheory
import Canon.Lemmas.DefectTQFT.RelativeStateSum
import Canon.Lemmas.FurtherTheory.DefectTQFT.ColourSystem
import Canon.Lemmas.FurtherTheory.DefectTQFT.FlatLines
import Canon.Lemmas.FurtherTheory.DefectTQFT.GradedColours
import Canon.Lemmas.FurtherTheory.SmoothTriangulation.Exists
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.HQFT.StateSum.Degree
import Canon.Lemmas.HQFT.StateSum.Existence.Union
import Canon.Lemmas.HQFT.StateSum.Marks
import Canon.Lemmas.Supplements.StateSumTheory.OppositeOrientation
import Canon.Lemmas.FurtherNotions.TuraevViro.FlatColourings
import Canon.Topology.EilenbergMacLane.Sanity

/-!
# Tests for the state sum theory of a graded category

* Paths that differ by a loop of the circle do not extend each other; where the paths of a
  subcomplex are extended, so are the labels.
* On the edge `i < j` exactly the objects of degree `(α (i, j))⁻¹` are allowed.
* Without ends the state sum is that of the closed manifold, a number.
* The state sum of a cylinder is a projector onto the space of the surface, and that of a cylinder
  between two triangulations is a bijection between the spaces: Theorem 4.4 of Kirillov and Balsam.
* For the lines of a finite group the functions in the space of a surface are invariant under gauge
  transformations, so that they are not all functions on the colourings.
* Two theories of one category are isomorphic, where triangulations of the bases of cobordisms
  extend, as they do by Whitehead's theorem.
* With the 2-sphere as target, which is no `K(G, 1)`, there is no theory.
* Over a trivial group a theory is that of Turaev and Viro of the category with the simple objects
  of degree one.  So for the vector spaces graded by a finite group the dimensions of the spaces are
  the numbers of homomorphisms up to conjugation, and the torus has eight for the symmetric group on
  three letters.
* Every theory has the value `dim(C₁)⁻¹` on the sphere: `1` for the graded lines and `1 / |ker p|`
  after regrading along `p`.  So neither the theory that vanishes on non-empty cobordisms nor, for
  a non-trivial kernel, the trivial theory is one.
* For the lines of a finite group the spaces of the theories are lines, and over the field with
  two elements the trivial theory is one of them, whatever the target `K(G, 1)`.
* The value of a closed manifold is its state sum invariant, for its own orientation.  With lines
  of a cyclic group of order four, twisted by a cocycle, the lens space `L(4, 1)` has the value
  `(1 + i) / 2`, which tells it from its mirror image.  The map of `-W` is the state sum of `W` with
  the orientation of Turaev and Virelizier.
-/

noncomputable section

namespace DefectTQFT.StateSumTheorySanity

universe u w w' v' v₁ u₁

open CategoryTheory MonoidalCategory TensorCat HQFT groupCohomology
  PreAbstractSimplicialComplex
open FurtherTheory (fusionStateSum_eq isGradedColours_of_isGFusion)
open scoped Manifold TensorProduct

section Labels

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]

/-- **A loop that is not null-homotopic.**  The loop once round the circle does not extend the
constant path. -/
theorem not_pathsExtend_loop :
    ¬ PathsExtend (id : Unit → Unit) (fun _ => Path.refl (Circle.exp 0))
      (fun _ => Circle.loop 0 1) := fun h => by
  obtain ⟨h', hh⟩ := h ()
  have hh : (Circle.loop 0 1).Homotopic (Path.refl (Circle.exp 0)) := hh
  have h2 := Circle.fundamentalGroupEquiv_loop 0 1
  rw [Path.Homotopic.Quotient.eq.2 hh] at h2
  change Circle.fundamentalGroupEquiv _ 1 = _ at h2
  rw [map_one] at h2
  exact absurd h2 (by decide)

/-- The labels `α₀` of a subcomplex are the restriction of the labels `α`. -/
def IsRestriction {m₀ m : ℕ} {K₀ : PreAbstractSimplicialComplex (Fin m₀)}
    {K : PreAbstractSimplicialComplex (Fin m)} (ι : Fin m₀ → Fin m) (α : K.OrdEdge → G)
    (α₀ : K₀.OrdEdge → G) : Prop :=
  ∀ e d, d.1 = (ι e.1.1, ι e.1.2) → α d = α₀ e

/-- **Labels of a subcomplex.**  Where the paths are extended, so are the labels. -/
theorem isRestriction_edgeLabel (φ : FundamentalGroup.Concat X x →* G) {M N : Type u}
    [TopologicalSpace M] [TopologicalSpace N] {f : M → N} (hf : Continuous f)
    {T : TriangulationB M} {T' : TriangulationB N} {ι : Fin T.numVertices → Fin T'.numVertices}
    (hι : IsSubtriangulation f T T' ι) {g : C(M, X)} {g' : C(N, X)} (hg : ∀ m, g m = g' (f m))
    {δ : ∀ v, Path (g (T.vertex v)) x} {δ' : ∀ v, Path (g' (T'.vertex v)) x}
    (hδ : PathsExtend ι δ δ') :
    IsRestriction ι (edgeLabel φ T' g' δ') (edgeLabel φ T g δ) := fun e d hd => by
  obtain rfl : d = hι.edge e := Subtype.ext hd
  exact TuraevViroSanity.edgeLabel_edge φ hf hι hg hδ e

/-- The image of a triangulation under a homeomorphism extends it. -/
theorem isSubtriangulation_mapHomeomorph {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
    (f : M ≃ₜ N) (T : TriangulationB M) : IsSubtriangulation f T (T.mapHomeomorph f) id := by
  refine ⟨Function.injective_id, fun _ _ h _ => h, fun s hs => ?_, fun y y' hy => ?_⟩
  · rwa [Finset.image_id]
  · obtain rfl : y' = y := Subtype.ext (funext hy)
    rfl

end Labels

section General

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ}
  (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})

/-- **The degree of a colour.**  It is the inverse of the label of the edge. -/
theorem mem_allowed_iff {E : Type} (α : E → G) (e : E) (j : Σ a, Fin (n a)) :
    j ∈ allowed n α e ↔ j.1 = (α e)⁻¹ := by
  simp only [allowed, Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨i, hi⟩ => hi ▸ rfl, fun h => by obtain ⟨a, i⟩ := j; subst h; exact ⟨i, rfl⟩⟩

/-- A colouring restricts to itself. -/
theorem restricts_id {V : Type} [LinearOrder V] [Fintype V] {J : Type*}
    {S : J → {Y : C // IsSimpleObject k Y}}
    {K : PreAbstractSimplicialComplex V} {A : K.OrdEdge → Finset J} (c : Colouring k S K A) :
    Restricts id c c :=
  ⟨fun e e' h => by rw [Subtype.ext h], fun t t' h => by rw [Subtype.ext h]⟩

variable {S} in
/-- A state sum that relates two functions on colourings relates the same functions for equal
labels. -/
theorem mulVec_relabel (φ : FundamentalGroup.Concat X x ≃* G) {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    {α₀ α₀' : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G}
    {α₁ α₁' : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G} (h₀ : α₀ = α₀')
    (h₁ : α₁ = α₁') {v₀ : GradedColouring S T₀ α₀ → k} {v₀' : GradedColouring S T₀ α₀' → k}
    {v₁ : GradedColouring S T₁ α₁ → k} {v₁' : GradedColouring S T₁ α₁' → k}
    (hv₀ : ∀ a c, Restricts id c a → v₀' c = v₀ a) (hv₁ : ∀ a c, Restricts id c a → v₁' c = v₁ a)
    (h : v₁' = (F.gradedStateSum S φ ε α₀' α₁').mulVec v₀') :
    v₁ = (F.gradedStateSum S φ ε α₀ α₁).mulVec v₀ := by
  subst h₀ h₁
  obtain rfl : v₀' = v₀ := funext fun a => hv₀ a a (restricts_id a)
  obtain rfl : v₁' = v₁ := funext fun a => hv₁ a a (restricts_id a)
  exact h

/-- For representatives of the simple objects of every degree the state sum is the weighted sum
over the colourings that restrict to those of the two ends. -/
theorem gradedStateSum_eq {γ : Grading G C} (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (φ : FundamentalGroup.Concat X x ≃* G) {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    F.gradedStateSum S φ ε α₀ α₁ =
      relativeStateSum k (fun j : Σ a, Fin (n a) => S j.1 j.2)
        ((Finset.univ : Finset (Fin (n 1))).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
        F.T.complex.toPreAbstractSimplicialComplex
        (allowed n (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε))
        (F.T.signedOrderings fun s => -F.sign s)
        T₀.complex.toPreAbstractSimplicialComplex (allowed n α₀) F.ι₀
        T₁.complex.toPreAbstractSimplicialComplex (allowed n α₁) F.ι₁ :=
  (FurtherTheory.gradedStateSum_eq_orientedGradedStateSum F S φ ε α₀ α₁).trans
    (fusionStateSum_eq (isGradedColours_of_isGFusion hγ hS) ..)

/-- **The labels of the bases.**  The state sum is zero for labels that are not the restrictions of
those of the cobordism. -/
theorem isRestriction_of_gradedStateSum_ne_zero {φ : FundamentalGroup.Concat X x ≃* G}
    {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    {F : CobordismTriangulation W T₀ T₁} {ε} {α₀} {α₁} (h : F.gradedStateSum S φ ε α₀ α₁ ≠ 0) :
    IsRestriction F.ι₀ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₀ ∧
      IsRestriction F.ι₁ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₁ := by
  by_contra hα
  refine h (dif_neg fun h' => hα ?_)
  obtain ⟨rfl, rfl⟩ := h'
  exact ⟨fun e d hd => congrArg _ (Subtype.ext hd), fun e d hd => congrArg _ (Subtype.ext hd)⟩

/-- **No ends.**  Between empty surfaces the state sum is one number, that of the closed manifold
with its map. -/
theorem gradedStateSum_eq_closedStateSum (φ : FundamentalGroup.Concat X x ≃* G)
    {W : XCobordism.{u} X x 2} (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε) (α₀) (α₁) (c₁) (c₀) :
    F.gradedStateSum S φ ε α₀ α₁ c₁ c₀ =
      TuraevViroSanity.closedStateSum h₀ h₁ F (φ : FundamentalGroup.Concat X x →* G) ε S := by
  have e₀ : IsEmpty (Fin T₀.numVertices) := ⟨fun v => h₀.false (T₀.vertex v)⟩
  have e₁ : IsEmpty (Fin T₁.numVertices) := ⟨fun v => h₁.false (T₁.vertex v)⟩
  obtain rfl : edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε ∘
      F.isSubtriangulation₀.edge = α₀ := funext fun e => e₀.elim e.1.1
  obtain rfl : edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε ∘
      F.isSubtriangulation₁.edge = α₁ := funext fun e => e₁.elim e.1.1
  refine (congrFun (congrFun (dif_pos ⟨rfl, rfl⟩) c₁) c₀).trans
    (congrArg₂ (F.labelledStateSum (φ : FundamentalGroup.Concat X x →* G) ε
      (fun j : Σ a, Fin (n a) => S j.1 j.2) _) ?_ ?_)
  · exact Sigma.ext (funext fun e => e₁.elim e.1.1) (Function.hfunext rfl fun t => e₁.elim t.1.1)
  · exact Sigma.ext (funext fun e => e₀.elim e.1.1) (Function.hfunext rfl fun t => e₀.elim t.1.1)

/-- **The value on a closed manifold** is the state sum of any triangulation, for all paths at its
vertices. -/
theorem isStateSumTheory_closed_value {γ : Grading G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{u} X x 2 k}
    (h : IsStateSumTheory S γ φ H) (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M)
    (h₁ : IsEmpty W.xBase₁.M) {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1) (ε) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) =
      TuraevViroSanity.closedStateSum h₀ h₁ F (φ : FundamentalGroup.Concat X x →* G) ε S := by
  obtain ⟨-, -, -, -, e, -, -, hE, hτ⟩ := h
  have e₀ : IsEmpty (Fin T₀.numVertices) := ⟨fun v => h₀.false (T₀.vertex v)⟩
  have e₁ : IsEmpty (Fin T₁.numVertices) := ⟨fun v => h₁.false (T₁.vertex v)⟩
  let δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x := isEmptyElim
  let δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x := isEmptyElim
  let c₀ : GradedColouring S T₀ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₀ _ δ₀) :=
    ⟨fun e => e₀.elim e.1.1, fun t => e₀.elim t.1.1⟩
  have : Subsingleton (GradedColouring S T₀
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₀ _ δ₀)) := ⟨fun _ _ =>
    Sigma.ext (funext fun e => e₀.elim e.1.1) (Function.hfunext rfl fun t => e₀.elim t.1.1)⟩
  let c₁ : GradedColouring S T₁ (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T₁ _ δ₁) :=
    ⟨fun e => e₁.elim e.1.1, fun t => e₁.elim t.1.1⟩
  rw [← gradedStateSum_eq_closedStateSum S φ h₀ h₁ F ε _ _ c₁ c₀,
    ← hE _ T₁ (TuraevViroSanity.isOfClass_of_isEmpty h₁ T₁) δ₁ h₁ _ c₁,
    hτ W T₀ T₁ (TuraevViroSanity.isOfClass_of_isEmpty h₀ T₀) _ δ₀ δ₁ F ε hF e₀.elim e₁.elim,
    Matrix.mulVec, dotProduct, Fintype.sum_subsingleton _ c₀, hE _ T₀ _ δ₀ h₀,
    LinearEquiv.apply_symm_apply, mul_one]

/-- **Dimension zero.**  A neutral component of dimension zero has no state sum theory. -/
theorem not_isStateSumTheory_of_dim_eq_zero {γ : Grading G C}
    {φ : FundamentalGroup.Concat X x ≃* G} (H : HQFT.{u} X x 2 k)
    (h0 : PivotalCategoryB.categoryDim k (fun i => (S 1 i : C)) = 0) :
    ¬ IsStateSumTheory S γ φ H := fun h => h.2.2.1 h0

/-- **Higher homotopy.**  The 2-sphere is simply connected, but with it as target there is no state
sum theory: the labels do not see its second homotopy group. -/
theorem not_isStateSumTheory_sphere {γ : Grading G C}
    {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    {φ : FundamentalGroup.Concat (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) y ≃* G}
    (H : HQFT.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) y 2 k) :
    ¬ IsStateSumTheory S γ φ H := fun h => IsEilenbergMacLaneOneB.not_sphere_two G h.1

end General

section Cylinders

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {H : HQFT.{u} X x 2 k}

/-- **Change of triangulation.**  For two triangulations of a surface the isomorphisms of a theory
with the state sum theory differ by the state sum of any cylinder between them. -/
theorem exists_equiv_cylinder (hH : IsStateSumTheory S γ φ H) :
    ∃ e : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M), T.IsOfClass (𝓡 2) 1 →
        ∀ δ : ∀ v, Path (M.charMap (T.vertex v)) x, H.space M ≃ₗ[k] stateSpace S φ M T δ,
      ∀ (M : XManifold.{u} X x 2) (T T' : TriangulationB M.M) (h : T.IsOfClass (𝓡 2) 1)
        (h' : T'.IsOfClass (𝓡 2) 1) (δ : ∀ v, Path (M.charMap (T.vertex v)) x)
        (δ' : ∀ v, Path (M.charMap (T'.vertex v)) x) (W : XCobordism.{u} X x 2)
        (Cy : M.Cylinder W)
        (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
          (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
        (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x), F.T.IsOfClass (𝓡∂ 3) 1 →
        PathsExtend F.ι₀ δ ε → PathsExtend F.ι₁ δ' ε → ∀ y : H.space M,
          (e M T' h' δ' y).1 = (F.gradedStateSum S φ ε
            (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T M.charMap δ)
            (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T' M.charMap δ')).mulVec
              (e M T h δ y).1 := by
  obtain ⟨-, -, -, -, e, hact, -, -, hτ⟩ := hH
  refine ⟨e, fun M T T' h h' δ δ' W Cy F ε hF h₀ h₁ y => ?_⟩
  have hlabel : ∀ {N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (U : TriangulationB M.M)
      (η : ∀ v, Path (M.charMap (U.vertex v)) x),
      edgeLabel (φ : FundamentalGroup.Concat X x →* G) U M.charMap η =
        edgeLabel (φ : FundamentalGroup.Concat X x →* G)
          (U.mapHomeomorph f.toDiffeomorph.toHomeomorph) N.charMap
          fun v => (η v).cast (f.charMap_comp (U.vertex v)) rfl := fun {N} f U η =>
    funext fun d => by
      refine congrArg (fun p => φ (FundamentalGroup.Concat.mk p)) ?_
      ext t
      simp only [Path.trans_apply]
      split_ifs
      exacts [rfl, (f.charMap_comp _).symm, rfl]
  have hcast : ∀ {N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (U : TriangulationB M.M)
      (η : ∀ v, Path (M.charMap (U.vertex v)) x),
      PathsExtend (id : Fin U.numVertices → Fin U.numVertices) η
        (b := fun v => N.charMap
          ((U.mapHomeomorph f.toDiffeomorph.toHomeomorph).vertex v))
        fun v => (η v).cast (f.charMap_comp (U.vertex v)) rfl :=
    fun f U η v => ⟨(f.charMap_comp _).symm, Path.Homotopic.refl _⟩
  refine mulVec_relabel φ F ε (hlabel Cy.base₀ T δ) (hlabel Cy.base₁ T' δ')
    (v₀' := (e _ _ (h.map_diffeomorph Cy.base₀.toDiffeomorph) _ (H.act Cy.base₀ y)).1)
    (v₁' := (e _ _ (h'.map_diffeomorph Cy.base₁.toDiffeomorph) _ (H.act Cy.base₁ y)).1)
    (fun a c hc => hact M _ Cy.base₀ T _ h _ δ _ id (isSubtriangulation_mapHomeomorph _ _)
      (hcast _ _ _) a c hc y)
    (fun a c hc => hact M _ Cy.base₁ T' _ h' _ δ' _ id (isSubtriangulation_mapHomeomorph _ _)
      (hcast _ _ _) a c hc y) ?_
  have hext : ∀ {a a' b : X} (p : Path b x) (q : Path a x) (ha : a' = a) (h : a = b),
      (p.cast h rfl).Homotopic q → ∃ h' : a' = b, (p.cast h' rfl).Homotopic (q.cast ha rfl) := by
    rintro _ _ _ p q rfl rfl h
    exact ⟨rfl, h⟩
  have hy : H.τ W (H.act Cy.base₀ y) = H.act Cy.base₁ y := LinearMap.congr_fun (H.τ_cylinder Cy) y
  exact (congrArg (fun z => (e _ _ _ _ z).1) hy.symm).trans
    (hτ W _ _ _ _ _ _ F ε hF (fun v => (h₀ v).elim (hext _ _ _)) (fun v => (h₁ v).elim (hext _ _ _))
      (H.act Cy.base₀ y))

variable {M : XManifold.{u} X x 2} {T T' : TriangulationB M.M}
  {δ : ∀ v, Path (M.charMap (T.vertex v)) x} {δ' : ∀ v, Path (M.charMap (T'.vertex v)) x}
  {W : XCobordism.{u} X x 2} {Cy : M.Cylinder W}

variable (φ S δ δ') in
/-- The state sum of a triangulated cylinder over `M`, between the spaces of functions on the
colourings of two triangulations of `M`. -/
abbrev cylinderSum (F : CobordismTriangulation W
      (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) :
    Matrix (GradedColouring S T' (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T' M.charMap δ'))
      (GradedColouring S T (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T M.charMap δ)) k :=
  F.gradedStateSum S φ ε _ _

theorem range_cylinderSum_le (F : CobordismTriangulation W
      (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ δ ε) (h₁ : PathsExtend F.ι₁ δ ε) :
    LinearMap.range (cylinderSum φ S δ δ F ε).mulVecLin ≤ stateSpace S φ M T δ :=
  le_iSup_of_le W <| le_iSup_of_le Cy <| le_iSup_of_le F <| le_iSup_of_le ε <|
    le_iSup_of_le hF <| le_iSup_of_le h₀ <| le_iSup_of_le h₁ le_rfl

/-- **Theorem 4.4 of Kirillov and Balsam: the projector.**  If there is a state sum theory, the
state sum of every cylinder over a triangulated surface is a projector onto the space of the
surface. -/
theorem isProj_cylinderSum (hH : IsStateSumTheory S γ φ H) (hT : T.IsOfClass (𝓡 2) 1)
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ δ ε) (h₁ : PathsExtend F.ι₁ δ ε) :
    LinearMap.IsProj (stateSpace S φ M T δ) (cylinderSum φ S δ δ F ε).mulVecLin := by
  obtain ⟨e, he⟩ := exists_equiv_cylinder hH
  refine ⟨fun v => range_cylinderSum_le F ε hF h₀ h₁ (LinearMap.mem_range_self _ v),
    fun v hv => ?_⟩
  obtain ⟨y, hy⟩ := (e M T hT δ).surjective ⟨v, hv⟩
  obtain rfl : (e M T hT δ y).1 = v := congrArg Subtype.val hy
  exact (he M T T hT hT δ δ W Cy F ε hF h₀ h₁ y).symm

/-- **Theorem 4.4 of Kirillov and Balsam: another triangulation.**  If there is a state sum theory,
the state sum of a cylinder between two triangulations of a surface is a bijection between the
spaces. -/
theorem bijOn_cylinderSum (hH : IsStateSumTheory S γ φ H) (hT : T.IsOfClass (𝓡 2) 1)
    (hT' : T'.IsOfClass (𝓡 2) 1)
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T'.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ δ ε) (h₁ : PathsExtend F.ι₁ δ' ε) :
    Set.BijOn (cylinderSum φ S δ δ' F ε).mulVec (stateSpace S φ M T δ)
      (stateSpace S φ M T' δ') := by
  obtain ⟨e, he⟩ := exists_equiv_cylinder hH
  have key := he M T T' hT hT' δ δ' W Cy F ε hF h₀ h₁
  have hsurj : ∀ v ∈ stateSpace S φ M T δ, ∃ y, (e M T hT δ y).1 = v := fun v hv =>
    ((e M T hT δ).surjective ⟨v, hv⟩).imp fun y hy => congrArg Subtype.val hy
  refine ⟨fun v hv => ?_, fun v hv v' hv' h => ?_, fun v hv => ?_⟩
  · obtain ⟨y, rfl⟩ := hsurj v hv
    exact key y ▸ (e M T' hT' δ' y).2
  · obtain ⟨y, rfl⟩ := hsurj v hv
    obtain ⟨y', rfl⟩ := hsurj v' hv'
    rw [(e M T' hT' δ').injective (Subtype.ext ((key y).trans (h.trans (key y').symm)))]
  · obtain ⟨y, hy⟩ := (e M T' hT' δ').surjective ⟨v, hv⟩
    exact ⟨_, (e M T hT δ y).2, (key y).symm.trans (congrArg Subtype.val hy)⟩

/-- **The dimension of a space** of a state sum theory is the rank of the state sum of a cylinder
over the surface. -/
theorem finrank_space_eq_rank (hH : IsStateSumTheory S γ φ H) (hT : T.IsOfClass (𝓡 2) 1)
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (h₀ : PathsExtend F.ι₀ δ ε) (h₁ : PathsExtend F.ι₁ δ ε) :
    Module.finrank k (H.space M) = (cylinderSum φ S δ δ F ε).rank := by
  have hP := isProj_cylinderSum hH hT F ε hF h₀ h₁
  obtain ⟨-, -, -, -, e, -⟩ := hH
  rw [(e M T hT δ).finrank_eq, Matrix.rank, hP.range]

end Cylinders

section TrivialGroup

variable {k : Type w} [Field k]

/-- An embedding onto the image of a matrix is carried along by a renaming of the basis. -/
theorem _root_.Supplements.range_reindex {A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    {p : Matrix A A k} {q : Matrix B B k} (hpq : ∀ a b, q (e a) (e b) = p a b) {V : Type*}
    [AddCommGroup V] [Module k V] {f : V →ₗ[k] (A → k)} {g : V →ₗ[k] (B → k)}
    (hfg : ∀ y a, g y (e a) = f y a) (h : LinearMap.range f = LinearMap.range p.mulVecLin) :
    LinearMap.range g = LinearMap.range q.mulVecLin := by
  obtain rfl : q = p.submatrix e.symm e.symm :=
    Matrix.ext fun a b => by simp [← hpq]
  obtain rfl : g = (LinearEquiv.funCongrLeft k k e.symm).toLinearMap ∘ₗ f :=
    LinearMap.ext fun y => funext fun b => by simp [← hfg, LinearMap.funLeft]
  have hq : (p.submatrix e.symm e.symm).mulVecLin =
      (LinearEquiv.funCongrLeft k k e.symm).toLinearMap ∘ₗ p.mulVecLin ∘ₗ
        (LinearEquiv.funCongrLeft k k e).toLinearMap :=
    LinearMap.ext fun v => Matrix.submatrix_mulVec_equiv p v e.symm e.symm
  rw [hq, LinearMap.range_comp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _
    (LinearEquiv.range _), h]

/-- So is the image of a vector under a matrix. -/
theorem mulVec_reindex {A A' B B' : Type*} [Fintype A'] [Fintype B'] (e : A ≃ B) (e' : A' ≃ B')
    {m : Matrix A A' k} {n : Matrix B B' k} (hmn : ∀ a b, n (e a) (e' b) = m a b)
    {v : A' → k} {v' : B' → k} (hv : ∀ a, v' (e' a) = v a) {w : A → k} {w' : B → k}
    (hw : ∀ a, w' (e a) = w a) (h : w = m.mulVec v) : w' = n.mulVec v' := by
  obtain rfl : n = m.submatrix e.symm e'.symm := Matrix.ext fun a b => by simp [← hmn]
  obtain rfl : w' = w ∘ e.symm := funext fun a => by simp [← hw]
  obtain rfl : v' = v ∘ e'.symm := funext fun a => by simp [← hv]
  rw [Matrix.submatrix_mulVec_equiv, h]
  simp [Function.comp_assoc]

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] [Subsingleton G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {n : G → ℕ}
  (S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y})

/-- Over a trivial group the simple objects are those of degree one. -/
def neutralEquiv (n : G → ℕ) : Fin (n 1) ≃ Σ a, Fin (n a) :=
  Equiv.ofBijective (fun i => ⟨1, i⟩) ⟨fun _ _ h => eq_of_heq (Sigma.mk.inj h).2, fun j => by
    obtain ⟨a, i⟩ := j
    obtain rfl := Subsingleton.elim a (1 : G)
    exact ⟨i, rfl⟩⟩

theorem mem_allowed_neutralEquiv {E : Type} (α : E → G) (e : E) (j : Fin (n 1)) :
    j ∈ (Finset.univ : Finset (Fin (n 1))) ↔ neutralEquiv n j ∈ allowed n α e :=
  iff_of_true (Finset.mem_univ j) ((mem_allowed_iff α e _).2 (Subsingleton.elim _ _))

/-- Over a trivial group the colourings are those by the simple objects of degree one. -/
def colouringEquiv {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (α : T.complex.toPreAbstractSimplicialComplex.OrdEdge → G) :
    SurfaceColouring (S 1) T ≃ GradedColouring S T α :=
  Colouring.reindex (fun j : Σ a, Fin (n a) => S j.1 j.2) (neutralEquiv n)
    (mem_allowed_neutralEquiv α)

/-- **The trivial group.**  Then the state sum is, up to the numbering of the colours, that of
Turaev and Viro of the category with the simples of degree `1`. -/
theorem gradedStateSum_eq_stateSum {γ : Grading G C} (hγ : γ.IsGFusion k)
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (φ : FundamentalGroup.Concat X x ≃* G) {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (c₁ : SurfaceColouring (S 1) T₁) (c₀ : SurfaceColouring (S 1) T₀) :
    F.gradedStateSum S φ ε α₀ α₁ (colouringEquiv S T₁ α₁ c₁) (colouringEquiv S T₀ α₀ c₀) =
      F.stateSum (S 1) c₁ c₀ := by
  rw [gradedStateSum_eq S hγ hS,
    TuraevViroSanity.stateSum_eq (FurtherTheory.isSemisimpleSpherical_of_isGFusion hγ)
      fun Y hY => FurtherTheory.existsUnique_iso_neutral hS hY]
  exact relativeStateSum_reindex (fun j : Σ a, Fin (n a) => S j.1 j.2) (neutralEquiv n)
    (mem_allowed_neutralEquiv _) (mem_allowed_neutralEquiv α₀) (mem_allowed_neutralEquiv α₁)
    (N := Finset.univ) (fun j => iff_of_true (Finset.mem_univ j)
      (Finset.mem_map_of_mem _ (Finset.mem_univ j))) _ _ _ c₁ c₀

variable {S} in
/-- **The trivial group.**  Over a trivial group a state sum theory is the theory of Turaev and
Viro of the category with the simples of degree `1`. -/
theorem isTuraevViroTheory_of_isStateSumTheory {γ : Grading G C}
    {φ : FundamentalGroup.Concat X x ≃* G} {H : HQFT.{u} X x 2 k}
    (hH : IsStateSumTheory S γ φ H) : IsTuraevViroTheory (S 1) H := by
  have ⟨hX, hγ, hd, hS, e, hact, hD, hE, hτ⟩ := hH
  have := hX.simplyConnectedSpace_of_subsingleton
  have hP : ∀ {U V : Type} {ι : U → V} {a : U → X} {b : V → X} {δ : ∀ u, Path (a u) x}
      {δ' : ∀ v, Path (b v) x}, (∀ u, a u = b (ι u)) → PathsExtend ι δ δ' :=
    fun h u => ⟨h u, SimplyConnectedSpace.paths_homotopic _ _⟩
  have hv₀ : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) a,
      W.xBase₀.charMap (T₀.vertex a) = W.charMap (F.T.vertex (F.ι₀ a)) := fun {W} _ _ F a =>
    congrArg W.charMap (TuraevViroSanity.isSubtriangulation_vertex
      W.isClosedEmbedding₀.continuous F.isSubtriangulation₀ a).symm
  have hv₁ : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) b,
      W.xBase₁.charMap (T₁.vertex b) = W.charMap (F.T.vertex (F.ι₁ b)) := fun {W} _ _ F b =>
    congrArg W.charMap (TuraevViroSanity.isSubtriangulation_vertex
      W.isClosedEmbedding₁.continuous F.isSubtriangulation₁ b).symm
  let δ : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M) v,
    Path (M.charMap (T.vertex v)) x := fun _ _ _ => PathConnectedSpace.somePath _ _
  let ε : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) v,
    Path (W.charMap (F.T.vertex v)) x := fun _ _ => PathConnectedSpace.somePath _ _
  have hS' : ∀ Y : C, IsSimpleObject k Y → ∃! i, Nonempty (Y ≅ (S 1 i : C)) := fun Y hY =>
    FurtherTheory.existsUnique_iso_neutral hS hY
  have hsum : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) α₀ α₁ a b,
      F.stateSum (S 1) ((colouringEquiv S T₁ α₁).symm a) ((colouringEquiv S T₀ α₀).symm b) =
        F.gradedStateSum S φ (ε F) α₀ α₁ a b := fun F α₀ α₁ a b => by
    simpa using (gradedStateSum_eq_stateSum S hγ hS φ F (ε F) α₀ α₁ ((colouringEquiv S _ α₁).symm a)
      ((colouringEquiv S _ α₀).symm b)).symm
  refine ⟨⟨FurtherTheory.isSemisimpleSpherical_of_isGFusion hγ, (Set.finite_range fun i =>
      Quotient.mk (isIsomorphicSetoid C) (S 1 i : C)).subset ?_⟩, hd, hS',
    fun M T hT => (LinearEquiv.funCongrLeft k k (colouringEquiv S T _)).toLinearMap ∘ₗ
      (stateSpace S φ M T (δ M T)).subtype ∘ₗ (e M T hT (δ M T)).toLinearMap,
    fun M T hT => (LinearEquiv.funCongrLeft k k (colouringEquiv S T _)).injective.comp
      (Subtype.val_injective.comp (e M T hT (δ M T)).injective), ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    obtain ⟨i, ⟨e⟩, -⟩ := hS' Y hY
    exact ⟨i, Quotient.sound ⟨e.symm⟩⟩
  · intro M T hT W Cy F hF
    refine Supplements.range_reindex (colouringEquiv S T _).symm (hsum F _ _)
      (f := (stateSpace S φ M T (δ M T)).subtype ∘ₗ (e M T hT (δ M T)).toLinearMap)
      (fun y a => congrArg (e M T hT (δ M T) y).1 ((colouringEquiv S T _).apply_symm_apply a)) ?_
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
    exact (isProj_cylinderSum hH hT F (ε F) hF
      (hP fun v => (Cy.base₀.charMap_comp _).symm.trans (hv₀ F v))
      (hP fun v => (Cy.base₁.charMap_comp _).symm.trans (hv₁ F v))).range.symm
  · intro W T₀ T₁ h₀ h₁ F hF y
    exact mulVec_reindex (colouringEquiv S T₁ _).symm (colouringEquiv S T₀ _).symm (hsum F _ _)
      (fun a => congrArg (e _ T₀ h₀ (δ _ T₀) y).1 ((colouringEquiv S T₀ _).apply_symm_apply a))
      (fun a => congrArg (e _ T₁ h₁ (δ _ T₁) (H.τ W y)).1
        ((colouringEquiv S T₁ _).apply_symm_apply a))
      (hτ W T₀ T₁ h₀ h₁ _ _ F (ε F) hF (hP (hv₀ F)) (hP (hv₁ F)) y)
  · intro M N f T h h' y
    exact funext fun c => hact M N f T _ h h' _ _ id
      (isSubtriangulation_mapHomeomorph f.toDiffeomorph.toHomeomorph T)
      (hP fun _ => (f.charMap_comp _).symm) _ _
      ((Colouring.restricts_reindex _ _ _ _ _ _ _).2 (restricts_id c)) y
  · intro M N L D T T' U h h' hU i j hi hj a b c ha hb y z
    exact hD M N L D T T' U h h' hU _ _ _ i j hi hj
      (hP fun v => (D.charMap_i _).symm.trans (congrArg L.charMap
        (TuraevViroSanity.isSubtriangulation_vertex D.isLocalDiffeomorph_i.contMDiff.continuous
          hi v).symm))
      (hP fun v => (D.charMap_j _).symm.trans (congrArg L.charMap
        (TuraevViroSanity.isSubtriangulation_vertex D.isLocalDiffeomorph_j.contMDiff.continuous
          hj v).symm))
      _ _ _ ((Colouring.restricts_reindex _ _ _ _ _ _ _).2 ha)
      ((Colouring.restricts_reindex _ _ _ _ _ _ _).2 hb) y z
  · exact fun M T hT hM y c => hE M T hT _ hM y _

end TrivialGroup

section Trivial

variable {X : Type v'} [TopologicalSpace X] {x : X}

/-- Paths at the vertices of two disjoint subcomplexes extend to all vertices. -/
theorem exists_pathsExtend [PathConnectedSpace X] {U₀ U₁ V : Type} {ι₀ : U₀ → V} {ι₁ : U₁ → V}
    (h₀ : Function.Injective ι₀) (h₁ : Function.Injective ι₁) (h : ∀ a b, ι₀ a ≠ ι₁ b)
    {a₀ : U₀ → X} {a₁ : U₁ → X} {b : V → X} (hb₀ : ∀ u, a₀ u = b (ι₀ u))
    (hb₁ : ∀ u, a₁ u = b (ι₁ u)) (δ₀ : ∀ u, Path (a₀ u) x) (δ₁ : ∀ u, Path (a₁ u) x) :
    ∃ ε : ∀ v, Path (b v) x, PathsExtend ι₀ δ₀ ε ∧ PathsExtend ι₁ δ₁ ε := by
  have key : ∀ v, ∃ p : Path (b v) x, (∀ u (hu : ι₀ u = v),
      (p.cast ((hb₀ u).trans (congrArg b hu)) rfl) = δ₀ u) ∧ ∀ u (hu : ι₁ u = v),
      (p.cast ((hb₁ u).trans (congrArg b hu)) rfl) = δ₁ u := fun v => by
    by_cases hv : ∃ u, ι₀ u = v
    · obtain ⟨u, rfl⟩ := hv
      refine ⟨(δ₀ u).cast (hb₀ u).symm rfl, fun u' hu' => ?_, fun u' hu' => (h _ _ hu'.symm).elim⟩
      obtain rfl := h₀ hu'
      rfl
    by_cases hv' : ∃ u, ι₁ u = v
    · obtain ⟨u, rfl⟩ := hv'
      refine ⟨(δ₁ u).cast (hb₁ u).symm rfl, fun u' hu' => (h _ _ hu').elim, fun u' hu' => ?_⟩
      obtain rfl := h₁ hu'
      rfl
    exact ⟨PathConnectedSpace.somePath _ _, fun u hu => (hv ⟨u, hu⟩).elim,
      fun u hu => (hv' ⟨u, hu⟩).elim⟩
  choose ε hε₀ hε₁ using key
  exact ⟨ε, fun u => ⟨hb₀ u, (hε₀ _ u rfl).symm ▸ Path.Homotopic.refl _⟩,
    fun u => ⟨hb₁ u, (hε₁ _ u rfl).symm ▸ Path.Homotopic.refl _⟩⟩

/-- **Cylinders.**  Over every `C¹` triangulation of a surface, with any paths at its vertices,
there is a triangulated cylinder with the same triangulation and paths at both ends. -/
theorem exists_cylinder [PathConnectedSpace X] (M : XManifold.{u} X x 2) (T : TriangulationB M.M)
    (hT : T.IsOfClass (𝓡 2) 1) (δ : ∀ v, Path (M.charMap (T.vertex v)) x) :
    ∃ (F : CobordismTriangulation M.cylinderCobordism
        (T.mapHomeomorph M.cylinderData.base₀.toDiffeomorph.toHomeomorph)
        (T.mapHomeomorph M.cylinderData.base₁.toDiffeomorph.toHomeomorph))
      (ε : ∀ v, Path (M.cylinderCobordism.charMap (F.T.vertex v)) x),
      F.T.IsOfClass (𝓡∂ 3) 1 ∧ PathsExtend F.ι₀ δ ε ∧ PathsExtend F.ι₁ δ ε := by
  obtain ⟨F, hF⟩ := TuraevViroSanity.exists_cylinder_cobordismTriangulation M T hT
  have hv := TuraevViroSanity.cobordismTriangulation_vertex F
  obtain ⟨ε, h⟩ := exists_pathsExtend (x := x) F.isSubtriangulation₀.injective
    F.isSubtriangulation₁.injective (fun a b => (hv a b).2.2)
    (a₀ := fun v => M.charMap (T.vertex v)) (a₁ := fun v => M.charMap (T.vertex v))
    (b := fun v => M.cylinderCobordism.charMap (F.T.vertex v))
    (fun v => ((M.cylinderData.base₀.charMap_comp _).symm.trans
      (congrArg M.cylinderCobordism.charMap (hv v v).1.symm)))
    (fun v => ((M.cylinderData.base₁.charMap_comp _).symm.trans
      (congrArg M.cylinderCobordism.charMap (hv v v).2.1.symm))) δ δ
  exact ⟨F, ε, hF, h⟩

variable {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}}

/-- **One colouring.**  Where a labelled surface has only one colouring and no state sum vanishes
the space of the surface is a line, all functions on the colouring. -/
theorem stateSpace_eq_top [PathConnectedSpace X] {M : XManifold.{u} X x 2} {T : TriangulationB M.M}
    (hT : T.IsOfClass (𝓡 2) 1) {δ : ∀ v, Path (M.charMap (T.vertex v)) x}
    (hu : Nonempty (Unique (GradedColouring S T
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T M.charMap δ))))
    (h : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) ε α₀ α₁,
      IsRestriction F.ι₀
        (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₀ →
      IsRestriction F.ι₁
        (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₁ →
      ∀ c₁ c₀, F.gradedStateSum S φ ε α₀ α₁ c₁ c₀ ≠ 0) :
    stateSpace S φ M T δ = ⊤ := by
  obtain ⟨u⟩ := hu
  obtain ⟨F, ε, hF, h₀, h₁⟩ := exists_cylinder M T hT δ
  have hz := h F ε _ _ (isRestriction_edgeLabel (M := M.M) (T := T) _
      (M.cylinderCobordism.isClosedEmbedding₀.continuous.comp
        M.cylinderData.base₀.toDiffeomorph.continuous) F.isSubtriangulation₀
      (fun m => (M.cylinderData.base₀.charMap_comp m).symm) h₀)
    (isRestriction_edgeLabel (M := M.M) (T := T) _
      (M.cylinderCobordism.isClosedEmbedding₁.continuous.comp
        M.cylinderData.base₁.toDiffeomorph.continuous) F.isSubtriangulation₁
      (fun m => (M.cylinderData.base₁.charMap_comp m).symm) h₁) u.default u.default
  refine eq_top_iff.2 (le_trans (fun v _ => ?_) (range_cylinderSum_le F ε hF h₀ h₁))
  refine ⟨fun _ => (cylinderSum φ S δ δ F ε u.default u.default)⁻¹ * v u.default,
    funext fun c => ?_⟩
  obtain rfl := u.uniq c
  rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_unique]
  exact mul_inv_cancel_left₀ hz _

/-- **An example.**  Where every labelled surface has only one colouring and all state sums are `1`
the trivial theory, with a line for every surface, is the state sum theory. -/
theorem isStateSumTheory_trivialHQFT (hX : IsEilenbergMacLaneOneB G X) (hγ : γ.IsGFusion k)
    (hd : PivotalCategoryB.categoryDim k (fun i => (S 1 i : C)) ≠ 0)
    (hS : ∀ a, γ.IsRepresentativeSimples k a fun i => (S a i : C))
    (hu : ∀ {M : XManifold.{u} X x 2} (T : TriangulationB M.M) δ, Nonempty (Unique (GradedColouring
      S T (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T M.charMap δ))))
    (h : ∀ {W : XCobordism.{u} X x 2} {T₀ : TriangulationB W.xBase₀.M}
      {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁) ε α₀ α₁,
      IsRestriction F.ι₀
        (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₀ →
      IsRestriction F.ι₁
        (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₁ →
      ∀ c₁ c₀, F.gradedStateSum S φ ε α₀ α₁ c₁ c₀ = 1) :
    IsStateSumTheory S γ φ (trivialHQFT.{u} X x 2 k) := by
  have := hX.1
  have htop := fun (M : XManifold.{u} X x 2) (T : TriangulationB M.M) hT δ =>
    stateSpace_eq_top hT (δ := δ) (hu T δ) fun F ε α₀ α₁ h₀ h₁ c₁ c₀ =>
      (h F ε α₀ α₁ h₀ h₁ c₁ c₀).trans_ne one_ne_zero
  refine ⟨hX, hγ, hd, hS, fun M T hT δ => ?_, ?_, ?_, ?_, ?_⟩
  · let := (hu T δ).some
    exact (LinearEquiv.funUnique _ k k).symm ≪≫ₗ (LinearEquiv.ofTop _ (htop M T hT δ)).symm
  · intros
    rfl
  · intros
    rfl
  · intros
    rfl
  · intro W T₀ T₁ hT₀ hT₁ δ₀ δ₁ F ε hF h₀ h₁ y
    let := (hu T₀ δ₀).some
    let := (hu T₁ δ₁).some
    funext c
    rw [Matrix.mulVec, dotProduct, Fintype.sum_unique]
    exact ((congrArg (· * _) (h F ε _ _
      (isRestriction_edgeLabel _ W.isClosedEmbedding₀.continuous F.isSubtriangulation₀
        (fun _ => rfl) h₀) (isRestriction_edgeLabel _ W.isClosedEmbedding₁.continuous
          F.isSubtriangulation₁ (fun _ => rfl) h₁) c _)).trans (one_mul _)).symm

end Trivial

section Uniqueness

open HQFT.StateSum (Mark)

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {H H' : HQFT.{u} X x 2 k}

/-- A colouring restricts to a subcomplex whose paths are extended. -/
theorem exists_restricts {M N : Type u} [TopologicalSpace M] [TopologicalSpace N] {f : M → N}
    (hf : Continuous f) {T : TriangulationB M} {T' : TriangulationB N}
    {ι : Fin T.numVertices → Fin T'.numVertices} (hι : IsSubtriangulation f T T' ι) {g : C(M, X)}
    {g' : C(N, X)} (hg : ∀ m, g' (f m) = g m) {δ : ∀ v, Path (g (T.vertex v)) x}
    {δ' : ∀ v, Path (g' (T'.vertex v)) x} (hδ : PathsExtend ι δ δ')
    (c : GradedColouring S T' (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T' g' δ')) :
    ∃ a : GradedColouring S T (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T g δ),
      Restricts ι c a := by
  have h := isRestriction_edgeLabel (φ : FundamentalGroup.Concat X x →* G) hf hι
    (fun m => (hg m).symm) hδ
  let edge : T.complex.toPreAbstractSimplicialComplex.OrdEdge →
      T'.complex.toPreAbstractSimplicialComplex.OrdEdge := fun e => ⟨(ι e.1.1, ι e.1.2),
    hι.2.1 _ _ e.2.1 e.2.2,
    by simpa [Finset.image_insert, Finset.image_singleton] using hι.2.2.1 _ e.2.2⟩
  let tri : T.complex.toPreAbstractSimplicialComplex.OrdTriangle →
      T'.complex.toPreAbstractSimplicialComplex.OrdTriangle := fun t =>
    ⟨(ι t.1.1, ι t.1.2.1, ι t.1.2.2), hι.2.1 _ _ t.2.1 t.edge2.2.2, hι.2.1 _ _ t.2.2.1 t.edge0.2.2,
      by simpa [Finset.image_insert, Finset.image_singleton] using hι.2.2.1 _ t.2.2.2⟩
  refine ⟨⟨fun e => ⟨(c.1 (edge e)).1, (mem_allowed_iff _ _ _).2
      (((mem_allowed_iff _ _ _).1 (c.1 (edge e)).2).trans (congrArg _ (h e (edge e) rfl)))⟩,
    fun t => c.2 (tri t)⟩, fun e e' he => ?_, fun t t' ht => ?_⟩
  · obtain rfl : e' = edge e := Subtype.ext he
    rfl
  · obtain rfl : t' = tri t := Subtype.ext ht
    rfl

/-- Triangulations with paths are carried along X-homeomorphisms. -/
theorem exists_mark_map {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M) :
    ∃ (m' : Mark x N) (i : _), IsSubtriangulation f.toDiffeomorph m.T m'.T i ∧
      PathsExtend i m.path m'.path :=
  ⟨m.push f, id, isSubtriangulation_mapHomeomorph f.toDiffeomorph.toHomeomorph m.T,
    (Mark.pushIso f m).path⟩

/-- They extend to disjoint unions. -/
theorem exists_mark_union {M N L : XManifold.{u} X x 2} (D : M.DisjointUnion N L) (m : Mark x M)
    (m' : Mark x N) : ∃ (u : Mark x L) (i j : _), IsSubtriangulation D.i m.T u.T i ∧
      IsSubtriangulation D.j m'.T u.T j ∧ PathsExtend i m.path u.path ∧
      PathsExtend j m'.path u.path :=
  ⟨m.union D m', m.unionInl D m', m.unionInr D m',
    ⟨(m.strictMono_unionInl D m').injective, fun _ _ h _ => m.strictMono_unionInl D m' h,
      fun _ hs => m.image_unionInl_mem D m' hs, HQFT.StateSum.unionTriangulation_apply_inl D m m'⟩,
    ⟨(m.strictMono_unionInr D m').injective, fun _ _ h _ => m.strictMono_unionInr D m' h,
      fun _ hs => m.image_unionInr_mem D m' hs, HQFT.StateSum.unionTriangulation_apply_inr D m m'⟩,
    m.union_path_inl D m', m.union_path_inr D m'⟩

/-- **Uniqueness.**  Two state sum theories of one category are isomorphic, where triangulations of
the bases extend to cobordisms. -/
theorem exists_hom_bijective (hH : IsStateSumTheory S γ φ H) (hH' : IsStateSumTheory S γ φ H')
    (hW : ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
      (T₁ : TriangulationB W.xBase₁.M), T₀.IsOfClass (𝓡 2) 1 → T₁.IsOfClass (𝓡 2) 1 →
      ∃ F : CobordismTriangulation W T₀ T₁, F.T.IsOfClass (𝓡∂ 3) 1) :
    ∃ f : HQFT.Hom H H', ∀ M, Function.Bijective (f.app M) := by
  obtain ⟨hX, -, -, -, e, hact, hD, hE, hτ⟩ := hH
  obtain ⟨-, -, -, -, e', hact', hD', hE', hτ'⟩ := hH'
  have := hX.1
  -- the identification given by a triangulation
  obtain ⟨g, hg⟩ : ∃ g : ∀ {M : XManifold.{u} X x 2}, Mark x M → H.space M ≃ₗ[k] H'.space M,
      ∀ {M : XManifold.{u} X x 2} (m : Mark x M) y,
        e' M m.T m.isOfClass m.path (g m y) = e M m.T m.isOfClass m.path y :=
    ⟨fun {M} m => e M m.T m.isOfClass m.path ≪≫ₗ (e' M m.T m.isOfClass m.path).symm,
      fun m y => (e' _ m.T m.isOfClass m.path).apply_symm_apply _⟩
  have gτ : ∀ {W : XCobordism.{u} X x 2} (m₀ : Mark x W.xBase₀) (m₁ : Mark x W.xBase₁) y,
      g m₁ (H.τ W y) = H'.τ W (g m₀ y) := by
    intro W m₀ m₁ y
    obtain ⟨F, hF⟩ := hW W m₀.T m₁.T m₀.isOfClass m₁.isOfClass
    obtain ⟨ε, h₀, h₁⟩ := exists_pathsExtend (x := x) F.isSubtriangulation₀.injective
      F.isSubtriangulation₁.injective
      (fun a b => (TuraevViroSanity.cobordismTriangulation_vertex F a b).2.2)
      (b := fun v => W.charMap (F.T.vertex v))
      (fun v => congrArg W.charMap (TuraevViroSanity.isSubtriangulation_vertex
        W.isClosedEmbedding₀.continuous F.isSubtriangulation₀ v).symm)
      (fun v => congrArg W.charMap (TuraevViroSanity.isSubtriangulation_vertex
        W.isClosedEmbedding₁.continuous F.isSubtriangulation₁ v).symm) m₀.path m₁.path
    refine (e' _ m₁.T m₁.isOfClass m₁.path).injective (Subtype.ext ?_)
    rw [hg, hτ W _ _ m₀.isOfClass m₁.isOfClass _ _ F ε hF h₀ h₁,
      hτ' W _ _ m₀.isOfClass m₁.isOfClass _ _ F ε hF h₀ h₁, hg]
  -- it does not depend on the triangulation
  have gact : ∀ {M N : XManifold.{u} X x 2} (f : M.XHomeomorph N) (m : Mark x M),
      ∃ m' : Mark x N, ∀ y, g m' (H.act f y) = H'.act f (g m y) := by
    intro M N f m
    obtain ⟨m', i, hi, hp⟩ := exists_mark_map f m
    refine ⟨m', fun y => (e' _ m'.T m'.isOfClass m'.path).injective
      (Subtype.ext (funext fun c => ?_))⟩
    obtain ⟨a, ha⟩ := exists_restricts f.toDiffeomorph.continuous hi f.charMap_comp hp c
    rw [hg, hact _ _ f _ _ m.isOfClass _ _ _ i hi hp a c ha,
      hact' _ _ f _ _ m.isOfClass _ _ _ i hi hp a c ha, hg]
  have gg : ∀ {M : XManifold.{u} X x 2} (m m' : Mark x M) y, g m y = g m' y := by
    intro M m m' y
    obtain ⟨m₀, h₀⟩ := gact M.cylinderData.base₀ m
    obtain ⟨m₁, h₁⟩ := gact M.cylinderData.base₁ m'
    have h := LinearMap.congr_fun (H.τ_cylinder M.cylinderData) y
    have h' := LinearMap.congr_fun (H'.τ_cylinder M.cylinderData) (g m y)
    exact (H'.act M.cylinderData.base₁).injective (h'.symm.trans ((congrArg _ (h₀ y).symm).trans
      ((gτ m₀ m₁ _).symm.trans ((congrArg _ h).trans (h₁ y)))))
  have hm : ∀ M : XManifold.{u} X x 2, Nonempty (Mark x M) := fun M =>
    (FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 2) M.M).elim fun T hT =>
      ⟨⟨T, hT, fun _ => PathConnectedSpace.somePath _ _⟩⟩
  let m := fun M => (hm M).some
  refine ⟨{
    app := fun M => (g (m M)).toLinearMap
    app_act := fun f => LinearMap.ext fun y => ?_
    app_tensor := fun {M N L} D => ?_
    app_unit := fun M h => LinearMap.ext fun y => ?_
    app_τ := fun W => LinearMap.ext (gτ (m _) (m _)) }, fun M => (g (m M)).bijective⟩
  · obtain ⟨m', h'⟩ := gact f (m _)
    exact (gg _ m' _).trans (h' y)
  · obtain ⟨u, i, j, hi, hj, hp, hq⟩ := exists_mark_union D (m M) (m N)
    have key : ∀ y z, g (m L) ((H.tensorIso D).symm (y ⊗ₜ z)) =
        (H'.tensorIso D).symm (g (m M) y ⊗ₜ g (m N) z) := by
      intro y z
      refine (gg _ u _).trans ((e' _ u.T u.isOfClass u.path).injective
        (Subtype.ext (funext fun c => ?_)))
      obtain ⟨a, ha⟩ := exists_restricts D.isLocalDiffeomorph_i.contMDiff.continuous hi D.charMap_i
        hp c
      obtain ⟨b, hb⟩ := exists_restricts D.isLocalDiffeomorph_j.contMDiff.continuous hj D.charMap_j
        hq c
      rw [hg, hD _ _ _ D _ _ _ (m M).isOfClass (m N).isOfClass u.isOfClass _ _ _ i j hi hj hp hq a b
        c ha hb, hD' _ _ _ D _ _ _ (m M).isOfClass (m N).isOfClass u.isOfClass _ _ _ i j hi hj hp hq
        a b c ha hb, hg, hg]
    refine LinearMap.ext fun y => ?_
    obtain ⟨y, rfl⟩ := (H.tensorIso D).symm.surjective y
    refine (LinearMap.congr_fun (TensorProduct.ext' fun y z => ((congrArg (H'.tensorIso D)
      (key y z)).trans ((H'.tensorIso D).apply_symm_apply _)) : (H'.tensorIso D).toLinearMap ∘ₗ
        (g (m L)).toLinearMap ∘ₗ (H.tensorIso D).symm.toLinearMap =
          TensorProduct.map (g (m M)).toLinearMap (g (m N)).toLinearMap) y).trans ?_
    exact congrArg _ ((H.tensorIso D).apply_symm_apply y).symm
  · have hc : IsEmpty (Fin (m M).T.numVertices) := ⟨fun v => h.false ((m M).T.vertex v)⟩
    let c : GradedColouring S (m M).T
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) _ M.charMap (m M).path) :=
      ⟨fun e => hc.elim e.1.1, fun t => hc.elim t.1.1⟩
    exact (hE' M _ (m M).isOfClass (m M).path h _ c).symm.trans
      ((congrArg (·.1 c) (hg (m M) y)).trans (hE M _ _ _ h y c))

end Uniqueness

section Sphere

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {H : HQFT.{0} X x 2 k}

/-- **`|S³|_C = dim(C₁)⁻¹`.**  For every category, whatever the dimensions of its simple
objects, a state sum theory gives the sphere the inverse of the dimension of the neutral
component. -/
theorem isStateSumTheory_sphere (hH : IsStateSumTheory S γ φ H)
    (h₀ : IsEmpty (SphereCobordism.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (SphereCobordism.xCobordism x).xBase₁.M) :
    H.unitIso _ h₁ (H.τ (SphereCobordism.xCobordism x) ((H.unitIso _ h₀).symm 1)) =
      (PivotalCategoryB.categoryDim k fun i => (S 1 i : C))⁻¹ :=
  (isStateSumTheory_closed_value S hH _ h₀ h₁ (TuraevViroSanity.sphereTriangulation x)
    SphereCobordism.isOfClass_triangulation fun _ => Path.refl x).trans
      (TuraevViroSanity.closedStateSum_sphere x hH.2.1 hH.2.2.2.1 h₀ h₁ _ _)

/-- **A theory that is not one.**  The theory that vanishes on non-empty cobordisms is the state
sum theory of no category. -/
theorem not_isStateSumTheory_vacuum :
    ¬ IsStateSumTheory S γ φ (HQFT.Model.vacuumHQFT X x 2 k) := fun hH => by
  have hz := isStateSumTheory_sphere hH
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  have : Nonempty (SphereCobordism.xCobordism x).W :=
    ⟨SphereCobordism.triangulation.vertex (0 : Fin 5)⟩
  rw [HQFT.Model.vacuumHQFT_τ_of_nonempty, LinearMap.zero_apply, map_zero] at hz
  exact inv_ne_zero hH.2.2.1 hz.symm

end Sphere

section Regraded

variable {X : Type v'} [TopologicalSpace X] {x : X} {A : Type} [Group A] [Finite A] {G : Type w'}
  [Group G] (p : A →* G) {φ : FundamentalGroup.Concat X x ≃* G} {n : G → ℕ}
  (e : ∀ a, Fin (n a) ≃ {b : A // p b = a})

/-- The lines in the fibres of `p`. -/
abbrev fibreLines : ∀ a, Fin (n a) →
    {Y : VecG ℂ (1 : mulCocycles₃ A ℂˣ) // IsSimpleObject ℂ Y} :=
  fun a i => ⟨VecG.single ℂ _ (e a i).1, VecG.isSimpleObject_single _⟩

/-- **A neutral component of dimension other than one.**  For the vector spaces regraded along
`p` the sphere has `1 / |ker p|`. -/
theorem isStateSumTheory_sphere_kernel {H : HQFT.{0} X x 2 ℂ}
    (hH : IsStateSumTheory (fibreLines p e) (VecG.gradingOfHom (k := ℂ) (ω := 1) p) φ H)
    (h₀ : IsEmpty (SphereCobordism.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (SphereCobordism.xCobordism x).xBase₁.M) :
    H.unitIso _ h₁ (H.τ (SphereCobordism.xCobordism x) ((H.unitIso _ h₀).symm 1)) =
      (Nat.card p.ker : ℂ)⁻¹ := by
  rw [isStateSumTheory_sphere hH h₀ h₁, PivotalCategoryB.categoryDim,
    finsum_eq_sum_of_fintype]
  simp [VecG.scalarDim_eq, ← Nat.card_congr (e 1)]

/-- **A theory that is not one.**  The trivial theory, which is `1` on the sphere, is no state
sum theory of the vector spaces regraded along a map with non-trivial kernel. -/
theorem not_isStateSumTheory_trivial (hp : Nat.card p.ker ≠ 1) :
    ¬ IsStateSumTheory (fibreLines p e) (VecG.gradingOfHom (k := ℂ) (ω := 1) p) φ
      (trivialHQFT.{0} X x 2 ℂ) := fun hH => by
  have hz := isStateSumTheory_sphere_kernel p e hH
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
    (inferInstanceAs (IsEmpty SphereCobordism.emptySurface.M))
  refine hp ?_
  have h1 : (1 : ℂ) = (Nat.card p.ker : ℂ)⁻¹ := hz
  exact_mod_cast inv_eq_one.1 h1.symm

/-- **Dimensions of spaces.**  For the vector spaces graded by a finite group `A`, as a category
over a trivial group, the dimension of the space of a connected surface is the number of the
homomorphisms from its fundamental group to `A` up to conjugation. -/
theorem finrank_space_eq_card_orbits [Subsingleton G] {H : HQFT.{0} X x 2 ℂ}
    (hH : IsStateSumTheory (fibreLines p e) (VecG.gradingOfHom (k := ℂ) (ω := 1) p) φ H)
    (M : XManifold.{0} X x 2) [PathConnectedSpace M.M] (m : M.M) :
    Module.finrank ℂ (H.space M) =
      (letI := MonoidHom.conjMulAction (FundamentalGroup M.M m) A
       Nat.card (MulAction.orbitRel.Quotient A (FundamentalGroup M.M m →* A))) := by
  have h := isTuraevViroTheory_of_isStateSumTheory hH
  exact TuraevViroSanity.finrank_space_eq_card_orbits
    ((e 1).trans (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)) h M m

/-- **The torus.**  For the symmetric group on three letters its space has dimension eight. -/
theorem finrank_space_torus [Subsingleton G] (p : Equiv.Perm (Fin 3) →* G)
    (e : ∀ a, Fin (n a) ≃ {b : Equiv.Perm (Fin 3) // p b = a}) {H : HQFT.{0} X x 2 ℂ}
    (hH : IsStateSumTheory (fibreLines p e) (VecG.gradingOfHom (k := ℂ) (ω := 1) p) φ H) :
    Module.finrank ℂ (H.space (SurfaceModel.torusX x)) = 8 := by
  have h := isTuraevViroTheory_of_isStateSumTheory hH
  exact TuraevViroSanity.finrank_space_torus
    ((e 1).trans (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _)) h

/-- **An example.**  For the vector spaces, over a simply connected target, the trivial theory is
the state sum theory. -/
theorem isStateSumTheory_vec (hX : IsEilenbergMacLaneOneB (Multiplicative (ZMod 1)) X)
    (φ : FundamentalGroup.Concat X x ≃* Multiplicative (ZMod 1))
    (ω : mulCocycles₃ (Multiplicative (ZMod 1)) ℂˣ) :
    IsStateSumTheory (n := fun _ => 1) (fun _ => UnitModel.unitFamily ℂ (C := VecG ℂ ω))
      (VecG.gradingOfHom (k := ℂ) (ω := ω) (MonoidHom.id _)) φ (trivialHQFT.{0} X x 2 ℂ) := by
  have hS : ∀ a, (VecG.gradingOfHom (k := ℂ) (ω := ω) (MonoidHom.id _)).IsRepresentativeSimples ℂ a
      fun _ : Fin 1 => 𝟙_ (VecG ℂ ω) := fun a =>
    VecG.isRepresentativeSimples_fibre (MonoidHom.id _) Function.surjective_id a
      ⟨fun _ => 0, fun _ => ⟨1, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩
  have hγ := VecG.isGFusion_gradingOfHom (k := ℂ) (ω := ω) (MonoidHom.id _) Function.surjective_id
  have := hX.1
  refine isStateSumTheory_trivialHQFT hX hγ ?_ hS (fun T δ => ?_) fun F ε α₀ α₁ _ _ c₁ c₀ => ?_
  · exact (TuraevViroSanity.isTuraevViroTheory_vec ω).2.1
  · obtain ⟨u⟩ := UnitModel.nonempty_unique_colouring ℂ (C := VecG ℂ ω)
      T.complex.toPreAbstractSimplicialComplex
    exact ⟨(colouringEquiv (n := fun _ => 1) (fun _ => UnitModel.unitFamily ℂ) T _).symm.unique⟩
  · obtain ⟨c₁, rfl⟩ := (colouringEquiv (n := fun _ => 1) _ _ _).surjective c₁
    obtain ⟨c₀, rfl⟩ := (colouringEquiv (n := fun _ => 1) _ _ _).surjective c₀
    refine (gradedStateSum_eq_stateSum (fun _ => UnitModel.unitFamily ℂ) hγ hS φ F ε α₀ α₁ c₁
      c₀).trans ?_
    rw [TuraevViroSanity.stateSum_eq (FurtherTheory.isSemisimpleSpherical_of_isGFusion hγ)
      fun Y hY => FurtherTheory.existsUnique_iso_neutral hS hY]
    exact UnitModel.relativeStateSum_unit ℂ _ _ _ _ _ _ c₁ c₀

end Regraded

section Lines

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  [Finite G] {φ : FundamentalGroup.Concat X x ≃* G}

variable (k G) in
/-- The line of each degree. -/
abbrev lines (a : G) (_ : Fin 1) : {Y : VecG k (1 : mulCocycles₃ G kˣ) // IsSimpleObject k Y} :=
  ⟨VecG.single k 1 a, VecG.isSimpleObject_single a⟩

theorem isGFusion_lines :
    (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)).IsGFusion k :=
  VecG.isGFusion_gradingOfHom _ Function.surjective_id

theorem isRepresentativeSimples_lines (a : G) :
    (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)).IsRepresentativeSimples k a
      fun i => (lines k G a i : VecG k (1 : mulCocycles₃ G kˣ)) :=
  VecG.isRepresentativeSimples_fibre (MonoidHom.id G) Function.surjective_id a
    ⟨fun _ => 0, fun _ => ⟨a, rfl⟩, fun b => Subtype.ext b.2.symm, fun _ => Subsingleton.elim _ _⟩

omit [Finite G] in
theorem categoryDim_lines : PivotalCategoryB.categoryDim k
    (fun i => (lines k G 1 i : VecG k (1 : mulCocycles₃ G kˣ))) = 1 := by
  rw [PivotalCategoryB.categoryDim, finsum_unique, VecG.scalarDim_eq]
  simp

/-- The state sum of a labelled cobordism is a unit for the lines of a finite group. -/
theorem exists_gradedStateSum_lines {W : XCobordism.{u} X x 2}
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x)
    (α₀ : T₀.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (α₁ : T₁.complex.toPreAbstractSimplicialComplex.OrdEdge → G)
    (h₀ : IsRestriction F.ι₀
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₀)
    (h₁ : IsRestriction F.ι₁
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε) α₁) (c₁) (c₀) :
    ∃ z : kˣ, F.gradedStateSum (lines k G) φ ε α₀ α₁ c₁ c₀ = z := by
  obtain ⟨z, hz⟩ := FurtherTheory.FlatLines.exists_gradedLines_eq (k := k)
    (TuraevViroSanity.edgeLabel_flat (φ : FundamentalGroup.Concat X x →* G) F.T W.charMap ε)
    (mem_allowed_iff _) (mem_allowed_iff α₀) (mem_allowed_iff α₁) h₀ h₁
    ((Finset.univ : Finset (Fin 1)).map ⟨Sigma.mk 1, sigma_mk_injective⟩)
    (F.T.signedOrderings fun s => -F.sign s) c₁ c₀
  refine ⟨z, (congrFun (congrFun (gradedStateSum_eq _ isGFusion_lines isRepresentativeSimples_lines
    φ F ε α₀ α₁) c₁) c₀).trans (hz.trans ?_)⟩
  rw [colourDim_map]
  refine (congrArg (fun d : k => d⁻¹ ^ _ * (z : k)) categoryDim_lines).trans ?_
  simp

/-- A labelled surface has one colouring by lines. -/
theorem nonempty_unique_colouring_lines {M : Type u} [TopologicalSpace M] (T : TriangulationB M)
    (g : C(M, X)) (δ : ∀ v, Path (g (T.vertex v)) x) :
    Nonempty (Unique (GradedColouring (lines k G) T
      (edgeLabel (φ : FundamentalGroup.Concat X x →* G) T g δ))) :=
  FurtherTheory.FlatLines.nonempty_unique_gradedLines (TuraevViroSanity.edgeLabel_flat _ T g δ)
    (mem_allowed_iff _)

/-- **The spaces are lines.**  For graded vector spaces every state sum theory has a line as the
space of every surface. -/
theorem finrank_space_lines {H : HQFT.{u} X x 2 k}
    (hH : IsStateSumTheory (lines k G) (VecG.gradingOfHom (k := k) (ω := 1) (MonoidHom.id G)) φ H)
    (M : XManifold.{u} X x 2) : Module.finrank k (H.space M) = 1 := by
  obtain ⟨hX, -, -, -, e, -⟩ := hH
  have := hX.1
  obtain ⟨T, hT⟩ := FurtherTheory.SmoothTriangulation.exists_isOfClass_one (𝓡 2) M.M
  let δ : ∀ v, Path (M.charMap (T.vertex v)) x := fun _ => PathConnectedSpace.somePath _ _
  have hu := nonempty_unique_colouring_lines (k := k) (φ := φ) T M.charMap δ
  rw [(e M T hT δ).finrank_eq, stateSpace_eq_top hT hu fun F ε α₀ α₁ h₀ h₁ c₁ c₀ => ?_, finrank_top,
    Module.finrank_fintype_fun_eq_card]
  · exact Fintype.card_eq_one_iff_nonempty_unique.2 hu
  · obtain ⟨z, hz⟩ := exists_gradedStateSum_lines (k := k) F ε α₀ α₁ h₀ h₁ c₁ c₀
    exact hz.trans_ne z.ne_zero

/-- **An example over every finite group.**  For the graded vector spaces over the field with two
elements the trivial theory is the state sum theory, whatever the target `K(G, 1)`. -/
theorem isStateSumTheory_lines (hX : IsEilenbergMacLaneOneB G X)
    (φ : FundamentalGroup.Concat X x ≃* G) :
    IsStateSumTheory (lines (ZMod 2) G) (VecG.gradingOfHom (k := ZMod 2) (ω := 1) (MonoidHom.id G))
      φ (trivialHQFT.{u} X x 2 (ZMod 2)) :=
  isStateSumTheory_trivialHQFT hX isGFusion_lines (categoryDim_lines.trans_ne one_ne_zero)
    isRepresentativeSimples_lines (fun {M} T δ => nonempty_unique_colouring_lines T M.charMap δ)
    fun F ε α₀ α₁ h₀ h₁ c₁ c₀ =>
      (exists_gradedStateSum_lines (k := ZMod 2) F ε α₀ α₁ h₀ h₁ c₁ c₀).elim fun z hz =>
        hz.trans ((by decide : ∀ z : (ZMod 2)ˣ, (z : ZMod 2) = 1) z)

end Lines

section Gauge

open FurtherNotions.TuraevViro (gaugeClasses extensions_eq_of_gauge exists_triangle_eq)

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] [Subsingleton G]
  {φ : FundamentalGroup.Concat X x ≃* G} {A : Type} [Group A] [Finite A] {m : ℕ} (f : Fin m ≃ A)
  {M : XManifold.{0} X x 2} {T : TriangulationB M.M} {δ : ∀ v, Path (M.charMap (T.vertex v)) x}

/-- The lines of a finite group `A` over the field with two elements, as a category over a trivial
group: gauge transformations at an end of a cylinder do not change its state sum. -/
theorem cylinderSum_eq_of_gauge {W : XCobordism.{0} X x 2} {Cy : M.Cylinder W}
    (F : CobordismTriangulation W (T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph)
      (T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph))
    (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) {a b : SurfaceColouring (Lines.family (ZMod 2) f) T}
    (h : gaugeClasses (ZMod 2) f T.complex.toPreAbstractSimplicialComplex a b) (c) :
    cylinderSum φ (fun _ : G => Lines.family (ZMod 2) f) δ δ F ε (colouringEquiv _ T _ a) c =
      cylinderSum φ (fun _ : G => Lines.family (ZMod 2) f) δ δ F ε (colouringEquiv _ T _ b) c := by
  classical
  let S : G → Fin m → _ := fun _ => Lines.family (ZMod 2) f
  let T₀ := T.mapHomeomorph Cy.base₀.toDiffeomorph.toHomeomorph
  let T₁ := T.mapHomeomorph Cy.base₁.toDiffeomorph.toHomeomorph
  have hS a := VecG.isRepresentativeSimples_fibre (k := ZMod 2) (ω := 1) (1 : A →* G)
    (fun a => ⟨1, Subsingleton.elim _ _⟩) a
    ((Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).trans f.symm)
  have hγ := VecG.isGFusion_gradingOfHom (k := ZMod 2) (ω := 1) (1 : A →* G)
    fun a => ⟨1, Subsingleton.elim _ _⟩
  obtain ⟨c, rfl⟩ := (colouringEquiv S T _).surjective c
  refine (gradedStateSum_eq_stateSum S hγ hS φ F ε _ _ a c).trans (Eq.trans ?_
    (gradedStateSum_eq_stateSum S hγ hS φ F ε _ _ b c).symm)
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron := Subtype.finite
  have : Finite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  have : Finite T.complex.toPreAbstractSimplicialComplex.OrdTriangle := Subtype.finite
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron
  let := Fintype.ofFinite F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  let := Fintype.ofFinite T.complex.toPreAbstractSimplicialComplex.OrdTriangle
  have h₀ : IsSubtriangulation W.incl₀ T₀ F.T F.ι₀ := F.isSubtriangulation₀
  have h₁ : IsSubtriangulation W.incl₁ T₁ F.T F.ι₁ := F.isSubtriangulation₁
  have e₀ : Lines.IsEnd F.ι₀ F.T.complex.toPreAbstractSimplicialComplex
    T.complex.toPreAbstractSimplicialComplex := ⟨h₀.injective, h₀.lt, h₀.mem⟩
  have e₁ : Lines.IsEnd F.ι₁ F.T.complex.toPreAbstractSimplicialComplex
    T.complex.toPreAbstractSimplicialComplex := ⟨h₁.injective, h₁.lt, h₁.mem⟩
  have hv₀ := TuraevViroSanity.isSubtriangulation_vertex W.isClosedEmbedding₀.continuous h₀
  have hv₁ := TuraevViroSanity.isSubtriangulation_vertex W.isClosedEmbedding₁.continuous h₁
  have hι : ∀ a b, F.ι₀ a ≠ F.ι₁ b := fun a b hab =>
    Set.disjoint_left.1 W.disjoint_range ⟨_, (hv₀ a).symm⟩ (hab ▸ ⟨_, (hv₁ b).symm⟩)
  have hbal (t : F.T.complex.toPreAbstractSimplicialComplex.OrdTriangle)
      (ht₀ : ∀ t₀, t ≠ e₀.triangle t₀) (ht₁ : ∀ t₁, t ≠ e₁.triangle t₁) :
      Lines.coefficient (F.T.signedOrderings fun s => -F.sign s) t = 0 :=
    Lines.coefficient_eq_zero F.isFundamentalCycle t fun hb => (W.range_union.symm.subset hb).elim
      (fun hb => (exists_triangle_eq (j := ⟨_, W.isClosedEmbedding₀.continuous⟩) h₀ e₀ t hb).elim
        ht₀)
      fun hb => (exists_triangle_eq (j := ⟨_, W.isClosedEmbedding₁.continuous⟩) h₁ e₁ t hb).elim ht₁
  have hu : ∀ z : (ZMod 2)ˣ, (z : ZMod 2) = 1 := by decide
  rw [TuraevViroSanity.stateSum_eq (FurtherTheory.isSemisimpleSpherical_of_isGFusion hγ)
    fun Y hY => FurtherTheory.existsUnique_iso_neutral hS hY]
  refine (Lines.relativeStateSum_apply f _ _ e₀ e₁ hι hbal a c).trans
    (Eq.trans ?_ (Lines.relativeStateSum_apply f _ _ e₀ e₁ hι hbal b c).symm)
  rw [hu, hu, hu, extensions_eq_of_gauge f h₁.injective hι h]

/-- **Gauge invariance.**  The functions in the space of a surface for these lines take the same
value on colourings that differ by a gauge transformation. -/
theorem eq_of_mem_stateSpace {v} (hv : v ∈ stateSpace (fun _ : G => Lines.family (ZMod 2) f) φ M T δ)
    {a b : SurfaceColouring (Lines.family (ZMod 2) f) T}
    (h : gaugeClasses (ZMod 2) f T.complex.toPreAbstractSimplicialComplex a b) :
    v (colouringEquiv _ T _ a) = v (colouringEquiv _ T _ b) := by
  have hU : stateSpace (fun _ : G => Lines.family (ZMod 2) f) φ M T δ ≤
      LinearMap.eqLocus (LinearMap.proj (colouringEquiv _ T _ a))
        (LinearMap.proj (colouringEquiv _ T _ b)) := by
    refine iSup_le fun W => iSup_le fun Cy => iSup_le fun F => iSup_le fun ε => iSup_le fun _ =>
      iSup_le fun _ => iSup_le fun _ => ?_
    rintro _ ⟨w, rfl⟩
    exact Finset.sum_congr rfl fun c _ => congrArg (· * w c) (cylinderSum_eq_of_gauge f F ε h c)
  exact hU hv

/-- A triangulation of an infinite space has an edge. -/
theorem nonempty_ordEdge {Y : Type} [TopologicalSpace Y] [Infinite Y] (T : TriangulationB Y) :
    Nonempty T.complex.toPreAbstractSimplicialComplex.OrdEdge := by
  by_contra h
  have hs : ∀ s ∈ T.faces, (AbstractSimplicialComplex.closedFace s).Subsingleton := by
    intro s hs
    obtain ⟨i, hi⟩ := T.nonempty_of_mem s hs
    have h1 : ∀ i ∈ s, ∀ j ∈ s, i ≤ j := fun i hi j hj => le_of_not_gt fun hij =>
      h ⟨⟨(j, i), hij, T.down_closed s hs _ (by simp [Finset.insert_subset_iff, hi, hj]) (by simp)⟩⟩
    have h2 : ∀ r ∈ AbstractSimplicialComplex.closedFace s, r = Pi.single i (1 : ℝ) := by
      intro r hr
      have h3 : ∀ j, j ≠ i → r j = 0 := fun j hj => hr.2 j fun hjs =>
        hj (le_antisymm (h1 j hjs i hi) (h1 i hi j hjs))
      ext j
      by_cases hj : j = i
      · subst hj
        rw [Pi.single_eq_same, ← hr.1.2, Fintype.sum_eq_single j h3]
      · rw [h3 j hj, Pi.single_eq_of_ne hj]
    exact fun p hp q hq => (h2 p hp).trans (h2 q hq).symm
  have : Finite (⋃ s ∈ T.faces, AbstractSimplicialComplex.closedFace s : Set _) :=
    ((Set.toFinite T.faces).biUnion fun s hs' => (hs s hs').finite).to_subtype
  have : Finite Y := .of_equiv _ T.toHomeomorph.toEquiv
  exact not_finite Y

/-- **The space is not that of all functions** on the colourings, on any surface that is not
empty. -/
theorem stateSpace_ne_top [Nontrivial A] [Nonempty M.M] :
    stateSpace (fun _ : G => Lines.family (ZMod 2) f) φ M T δ ≠ ⊤ := fun h => by
  classical
  obtain ⟨p⟩ := ‹Nonempty M.M›
  let κ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  have : Infinite M.M := Set.infinite_univ_iff.1 <| ((infinite_of_mem_nhds _
    (κ.open_target.mem_nhds (mem_chart_target _ p))).image κ.symm.injOn).mono (Set.subset_univ _)
  obtain ⟨e⟩ := nonempty_ordEdge T
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  let a := Lines.trivialColouring (k := ZMod 2) (K := T.complex.toPreAbstractSimplicialComplex) f
  let b := Lines.gauge f (Pi.mulSingle e.1.2 g) a
  have hab : a ≠ b := fun hab => hg <| by
    simpa [eq_comm, b, a, Lines.deg_gauge, Lines.trivialColouring, Lines.deg, e.2.1.ne,
      Pi.mulSingle_apply] using congrArg (fun c => Lines.deg f c e) hab
  have := eq_of_mem_stateSpace f (φ := φ) (δ := δ) (v := Pi.single (colouringEquiv _ T _ a) 1)
    (h ▸ Submodule.mem_top) ⟨_, rfl⟩ (a := a) (b := b)
  rw [Pi.single_eq_same, Pi.single_eq_of_ne fun h => hab ((Equiv.injective _ h).symm)] at this
  exact one_ne_zero this

end Gauge

end DefectTQFT.StateSumTheorySanity

namespace Supplements.StateSumTheory

universe u w w' v' v₁ u₁

open CategoryTheory MonoidalCategory TensorCat HQFT DefectTQFT DefectTQFT.StateSumTheorySanity
open scoped Manifold

section Closed

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {n : G → ℕ} {S : ∀ a, Fin (n a) → {Y : C // IsSimpleObject k Y}} {H : HQFT.{u} X x 2 k}

/-- **The closed manifolds.**  The value of a state sum theory is the state sum invariant
`HQFT.IsGradedStateSum` of the manifold with its own orientation, for which a tetrahedron gives a
vector in the spaces of its faces, oriented as its boundary. -/
theorem closed_value_eq_of_isGradedStateSum (h : IsStateSumTheory S γ φ H)
    (W : XCobordism.{u} X x 2) (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M)
    {T₀ : TriangulationB W.xBase₀.M} {T₁ : TriangulationB W.xBase₁.M}
    (F : CobordismTriangulation W T₀ T₁) (hF : F.T.IsOfClass (𝓡∂ 3) 1)
    (hK : F.T.complex.toPreAbstractSimplicialComplex.IsSingularManifold)
    (o : F.T.Orientation 3) (ho : o.sign = F.sign) {z : k}
    (hz : IsGradedStateSum k γ φ W.orientation.toOrientation W.charMap z) :
    H.unitIso _ h₁ (H.τ W ((H.unitIso _ h₀).symm 1)) = z := by
  have := h.1.1
  let δ : ∀ v, Path (W.charMap (F.T.vertex v)) x := fun _ => PathConnectedSpace.somePath _ _
  obtain ⟨g', hg, hα⟩ := (TuraevViroSanity.exists_edgeLabel_eq_iff F.T φ W.charMap _).1 ⟨δ, rfl⟩
  refine (hz _).1 ⟨F.T, o, g', _, n, fun a i => S a i, h.2.2.2.1, h.2.1, h.2.2.1, hK, ?_, hg, hα, ?_⟩
  · rw [← o.signedChain_sign, ho]
    exact F.isFundamentalCycle
  · rw [isStateSumTheory_closed_value S h W h₀ h₁ F hF δ]
    exact TuraevViroSanity.closedStateSum_eq h.2.1 h.2.2.2.1 h₀ h₁ F o ho hK _ δ

/-- **Turaev and Virelizier's numbers.**  A closed manifold with the opposite orientation has as
value the state sum in which the tetrahedra that are positive in the manifold are the positive ones
of the model. -/
theorem closed_value_opposite (h : IsStateSumTheory S γ φ H) (W : XCobordism.{u} X x 2)
    (h₀ : IsEmpty W.xBase₀.M) (h₁ : IsEmpty W.xBase₁.M) {T₀ : TriangulationB W.xBase₀.M}
    {T₁ : TriangulationB W.xBase₁.M} (F : CobordismTriangulation W T₀ T₁)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x) (α₀ α₁) (c₁ c₀) :
    H.unitIso (opposite W).xBase₁ h₁
        (H.τ (opposite W) ((H.unitIso (opposite W).xBase₀ h₀).symm 1)) =
      positiveStateSum S φ F ε α₀ α₁ c₁ c₀ :=
  value_opposite h h₀ h₁ F hF ε α₀ α₁ c₁ c₀

/-- **Turaev and Virelizier's theory.**  With their orientation of the tetrahedra the state sum of
a cobordism `W` is the map of `-W`, for the same spaces of colourings. -/
theorem exists_opposite (h : IsStateSumTheory S γ φ H) :
    ∃ e : ∀ (M : XManifold.{u} X x 2) (T : TriangulationB M.M), T.IsOfClass (𝓡 2) 1 →
        ∀ δ : ∀ v, Path (M.charMap (T.vertex v)) x, H.space M ≃ₗ[k] stateSpace S φ M T δ,
      ∀ (W : XCobordism.{u} X x 2) (T₀ : TriangulationB W.xBase₀.M)
        (T₁ : TriangulationB W.xBase₁.M) (h₀ : T₀.IsOfClass (𝓡 2) 1) (h₁ : T₁.IsOfClass (𝓡 2) 1)
        (δ₀ : ∀ v, Path (W.xBase₀.charMap (T₀.vertex v)) x)
        (δ₁ : ∀ v, Path (W.xBase₁.charMap (T₁.vertex v)) x)
        (F : CobordismTriangulation W T₀ T₁) (ε : ∀ v, Path (W.charMap (F.T.vertex v)) x),
        F.T.IsOfClass (𝓡∂ 3) 1 → PathsExtend F.ι₀ δ₀ ε → PathsExtend F.ι₁ δ₁ ε →
        ∀ y : H.space (opposite W).xBase₀,
          (e (opposite W).xBase₁ T₁ h₁ δ₁ (H.τ (opposite W) y)).1 =
            (positiveStateSum S φ F ε _ _).mulVec (e (opposite W).xBase₀ T₀ h₀ δ₀ y).1 := by
  obtain ⟨-, -, -, -, e, -, -, -, he⟩ := h
  exact ⟨e, fun W T₀ T₁ h₀ h₁ δ₀ δ₁ F ε hF hδ₀ hδ₁ y =>
    τ_opposite e he h₀ h₁ δ₀ δ₁ F ε hF hδ₀ hδ₁ y⟩

end Closed

section Lens

open FurtherTheory FurtherTheory.GradedLines

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G] [Subsingleton G]
  {φ : FundamentalGroup.Concat X x ≃* G} {n : ℕ} (f : Fin n ≃ Multiplicative (ZMod 4))

/-- **The orientation.**  For the lines of the cyclic group of order four, twisted by a cocycle, as
a category over a trivial group, every triangulation of the lens space `L(4, 1)` has the state sum
`(1 + i) / 2`; with the opposite orientation it would be the conjugate number. -/
theorem gradedStateSum_lens (F : CobordismTriangulation (LensFourOne.xCobordism x)
      SphereCobordism.emptyTriangulation SphereCobordism.emptyTriangulation)
    (hF : F.T.IsOfClass (𝓡∂ 3) 1) (ε) (α₀ α₁) (c₁ c₀) :
    F.gradedStateSum (n := fun _ => n)
        (fun _ => family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f) φ ε α₀ α₁ c₁ c₀ =
      (1 + Complex.I) / 2 := by
  let S : G → Fin n → {Y : VecG ℂ (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) //
    IsSimpleObject ℂ Y} := fun _ => family _ f
  have hS a := VecG.isRepresentativeSimples_fibre (k := ℂ)
    (ω := invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) (1 : Multiplicative (ZMod 4) →* G)
    (fun a => ⟨1, Subsingleton.elim _ _⟩) a
    ((Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim _ _).trans f.symm)
  obtain ⟨c₁, rfl⟩ := (colouringEquiv (n := fun _ => n) S _ _).surjective c₁
  obtain ⟨c₀, rfl⟩ := (colouringEquiv (n := fun _ => n) S _ _).surjective c₀
  exact (gradedStateSum_eq_stateSum (n := fun _ => n) S (VecG.isGFusion_gradingOfHom
    (1 : Multiplicative (ZMod 4) →* G) fun a => ⟨1, Subsingleton.elim _ _⟩) hS φ F ε α₀ α₁
    c₁ c₀).trans (TuraevViroSanity.stateSum_lens x f F hF c₁ c₀)

/-- So every state sum theory of these lines gives the lens space this value. -/
theorem isStateSumTheory_lens
    {γ : Grading G (VecG ℂ (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle))}
    {H : HQFT.{0} X x 2 ℂ}
    (h : IsStateSumTheory (n := fun _ => n)
      (fun _ => family (invertedCocycle _ LensFourOne.isMulCocycle₃_cocycle) f) γ φ H)
    (h₀ : IsEmpty (LensFourOne.xCobordism x).xBase₀.M)
    (h₁ : IsEmpty (LensFourOne.xCobordism x).xBase₁.M) :
    H.unitIso _ h₁ (H.τ (LensFourOne.xCobordism x) ((H.unitIso _ h₀).symm 1)) =
      (1 + Complex.I) / 2 :=
  TuraevViroSanity.isTuraevViroTheory_lens x f (isTuraevViroTheory_of_isStateSumTheory h) h₀ h₁

end Lens

end Supplements.StateSumTheory

end
