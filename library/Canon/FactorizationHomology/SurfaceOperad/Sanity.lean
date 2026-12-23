import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.Analysis.MulAbs
import Canon.Lemmas.FactorizationHomology.FramedTranslation
import Canon.Lemmas.FactorizationHomology.LinearLoop
import Canon.Lemmas.FactorizationHomology.OrthantBoundary
import Canon.Lemmas.FactorizationHomology.PlaneJacobian
import Canon.Lemmas.FactorizationHomology.PlaneProduct
import Canon.Lemmas.FactorizationHomology.SurfaceEmbedding
import Canon.Lemmas.FactorizationHomology.SurfaceUnion
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.DiscreteLeftFibration
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.OperadicNerveDiscrete
import Canon.Lemmas.InfinityCat.OperadicNerveInvariant
import Canon.Lemmas.InfinityCat.OperadicNervePair

/-!
# Tests for the ∞-category of framed or oriented surfaces

## The operad of disjoint embeddings

* the morphisms from `n` copies of an object to an object, over the map `⟨n⟩ → ⟨1⟩`, are the
  `n`-tuples of morphisms with injective underlying maps and pairwise disjoint images
  (`OperadicNerve.Fam.isHom_copies_iff`); for `n = 1` these are the morphisms with injective
  underlying map (`OperadicNerve.Fam.isHom_single_iff`);
* non-example: the two identities of an object with a point do not make a morphism from two
  copies of it to it (`OperadicNerve.Fam.not_isHom_fold`);
* every family of members may be discarded (`OperadicNerve.Fam.isHom_discard`), and the empty
  family is a zero object (`OperadicNerve.Fam.isZero_empty`);
* the vertices of the operadic nerve are the finite families (`OperadicNerve.vertex_bijective`),
  its edges the morphisms of families (`OperadicNerve.exists_edge`,
  `OperadicNerve.edge_eq_edge_iff`), and two morphisms of families are the faces of a 2-simplex
  with a degenerate third face exactly when a path joins them in the space of morphisms
  (`OperadicNerve.exists_two_simplex_iff_joined`).

## Surfaces

* morphisms of surfaces are smooth injective open maps which preserve the boundary
  (`Surface.contMDiff_toContinuousMap`, `Surface.injective_toContinuousMap`,
  `Surface.isOpenEmbedding_toContinuousMap`, `Surface.isBoundaryPoint_toContinuousMap_iff`); so
  there is no morphism from the half-plane to the plane (`Surface.isEmpty_hom_halfPlane_plane`);
* the inclusions of open subsets are morphisms, and those of a family of open subsets of a
  surface make a morphism of families to the surface exactly when the open subsets are pairwise
  disjoint (`Surface.isHom_ofRestrict_iff`);
* the spaces of oriented embeddings carry the compact-open topology
  (`Surface.isInducing_toContinuousMap`); the underlying map and the length of a framed
  embedding depend continuously on it; the differential of a strict framed embedding carries
  the framing to the framing (`Surface.mfderiv_framing_of_isStrict`).

## The simplicial set

* `Mfld2Op.pt` is injective, the vertex of a surface stands for the one-member family
  (`Mfld2Op.family_pt`) and lies over `⟨1⟩`; the structure map sends a family of `k` surfaces
  to `⟨k⟩` and the edge of a morphism of families to its map of pointed sets;
* `Mfld2Op.ofNerve` sends a family to its vertex, a morphism of families to its edge, and a
  chain of two morphisms to the 2-simplex with these two edges, the edge of the composite as
  third face and the constant homotopy at the composite (`Mfld2Op.δ_ofNerve_app_two`,
  `Mfld2Op.twoCell_ofNerve_app_two`), and in every dimension all coherences of the simplex of a
  chain are constant (`Mfld2Op.map_app_ofNerve_app`); it is
  injective on simplices; it sends the embedding `(x, y) ↦ (exp x, y)` of the plane to an edge
  from the plane to the plane other than the image of the identity
  (`Mfld2Op.ofNerve_app_one_planeProd_exp`); it is not onto the 2-simplices, since an isotopy
  between two different embeddings is a 2-simplex (`Mfld2Op.not_surjective_ofNerve_app_two`):
  the ∞-category of surfaces is not the nerve of the category of families; nor is the
  ∞-category of framed surfaces, by the path of the translations of the framed plane
  (`Mfld2Op.not_surjective_ofNerve_app_two_framed`);
* the discrete case: a simplex between whose vertices the spaces of morphisms are discrete
  comes from the nerve (`Mfld2Op.exists_ofNerve_app_eq_of_discreteTopology`), for instance a
  simplex whose vertices are families of empty surfaces
  (`Mfld2Op.exists_ofNerve_app_eq_of_isEmpty`);
* the edges between two surfaces over the map `⟨1⟩ → ⟨1⟩` that keeps the point are the framed
  or oriented embeddings (`Mfld2Op.exists_edge_of_hom`, `Mfld2Op.exists_hom_of_edge`); there
  is none from the half-plane to the plane, and the map `(x, y) ↦ (x + x |x|, y)` of the plane,
  which is not smooth, is none (`Mfld2Op.not_exists_edge_add_mul_abs`);
* the framing or orientation matters: an edge from the plane to itself is an embedding whose
  differential has positive determinant everywhere (`Mfld2Op.exists_hom_det_pos_of_edge`), so
  the reflection `(x, y) ↦ (x, -y)` is not an edge, framed or oriented
  (`Mfld2Op.not_exists_edge_reflection`); the framed edges carry the homotopies of framings:
  every loop of invertible linear maps is the homotopy of an edge over the identity map
  (`Mfld2Op.exists_edge_homotopy_eq`), and different homotopies give different edges
  (`Mfld2Op.exists_edge_ne_of_toContinuousMap_eq`);
* the inclusions of two open subsets of a surface are the components of an edge over the map
  `⟨2⟩ → ⟨1⟩` exactly when the open subsets are disjoint
  (`Mfld2Op.exists_edge_ofRestrict_iff`).

## The symmetric monoidal structure

* the structure map is a symmetric monoidal ∞-category (`Mfld2Op.isSymmetricMonoidal`);
* the unit is the empty surface: the edge from the empty family to an empty surface lies over
  the map `⟨0⟩ → ⟨1⟩` and is coCartesian (`Mfld2Op.isCoCartesianEdge_edge_ofEmpty`);
* the tensor product is the disjoint union: two surfaces `A` and `B` embed in a surface `S`
  with disjoint images that cover `S` such that the edge of the two embeddings, from the
  family `(A, B)` to `S` over the map `⟨2⟩ → ⟨1⟩`, is coCartesian
  (`Mfld2Op.exists_isCoCartesianEdge_edge_ofPair`).
-/

namespace InfinityCat

namespace OperadicNerve

universe u

open CategoryTheory Simplicial Opposite Set

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- Example. Discarding every member of a family is a morphism to any family. -/
theorem isHom_discard (X Y : Fam U hC) :
    IsHom fun i : Fin X.1 => (Sum.inl PUnit.unit : Component X Y i) :=
  ⟨fun _ _ _ h => (nomatch h), fun _ _ _ _ _ _ h => (nomatch h)⟩

/-- The morphisms from `n` copies of an object `X` to an object `Y` that send every copy into
`Y` are the `n`-tuples of morphisms `X ⟶ Y` with injective underlying maps and pairwise
disjoint images: the operations with `n` inputs of the operad of disjoint embeddings. -/
theorem isHom_copies_iff {n : ℕ} {X Y : C} (f : Fin n → (X ⟶ Y)) :
    IsHom (U := U) (hC := hC) (X := ⟨n, fun _ => X⟩) (Y := ⟨1, fun _ => Y⟩)
        (fun i => Sum.inr ⟨0, f i⟩) ↔
      (∀ i, Function.Injective (U.map (f i))) ∧
        Pairwise (Function.onFun Disjoint fun i => range (U.map (f i))) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun i => h₁ i 0 (f i) rfl, fun i i' hii' => h₂ i i' 0 (f i) (f i') hii' rfl rfl⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i j g h => ?_, fun i i' j g g' hii' h h' => ?_⟩
    · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hg
      exact h₁ i
    · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
      obtain rfl := eq_of_heq hg
      obtain ⟨-, hg'⟩ := Sigma.mk.inj (Sum.inr.inj h')
      obtain rfl := eq_of_heq hg'
      exact h₂ hii'

/-- The morphisms between one-member families that keep the member are the morphisms with
injective underlying map. -/
theorem isHom_single_iff {X Y : C} (f : X ⟶ Y) :
    IsHom (U := U) (hC := hC) (X := ⟨1, fun _ => X⟩) (Y := ⟨1, fun _ => Y⟩)
        (fun _ => Sum.inr ⟨0, f⟩) ↔
      Function.Injective (U.map f) := by
  rw [isHom_copies_iff (n := 1) fun _ => f]
  exact ⟨fun h => h.1 0, fun h => ⟨fun _ => h, fun i i' hii' =>
    absurd (Subsingleton.elim i i') hii'⟩⟩

/-- Non-example. The two identities of an object with a point are not a morphism from two
copies of the object to the object: their images are not disjoint. -/
theorem not_isHom_fold (X : C) (x : U.obj X) :
    ¬ IsHom (U := U) (hC := hC) (X := ⟨2, fun _ => X⟩) (Y := ⟨1, fun _ => X⟩)
        (fun _ => Sum.inr ⟨0, 𝟙 X⟩) := fun h =>
  (h.2 0 1 0 (𝟙 X) (𝟙 X) (by decide : (0 : Fin 2) ≠ 1) rfl rfl).le_bot
    (⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩ : U.map (𝟙 X) x ∈ range (U.map (𝟙 X)) ∩ range (U.map (𝟙 X)))

/-- The empty family is a zero object: there is exactly one morphism from it to any family,
and exactly one morphism to it from any family, the one that discards every member. -/
theorem isZero_empty : Limits.IsZero (C := Fam U hC) ⟨0, Fin.elim0⟩ where
  unique_to Y := ⟨⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩, fun F =>
    Subtype.ext (funext fun i => i.elim0)⟩⟩
  unique_from X := ⟨⟨⟨⟨fun _ => Sum.inl PUnit.unit, isHom_discard X _⟩⟩, fun F =>
    Subtype.ext (funext fun i => by
      rcases h : F.1 i with c | ⟨j, f⟩
      · rfl
      · exact j.elim0)⟩⟩

/-- Value. On a member that both morphisms keep, the composite of two morphisms of families
is the composite of the two morphisms of `C`. -/
theorem comp_apply_inr {X Y Z : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ Z) {i : Fin X.1} {j : Fin Y.1}
    {m : Fin Z.1} {f : X.2 i ⟶ Y.2 j} {g : Y.2 j ⟶ Z.2 m} (hF : F.1 i = Sum.inr ⟨j, f⟩)
    (hG : G.1 j = Sum.inr ⟨m, g⟩) : (F ≫ G).1 i = Sum.inr ⟨m, f ≫ g⟩ :=
  (compComponent_eq_inr_iff _ _ _ _).2 ⟨j, f, g, hF, hG, rfl⟩

/-- Value. The composite of two morphisms of families discards a member that the first one
discards. -/
theorem comp_apply_inl {X Y Z : Fam U hC} (F : X ⟶ Y) (G : Y ⟶ Z) {i : Fin X.1}
    {c : PUnit.{u + 1}} (hF : F.1 i = Sum.inl c) : (F ≫ G).1 i = Sum.inl PUnit.unit := by
  change compComponent (F.1 i) G.1 = _
  rw [hF]
  rfl

end Fam

/-- The vertices of the operadic nerve are the finite families of objects. -/
theorem vertex_bijective :
    Function.Bijective (vertex : Fam U hC → (OperadicNerve U hC) _⦋0⦌) :=
  ⟨vertex_injective, fun S => ⟨family S, vertex_family S⟩⟩

/-- Every edge of the operadic nerve is the edge of a morphism of families. -/
theorem exists_edge (e : (OperadicNerve U hC) _⦋1⦌) :
    ∃ (X Y : Fam U hC) (F : X ⟶ Y), e = edge F :=
  exists_edge_eq e

/-- Different morphisms of families give different edges. -/
theorem edge_eq_edge_iff {X Y : Fam U hC} (F G : X ⟶ Y) : edge F = edge G ↔ F = G :=
  edge_injective.eq_iff

/-- The 2-simplices of the operadic nerve are homotopies: two morphisms of families `f` and
`g` between the same families are the faces of a 2-simplex whose third face is the edge of an
identity exactly when a path joins `f` to `g` in the space of morphisms. -/
theorem exists_two_simplex_iff_joined {X Y : Fam U hC} (f g : X ⟶ Y) :
    (∃ σ : (OperadicNerve U hC) _⦋2⦌, (OperadicNerve U hC).δ 0 σ = edge (𝟙 Y) ∧
        (OperadicNerve U hC).δ 1 σ = edge f ∧ (OperadicNerve U hC).δ 2 σ = edge g) ↔
      Joined f g := by
  refine (CoherentNerve.exists_two_simplex_iff f g).trans ⟨?_, ?_⟩
  · rintro ⟨e, h1, h0⟩
    rw [Fam.homEquiv'_eq] at h1 h0
    exact ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y)) ⟨e, h1, h0⟩)⟩
  · rintro ⟨γ⟩
    exact ⟨Fam.pathEdge γ, Fam.δ_one_pathEdge γ, Fam.δ_zero_pathEdge γ⟩

/-- The operadic nerve is not the nerve of the category of families: as soon as a path joins
two different morphisms of families, the map from the nerve is not onto the 2-simplices, since
the 2-simplex of the path is not the simplex of a chain of two morphisms. -/
theorem not_surjective_ofNerve_app_two_of_joined {X Y : Fam U hC} {f g : X ⟶ Y} (hfg : f ≠ g)
    (h : Joined f g) :
    ¬ Function.Surjective ((CoherentNerve.ofNerve (Fam U hC)).app (op ⦋2⦌)) := by
  intro hs
  obtain ⟨σ, h0, h1, h2⟩ := (exists_two_simplex_iff_joined f g).2 h
  obtain ⟨x, rfl⟩ := hs σ
  have inj := CoherentNerve.ofNerve_app_injective (C := Fam U hC) (op ⦋1⦌)
  have e2 : (nerve (Fam U hC)).δ 2 x = ComposableArrows.mk₁ g :=
    inj ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) 2 x).trans h2)
  have e0 : (nerve (Fam U hC)).δ 0 x = ComposableArrows.mk₁ (𝟙 Y) :=
    inj ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) 0 x).trans h0)
  have e1 : (nerve (Fam U hC)).δ 1 x = ComposableArrows.mk₁ f :=
    inj ((SSet.δ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) 1 x).trans h1)
  have key : g ≫ 𝟙 Y = f := (nerve.nonempty_compStruct_iff g (𝟙 Y) f).1 ⟨⟨x, e2, e0, e1⟩⟩
  exact hfg (key.symm.trans (Category.comp_id g))

end OperadicNerve

end InfinityCat

namespace FactorizationHomology

universe u

open CategoryTheory Simplicial Opposite Set InfinityCat
open scoped Manifold ContDiff NNReal

variable {s : Bool}

namespace Surface

/-! ### Morphisms of surfaces -/

/-- The underlying map of a morphism of surfaces is injective. -/
theorem injective_toContinuousMap {M N : Surface.{u} s} (f : M ⟶ N) :
    Function.Injective (Hom.toContinuousMap f) :=
  Hom.injective f

/-- The underlying map of a morphism of surfaces is an open embedding: a homeomorphism onto an
open subset of the target. -/
theorem isOpenEmbedding_toContinuousMap {M N : Surface.{u} s} (f : M ⟶ N) :
    Topology.IsOpenEmbedding (Hom.toContinuousMap f) :=
  Hom.isOpenEmbedding f

/-- The underlying map of a morphism of surfaces is smooth. -/
theorem contMDiff_toContinuousMap {M N : Surface.{u} s} (f : M ⟶ N) :
    ContMDiff M.corners N.corners ∞ (Hom.toContinuousMap f) :=
  (Hom.isEmbedding f).2.contMDiff

/-- A morphism of surfaces sends boundary points to boundary points and interior points to
interior points. -/
theorem isBoundaryPoint_toContinuousMap_iff {M N : Surface.{u} s} (f : M ⟶ N) (x : M) :
    N.corners.IsBoundaryPoint (Hom.toContinuousMap f x) ↔ M.corners.IsBoundaryPoint x :=
  Hom.isBoundaryPoint_iff f x

/-- Non-example. There is no morphism from the half-plane to the plane: the image of the origin
would be a boundary point of the plane. -/
theorem isEmpty_hom_halfPlane_plane (s : Bool) :
    IsEmpty (disk.{u} s {1} ⟶ plane.{u} s) :=
  ⟨fun f => ModelDisk.not_isBoundaryPoint_orthant_empty _
    ((Hom.isBoundaryPoint_iff f _).2
      (ModelDisk.isBoundaryPoint_orthant_zero (Finset.mem_singleton_self 1)))⟩

/-- Example. The image of the inclusion of an open subset of a surface is this subset. -/
theorem range_toContinuousMap_ofRestrict (M : Surface.{u} s) (W : TopologicalSpace.Opens M) :
    range (Hom.toContinuousMap (M.ofRestrict W)) = W := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (toContinuousMap_ofRestrict M W y).symm ▸ y.2
  · intro hx
    exact ⟨⟨x, hx⟩, toContinuousMap_ofRestrict M W ⟨x, hx⟩⟩

/-- Example and non-example. The inclusions of `n` open subsets of a surface make a morphism
from the family of these open subsets to the surface exactly when the open subsets are
pairwise disjoint: disjoint open subsets embed their disjoint union, and overlapping ones do
not. -/
theorem isHom_ofRestrict_iff (M : Surface.{u} s) {n : ℕ} (W : Fin n → TopologicalSpace.Opens M) :
    OperadicNerve.Fam.IsHom (U := Surface.forget.{u} s) (hC := Surface.continuous_comp.{u} s)
        (X := ⟨n, fun i => M.restrict (W i)⟩) (Y := ⟨1, fun _ => M⟩)
        (fun i => Sum.inr ⟨0, M.ofRestrict (W i)⟩) ↔
      Pairwise (Function.onFun Disjoint fun i => (W i : Set M)) := by
  have hr : ∀ i, range ((Surface.forget.{u} s).map (M.ofRestrict (W i))) = (W i : Set M) :=
    fun i => range_toContinuousMap_ofRestrict M (W i)
  constructor
  · intro h i i' hii'
    have h1 := h.2 i i' 0 (M.ofRestrict (W i)) (M.ofRestrict (W i')) hii' rfl rfl
    rwa [hr, hr] at h1
  · intro h
    refine ⟨fun i j g hg => ?_, fun i i' j g g' hii' hg hg' => ?_⟩
    · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
      obtain rfl := eq_of_heq hg
      exact Hom.injective (M.ofRestrict (W i))
    · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj hg)
      obtain rfl := eq_of_heq hg
      obtain ⟨-, hg'⟩ := Sigma.mk.inj (Sum.inr.inj hg')
      obtain rfl := eq_of_heq hg'
      rw [hr, hr]
      exact h hii'

/-! ### The spaces of morphisms -/

/-- The underlying map of a morphism of surfaces depends continuously on the morphism, for the
compact-open topology on maps. -/
theorem continuous_toContinuousMap (M N : Surface.{u} s) :
    Continuous (Hom.toContinuousMap : (M ⟶ N) → C(M, N)) :=
  match s, M, N with
  | true, M, N => FramedEmbedding.continuous_toContinuousMap M N
  | false, _, _ => continuous_subtype_val

/-- The space of oriented embeddings carries the compact-open topology: its topology is induced
by the map to the space of continuous maps. -/
theorem isInducing_toContinuousMap (M N : Surface.{u} false) :
    Topology.IsInducing (Hom.toContinuousMap : (M ⟶ N) → C(M, N)) :=
  Topology.IsInducing.subtypeVal

/-- The homotopy of framings of a framed embedding depends continuously on it, for the
compact-open topology. -/
theorem continuous_homotopy (M N : Surface.{u} true) :
    Continuous fun f : M ⟶ N => FramedEmbedding.homotopy f :=
  FramedEmbedding.continuous_homotopy M N

/-- Example. A framed embedding is more than its underlying map: every loop `γ` at `1` in the
group of invertible linear maps of the plane is the homotopy, the same at all points, of a
framed embedding whose underlying map is the identity of a framed surface. -/
theorem exists_homotopy_eq (M : Surface.{u} true)
    (γ : C(unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ))
    (h₀ : γ 0 = 1) (h₁ : γ 1 = 1) :
    ∃ f : M ⟶ M, Hom.toContinuousMap f = ContinuousMap.id M ∧
      ∀ (p : M) (t : unitInterval), FramedEmbedding.homotopy f (p, t) = γ t :=
  ⟨⟨(ContinuousMap.id M, γ.comp ⟨Prod.snd, continuous_snd⟩), isEmbedding_id M,
    fun p v => (congrArg (fun A : (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ =>
      A.1 v) h₀).trans (FramedEmbedding.id_homotopy_zero M p v), fun _ => h₁⟩, rfl,
    fun _ _ => rfl⟩

/-- The identity of a framed surface is the identity map with the constant homotopy, and the
homotopy of a composite of framed embeddings is the product of the homotopy of the second,
transported along the first, and of the homotopy of the first. -/
theorem homotopy_comp {M N P : Surface.{u} true} (f : M ⟶ N) (g : N ⟶ P) (p : M)
    (t : unitInterval) :
    FramedEmbedding.homotopy (f ≫ g) (p, t) =
      FramedEmbedding.homotopy g (Hom.toContinuousMap f p, t) * FramedEmbedding.homotopy f (p, t) :=
  rfl

/-- The differential of a strict morphism of framed surfaces carries the framing of the source
to the framing of the target. -/
theorem mfderiv_framing_of_isStrict {M N : Surface.{u} true} (f : M ⟶ N) (h : Hom.IsStrict f)
    (p : M) (v : EuclideanSpace ℝ (Fin 2)) :
    mfderiv M.corners N.corners (Hom.toContinuousMap f) p (M.framing p v) =
      N.framing (Hom.toContinuousMap f p) v := by
  have h0 : FramedEmbedding.homotopy f (p, 0) = 1 := h (p, 0)
  have h1 := FramedEmbedding.homotopy_zero f p v
  rw [h0] at h1
  exact ((LinearEquiv.eq_symm_apply _).1 h1).symm

end Surface

namespace Mfld2Op

/-! ### The simplicial set of surfaces -/

/-- Value. The vertex of a surface stands for the family whose one member is the surface. -/
theorem family_pt (M : Surface.{u} s) : OperadicNerve.family (pt M) = ⟨1, fun _ => M⟩ :=
  rfl

/-- Different surfaces are different objects. -/
theorem pt_injective : Function.Injective (pt : Surface.{u} s → (Mfld2Op.{u} s).1 _⦋0⦌) :=
  fun M N h => congr_fun (eq_of_heq (Sigma.mk.inj
    (congrArg OperadicNerve.family h : (⟨1, fun _ => M⟩ : Σ k : ℕ, (Fin k → Surface.{u} s)) =
      ⟨1, fun _ => N⟩)).2) (0 : Fin 1)

/-- The vertex of a surface lies over the pointed set `⟨1⟩`. -/
theorem proj_app_pt (M : Surface.{u} s) : (Mfld2Op.{u} s).2.app _ (pt M) = NFin.pt 1 :=
  proj_pt M

/-- Value. The structure map sends the vertex of a family of `k` surfaces to the pointed set
`⟨k⟩`. -/
theorem proj_app_vertex
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) :
    (Mfld2Op.{u} s).2.app _ (OperadicNerve.vertex X) = NFin.pt X.1 :=
  OperadicNerve.proj_app_vertex X

/-- Value. The structure map sends the edge of a morphism of families of surfaces to its map of
pointed finite sets, which sends the index of a member that is discarded to the base point and
the index of a member that is embedded to the index of its target. -/
theorem proj_app_edge
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) :
    (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1)
        (OperadicNerve.Fam.Hom.index F) :=
  OperadicNerve.proj_app_edge F

/-- Value. The map from the nerve sends a family of surfaces to its vertex. -/
theorem ofNerve_app_zero
    (X : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) :
    (ofNerve s).app (op ⦋0⦌) (nerveEquiv.symm X) = OperadicNerve.vertex X :=
  rfl

/-- Value. The map from the nerve sends a morphism of families of surfaces to its edge. -/
theorem ofNerve_app_one
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) :
    (ofNerve s).app (op ⦋1⦌) (ComposableArrows.mk₁ F) = OperadicNerve.edge F :=
  rfl

/-- Value. The map from the nerve sends a chain of two morphisms of families of surfaces to a
2-simplex whose faces are the edges of the second morphism, of the composite and of the first
morphism. -/
theorem δ_ofNerve_app_two
    {X Y Z : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    (Mfld2Op.{u} s).1.δ 0 ((ofNerve s).app (op ⦋2⦌) (ComposableArrows.mk₂ F G)) =
        OperadicNerve.edge G ∧
      (Mfld2Op.{u} s).1.δ 1 ((ofNerve s).app (op ⦋2⦌) (ComposableArrows.mk₂ F G)) =
        OperadicNerve.edge (F ≫ G) ∧
      (Mfld2Op.{u} s).1.δ 2 ((ofNerve s).app (op ⦋2⦌) (ComposableArrows.mk₂ F G)) =
        OperadicNerve.edge F :=
  ⟨(SSet.δ_naturality_apply (ofNerve s) 0 _).symm.trans
      (congrArg ((ofNerve s).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq F G)),
    (SSet.δ_naturality_apply (ofNerve s) 1 _).symm.trans
      (congrArg ((ofNerve s).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq F G)),
    (SSet.δ_naturality_apply (ofNerve s) 2 _).symm.trans
      (congrArg ((ofNerve s).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq F G))⟩

/-- Value. The homotopy of the 2-simplex of a chain of two morphisms of families of surfaces,
an edge of the simplicial set of morphisms from the first family to the last, is constant:
it is the degenerate edge at the composite. -/
theorem twoCell_ofNerve_app_two
    {X Y Z : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (F : X ⟶ Y) (G : Y ⟶ Z) :
    CoherentNerve.twoCell ((ofNerve s).app (op ⦋2⦌) (ComposableArrows.mk₂ F G)) =
      (SimplicialCategory.sHom X Z).σ 0 (SimplicialCategory.homEquiv' X Z (F ≫ G)) := by
  have h : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ (n := 0) 0 :=
    Subsingleton.elim _ _
  change (SimplicialCategory.sHom X Z).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
    (SimplicialCategory.homEquiv' X Z (F ≫ G)) = _
  rw [h]
  rfl

/-- Value. In every dimension the simplex of a chain of composable morphisms of families of
surfaces has no higher coherence of its own: every simplex of the space of paths from the
vertex `i` to the vertex `j` of the thickened simplex, whatever intermediate vertices it passes
through, goes to the degenerate simplex at the composite of the morphisms from `i` to `j`. -/
theorem map_app_ofNerve_app {n : ℕ}
    (x : ComposableArrows
      (OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)) n)
    {i j : SimplicialThickening (ULift.{u} (Fin (n + 1)))} (h : i.as.down ≤ j.as.down)
    (d : SimplexCategoryᵒᵖ) (σ : (i ⟶[SSet] j).obj d) :
    (((ofNerve s).app (op ⦋n⦌) x).map i j).app d σ =
      (SimplicialCategory.sHom (x.obj i.as.down) (x.obj j.as.down)).map
        (d.unop.const ⦋0⦌ 0).op
        (SimplicialCategory.homEquiv' (x.obj i.as.down) (x.obj j.as.down)
          (x.map (homOfLE h))) :=
  CoherentNerve.constMap_app _ i j h d σ

/-- Different chains of composable morphisms of families of surfaces give different
simplices. -/
theorem ofNerve_app_injective (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((ofNerve.{u} s).app d) :=
  CoherentNerve.ofNerve_app_injective _ d

/-- Example. The embedding `(x, y) ↦ (exp x, y)` of the oriented plane in itself is a morphism
of one-member families, and the map from the nerve sends it to an edge from the plane to the
plane which is not the image of the identity of the plane. -/
theorem ofNerve_app_one_planeProd_exp :
    ∃ F : OperadicNerve.Fam.singleObj (Surface.forget.{u} false)
        (Surface.continuous_comp.{u} false) (Surface.plane false) ⟶
          OperadicNerve.Fam.singleObj _ _ (Surface.plane false),
      F.1 0 = Sum.inr ⟨0, Surface.planeProd IncreasingMap.exp IncreasingMap.id⟩ ∧
        (Mfld2Op.{u} false).1.δ 1 ((ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) =
          pt (Surface.plane false) ∧
        (Mfld2Op.{u} false).1.δ 0 ((ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ F)) =
          pt (Surface.plane false) ∧
        (ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁ F) ≠
          (ofNerve false).app (op ⦋1⦌) (ComposableArrows.mk₁
            (𝟙 (OperadicNerve.Fam.singleObj _ _ (Surface.plane false)))) := by
  refine ⟨Disk2Op.prodHom.{u} (m := 1) (n := 1) id (fun _ => IncreasingMap.exp)
      (fun _ => IncreasingMap.id) fun i i' hii' => absurd (Subsingleton.elim i i') hii'.ne,
    rfl, OperadicNerve.δ_one_edge _, OperadicNerve.δ_zero_edge _, fun h => ?_⟩
  have h' := mk₁_injective (ofNerve_app_injective.{u} (s := false) _ h)
  rw [← Disk2Op.prodHom_id.{u} (n := 1) fun i i' hii' => absurd (Subsingleton.elim i i') hii'.ne]
    at h'
  have h0 : (Sum.inr ⟨(0 : Fin 1), Surface.planeProd.{u} IncreasingMap.exp IncreasingMap.id⟩ :
      OperadicNerve.Fam.Component (Disk2Op.planes.{u} 1) (Disk2Op.planes.{u} 1) 0) =
        Sum.inr ⟨0, Surface.planeProd IncreasingMap.id IncreasingMap.id⟩ :=
    congrArg (fun F => F.1 (0 : Fin 1)) h'
  have h1 : Surface.planeProd.{u} IncreasingMap.exp IncreasingMap.id =
      Surface.planeProd IncreasingMap.id IncreasingMap.id :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj h0)).2
  let x₀ : Surface.plane.{u} false := ModelDisk.ofPlane 0
  have h2 : ModelDisk.toPlane ((Surface.forget false).map
      (Surface.planeProd.{u} IncreasingMap.exp IncreasingMap.id) x₀) =
        ModelDisk.toPlane ((Surface.forget false).map
          (Surface.planeProd.{u} IncreasingMap.id IncreasingMap.id) x₀) := by
    rw [h1]
  have h3 : Real.exp 0 = (0 : ℝ) := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
  exact absurd h3 (by rw [Real.exp_zero]; exact one_ne_zero)

/-- The ∞-category of oriented surfaces is not the nerve of the category of families of
surfaces: the map from the nerve is not onto the 2-simplices.  The straight isotopy from the
identity of the plane to the embedding `(x, y) ↦ (exp x, y)` is a 2-simplex that is not the
simplex of a chain of two morphisms. -/
theorem not_surjective_ofNerve_app_two :
    ¬ Function.Surjective ((ofNerve.{u} false).app (op ⦋2⦌)) := by
  refine OperadicNerve.not_surjective_ofNerve_app_two_of_joined (fun h => ?_)
    ⟨Disk2Op.prodPath.{u} (m := 1) (n := 1) id (fun _ => IncreasingMap.id)
      (fun _ => IncreasingMap.id) (fun _ => IncreasingMap.exp) (fun _ => IncreasingMap.id)
      fun _ i i' hii' => absurd (Subsingleton.elim i i') hii'.ne⟩
  have h0 : (Sum.inr ⟨(0 : Fin 1), Surface.planeProd.{u} IncreasingMap.id IncreasingMap.id⟩ :
      OperadicNerve.Fam.Component (Disk2Op.planes.{u} 1) (Disk2Op.planes.{u} 1) 0) =
        Sum.inr ⟨0, Surface.planeProd IncreasingMap.exp IncreasingMap.id⟩ :=
    congrArg (fun F => F.1 (0 : Fin 1)) h
  have h1 : Surface.planeProd.{u} IncreasingMap.id IncreasingMap.id =
      Surface.planeProd IncreasingMap.exp IncreasingMap.id :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj h0)).2
  let x₀ : Surface.plane.{u} false := ModelDisk.ofPlane 0
  have h2 : ModelDisk.toPlane ((Surface.forget false).map
      (Surface.planeProd.{u} IncreasingMap.id IncreasingMap.id) x₀) =
        ModelDisk.toPlane ((Surface.forget false).map
          (Surface.planeProd.{u} IncreasingMap.exp IncreasingMap.id) x₀) := by
    rw [h1]
  have h3 : (0 : ℝ) = Real.exp 0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h2
  exact absurd h3 (by rw [Real.exp_zero]; exact zero_ne_one)

/-- The ∞-category of framed surfaces is not the nerve of the category of families of framed
surfaces either: the map from the nerve is not onto the 2-simplices.  The translations of the
framed plane by the vectors `(t, 0)`, with the constant homotopy of framings, are a path of
framed embeddings from the identity to the translation by `(1, 0)`, and this path is a
2-simplex that is not the simplex of a chain of two morphisms. -/
theorem not_surjective_ofNerve_app_two_framed :
    ¬ Function.Surjective ((ofNerve.{u} true).app (op ⦋2⦌)) := by
  have hinj : ∀ (c : EuclideanSpace ℝ (Fin 2)) (_ : Fin 1),
      Function.Injective ((Surface.forget true).map (Surface.planeTranslation.{u} c)) :=
    fun c _ => Surface.injective_forget_map_planeTranslation c
  have hdisj : ∀ (c : EuclideanSpace ℝ (Fin 2)) (i i' : Fin 1), i ≠ i' → id i = id i' →
      Disjoint (Set.range ((Surface.forget true).map (Surface.planeTranslation.{u} c)))
        (Set.range ((Surface.forget true).map (Surface.planeTranslation.{u} c))) :=
    fun _ i i' hii' => absurd (Subsingleton.elim i i') hii'
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let F : EuclideanSpace ℝ (Fin 2) →
      (OperadicNerve.Fam.copies (Surface.forget.{u} true) (Surface.continuous_comp.{u} true) 1
        (Surface.plane.{u} true) ⟶ OperadicNerve.Fam.copies (Surface.forget.{u} true)
          (Surface.continuous_comp.{u} true) 1 (Surface.plane.{u} true)) := fun c =>
    OperadicNerve.Fam.Hom.ofCopies id (fun _ => Surface.planeTranslation c) (hinj c) (hdisj c)
  have hF : Continuous F := OperadicNerve.Fam.Hom.continuous_ofCopies id
    (fun c _ => Surface.planeTranslation c) hinj hdisj fun _ => Surface.continuous_planeTranslation
  refine OperadicNerve.not_surjective_ofNerve_app_two_of_joined (f := F 0) (g := F e)
    (fun h => ?_) ⟨⟨⟨fun t => F ((t : ℝ) • e),
      hF.comp (continuous_subtype_val.smul continuous_const)⟩, by simp, by simp⟩⟩
  have h0 : (Sum.inr ⟨(0 : Fin 1), Surface.planeTranslation.{u} 0⟩ :
      OperadicNerve.Fam.Component (OperadicNerve.Fam.copies (Surface.forget.{u} true)
        (Surface.continuous_comp.{u} true) 1 (Surface.plane.{u} true))
        (OperadicNerve.Fam.copies (Surface.forget.{u} true)
          (Surface.continuous_comp.{u} true) 1 (Surface.plane.{u} true)) 0) =
        Sum.inr ⟨0, Surface.planeTranslation e⟩ :=
    congrArg (fun G => G.1 (0 : Fin 1)) h
  have h1 : Surface.planeTranslation.{u} 0 = Surface.planeTranslation e :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj h0)).2
  let x₀ : Surface.plane.{u} true := ModelDisk.ofPlane 0
  have h2 : ModelDisk.toPlane x₀ + 0 = ModelDisk.toPlane x₀ + e :=
    (Surface.toPlane_forget_map_planeTranslation.{u} 0 x₀).symm.trans
      ((congrArg (fun g : Surface.plane.{u} true ⟶ Surface.plane.{u} true =>
        ModelDisk.toPlane ((Surface.forget true).map g x₀)) h1).trans
        (Surface.toPlane_forget_map_planeTranslation.{u} e x₀))
  have h3 : (0 : EuclideanSpace ℝ (Fin 2)) = e := add_left_cancel h2
  have h4 : (0 : ℝ) = 1 := by
    simpa [e] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h3
  exact zero_ne_one h4

/-- Every vertex and every edge of `(Mfld2Op s).1` comes from the nerve: the vertices are the
families of surfaces and the edges are the morphisms of families. -/
theorem exists_ofNerve_app_eq (e : (Mfld2Op.{u} s).1 _⦋1⦌) :
    ∃ x, (ofNerve s).app (op ⦋1⦌) x = e := by
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge e
  exact ⟨ComposableArrows.mk₁ F, rfl⟩

/-- The discrete case. A simplex of `(Mfld2Op s).1`, of any dimension, between whose vertices
the spaces of morphisms of families are discrete comes from the nerve: it is the simplex of a
chain of composable morphisms of families. -/
theorem exists_ofNerve_app_eq_of_discreteTopology (d : SimplexCategoryᵒᵖ)
    (σ : (Mfld2Op.{u} s).1.obj d)
    (h : ∀ i j : Fin (d.unop.len + 1), DiscreteTopology
      (OperadicNerve.family ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ) ⟶
        OperadicNerve.family ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ))) :
    ∃ x, (ofNerve s).app d x = σ :=
  OperadicNerve.exists_ofNerve_app_eq_of_discreteTopology d σ fun i j => h i.as.down j.as.down

/-- Example of the discrete case. A simplex of `(Mfld2Op s).1`, of any dimension, whose
vertices are families of empty surfaces comes from the nerve: between such families the spaces
of morphisms are discrete. -/
theorem exists_ofNerve_app_eq_of_isEmpty (d : SimplexCategoryᵒᵖ) (σ : (Mfld2Op.{u} s).1.obj d)
    (h : ∀ (i : Fin (d.unop.len + 1))
      (k : Fin (OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)).1),
      IsEmpty ((OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)).2 k)) :
    ∃ x, (ofNerve s).app d x = σ := by
  refine exists_ofNerve_app_eq_of_discreteTopology d σ fun i j => ?_
  have hsub : ∀ (k : Fin _) (l : Fin _), DiscreteTopology
      ((OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)).2 k ⟶
      (OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ)).2 l) := fun k l => by
    have := h i k
    obtain ⟨hu⟩ := Surface.nonempty_unique_hom_of_isEmpty
      ((OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop i).op σ)).2 k)
      ((OperadicNerve.family
        ((Mfld2Op s).1.map (SimplexCategory.const ⦋0⦌ d.unop j).op σ)).2 l)
    exact Subsingleton.discreteTopology
  exact inferInstanceAs (DiscreteTopology {F : ∀ k, OperadicNerve.Fam.Component _ _ k //
    OperadicNerve.Fam.IsHom F})

/-- The 2-morphisms of `(Mfld2Op s).1` are the isotopies: two morphisms `f` and `g` between the
same families of surfaces are the faces of a 2-simplex whose third face is the edge of an
identity exactly when a path joins them in the space of morphisms. -/
theorem exists_two_simplex_iff_isotopic
    {X Y : OperadicNerve.Fam (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)}
    (f g : X ⟶ Y) :
    (∃ σ : (Mfld2Op.{u} s).1 _⦋2⦌, (Mfld2Op s).1.δ 0 σ = OperadicNerve.edge (𝟙 Y) ∧
        (Mfld2Op s).1.δ 1 σ = OperadicNerve.edge f ∧ (Mfld2Op s).1.δ 2 σ = OperadicNerve.edge g) ↔
      Joined f g :=
  OperadicNerve.exists_two_simplex_iff_joined f g

/-! ### Surfaces and embeddings as vertices and edges -/

/-- Example. A morphism of surfaces `f : M ⟶ N`, a framed or oriented embedding, is an edge
from `M` to `N` over the map `⟨1⟩ → ⟨1⟩` that keeps the point. -/
theorem exists_edge_of_hom {M N : Surface.{u} s} (f : M ⟶ N) :
    ∃ F : OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) M ⟶
        OperadicNerve.Fam.singleObj _ _ N,
      F.1 0 = Sum.inr ⟨0, f⟩ ∧ (Mfld2Op.{u} s).1.δ 1 (OperadicNerve.edge F) = pt M ∧
        (Mfld2Op.{u} s).1.δ 0 (OperadicNerve.edge F) = pt N ∧
        (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) = (NFin.fold 1).edge :=
  ⟨OperadicNerve.Fam.Hom.ofCopies (m := 1) (n := 1) (fun _ => 0) (fun _ => f)
      (fun _ => Surface.Hom.injective f) (fun i i' hii' _ => absurd (Subsingleton.elim i i') hii'),
    rfl, OperadicNerve.δ_one_edge _, OperadicNerve.δ_zero_edge _,
    (OperadicNerve.proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => rfl))⟩

/-- The edges between two surfaces over the map `⟨1⟩ → ⟨1⟩` that keeps the point are the
morphisms of surfaces: such an edge from `M` to `N` is the edge of a morphism of one-member
families whose component is a framed or oriented embedding `M ⟶ N`. -/
theorem exists_hom_of_edge {M N : Surface.{u} s} (e : (Mfld2Op.{u} s).1 _⦋1⦌)
    (h₁ : (Mfld2Op.{u} s).1.δ 1 e = pt M) (h₀ : (Mfld2Op.{u} s).1.δ 0 e = pt N)
    (hp : (Mfld2Op.{u} s).2.app _ e = (NFin.fold 1).edge) :
    ∃ (f : M ⟶ N) (F : OperadicNerve.Fam.singleObj (Surface.forget.{u} s)
        (Surface.continuous_comp.{u} s) M ⟶ OperadicNerve.Fam.singleObj _ _ N),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧ e = OperadicNerve.edge F := by
  obtain ⟨X, Y, F, rfl⟩ := OperadicNerve.exists_edge_eq e
  obtain rfl : X = OperadicNerve.Fam.singleObj _ _ M :=
    OperadicNerve.vertex_injective ((OperadicNerve.δ_one_edge F).symm.trans h₁)
  obtain rfl : Y = OperadicNerve.Fam.singleObj _ _ N :=
    OperadicNerve.vertex_injective ((OperadicNerve.δ_zero_edge F).symm.trans h₀)
  have hi : OperadicNerve.Fam.Hom.index F = FinPtd.fold 1 :=
    mk₁_injective ((OperadicNerve.proj_app_edge F).symm.trans hp)
  obtain ⟨f, hf⟩ := OperadicNerve.Fam.Hom.exists_of_index_eq_some F (congrFun hi 0)
  exact ⟨f, F, hf, rfl⟩

/-- Non-example. There is no edge from the half-plane to the plane over the map that keeps the
point: the half-plane does not embed in the plane. -/
theorem not_exists_edge_halfPlane_plane (s : Bool) :
    ¬ ∃ e : (Mfld2Op.{u} s).1 _⦋1⦌, (Mfld2Op.{u} s).1.δ 1 e = pt (Surface.disk.{u} s {1}) ∧
      (Mfld2Op.{u} s).1.δ 0 e = pt (Surface.plane.{u} s) ∧
        (Mfld2Op.{u} s).2.app _ e = (NFin.fold 1).edge := by
  rintro ⟨e, h₁, h₀, hp⟩
  obtain ⟨f, -⟩ := exists_hom_of_edge e h₁ h₀ hp
  exact (Surface.isEmpty_hom_halfPlane_plane s).false f

/-- The framing or the orientation restricts the edges: an edge from the plane to itself over
the map that keeps the point is the edge of a framed or oriented embedding, and the
differential of this embedding has positive determinant at every point.  An oriented embedding
preserves the orientation; the homotopy of a framed embedding joins its differential, written
in the framings, to the identity among the invertible linear maps. -/
theorem exists_hom_det_pos_of_edge (e : (Mfld2Op.{u} s).1 _⦋1⦌)
    (h₁ : (Mfld2Op.{u} s).1.δ 1 e = pt (Surface.plane.{u} s))
    (h₀ : (Mfld2Op.{u} s).1.δ 0 e = pt (Surface.plane.{u} s))
    (hp : (Mfld2Op.{u} s).2.app _ e = (NFin.fold 1).edge) :
    ∃ (f : Surface.plane.{u} s ⟶ Surface.plane.{u} s)
      (F : OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
        (Surface.plane.{u} s) ⟶ OperadicNerve.Fam.singleObj _ _ (Surface.plane.{u} s)),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧ e = OperadicNerve.edge F ∧
        ∀ p, 0 < (mfderiv (Surface.plane.{u} s).corners (Surface.plane.{u} s).corners
          (Surface.Hom.toContinuousMap f) p).det := by
  obtain ⟨f, F, hF, he⟩ := exists_hom_of_edge e h₁ h₀ hp
  exact ⟨f, F, hF, he, Surface.det_mfderiv_pos s f⟩

/-- Non-example. The reflection `(x, y) ↦ (x, -y)` of the plane is not an edge from the plane
to itself, framed or oriented: no edge over the map that keeps the point is the edge of a
morphism of surfaces whose underlying map is the reflection.  The reflection is an embedding
of the plane in itself, which reverses the orientation and which no homotopy of framings
joins to the identity. -/
theorem not_exists_edge_reflection (s : Bool) :
    ¬ ∃ (f : Surface.plane.{u} s ⟶ Surface.plane.{u} s)
        (F : OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
          (Surface.plane.{u} s) ⟶ OperadicNerve.Fam.singleObj _ _ (Surface.plane.{u} s)),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧
        (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) = (NFin.fold 1).edge ∧
        ∀ x, Surface.planeHomeo s (Surface.Hom.toContinuousMap f x) =
          ((Surface.planeHomeo s x).1, -(Surface.planeHomeo s x).2) := by
  rintro ⟨f, -, -, -, h⟩
  exact Surface.not_toContinuousMap_eq_reflection s f h

/-- Non-example. The map `(x, y) ↦ (x + x |x|, y)` of the plane is a bijection that is
continuously differentiable with its inverse and preserves the orientation, but it is not smooth,
so it is not an edge from the plane to itself, framed or oriented. -/
theorem not_exists_edge_add_mul_abs (s : Bool) :
    ¬ ∃ (f : Surface.plane.{u} s ⟶ Surface.plane.{u} s)
        (F : OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
          (Surface.plane.{u} s) ⟶ OperadicNerve.Fam.singleObj _ _ (Surface.plane.{u} s)),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧
        (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) = (NFin.fold 1).edge ∧
        ∀ x, Surface.planeHomeo s (Surface.Hom.toContinuousMap f x) =
          ((Surface.planeHomeo s x).1 + (Surface.planeHomeo s x).1 * |(Surface.planeHomeo s x).1|,
            (Surface.planeHomeo s x).2) := by
  rintro ⟨f, -, -, -, h⟩
  let g : ModelDisk.{u} (Orthant ∅) → ModelDisk.{u} (Orthant ∅) := Surface.Hom.toContinuousMap f
  have hg : ContMDiff (orthantCorners ∅) (orthantCorners ∅) ∞ g :=
    Surface.contMDiff_toContinuousMap f
  have hc : ContDiff ℝ ∞ fun y => ModelDisk.toPlane (g (ModelDisk.ofPlane y)) :=
    ((ModelDisk.contMDiff_toPlane ∞).comp (hg.comp (ModelDisk.contMDiff_ofPlane ∞))).contDiff
  let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ModelDisk.toPlane (g (ModelDisk.ofPlane (t • e))) 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp
      (hc.comp (contDiff_id.smul contDiff_const))
  have h2 (t : ℝ) : ModelDisk.toPlane (g (ModelDisk.ofPlane (t • e))) 0 - t = t * |t| := by
    have h3 : ModelDisk.toPlane (g (ModelDisk.ofPlane (t • e))) 0 =
        (t • e) 0 + (t • e) 0 * |(t • e) 0| := congrArg Prod.fst (h (ModelDisk.ofPlane (t • e)))
    simp [h3, e]
  exact Real.not_contDiff_two_mul_abs (funext h2 ▸ contDiff_infty.1 (h1.sub contDiff_id) 2)

/-- Example. An edge between framed surfaces is more than an embedding: for every loop `γ` at
`1` in the group of invertible linear maps of the plane there is an edge from a framed surface
`M` to itself, over the map that keeps the point, which is the edge of a framed embedding
whose underlying map is the identity and whose homotopy of framings is `γ` at every point. -/
theorem exists_edge_homotopy_eq (M : Surface.{u} true)
    (γ : C(unitInterval, (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))ˣ))
    (h₀ : γ 0 = 1) (h₁ : γ 1 = 1) :
    ∃ (f : M ⟶ M)
      (F : OperadicNerve.Fam.singleObj (Surface.forget.{u} true)
        (Surface.continuous_comp.{u} true) M ⟶ OperadicNerve.Fam.singleObj _ _ M),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧
        (Mfld2Op.{u} true).2.app _ (OperadicNerve.edge F) = (NFin.fold 1).edge ∧
        Surface.Hom.toContinuousMap f = ContinuousMap.id M ∧
        ∀ (p : M) (t : unitInterval), Surface.FramedEmbedding.homotopy f (p, t) = γ t := by
  obtain ⟨f, hf, hγ⟩ := Surface.exists_homotopy_eq M γ h₀ h₁
  obtain ⟨F, hF, -, -, hp⟩ := exists_edge_of_hom f
  exact ⟨f, F, hF, hp, hf, hγ⟩

/-- The edges between framed surfaces carry the homotopies of framings: two framed embeddings
with the same underlying map and different homotopies give different edges.  There are such
framed embeddings of every framed surface with a point in itself. -/
theorem exists_edge_ne_of_toContinuousMap_eq (M : Surface.{u} true) [Nonempty M] :
    ∃ (f g : M ⟶ M)
      (F G : OperadicNerve.Fam.singleObj (Surface.forget.{u} true)
        (Surface.continuous_comp.{u} true) M ⟶ OperadicNerve.Fam.singleObj _ _ M),
      F.1 0 = Sum.inr ⟨0, f⟩ ∧ G.1 0 = Sum.inr ⟨0, g⟩ ∧
        Surface.Hom.toContinuousMap f = Surface.Hom.toContinuousMap g ∧
        (OperadicNerve.edge F : (Mfld2Op.{u} true).1 _⦋1⦌) ≠ OperadicNerve.edge G := by
  obtain ⟨γ, h₀, h₁, hγ⟩ := exists_loop_units_ne_one (EuclideanSpace ℝ (Fin 2))
  obtain ⟨f, F, hF, -, hf, hfγ⟩ := exists_edge_homotopy_eq M γ h₀ h₁
  obtain ⟨G, hG, -⟩ := exists_edge_of_hom (𝟙 M)
  refine ⟨f, 𝟙 M, F, G, hF, hG, hf.trans (Surface.Hom.toContinuousMap_id M).symm, fun h => ?_⟩
  have hFG : F = G := OperadicNerve.edge_injective h
  have hfg : f = 𝟙 M :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hF.symm.trans (congrArg (fun H => H.1 0) hFG)).trans
      hG))).2
  obtain ⟨p⟩ := ‹Nonempty M›
  refine hγ ((hfγ p _).symm.trans ?_)
  rw [hfg]
  rfl

/-- Example and non-example. The inclusions of two open subsets of a surface `M` are the
components of an edge from the family of the two open subsets to `M`, over the map
`⟨2⟩ → ⟨1⟩` that sends both points to the point, exactly when the open subsets are disjoint:
disjoint open subsets embed their disjoint union, and overlapping ones do not. -/
theorem exists_edge_ofRestrict_iff (M : Surface.{u} s) (W₁ W₂ : TopologicalSpace.Opens M) :
    (∃ F : OperadicNerve.Fam.pair (Surface.forget.{u} s) (Surface.continuous_comp.{u} s)
        (M.restrict W₁) (M.restrict W₂) ⟶ OperadicNerve.Fam.singleObj _ _ M,
      F.1 0 = Sum.inr ⟨0, M.ofRestrict W₁⟩ ∧ F.1 1 = Sum.inr ⟨0, M.ofRestrict W₂⟩ ∧
        (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge F) = (NFin.fold 2).edge) ↔
      Disjoint (W₁ : Set M) (W₂ : Set M) := by
  have hr : ∀ W : TopologicalSpace.Opens M,
      range ((Surface.forget.{u} s).map (M.ofRestrict W)) = (W : Set M) :=
    fun W => Surface.range_toContinuousMap_ofRestrict M W
  constructor
  · rintro ⟨F, h₀, h₁, -⟩
    have h : Disjoint (range ((Surface.forget.{u} s).map (M.ofRestrict W₁)))
        (range ((Surface.forget.{u} s).map (M.ofRestrict W₂))) :=
      F.2.2 0 1 0 (M.ofRestrict W₁) (M.ofRestrict W₂) (by decide : (0 : Fin 2) ≠ 1) h₀ h₁
    rwa [hr, hr] at h
  · intro h
    have h' : Disjoint (range ((Surface.forget.{u} s).map (M.ofRestrict W₁)))
        (range ((Surface.forget.{u} s).map (M.ofRestrict W₂))) := by
      rwa [hr, hr]
    exact ⟨OperadicNerve.Fam.Hom.ofPair (M.ofRestrict W₁) (M.ofRestrict W₂)
      (Surface.Hom.injective _) (Surface.Hom.injective _) h', rfl, rfl,
      OperadicNerve.proj_app_edge_ofPair _ _ _ _ _⟩

/-! ### The symmetric monoidal structure -/

/-- The ∞-category of surfaces, with disjoint union, is a symmetric monoidal ∞-category: its
structure map is a coCartesian fibration that satisfies the Segal condition. -/
theorem isSymmetricMonoidal (s : Bool) : IsSymmetricMonoidal (Mfld2Op.{u} s).2 :=
  OperadicNerve.isSymmetricMonoidal_proj _ _
    ⟨(Surface.plane.{u} s).restrict ⊥, Surface.isEmpty_restrict_bot _,
      fun Z => Surface.nonempty_unique_hom_of_isEmpty _ Z⟩
    fun A B =>
      let ⟨S, inl, inr, _, _, h⟩ := Surface.exists_isBinaryDisjointUnion A B
      ⟨S, inl, inr, h⟩

/-- The unit is the empty surface: the edge from the empty family to an empty surface lies
over the map `⟨0⟩ → ⟨1⟩` and is coCartesian. -/
theorem isCoCartesianEdge_edge_ofEmpty (E : Surface.{u} s) [IsEmpty E] :
    (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
        (OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) E))) =
      (NFin.fold 0).edge ∧
    IsCoCartesianEdge (Mfld2Op.{u} s).2 (OperadicNerve.edge (OperadicNerve.Fam.Hom.ofEmpty
      (OperadicNerve.Fam.singleObj (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) E))) :=
  ⟨OperadicNerve.proj_app_edge_ofEmpty E,
    OperadicNerve.isCoCartesianEdge_edge_of_isEmpty ‹IsEmpty E›
      (fun Z => Surface.nonempty_unique_hom_of_isEmpty E Z) _⟩

/-- The tensor product is the disjoint union: two surfaces `A` and `B` have morphisms to a
surface `S` whose images are disjoint and cover `S`, such that the edge of the morphism of
families from `(A, B)` to `S` with these two components lies over the map `⟨2⟩ → ⟨1⟩` that
sends both points to the point and is coCartesian. -/
theorem exists_isCoCartesianEdge_edge_ofPair (A B : Surface.{u} s) :
    ∃ (S : Surface.{u} s) (inl : A ⟶ S) (inr : B ⟶ S)
      (e : OperadicNerve.Fam.pair (Surface.forget.{u} s) (Surface.continuous_comp.{u} s) A B ⟶
        OperadicNerve.Fam.singleObj _ _ S),
      e.1 0 = Sum.inr ⟨0, inl⟩ ∧ e.1 1 = Sum.inr ⟨0, inr⟩ ∧
        Disjoint (range (Surface.Hom.toContinuousMap inl))
          (range (Surface.Hom.toContinuousMap inr)) ∧
        range (Surface.Hom.toContinuousMap inl) ∪ range (Surface.Hom.toContinuousMap inr) =
          univ ∧
        (Mfld2Op.{u} s).2.app _ (OperadicNerve.edge e) = (NFin.fold 2).edge ∧
        IsCoCartesianEdge (Mfld2Op.{u} s).2 (OperadicNerve.edge e) := by
  obtain ⟨S, inl, inr, -, -, h⟩ := Surface.exists_isBinaryDisjointUnion A B
  exact ⟨S, inl, inr, OperadicNerve.Fam.Hom.ofPair inl inr h.1.1 h.1.2 h.2.1, rfl, rfl,
    h.2.1, h.2.2.1, OperadicNerve.proj_app_edge_ofPair inl inr _ _ _,
    OperadicNerve.isCoCartesianEdge_edge_ofPair h⟩

end Mfld2Op

end FactorizationHomology
