import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding
import Canon.Geometry.Manifold.StructuredManifold.StructuredSite.Sanity
import Canon.Lemmas.Manifold.LineCube

/-!
# Tests for open embeddings of structured manifolds

For the smooth manifolds, with the identity as reduction, the open embeddings are the open
embeddings of manifolds: the inclusions of open subsets are open embeddings, and the map of the
line to the point is not. Neither is the cube map of the line, a smooth homeomorphism: an open
embedding of manifolds is a diffeomorphism onto an open subset, not only an open embedding of
the underlying spaces. Both clauses of the definition matter: over the manifolds paired with
a natural number, with the projection as reduction, a morphism which raises the number is not
cartesian, although its reduction is an identity. Isomorphisms are open embeddings, open
embeddings compose and are monomorphisms, and in a site of structured manifolds every open subset
of a reduction is the image of an open embedding and families of open embeddings whose reductions
cover are covering.
-/

namespace Manifold

namespace StructuredOpenEmbeddingTest

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff
open SmallSmoothManifoldCat.Sanity StructuredSiteTest

noncomputable section

/-! ### The smooth manifolds -/

/-- Every smooth map is strongly cartesian for the identity functor. -/
theorem isStronglyCartesian_id {M N : SmallSmoothManifoldCat} (f : M ⟶ N) :
    (𝟭 SmallSmoothManifoldCat).IsStronglyCartesian f f := by
  have hlift : (𝟭 SmallSmoothManifoldCat).IsHomLift f f := IsHomLift.map (𝟭 _) f
  refine { toIsHomLift := hlift, universal_property' := fun {_} k ψ _ => ?_ }
  refine ⟨k, ⟨IsHomLift.map (𝟭 _) k, IsHomLift.eq_of_isHomLift (𝟭 _) (k ≫ f) ψ⟩, ?_⟩
  rintro χ ⟨_, -⟩
  exact (IsHomLift.eq_of_isHomLift (𝟭 _) k χ).symm

/-- Value: for the smooth manifolds, with the identity as reduction, the open embeddings are the
open embeddings of manifolds. -/
theorem isStructuredOpenEmbedding_id_iff {M N : SmallSmoothManifoldCat} (f : M ⟶ N) :
    IsStructuredOpenEmbedding (𝟭 SmallSmoothManifoldCat) f ↔ IsSmoothOpenEmbedding f :=
  ⟨And.right, fun h => ⟨isStronglyCartesian_id f, h⟩⟩

/-- Value: in the canonical site of structured manifolds the open embeddings are the open
embeddings of manifolds. -/
theorem isStructuredOpenEmbedding_ofMan_iff {M N : SmallSmoothManifoldCat} (f : M ⟶ N) :
    IsStructuredOpenEmbedding ofMan.reduction (X := M) (Y := N) f ↔ IsSmoothOpenEmbedding f :=
  isStructuredOpenEmbedding_id_iff f

/-- Example: the inclusion of an open subset of a manifold is an open embedding. -/
theorem isStructuredOpenEmbedding_subIncl (M : SmallSmoothManifoldCat) (U : Opens M) :
    IsStructuredOpenEmbedding (𝟭 SmallSmoothManifoldCat) (subIncl M U) :=
  (isStructuredOpenEmbedding_id_iff _).2 (subIncl_isOpenEmbedding M U)

/-- Example: the inclusion of the empty manifold in the point is an open embedding, although it
is not surjective. -/
theorem isStructuredOpenEmbedding_subIncl_bot :
    IsStructuredOpenEmbedding (𝟭 SmallSmoothManifoldCat) (subIncl point ⊥) ∧
      ¬ Function.Surjective (subIncl point ⊥) :=
  ⟨isStructuredOpenEmbedding_subIncl point ⊥, fun h => by
    obtain ⟨x, -⟩ := h default
    exact (subDiffeo point ⊥ x).2.elim⟩

/-- The line has more than one point. -/
theorem not_subsingleton_line : ¬ Subsingleton line := by
  intro h
  let e : line ≃ₜ EuclideanSpace ℝ (Fin 1) := ofEmbedding.homeo _ _ _ _ _
  have h1 : e.symm 0 = e.symm (EuclideanSpace.single 0 1) := Subsingleton.elim _ _
  have h2 : (0 : EuclideanSpace ℝ (Fin 1)) = EuclideanSpace.single 0 1 := e.symm.injective h1
  have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h2
  simp at h3

/-- Non-example: the map of the line to the point is not an open embedding: it is cartesian for
the identity functor, but it is not injective. -/
theorem not_isStructuredOpenEmbedding_line_point :
    ¬ IsStructuredOpenEmbedding (𝟭 SmallSmoothManifoldCat) (isTerminalPoint.from line) := by
  intro h
  have hinj : Function.Injective (isTerminalPoint.from line : line → point) := h.2.1.injective
  exact not_subsingleton_line hinj.subsingleton

/-- Non-example: the cube map of the line is smooth and a homeomorphism, so it is an open
embedding of the underlying spaces, and it is cartesian for the identity functor; but it is not
an open embedding, because its inverse is not smooth at the origin. -/
theorem isOpenEmbedding_and_not_isStructuredOpenEmbedding_lineCube :
    Topology.IsOpenEmbedding StructuredManifoldSite.Sanity.lineCube ∧
      ¬ IsStructuredOpenEmbedding (𝟭 SmallSmoothManifoldCat)
        StructuredManifoldSite.Sanity.lineCube :=
  ⟨StructuredManifoldSite.Sanity.isOpenEmbedding_lineCube,
    fun h => StructuredManifoldSite.Sanity.not_isLocalDiffeomorph_lineCube h.2.2⟩

/-! ### The two clauses -/

/-- The reduction of an open embedding is injective with open range. -/
theorem injective_and_isOpen_range {C : Type*} [Category C] (ℜ : C ⥤ SmallSmoothManifoldCat)
    {X Y : C} {f : X ⟶ Y} (hf : IsStructuredOpenEmbedding ℜ f) :
    Function.Injective (ℜ.map f) ∧ IsOpen (Set.range (ℜ.map f)) :=
  ⟨hf.2.1.injective, hf.2.1.isOpen_range⟩

/-- An open embedding is cartesian: a morphism to its codomain whose reduction factors through
the reduction of the open embedding factors through the open embedding. -/
theorem exists_comp_eq {C : Type*} [Category C] (ℜ : C ⥤ SmallSmoothManifoldCat)
    {X Y : C} {f : X ⟶ Y} (hf : IsStructuredOpenEmbedding ℜ f) {W : C} (φ : W ⟶ Y)
    (g : ℜ.obj W ⟶ ℜ.obj X) (hg : ℜ.map φ = g ≫ ℜ.map f) :
    ∃ χ : W ⟶ X, χ ≫ f = φ ∧ ℜ.map χ = g := by
  have := hf.1
  have : ℜ.IsHomLift (g ≫ ℜ.map f) φ := hg ▸ IsHomLift.map ℜ φ
  refine ⟨Functor.IsStronglyCartesian.map ℜ (ℜ.map f) f (g := g) rfl φ,
    Functor.IsStronglyCartesian.fac ℜ (ℜ.map f) f (g := g) rfl φ, ?_⟩
  exact (IsHomLift.eq_of_isHomLift ℜ g
    (Functor.IsStronglyCartesian.map ℜ (ℜ.map f) f (g := g) rfl φ)).symm

/-- Non-example: over the manifolds paired with a natural number, with the projection as
reduction, the morphism from the point paired with `0` to the point paired with `1` is not an
open embedding, although its reduction is the identity of the point: it is not cartesian. -/
theorem not_isStructuredOpenEmbedding_raise :
    ¬ IsStructuredOpenEmbedding (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ)
      (X := (point, 0)) (Y := (point, 1)) (𝟙 point, homOfLE (Nat.zero_le 1)) := by
  intro h
  have h1 : (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ).IsStronglyCartesian (𝟙 point)
      (a := (point, 0)) (b := (point, 1)) (𝟙 point, homOfLE (Nat.zero_le 1)) := h.1
  have h2 := Functor.IsStronglyCartesian.isIso_of_base_isIso
    (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) (𝟙 point)
    (a := (point, 0)) (b := (point, 1)) (𝟙 point, homOfLE (Nat.zero_le 1))
  exact absurd (leOfHom (inv (C := SmallSmoothManifoldCat × ℕ) (X := (point, 0))
    (Y := (point, 1)) (𝟙 point, homOfLE (Nat.zero_le 1))).2) (by decide)

/-- The reduction of the morphism of the preceding non-example is an open embedding of
manifolds. -/
theorem isSmoothOpenEmbedding_fst_map_raise :
    IsSmoothOpenEmbedding ((CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ).map
      (X := (point, 0)) (Y := (point, 1)) (𝟙 point, homOfLE (Nat.zero_le 1))) :=
  isOpenEmbedding_id point

/-- Value: over the manifolds paired with a natural number, a morphism is an open embedding
exactly when its component in the manifolds is an open embedding of manifolds and it does not
change the number. -/
theorem isStructuredOpenEmbedding_fst_iff {X Y : SmallSmoothManifoldCat × ℕ} (φ : X ⟶ Y) :
    IsStructuredOpenEmbedding (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) φ ↔
      IsSmoothOpenEmbedding φ.1 ∧ X.2 = Y.2 := by
  constructor
  · intro h
    refine ⟨h.2, le_antisymm (leOfHom φ.2) ?_⟩
    have h1 : (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ).IsStronglyCartesian φ.1 φ := h.1
    let φ' : (X.1, Y.2) ⟶ Y := (φ.1, 𝟙 Y.2)
    have : (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ).IsHomLift (𝟙 X.1 ≫ φ.1) φ' := by
      rw [Category.id_comp]
      exact IsHomLift.map (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) φ'
    obtain ⟨χ, -, -⟩ := h1.universal_property' (a' := (X.1, Y.2)) (𝟙 X.1) φ'
    exact leOfHom χ.2
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h1⟩
    change (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ).IsStronglyCartesian φ.1 φ
    refine { toIsHomLift := IsHomLift.map (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) φ
             universal_property' := fun {W} g φ' _ => ?_ }
    have hg : g ≫ φ.1 = φ'.1 := IsHomLift.eq_of_isHomLift
      (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) (g ≫ φ.1) φ'
    let χ : W ⟶ X := (g, homOfLE (h2 ▸ leOfHom φ'.2))
    refine ⟨χ, ⟨IsHomLift.map (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) χ,
      Prod.ext hg (Subsingleton.elim _ _)⟩, ?_⟩
    rintro χ' ⟨_, -⟩
    exact Prod.ext (IsHomLift.eq_of_isHomLift
      (CategoryTheory.Prod.fst SmallSmoothManifoldCat ℕ) g χ').symm (Subsingleton.elim _ _)

/-! ### Isomorphisms, composition, monomorphisms -/

/-- An isomorphism of manifolds is an open embedding of manifolds. -/
theorem isSmoothOpenEmbedding_of_isIso {M N : SmallSmoothManifoldCat} (g : M ⟶ N) [IsIso g] :
    IsSmoothOpenEmbedding g := by
  let e : Diffeomorph (𝓡 M.dim) (𝓡 N.dim) M N ∞ :=
    { toFun := g, invFun := inv g
      left_inv := fun x => congrArg (fun k : M ⟶ M => k x) (IsIso.hom_inv_id g)
      right_inv := fun y => congrArg (fun k : N ⟶ N => k y) (IsIso.inv_hom_id g)
      contMDiff_toFun := g.2
      contMDiff_invFun := (inv g).2 }
  refine ⟨?_, e.isLocalDiffeomorph⟩
  exact e.toHomeomorph.isOpenEmbedding

/-- Isomorphisms, in particular identities, are open embeddings. -/
theorem isStructuredOpenEmbedding_of_isIso {C : Type*} [Category C]
    (ℜ : C ⥤ SmallSmoothManifoldCat) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    IsStructuredOpenEmbedding ℜ f :=
  ⟨inferInstance, isSmoothOpenEmbedding_of_isIso (ℜ.map f)⟩

/-- The composite of two open embeddings is an open embedding. -/
theorem isStructuredOpenEmbedding_comp {C : Type*} [Category C]
    (ℜ : C ⥤ SmallSmoothManifoldCat) {X Y Z : C} {g : X ⟶ Y} {f : Y ⟶ Z}
    (hg : IsStructuredOpenEmbedding ℜ g) (hf : IsStructuredOpenEmbedding ℜ f) :
    IsStructuredOpenEmbedding ℜ (g ≫ f) := by
  have := hg.1
  have := hf.1
  refine ⟨?_, ?_⟩
  · rw [ℜ.map_comp]
    infer_instance
  · rw [ℜ.map_comp]
    obtain ⟨-, hf₂⟩ := hf
    obtain ⟨-, hg₂⟩ := hg
    exact isOpenEmbedding_comp hf₂ hg₂

/-- An open embedding is a monomorphism. -/
theorem mono_of_isStructuredOpenEmbedding {C : Type*} [Category C]
    (ℜ : C ⥤ SmallSmoothManifoldCat) {X Y : C} {f : X ⟶ Y}
    (hf : IsStructuredOpenEmbedding ℜ f) : Mono f := by
  have := hf.1
  refine ⟨fun {W} a b hab => ?_⟩
  have hred : ℜ.map a = ℜ.map b := by
    have h := congrArg ℜ.map hab
    rw [ℜ.map_comp, ℜ.map_comp] at h
    refine ContMDiffMap.ext fun x => hf.2.1.injective ?_
    exact congrArg (fun k : ℜ.obj W ⟶ ℜ.obj Y => k x) h
  have : ℜ.IsHomLift (ℜ.map a) b := hred ▸ IsHomLift.map ℜ b
  exact Functor.IsStronglyCartesian.ext ℜ (ℜ.map f) f (ℜ.map a) hab

/-! ### Sites of structured manifolds -/

/-- For the older structure `StructuredManifoldSite` the open embeddings are those of the older
declaration `StructuredManifoldSite.IsOpenEmbedding`. -/
theorem isStructuredOpenEmbedding_reduction_iff (S : StructuredManifoldSite) {X Y : S.C}
    (f : X ⟶ Y) :
    IsStructuredOpenEmbedding S.reduction f ↔ StructuredManifoldSite.IsOpenEmbedding f :=
  Iff.rfl

/-- In a site of structured manifolds every open embedding of a manifold into the reduction of
`X` has the same range as the reduction of an open embedding with codomain `X`. -/
theorem exists_isStructuredOpenEmbedding_of_isSmoothOpenEmbedding (S : StructuredSite)
    (X : S.Obj) {V : SmallSmoothManifoldCat} (g : V ⟶ S.reduction.obj X)
    (hg : IsSmoothOpenEmbedding g) :
    ∃ (Y : S.Obj) (f : Y ⟶ X), IsStructuredOpenEmbedding S.reduction f ∧
      Set.range (S.reduction.map f) = Set.range g := by
  obtain ⟨Y, f, hf⟩ := S.exists_isStronglyCartesian X g hg
  have := hf
  obtain rfl := IsHomLift.domain_eq S.reduction g f
  have e : S.reduction.map f = g := (IsHomLift.eq_of_isHomLift S.reduction g f).symm
  refine ⟨Y, f, ⟨?_, ?_⟩, by rw [e]⟩
  · rw [e]
    exact hf
  · rw [e]
    exact hg

/-- In a site of structured manifolds every open subset `U` of the reduction of `X` is the range
of the reduction of an open embedding with codomain `X`. -/
theorem exists_isStructuredOpenEmbedding (S : StructuredSite) (X : S.Obj)
    (U : Opens (S.reduction.obj X)) :
    ∃ (Y : S.Obj) (f : Y ⟶ X), IsStructuredOpenEmbedding S.reduction f ∧
      Set.range (S.reduction.map f) = U := by
  obtain ⟨Y, f, hf, hr⟩ := exists_isStructuredOpenEmbedding_of_isSmoothOpenEmbedding S X
    (subIncl _ U) (subIncl_isOpenEmbedding _ U)
  refine ⟨Y, f, hf, ?_⟩
  rw [hr]
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact (subDiffeo _ U y).2
  · intro hx
    exact mem_range_subIncl _ U hx

/-- In a site of structured manifolds a family of open embeddings the ranges of whose reductions
cover the reduction of the common codomain is a covering family. -/
theorem generate_mem_topology (S : StructuredSite) {X : S.Obj} (R : Presieve X)
    (hR : ∀ ⦃Y⦄ (f : Y ⟶ X), R f → IsStructuredOpenEmbedding S.reduction f)
    (hX : ∀ x : S.reduction.obj X, ∃ (Y : S.Obj) (f : Y ⟶ X),
      R f ∧ x ∈ Set.range (S.reduction.map f)) :
    Sieve.generate R ∈ S.topology X := by
  refine generate_mem_topology_of_openCover S R ⟨?_, ?_⟩
  · rintro N g ⟨hf⟩
    exact (hR _ hf).2
  · intro x
    obtain ⟨Y, f, hf, hx⟩ := hX x
    exact ⟨_, _, Presieve.map.of hf, hx⟩

end

end StructuredOpenEmbeddingTest

end Manifold
