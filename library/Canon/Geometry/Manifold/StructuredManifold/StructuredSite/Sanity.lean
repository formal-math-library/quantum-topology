import Canon.Geometry.Manifold.StructuredManifold.StructuredSite
import Canon.Lemmas.Manifold.StructuredPlane

/-!
# Tests for sites of structured manifolds

The smooth manifolds with the identity functors are a site of structured manifolds, the canonical
example; its covering sieves are those that contain an open cover. In every site of structured
manifolds the covering sieves are created by the reduction functor: a family whose reductions
form an open cover is covering, a morphism whose reduction is invertible covers and is an
epimorphism, and the empty family covers exactly the objects with empty reduction, so that the
topology is neither the trivial one nor the one in which every sieve covers. The embedding is
faithful and injective on objects, so that a site of structured manifolds has more than one
object; reduction commutes with products and sends the terminal object to a point; every open
subset of a reduction is the reduction of a strongly cartesian morphism. The structured cartesian
spaces are the objects whose reduction is diffeomorphic to an object of the site of cartesian
spaces: the embedded point and the embedded line are such, an embedded manifold is one exactly
when it is a cartesian space, and the embedded empty manifold is not; they are closed under
isomorphism and form a full subcategory. The strongly cartesian open embeddings that cover
generate a topology contained in that of a site, and a `StructuredManifoldSite` is the same thing
as a site of structured manifolds without the named class of cartesian spaces.
-/

namespace Manifold

namespace StructuredSiteTest

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff
open SmallSmoothManifoldCat.Sanity

noncomputable section

/-! ### The other presentation -/

/-- The topology of the site of manifolds used here is `SmallSmoothManifoldCat.grothendieckTopology`. -/
theorem openCoverTopology_eq :
    openCoverTopology = SmallSmoothManifoldCat.grothendieckTopology :=
  rfl

instance : openCoverTopology.Subcanonical :=
  inferInstanceAs SmallSmoothManifoldCat.grothendieckTopology.Subcanonical

/-! ### The canonical example -/

/-- Example: the smooth manifolds, with the identity as reduction and as embedding. -/
def ofMan : StructuredSite where
  Obj := SmallSmoothManifoldCat
  topology := openCoverTopology
  reduction := 𝟭 _
  generate_mem_topology_iff R := by rw [Presieve.map_id]; rfl
  exists_isStronglyCartesian _ V j _ := ⟨V, j,
    { universal_property' := fun {_} k ψ _ =>
        ⟨k, ⟨IsHomLift.map (𝟭 _) k, IsHomLift.eq_of_isHomLift (𝟭 _) (k ≫ j) ψ⟩,
          fun θ ⟨_, _⟩ => (IsHomLift.eq_of_isHomLift (𝟭 _) k θ).symm⟩
      toIsHomLift := IsHomLift.map (𝟭 _) j }⟩
  embedding := 𝟭 _
  embedding_comp_reduction := rfl
  cartesian M := ∃ n, IsEuclidean M n
  cartesian_iff _ := Iff.rfl

/-- Example: there is a site of structured manifolds, the canonical example. -/
theorem nonempty_structuredSite : Nonempty StructuredSite :=
  ⟨ofMan⟩

/-- Value: the reduction and the embedding of the canonical example are the identity. -/
theorem ofMan_reduction : ofMan.reduction = 𝟭 _ ∧ ofMan.embedding = 𝟭 _ :=
  ⟨rfl, rfl⟩

/-- The canonical example is the site of manifolds of the structure
`StructuredManifoldSite`: same category, topology, reduction and embedding. -/
theorem ofMan_eq_manSite :
    ofMan.Obj = StructuredManifoldSite.Sanity.manSite.C ∧
      ofMan.topology = StructuredManifoldSite.Sanity.manSite.topology ∧
      ofMan.reduction = StructuredManifoldSite.Sanity.manSite.reduction ∧
      ofMan.embedding = StructuredManifoldSite.Sanity.manSite.embedding :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Value: in the canonical example a sieve on a manifold `M` is covering exactly when every
point of `M` lies in the range of an open embedding that belongs to the sieve. -/
theorem mem_ofMan_topology_iff {M : SmallSmoothManifoldCat} (T : Sieve M) :
    T ∈ ofMan.topology M ↔ ∀ x : M, ∃ (N : SmallSmoothManifoldCat) (f : N ⟶ M),
      T f ∧ IsSmoothOpenEmbedding f ∧ x ∈ Set.range f := by
  constructor
  · intro hT
    exact isLocallyOpen_of_mem hT
  · intro h
    have hR : (fun N (f : N ⟶ M) => T f ∧ IsSmoothOpenEmbedding f) ∈ openCovers M :=
      ⟨fun N f hf => hf.2, fun x => by
        obtain ⟨N, f, hf, hfo, hx⟩ := h x
        exact ⟨N, f, ⟨hf, hfo⟩, hx⟩⟩
    refine openCoverTopology.superset_covering ?_ (Precoverage.generate_mem_toGrothendieck hR)
    rintro N f ⟨W, g, k, ⟨hk, -⟩, rfl⟩
    exact T.downward_closed hk g

/-! ### Covering families are created by the reduction -/

/-- A sieve is covering exactly when its reductions generate a covering sieve of manifolds. -/
theorem mem_topology_iff (S : StructuredSite) {X : S.Obj} (T : Sieve X) :
    T ∈ S.topology X ↔
      Sieve.generate (T.arrows.map S.reduction) ∈ openCoverTopology (S.reduction.obj X) := by
  rw [← S.generate_mem_topology_iff, Sieve.generate_sieve]

/-- The reduction reflects covers: a family whose reductions form an open cover is covering. -/
theorem generate_mem_topology_of_openCover (S : StructuredSite) {X : S.Obj} (R : Presieve X)
    (h : R.map S.reduction ∈ openCovers (S.reduction.obj X)) :
    Sieve.generate R ∈ S.topology X :=
  (S.generate_mem_topology_iff R).2 (Precoverage.generate_mem_toGrothendieck h)

/-- A morphism whose reduction is invertible covers its codomain; it need not be cartesian. -/
theorem generate_singleton_mem_topology (S : StructuredSite) {X Y : S.Obj} (f : Y ⟶ X)
    [IsIso (S.reduction.map f)] : Sieve.generate (Presieve.singleton f) ∈ S.topology X := by
  rw [S.generate_mem_topology_iff]
  refine openCoverTopology.covering_of_eq_top (Sieve.id_mem_iff_eq_top.mp ?_)
  exact ⟨_, inv (S.reduction.map f), S.reduction.map f,
    Presieve.map.of (Presieve.singleton.mk), IsIso.inv_hom_id _⟩

/-- A morphism whose reduction is invertible is an epimorphism: the topology is subcanonical. -/
theorem epi_of_isIso_reduction_map (S : StructuredSite) {X Y : S.Obj} (f : Y ⟶ X)
    [IsIso (S.reduction.map f)] : Epi f := by
  refine ⟨fun {Z} a b hab => ?_⟩
  have hsheaf : Presieve.IsSheaf S.topology (yoneda.obj Z) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj Z)
  refine (hsheaf _ (generate_singleton_mem_topology S f)).isSeparatedFor.ext ?_
  rintro W g ⟨V, k, m, ⟨⟩, rfl⟩
  change (k ≫ f) ≫ a = (k ≫ f) ≫ b
  rw [Category.assoc, Category.assoc, hab]

/-- The reductions of the empty family are the empty family. -/
theorem map_bot (S : StructuredSite) (X : S.Obj) :
    (⊥ : Presieve X).map S.reduction = ⊥ := by
  funext N
  ext g
  constructor
  · rintro ⟨h⟩
    exact h.elim
  · intro h
    exact h.elim

/-- The empty sieve covers a manifold exactly when the manifold is empty. -/
theorem bot_mem_openCoverTopology_iff (M : SmallSmoothManifoldCat) :
    (⊥ : Sieve M) ∈ openCoverTopology M ↔ IsEmpty M := by
  constructor
  · intro h
    refine ⟨fun x => ?_⟩
    obtain ⟨N, f, hf, -⟩ := isLocallyOpen_of_mem h x
    exact hf
  · intro h
    have hR : (⊥ : Presieve M) ∈ openCovers M := ⟨fun N f hf => hf.elim, fun x => h.elim x⟩
    have := Precoverage.generate_mem_toGrothendieck hR
    rwa [Sieve.generate_bot] at this

/-- The empty family covers exactly the objects whose reduction is the empty manifold. -/
theorem generate_bot_mem_topology_iff (S : StructuredSite) (X : S.Obj) :
    Sieve.generate (⊥ : Presieve X) ∈ S.topology X ↔ IsEmpty (S.reduction.obj X) := by
  rw [S.generate_mem_topology_iff, map_bot, Sieve.generate_bot, bot_mem_openCoverTopology_iff]

/-! ### The embedding -/

/-- The reduction of an embedded manifold is the manifold. -/
theorem reduction_obj_embedding_obj (S : StructuredSite) (M : SmallSmoothManifoldCat) :
    S.reduction.obj (S.embedding.obj M) = M :=
  Functor.congr_obj S.embedding_comp_reduction M

/-- Different manifolds are embedded as different objects. -/
theorem embedding_obj_injective (S : StructuredSite) : Function.Injective S.embedding.obj := by
  intro M N h
  have h' := congrArg S.reduction.obj h
  rwa [reduction_obj_embedding_obj, reduction_obj_embedding_obj] at h'

/-- Different smooth maps are embedded as different morphisms. -/
theorem embedding_faithful (S : StructuredSite) : S.embedding.Faithful := by
  have : (S.embedding ⋙ S.reduction).Faithful := by
    rw [S.embedding_comp_reduction]
    infer_instance
  exact Functor.Faithful.of_comp S.embedding S.reduction

/-- Every manifold is the reduction of a structured manifold. -/
theorem exists_reduction_obj_eq (S : StructuredSite) (M : SmallSmoothManifoldCat) :
    ∃ X : S.Obj, S.reduction.obj X = M :=
  ⟨S.embedding.obj M, reduction_obj_embedding_obj S M⟩

/-- Non-example: a category with only one object carries no site of structured manifolds, since
the point and the line are embedded as different objects. -/
theorem not_subsingleton_obj (S : StructuredSite) : ¬ Subsingleton S.Obj := by
  intro h
  have h1 : point = line := embedding_obj_injective S (Subsingleton.elim _ _)
  have h2 : point.dim = line.dim := congrArg SmallSmoothManifoldCat.dim h1
  exact absurd h2 (by decide)

/-! ### The topology is neither trivial nor everything -/

/-- The empty manifold, as the empty open subset of the point. -/
def emptyMan : SmallSmoothManifoldCat := subObj point ⊥

instance : IsEmpty emptyMan :=
  ⟨fun x => (subDiffeo point ⊥ x).2.elim⟩

/-- Non-example: the topology in which every sieve covers is not the topology of a site of
structured manifolds, since the empty family does not cover the embedded point. -/
theorem topology_ne_top (S : StructuredSite) : S.topology ≠ ⊤ := by
  intro h
  have h1 : Sieve.generate (⊥ : Presieve (S.embedding.obj point)) ∈ S.topology _ := by
    rw [h]
    exact GrothendieckTopology.top_covering
  have h2 := (generate_bot_mem_topology_iff S _).mp h1
  rw [reduction_obj_embedding_obj] at h2
  exact h2.elim default

/-- Non-example: the trivial topology, in which only the maximal sieves cover, is not the
topology of a site of structured manifolds, since the empty family covers the embedded empty
manifold. -/
theorem topology_ne_bot (S : StructuredSite) : S.topology ≠ ⊥ := by
  intro h
  have h1 : Sieve.generate (⊥ : Presieve (S.embedding.obj emptyMan)) ∈ S.topology _ := by
    rw [generate_bot_mem_topology_iff, reduction_obj_embedding_obj]
    infer_instance
  rw [h, GrothendieckTopology.bot_covering, Sieve.generate_bot] at h1
  have h2 : (⊥ : Sieve (S.embedding.obj emptyMan)) (𝟙 _) := by
    rw [h1]
    trivial
  exact h2

/-! ### Products and cartesian lifts -/

/-- The reduction of a product is the product of the reductions. -/
theorem nonempty_reduction_prod_iso (S : StructuredSite) (X Y : S.Obj) :
    Nonempty (S.reduction.obj (X ⨯ Y) ≅ S.reduction.obj X ⨯ S.reduction.obj Y) :=
  ⟨PreservesLimitPair.iso S.reduction X Y⟩

/-- The embedding of a product is the product of the embeddings. -/
theorem nonempty_embedding_prod_iso (S : StructuredSite) (M N : SmallSmoothManifoldCat) :
    Nonempty (S.embedding.obj (M ⨯ N) ≅ S.embedding.obj M ⨯ S.embedding.obj N) :=
  ⟨PreservesLimitPair.iso S.embedding M N⟩

/-- Value: the reduction of the terminal object is a manifold with exactly one point. -/
theorem nonempty_unique_reduction_terminal (S : StructuredSite) :
    Nonempty (Unique (S.reduction.obj (⊤_ S.Obj))) := by
  let e : S.reduction.obj (⊤_ S.Obj) ≅ point :=
    (PreservesTerminal.iso S.reduction).trans (terminalIsTerminal.uniqueUpToIso isTerminalPoint)
  exact ⟨Equiv.unique
    { toFun := e.hom
      invFun := e.inv
      left_inv := fun x => congrArg (fun φ : S.reduction.obj (⊤_ S.Obj) ⟶ _ => φ x) e.hom_inv_id
      right_inv := fun x => congrArg (fun φ : point ⟶ point => φ x) e.inv_hom_id }⟩

/-- Every open subset of the reduction of `X` is the reduction of a strongly cartesian morphism
with codomain `X`. -/
theorem exists_isStronglyCartesian_subIncl (S : StructuredSite) (X : S.Obj)
    (U : Opens (S.reduction.obj X)) :
    ∃ (Y : S.Obj) (f : Y ⟶ X), S.reduction.IsStronglyCartesian (subIncl _ U) f :=
  S.exists_isStronglyCartesian X _ (subIncl_isOpenEmbedding _ U)

/-- The object over an open subset `U` of the reduction of `X` has reduction `U`, and the
morphism to `X` reduces to the inclusion of `U`. -/
theorem exists_reduction_map_eq_subIncl (S : StructuredSite) (X : S.Obj)
    (U : Opens (S.reduction.obj X)) :
    ∃ (Y : S.Obj) (f : Y ⟶ X) (h : S.reduction.obj Y = subObj _ U),
      S.reduction.map f = eqToHom h ≫ subIncl _ U :=
  S.exists_reduction_map_eq X _ (subIncl_isOpenEmbedding _ U)

/-! ### Cartesian spaces -/

/-- The cartesian spaces of dimension `n` are those of
`SmallSmoothManifoldCat.IsDiffeomorphicEuclidean`. -/
theorem isEuclidean_iff (M : SmallSmoothManifoldCat) (n : ℕ) :
    IsEuclidean M n ↔ M.IsDiffeomorphicEuclidean n :=
  Iff.rfl

/-- Example: the point is a cartesian space of dimension `0`. -/
theorem isEuclidean_point : IsEuclidean point 0 :=
  StructuredManifoldSite.Sanity.point_isDiffeomorphicEuclidean_zero

/-- Example: the line is a cartesian space of dimension `1`. -/
theorem isEuclidean_line : IsEuclidean line 1 :=
  line_isDiffeomorphicEuclidean

/-- A cartesian space has a point. -/
theorem nonempty_of_isEuclidean {M : SmallSmoothManifoldCat} {n : ℕ} (h : IsEuclidean M n) :
    Nonempty M := by
  obtain ⟨Φ⟩ := h
  exact ⟨Φ.symm 0⟩

/-- Non-example: the empty manifold is not a cartesian space. -/
theorem not_isEuclidean_emptyMan (n : ℕ) : ¬ IsEuclidean emptyMan n := fun h =>
  (nonempty_of_isEuclidean h).elim fun x => isEmptyElim x

/-- A smooth map which is a local diffeomorphism at a point joins manifolds of the same
dimension. -/
theorem dim_eq_of_isLocalDiffeomorphAt {M N : SmallSmoothManifoldCat} {g : M → N} {x : M}
    (hg : IsLocalDiffeomorphAt (𝓡 M.dim) (𝓡 N.dim) ∞ g x) : M.dim = N.dim := by
  have e := (hg.mfderivToContinuousLinearEquiv (by simp)).toLinearEquiv.finrank_eq
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 M.dim) x) = M.dim :=
    finrank_euclideanSpace_fin
  have h2 : Module.finrank ℝ (TangentSpace (𝓡 N.dim) (g x)) = N.dim :=
    finrank_euclideanSpace_fin
  rw [h1, h2] at e
  exact e

/-- Value: a cartesian space of dimension `n` is a manifold of dimension `n`. -/
theorem dim_eq_of_isEuclidean {M : SmallSmoothManifoldCat} {n : ℕ} (h : IsEuclidean M n) :
    M.dim = n := by
  obtain ⟨Φ⟩ := h
  have e := (Φ.mfderivToContinuousLinearEquiv (by simp) (Φ.symm 0)).toLinearEquiv.finrank_eq
  have h1 : Module.finrank ℝ (TangentSpace (𝓡 M.dim) (Φ.symm 0)) = M.dim :=
    finrank_euclideanSpace_fin
  have h2 : Module.finrank ℝ (TangentSpace (𝓡 n) (Φ (Φ.symm 0))) = n :=
    finrank_euclideanSpace_fin
  rw [h1, h2] at e
  exact e

/-- Non-example: the line is not a cartesian space of dimension `0`, and the point is not a
cartesian space of dimension `1`. -/
theorem not_isEuclidean_line_zero : ¬ IsEuclidean line 0 ∧ ¬ IsEuclidean point 1 :=
  ⟨fun h => absurd (dim_eq_of_isEuclidean h) (by decide),
    fun h => absurd (dim_eq_of_isEuclidean h) (by decide)⟩

/-- `ℝ^n` is diffeomorphic to its open subset `⊤`. -/
theorem nonempty_diffeomorph_top (n : ℕ) :
    Nonempty (Diffeomorph (𝓡 n) (𝓡 n) (⊤ : Opens (EuclideanSpace ℝ (Fin n)))
      (EuclideanSpace ℝ (Fin n)) ∞) :=
  ⟨{ toFun := fun w => w
     invFun := fun x => ⟨x, trivial⟩
     left_inv := fun _ => rfl
     right_inv := fun _ => rfl
     contMDiff_toFun := contMDiff_subtype_val
     contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff ⊤ _).1 contMDiff_id }⟩

/-! ### Structured cartesian spaces -/

/-- Value: an object is a structured cartesian space exactly when its reduction is diffeomorphic
to an object of the site of cartesian spaces `CartesianSpace`, an open subset of some `ℝ^n` which
is diffeomorphic to `ℝ^n`. -/
theorem cartesian_iff_exists_cartesianSpace (S : StructuredSite) (X : S.Obj) :
    S.cartesian X ↔ ∃ U : CartesianSpace, Nonempty (Diffeomorph
      (𝓡 (S.reduction.obj X).dim) (𝓡 U.dim) (S.reduction.obj X) U.carrier ∞) := by
  rw [S.cartesian_iff]
  constructor
  · rintro ⟨n, ⟨Φ⟩⟩
    obtain ⟨Ψ⟩ := nonempty_diffeomorph_top n
    exact ⟨⟨n, ⊤, ⟨Ψ⟩⟩, ⟨Φ.trans Ψ.symm⟩⟩
  · rintro ⟨U, ⟨Φ⟩⟩
    obtain ⟨Ψ⟩ := U.diffeomorphic
    exact ⟨U.dim, ⟨Φ.trans Ψ⟩⟩

/-- Value: in the canonical example the structured cartesian spaces are the cartesian spaces,
and these are those of `StructuredManifoldSite.cartesian`. -/
theorem cartesian_ofMan_iff (M : SmallSmoothManifoldCat) :
    (ofMan.cartesian M ↔ ∃ n, IsEuclidean M n) ∧
      (ofMan.cartesian M ↔ StructuredManifoldSite.Sanity.manSite.cartesian M) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Value: an embedded manifold is a structured cartesian space exactly when it is a cartesian
space. -/
theorem cartesian_embedding_obj_iff (S : StructuredSite) (M : SmallSmoothManifoldCat) :
    S.cartesian (S.embedding.obj M) ↔ ∃ n, IsEuclidean M n := by
  rw [S.cartesian_iff, reduction_obj_embedding_obj]

/-- Example: the embedded point is a structured cartesian space. -/
theorem cartesian_embedding_point (S : StructuredSite) : S.cartesian (S.embedding.obj point) :=
  (cartesian_embedding_obj_iff S point).2 ⟨0, isEuclidean_point⟩

/-- Example: the embedded line is a structured cartesian space. -/
theorem cartesian_embedding_line (S : StructuredSite) : S.cartesian (S.embedding.obj line) :=
  (cartesian_embedding_obj_iff S line).2 ⟨1, isEuclidean_line⟩

/-- The reduction of a structured cartesian space has a point. -/
theorem nonempty_reduction_obj (S : StructuredSite) {X : S.Obj} (h : S.cartesian X) :
    Nonempty (S.reduction.obj X) := by
  obtain ⟨n, hn⟩ := (S.cartesian_iff X).1 h
  exact nonempty_of_isEuclidean hn

/-- Non-example: the embedded empty manifold is not a structured cartesian space. -/
theorem not_cartesian_embedding_emptyMan (S : StructuredSite) :
    ¬ S.cartesian (S.embedding.obj emptyMan) := by
  rw [cartesian_embedding_obj_iff]
  rintro ⟨n, hn⟩
  exact not_isEuclidean_emptyMan n hn

/-- Value: the reduction of a structured cartesian space is a cartesian space of one dimension
only, the dimension of the manifold. -/
theorem isEuclidean_reduction_obj_iff (S : StructuredSite) {X : S.Obj} (h : S.cartesian X)
    (n : ℕ) : IsEuclidean (S.reduction.obj X) n ↔ n = (S.reduction.obj X).dim := by
  constructor
  · intro hn
    exact (dim_eq_of_isEuclidean hn).symm
  · rintro rfl
    obtain ⟨m, hm⟩ := (S.cartesian_iff X).1 h
    rwa [dim_eq_of_isEuclidean hm]

/-- The structured cartesian spaces are closed under isomorphism. -/
theorem cartesian_of_iso (S : StructuredSite) {X Y : S.Obj} (i : X ≅ Y) (h : S.cartesian X) :
    S.cartesian Y := by
  obtain ⟨n, ⟨Φ⟩⟩ := (S.cartesian_iff X).1 h
  have h1 : S.reduction.map i.inv ≫ S.reduction.map i.hom = 𝟙 (S.reduction.obj Y) := by
    rw [← S.reduction.map_comp, i.inv_hom_id, S.reduction.map_id]
  have h2 : S.reduction.map i.hom ≫ S.reduction.map i.inv = 𝟙 (S.reduction.obj X) := by
    rw [← S.reduction.map_comp, i.hom_inv_id, S.reduction.map_id]
  let Ψ : Diffeomorph (𝓡 (S.reduction.obj Y).dim) (𝓡 (S.reduction.obj X).dim)
      (S.reduction.obj Y) (S.reduction.obj X) ∞ :=
    { toFun := S.reduction.map i.inv
      invFun := S.reduction.map i.hom
      left_inv := fun y => congrArg (fun k : S.reduction.obj Y ⟶ S.reduction.obj Y => k y) h1
      right_inv := fun x => congrArg (fun k : S.reduction.obj X ⟶ S.reduction.obj X => k x) h2
      contMDiff_toFun := (S.reduction.map i.inv).2
      contMDiff_invFun := (S.reduction.map i.hom).2 }
  exact (S.cartesian_iff Y).2 ⟨n, ⟨Ψ.trans Φ⟩⟩

/-- Example: the embedded point is an object of the category of structured cartesian spaces. -/
theorem nonempty_stCart (S : StructuredSite) : Nonempty S.StCart :=
  ⟨⟨S.embedding.obj point, cartesian_embedding_point S⟩⟩

/-- The objects of the category of structured cartesian spaces are the structured cartesian
spaces. -/
theorem exists_stCart_obj_eq_iff (S : StructuredSite) (X : S.Obj) :
    (∃ U : S.StCart, U.obj = X) ↔ S.cartesian X :=
  ⟨fun ⟨U, hU⟩ => hU ▸ U.property, fun h => ⟨⟨X, h⟩, rfl⟩⟩

/-- The category of structured cartesian spaces is a full subcategory: its morphisms are all the
morphisms between the underlying objects. -/
theorem bijective_stCart_hom (S : StructuredSite) (U V : S.StCart) :
    Function.Bijective (S.cartesian.ι.map : (U ⟶ V) → (U.obj ⟶ V.obj)) :=
  ⟨fun _ _ h => S.cartesian.ι.map_injective h, fun f => S.cartesian.ι.map_surjective f⟩

/-! ### The other presentation of sites -/

/-- Covering families made of open embeddings of a site of
structured manifolds: the families of strongly cartesian morphisms whose reductions are open
embeddings that cover. -/
def cartesianOpenCovers (S : StructuredSite) : Precoverage S.Obj where
  coverings Y := {R | (∀ ⦃Z⦄ (e : Z ⟶ Y), R e →
      S.reduction.IsStronglyCartesian (S.reduction.map e) e ∧
        Manifold.IsSmoothOpenEmbedding (S.reduction.map e)) ∧
    ∀ x : S.reduction.obj Y, ∃ (Z : S.Obj) (f : Z ⟶ Y), R f ∧ x ∈ Set.range (S.reduction.map f)}

/-- A family of cartesian open embeddings that cover is covering in every site of structured
manifolds: its reductions form an open cover. -/
theorem generate_mem_topology_of_cartesianOpenCovers (S : StructuredSite) {X : S.Obj}
    {R : Presieve X} (h : R ∈ cartesianOpenCovers S X) : Sieve.generate R ∈ S.topology X := by
  refine generate_mem_topology_of_openCover S R ⟨?_, fun x => ?_⟩
  · rintro N g ⟨hf⟩
    exact (h.1 _ hf).2
  · obtain ⟨Z, f, hf, hx⟩ := h.2 x
    exact ⟨_, S.reduction.map f, Presieve.map.of hf, hx⟩

/-- The topology that these families generate is contained in the topology of a site of
structured manifolds. -/
theorem toGrothendieck_cartesianOpenCovers_le (S : StructuredSite) :
    (cartesianOpenCovers S).toGrothendieck ≤ S.topology :=
  Precoverage.toGrothendieck_le_iff_le_toPrecoverage.2 fun _ _ h =>
    generate_mem_topology_of_cartesianOpenCovers S h

/-- A site of structured manifolds is a `StructuredManifoldSite` with the same category, topology,
reduction and embedding. -/
def toStructuredManifoldSite (S : StructuredSite) : StructuredManifoldSite where
  C := S.Obj
  topology := S.topology
  reduction := S.reduction
  embedding := S.embedding
  mem_topology_iff X T := by
    have h := S.generate_mem_topology_iff T.arrows
    rw [Sieve.generate_map_eq_functorPushforward, Sieve.generate_sieve] at h
    exact h
  exists_isFiberedPullback X _ g hg := S.exists_isStronglyCartesian X g hg
  embedding_comp_reduction := S.embedding_comp_reduction

/-- A `StructuredManifoldSite` is a site of structured manifolds, with the same category,
topology, reduction, embedding and structured cartesian spaces. -/
def ofStructuredManifoldSite (T : StructuredManifoldSite) : StructuredSite where
  Obj := T.C
  topology := T.topology
  reduction := T.reduction
  generate_mem_topology_iff R := by
    rw [T.mem_topology_iff, ← Sieve.generate_map_eq_functorPushforward]
    rfl
  exists_isStronglyCartesian X _ g hg := T.exists_isFiberedPullback X _ g hg
  embedding := T.embedding
  embedding_comp_reduction := T.embedding_comp_reduction
  cartesian := T.cartesian
  cartesian_iff _ := Iff.rfl

/-- The two passages between the structures keep the data: going to the other structure and
back gives the site again. -/
theorem ofStructuredManifoldSite_toStructuredManifoldSite (S : StructuredSite) :
    (ofStructuredManifoldSite (toStructuredManifoldSite S)).Obj = S.Obj ∧
      (ofStructuredManifoldSite (toStructuredManifoldSite S)).topology = S.topology ∧
      (ofStructuredManifoldSite (toStructuredManifoldSite S)).reduction = S.reduction ∧
      (ofStructuredManifoldSite (toStructuredManifoldSite S)).embedding = S.embedding ∧
      ∀ X : S.Obj, (ofStructuredManifoldSite (toStructuredManifoldSite S)).cartesian X ↔
        S.cartesian X :=
  ⟨rfl, rfl, rfl, rfl, fun X => (S.cartesian_iff X).symm⟩

/-- As a `StructuredManifoldSite`, the canonical example is the site of manifolds `manSite`. -/
theorem toStructuredManifoldSite_ofMan :
    toStructuredManifoldSite ofMan = StructuredManifoldSite.Sanity.manSite :=
  rfl

end

end StructuredSiteTest

end Manifold
