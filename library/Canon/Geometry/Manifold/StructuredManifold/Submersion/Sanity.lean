import Canon.Geometry.Manifold.StructuredManifold.Submersion
import Canon.Geometry.Manifold.StructuredManifold.OpenEmbedding.Sanity
import Canon.Lemmas.Manifold.StructuredSiteManifolds

/-!
# Tests for submersions of structured manifolds

In every site of structured manifolds the projection of a product with an embedded `ℝ^d` onto a
structured cartesian space is a submersion with `d`-dimensional fibres, as are the embedded map
of `ℝ^d` to the point and, for `d = 0`, the identity of a structured cartesian space. Being a
submersion is local on the domain: it means that the open embeddings on which the morphism is a
projection form a covering family, and it may be checked on the members of a family of open
embeddings whose reductions cover. The range of the reduction of a submersion is open, and the
reduction raises the dimension by `d`. So the embedded map of the line to the point is a
submersion with `d`-dimensional fibres exactly for `d = 1` and the identity of the embedded line
exactly for `d = 0`, while the embedded inclusion of a point in the line and the embedded
constant maps of the line to itself are not submersions for any `d`.
-/

namespace Manifold

namespace StructuredSubmersionTest

open CategoryTheory Limits TopologicalSpace
open scoped Manifold ContDiff
open SmallSmoothManifoldCat.Sanity StructuredSiteTest StructuredOpenEmbeddingTest

noncomputable section

/-! ### The local model and the empty case -/

/-- Example: the projection of the product of an embedded cartesian space of dimension `d` with
a structured cartesian space `U` onto `U` is a submersion with `d`-dimensional fibres. -/
theorem isSubmersion_prod_snd (S : StructuredSite) {D : SmallSmoothManifoldCat} {d : ℕ}
    (hD : IsEuclidean D d) {U : S.Obj} (hU : S.cartesian U) :
    S.IsSubmersion d (prod.snd : S.embedding.obj D ⨯ U ⟶ U) := fun x =>
  ⟨_, 𝟙 _, U, 𝟙 U, D, Iso.refl _, isStructuredOpenEmbedding_of_isIso _ _,
    ⟨x, by rw [S.reduction.map_id]; rfl⟩, isStructuredOpenEmbedding_of_isIso _ _, hD, hU, by
      rw [Iso.refl_hom, Category.id_comp, Category.id_comp, Category.comp_id]⟩

/-- A morphism whose domain has empty reduction is a submersion with `d`-dimensional fibres for
every `d`: the condition is local on the domain. -/
theorem isSubmersion_of_isEmpty (S : StructuredSite) (d : ℕ) {X Y : S.Obj} (f : X ⟶ Y)
    [IsEmpty (S.reduction.obj X)] : S.IsSubmersion d f := fun x =>
  isEmptyElim x

/-- A submersion followed by an open embedding is a submersion with fibres of the same
dimension. -/
theorem isSubmersion_comp (S : StructuredSite) {d : ℕ} {X Y Z : S.Obj} {f : X ⟶ Y}
    (hf : S.IsSubmersion d f) {g : Y ⟶ Z} (hg : IsStructuredOpenEmbedding S.reduction g) :
    S.IsSubmersion d (f ≫ g) := by
  intro x
  obtain ⟨V, a, U, b, D, e, ha, hx, hb, hD, hU, h⟩ := hf x
  refine ⟨V, a, U, b ≫ g, D, e, ha, hx, isStructuredOpenEmbedding_comp _ hb hg, hD, hU, ?_⟩
  rw [← Category.assoc, h, Category.assoc, Category.assoc]

/-- An isomorphism followed by a submersion is a submersion with fibres of the same
dimension. -/
theorem isSubmersion_iso_comp (S : StructuredSite) {d : ℕ} {W X Y : S.Obj} (i : W ≅ X)
    {f : X ⟶ Y} (hf : S.IsSubmersion d f) : S.IsSubmersion d (i.hom ≫ f) := by
  intro w
  obtain ⟨V, a, U, b, D, e, ha, ⟨v, hv⟩, hb, hD, hU, h⟩ := hf (S.reduction.map i.hom w)
  refine ⟨V, a ≫ i.inv, U, b, D, e,
    isStructuredOpenEmbedding_comp _ ha (isStructuredOpenEmbedding_of_isIso _ _), ⟨v, ?_⟩,
    hb, hD, hU, ?_⟩
  · have h1 : S.reduction.map i.hom ≫ S.reduction.map i.inv = 𝟙 _ := by
      rw [← S.reduction.map_comp, i.hom_inv_id, S.reduction.map_id]
    have h2 := congrArg (fun φ : S.reduction.obj W ⟶ S.reduction.obj W => φ w) h1
    rw [S.reduction.map_comp]
    change S.reduction.map i.inv (S.reduction.map a v) = w
    rw [hv]
    exact h2
  · rw [Category.assoc, Iso.inv_hom_id_assoc, h]

/-! ### Locally on the domain: covering families -/

/-- Being a submersion is local on the domain: a morphism `f` is a submersion with
`d`-dimensional fibres as soon as every point of the reduction of its domain lies in the
reduction of an open embedding `a` for which `a ≫ f` is one. -/
theorem isSubmersion_of_forall_exists (S : StructuredSite) {d : ℕ} {X Y : S.Obj} (f : X ⟶ Y)
    (h : ∀ x : S.reduction.obj X, ∃ (W : S.Obj) (a : W ⟶ X),
      IsStructuredOpenEmbedding S.reduction a ∧ x ∈ Set.range (S.reduction.map a) ∧
        S.IsSubmersion d (a ≫ f)) :
    S.IsSubmersion d f := by
  intro x
  obtain ⟨W, a, ha, ⟨w, rfl⟩, hf⟩ := h x
  obtain ⟨V, a', U, b, D, e, ha', ⟨v, rfl⟩, hb, hD, hU, hcomm⟩ := hf w
  refine ⟨V, a' ≫ a, U, b, D, e, isStructuredOpenEmbedding_comp _ ha' ha, ⟨v, ?_⟩, hb, hD, hU,
    ?_⟩
  · rw [S.reduction.map_comp]
    rfl
  · rw [Category.assoc, hcomm]

/-- Value: a morphism `f : X ⟶ Y` is a submersion with `d`-dimensional fibres exactly when the
open embeddings into `X` on which `f` is a projection form a covering family of `X`. -/
theorem isSubmersion_iff_generate_mem_topology (S : StructuredSite) (d : ℕ) {X Y : S.Obj}
    (f : X ⟶ Y) :
    S.IsSubmersion d f ↔ Sieve.generate (fun V (a : V ⟶ X) =>
      IsStructuredOpenEmbedding S.reduction a ∧ ∃ (U : S.Obj) (b : U ⟶ Y)
        (D : SmallSmoothManifoldCat) (e : V ≅ S.embedding.obj D ⨯ U),
        IsStructuredOpenEmbedding S.reduction b ∧ IsEuclidean D d ∧ S.cartesian U ∧
          a ≫ f = e.hom ≫ prod.snd ≫ b) ∈ S.topology X := by
  constructor
  · intro hf
    refine generate_mem_topology S _ (fun V a ha => ha.1) fun x => ?_
    obtain ⟨V, a, U, b, D, e, ha, hx, hb, hD, hU, h⟩ := hf x
    exact ⟨V, a, ⟨ha, U, b, D, e, hb, hD, hU, h⟩, hx⟩
  · intro hT x
    obtain ⟨N, g, ⟨W, k, m, hm, rfl⟩, -, n, rfl⟩ :=
      isLocallyOpen_of_mem ((S.generate_mem_topology_iff _).1 hT) x
    obtain ⟨⟨ha, U, b, D, e, hb, hD, hU, h⟩⟩ := hm
    exact ⟨_, _, U, b, D, e, ha, ⟨k n, rfl⟩, hb, hD, hU, h⟩

/-! ### The range of a submersion is open -/

/-- The range of the reduction of a submersion is open. -/
theorem isOpen_range_reduction_map (S : StructuredSite) {d : ℕ} {X Y : S.Obj} {f : X ⟶ Y}
    (hf : S.IsSubmersion d f) : IsOpen (Set.range (S.reduction.map f)) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, rfl⟩
  obtain ⟨V, a, U, b, D, e, ha, ⟨v, rfl⟩, hb, hD, hU, h⟩ := hf x
  have := nonempty_of_isEuclidean hD
  have key : S.reduction.map a ≫ S.reduction.map f =
      S.reduction.map e.hom ≫ S.reduction.map prod.snd ≫ S.reduction.map b := by
    simp only [← Functor.map_comp, h]
  have key' : ∀ v' : S.reduction.obj V, S.reduction.map f (S.reduction.map a v') =
      S.reduction.map b (S.reduction.map prod.snd (S.reduction.map e.hom v')) := fun v' =>
    congrArg (fun φ : S.reduction.obj V ⟶ S.reduction.obj Y => φ v') key
  refine ⟨Set.range (S.reduction.map b), ?_, hb.2.1.isOpen_range, ⟨_, (key' v).symm⟩⟩
  rintro _ ⟨u, rfl⟩
  obtain ⟨w, rfl⟩ := S.surjective_reduction_map_prod_snd D U u
  have h1 : S.reduction.map e.inv ≫ S.reduction.map e.hom = 𝟙 _ := by
    rw [← S.reduction.map_comp, e.inv_hom_id, S.reduction.map_id]
  have h2 : S.reduction.map e.hom (S.reduction.map e.inv w) = w :=
    congrArg (fun φ : S.reduction.obj (S.embedding.obj D ⨯ U) ⟶ _ => φ w) h1
  exact ⟨S.reduction.map a (S.reduction.map e.inv w), by rw [key', h2]⟩

/-! ### Embedded cartesian spaces over the embedded point -/

/-- Example: the embedding of the map of a cartesian space of dimension `d` to the point is a
submersion with `d`-dimensional fibres. -/
theorem isSubmersion_embedding_map_from (S : StructuredSite) {D : SmallSmoothManifoldCat}
    {d : ℕ} (hD : IsEuclidean D d) :
    S.IsSubmersion d (S.embedding.map (isTerminalPoint.from D)) := by
  have h := isSubmersion_iso_comp S (S.prodEmbeddingPoint D)
    (isSubmersion_prod_snd S hD (cartesian_embedding_point S))
  rwa [S.prodEmbeddingPoint_hom_snd] at h

/-- Example: the identity of a structured cartesian space is a submersion with `0`-dimensional
fibres. -/
theorem isSubmersion_id (S : StructuredSite) {U : S.Obj} (hU : S.cartesian U) :
    S.IsSubmersion 0 (𝟙 U) := by
  have h := isSubmersion_iso_comp S (S.embeddingPointProd U)
    (isSubmersion_prod_snd S isEuclidean_point hU)
  rwa [S.embeddingPointProd_hom_snd] at h

/-! ### Dimensions -/

/-- Isomorphic manifolds with a point have the same dimension. -/
theorem dim_eq_of_iso {M N : SmallSmoothManifoldCat} (i : M ≅ N) (x : M) : M.dim = N.dim :=
  dim_eq_of_isLocalDiffeomorphAt ((isSmoothOpenEmbedding_of_isIso i.hom).2 x)

/-- The dimension of a product of manifolds that has a point is the sum of the dimensions. -/
theorem dim_prod (M N : SmallSmoothManifoldCat) (z : (M ⨯ N : SmallSmoothManifoldCat)) :
    (M ⨯ N : SmallSmoothManifoldCat).dim = M.dim + N.dim :=
  dim_eq_of_iso ((limit.isLimit (pair M N)).conePointUniqueUpToIso (prodFanIsLimit M N)) z

/-- A smooth map that is a projection from a product with a cartesian space of dimension `d`
near a point raises the dimension by `d`. -/
theorem dim_eq_add_of_iso {X Y V U D : SmallSmoothManifoldCat} {d : ℕ} (a : V ⟶ X) (b : U ⟶ Y)
    (e : V ≅ D ⨯ U) (ha : IsSmoothOpenEmbedding a) (hb : IsSmoothOpenEmbedding b)
    (hD : IsEuclidean D d) (v : V) : X.dim = d + Y.dim := by
  have h1 : V.dim = X.dim := dim_eq_of_isLocalDiffeomorphAt (ha.2 v)
  have h2 : V.dim = (D ⨯ U).dim := dim_eq_of_iso e v
  have h3 : (D ⨯ U).dim = D.dim + U.dim := dim_prod D U (e.hom v)
  have h4 : U.dim = Y.dim :=
    dim_eq_of_isLocalDiffeomorphAt (hb.2 ((prod.snd : D ⨯ U ⟶ U) (e.hom v)))
  have h5 : D.dim = d := dim_eq_of_isEuclidean hD
  omega

/-- Value: the reduction of a submersion with `d`-dimensional fibres whose domain has a point
raises the dimension by `d`. -/
theorem dim_eq_add (S : StructuredSite) {d : ℕ} {X Y : S.Obj} {f : X ⟶ Y}
    (hf : S.IsSubmersion d f) (x : S.reduction.obj X) :
    (S.reduction.obj X).dim = d + (S.reduction.obj Y).dim := by
  obtain ⟨V, a, U, b, D, e, ha, ⟨v, -⟩, hb, hD, -, -⟩ := hf x
  have hD' : IsEuclidean (S.reduction.obj (S.embedding.obj D)) d := by
    rw [S.reduction_embedding_obj]
    exact hD
  exact dim_eq_add_of_iso (S.reduction.map a) (S.reduction.map b)
    (S.reduction.mapIso e ≪≫ PreservesLimitPair.iso S.reduction _ _) ha.2 hb.2 hD' v

/-- The reduction of the embedded line has a point. -/
theorem nonempty_reduction_embedding_line (S : StructuredSite) :
    Nonempty (S.reduction.obj (S.embedding.obj line)) := by
  rw [S.reduction_embedding_obj]
  exact nonempty_of_isEuclidean isEuclidean_line

/-- Value: in every site of structured manifolds the embedded map of the line to the point is a
submersion with `d`-dimensional fibres only for `d = 1`. -/
theorem isSubmersion_embedding_map_from_line_iff (S : StructuredSite) (d : ℕ) :
    S.IsSubmersion d (S.embedding.map (isTerminalPoint.from line)) ↔ d = 1 := by
  constructor
  · intro h
    obtain ⟨x⟩ := nonempty_reduction_embedding_line S
    have h1 := dim_eq_add S h x
    have h2 : (S.reduction.obj (S.embedding.obj line)).dim = 1 :=
      congrArg SmallSmoothManifoldCat.dim (S.reduction_embedding_obj line)
    have h3 : (S.reduction.obj (S.embedding.obj point)).dim = 0 :=
      congrArg SmallSmoothManifoldCat.dim (S.reduction_embedding_obj point)
    omega
  · rintro rfl
    exact isSubmersion_embedding_map_from S isEuclidean_line

/-- Value: the identity of the embedded line is a submersion with `d`-dimensional fibres only
for `d = 0`. -/
theorem isSubmersion_id_embedding_line_iff (S : StructuredSite) (d : ℕ) :
    S.IsSubmersion d (𝟙 (S.embedding.obj line)) ↔ d = 0 := by
  constructor
  · intro h
    obtain ⟨x⟩ := nonempty_reduction_embedding_line S
    have h1 := dim_eq_add S h x
    omega
  · rintro rfl
    exact isSubmersion_id S (cartesian_embedding_line S)

/-- Non-example: the embedded inclusion of a point in the line is not a submersion, whatever the
dimension of the fibres. -/
theorem not_isSubmersion_embedding_map_pt (S : StructuredSite) (d : ℕ) (x : line) :
    ¬ S.IsSubmersion d (S.embedding.map (pt x)) := by
  intro h
  have hne : Nonempty (S.reduction.obj (S.embedding.obj point)) := by
    rw [S.reduction_embedding_obj]
    infer_instance
  obtain ⟨y⟩ := hne
  have h1 := dim_eq_add S h y
  have h2 : (S.reduction.obj (S.embedding.obj line)).dim = 1 :=
    congrArg SmallSmoothManifoldCat.dim (S.reduction_embedding_obj line)
  have h3 : (S.reduction.obj (S.embedding.obj point)).dim = 0 :=
    congrArg SmallSmoothManifoldCat.dim (S.reduction_embedding_obj point)
  omega

/-! ### Constant maps -/

/-- No point of the line is open. -/
theorem not_isOpen_singleton_line (x : line) : ¬ IsOpen ({x} : Set line) := by
  intro h
  let e : line ≃ₜ EuclideanSpace ℝ (Fin 1) := ofEmbedding.homeo _ _ _ _ _
  have h1 : IsOpen (e '' {x}) := e.isOpenMap _ h
  rw [Set.image_singleton] at h1
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) :=
    ⟨⟨0, EuclideanSpace.single 0 1, fun h0 => by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) => v 0) h0
      simp at this⟩⟩
  have := Module.punctured_nhds_neBot ℝ (EuclideanSpace ℝ (Fin 1)) (e x)
  exact not_isOpen_singleton (e x) h1

/-- The range of a constant map of the line to itself is not open. -/
theorem not_isOpen_range_const (x : line) :
    ¬ IsOpen (Set.range (isTerminalPoint.from line ≫ pt x)) := by
  have h2 : Set.range (isTerminalPoint.from line ≫ pt x) = {x} := by
    obtain ⟨y⟩ := nonempty_of_isEuclidean isEuclidean_line
    ext z
    constructor
    · rintro ⟨w, rfl⟩
      rfl
    · rintro rfl
      exact ⟨y, rfl⟩
  rw [h2]
  exact not_isOpen_singleton_line x

/-- Identifications of equal manifolds do not change whether the range of a smooth map is
open. -/
theorem isOpen_range_eqToHom_comp {M M' N N' : SmallSmoothManifoldCat} (h : M' = M)
    (h' : N = N') (g : M ⟶ N) :
    IsOpen (Set.range (eqToHom h ≫ g ≫ eqToHom h')) ↔ IsOpen (Set.range g) := by
  subst h
  subst h'
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Non-example: the embedding of a constant map of the line to itself is not a submersion,
whatever the dimension of the fibres: the range of its reduction is not open. -/
theorem not_isSubmersion_embedding_map_const (S : StructuredSite) (d : ℕ) (x : line) :
    ¬ S.IsSubmersion d (S.embedding.map (isTerminalPoint.from line ≫ pt x)) := by
  intro h
  have h1 := isOpen_range_reduction_map S h
  have h2 : S.reduction.map (S.embedding.map (isTerminalPoint.from line ≫ pt x)) =
      eqToHom _ ≫ (isTerminalPoint.from line ≫ pt x) ≫ eqToHom _ :=
    Functor.congr_hom S.embedding_comp_reduction (isTerminalPoint.from line ≫ pt x)
  rw [h2, isOpen_range_eqToHom_comp] at h1
  exact not_isOpen_range_const x h1

/-! ### The canonical site -/

/-- The smooth manifolds, as a site of structured manifolds, are the canonical example. -/
theorem manifolds_eq_ofMan : StructuredSite.manifolds = ofMan :=
  rfl

/-- Example: in the canonical site the map of the line to the point is a submersion with
`d`-dimensional fibres exactly for `d = 1`. -/
theorem isSubmersion_line_point_iff (d : ℕ) :
    ofMan.IsSubmersion d (X := line) (Y := point) (isTerminalPoint.from line) ↔ d = 1 :=
  isSubmersion_embedding_map_from_line_iff ofMan d

/-- Non-example: in the canonical site a constant map of the line to itself is not a submersion,
whatever the dimension of the fibres. -/
theorem not_isSubmersion_const (d : ℕ) (x : line) :
    ¬ ofMan.IsSubmersion d (X := line) (Y := line) (isTerminalPoint.from line ≫ pt x) :=
  not_isSubmersion_embedding_map_const ofMan d x


/-- For the canonical site the submersions with `d`-dimensional fibres are those of the older
declaration `StructuredManifoldSite.IsSubmersion`. -/
theorem isSubmersion_ofMan_iff {X Y : SmallSmoothManifoldCat} (d : ℕ) (f : X ⟶ Y) :
    ofMan.IsSubmersion d (X := X) (Y := Y) f ↔
      StructuredManifoldSite.IsSubmersion (S := StructuredManifoldSite.Sanity.manSite) d f := by
  refine (isSubmersion_iff_generate_mem_topology ofMan d (X := X) (Y := Y) f).trans ?_
  constructor
  · intro h
    refine GrothendieckTopology.superset_covering _ ?_ h
    rintro W g ⟨V, k, a, ⟨ha, U, b, D, e, hb, hD, hU, hf⟩, rfl⟩
    exact ⟨V, k, a, ⟨ha, D, U, b, e, hD, hU, hb, hf⟩, rfl⟩
  · intro h
    refine GrothendieckTopology.superset_covering _ ?_ h
    rintro W g ⟨V, k, a, ⟨ha, D, U, b, e, hD, hU, hb, hf⟩, rfl⟩
    exact ⟨V, k, a, ⟨ha, U, b, D, e, hb, hD, hU, hf⟩, rfl⟩

end

end StructuredSubmersionTest

end Manifold
