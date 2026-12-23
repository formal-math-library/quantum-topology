import Canon.FactorizationHomology.ChiralHomology
import Canon.FactorizationHomology.FramedPiece.Sanity
import Canon.FactorizationHomology.Models.CubeMonoidColimit
import Canon.FactorizationHomology.Models.FirstLabelCircle
import Canon.Lemmas.FactorizationHomology.ChiralInvariant
import Canon.Lemmas.FactorizationHomology.CompactPart
import Canon.Lemmas.FactorizationHomology.CubeInvariant
import Canon.Lemmas.FactorizationHomology.CubeFamilies
import Canon.Lemmas.FactorizationHomology.CubesOverEdge
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveColimitUnique
import Canon.Lemmas.InfinityCat.TruthValuesMonoidal

/-!
# Tests for topological chiral homology

In the symmetric monoidal ∞-category of truth values, with disjunction as tensor product, a
colimit is a disjunction, and an invariant of pieces that is inherited along embeddings gives a
map on framed manifolds with little cubes.

In sets with the cartesian product, whose spaces of maps are not trivial, the chiral homology of
a framed manifold `M` with coefficients in a commutative monoid `A` is the set `π₀ M →₀ A`, and
`M ↦ (π₀ M →₀ A)` is chiral homology as a functor, the restriction of a map of families that
sends disjoint unions to products.

The monoid `Option Bool` of first labels is not commutative.  Its chiral homology is a functor on
framed 1-manifolds; at the interval it is the monoid, with three elements, and at the circle the
quotient by `a * b = b * a`, with two elements, the Hochschild homology in sets.

In a good symmetric monoidal ∞-category, such as that of spectra, every algebra has topological
chiral homology as a functor: this is `FactorizationHomology.exists_isChiralHomologyFunctor`, in
`Canon/Lemmas/FactorizationHomology/Proofs/ChiralExistence.lean`.
-/

namespace FactorizationHomology

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

variable {n : ℕ}

/-! ### The cubes over a framed manifold -/

/-- An object of the cubes over a framed manifold projects to a disjoint union of cubes that
has a framed embedding in the manifold. -/
theorem exists_emb1_of_vertex_cubesOver (G : FramedManifold n)
    (k : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) _⦋0⦌) :
    ∃ l : ℕ, Nonempty (Emb1 (Sum.inl l : Piece n) (Sum.inr G)) ∧
      ((CubeUnions n).fromPreimage _ ≫ (CubeUnions n).ι).app _ k =
        FrOp.vertex (FrFam.single (Sum.inl l)) := by
  obtain ⟨N, ⟨l, rfl⟩, hg, hk⟩ := FrOp.exists_emb1_of_vertex_preimage (CubeUnions n) _
    FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
    (IsChiralHomology.pieceVertex (Sum.inr G)) rfl k
  exact ⟨l, hg, hk⟩

/-- A framed embedding of a disjoint union of cubes in a framed manifold is an object of the
cubes over the manifold. -/
theorem exists_vertex_cubesOver_of_emb1 (G : FramedManifold n) {l : ℕ}
    (g : Emb1 (Sum.inl l : Piece n) (Sum.inr G)) :
    ∃ k : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) _⦋0⦌,
      ((CubeUnions n).fromPreimage _ ≫ (CubeUnions n).ι).app _ k =
        FrOp.vertex (FrFam.single (Sum.inl l)) :=
  FrOp.exists_vertex_preimage_of_emb1 (CubeUnions n) _
    FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
    (IsChiralHomology.pieceVertex (Sum.inr G)) rfl ⟨l, rfl⟩ g

/-- The morphisms of the cubes over a framed manifold: a rectilinear embedding of one union of
cubes in another, with a framed embedding of the latter in the manifold, is an edge. -/
theorem exists_edge_cubesOver_of_emb1 (G : FramedManifold n) {k l : ℕ}
    {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l)} (hε : ε.IsRect)
    (g : Emb1 (Sum.inl l : Piece n) (Sum.inr G)) :
    ∃ e : (IsChiralHomology.cubesOver.{w} G : SSet.{w}) _⦋1⦌,
      (IsChiralHomology.forget G ≫ (cubeFamilies n).ι).app _ e =
        (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) :=
  exists_edge_cubesOver G hε g

/-- The tautological cocone starts at the projection that sends a framed embedding of a union
of cubes to the union of cubes. -/
theorem ι₀_cubesCocone (G : FramedManifold n) :
    ι₀ ≫ IsChiralHomology.cubesCocone.{w} G ≫ (underlying (FrOp.proj n)).ι =
      (CubeUnions n).fromPreimage _ ≫ (CubeUnions n).ι := by
  have h := ι₀_cocone_preimage_comp (FrOp.proj.{w} n) (CubeUnions n)
    (IsChiralHomology.pieceVertex (Sum.inr G)) (𝟙 _)
  rw [Category.comp_id, Category.comp_id] at h
  exact h

/-- The tautological cocone ends at the framed manifold. -/
theorem ι₁_cubesCocone (G : FramedManifold n) :
    ι₁ ≫ IsChiralHomology.cubesCocone.{w} G ≫ (underlying (FrOp.proj n)).ι =
      const (FrOp.vertex (FrFam.single (Sum.inr G))) := by
  have h := ι₁_cocone_preimage_comp (FrOp.proj.{w} n) (CubeUnions n)
    (IsChiralHomology.pieceVertex (Sum.inr G)) (𝟙 _)
  rw [Category.comp_id] at h
  exact h

/-- The forgetful functor to the unions of cubes is the projection of the cubes over the
manifold to the unions of cubes. -/
theorem forget_comp_ι (G : FramedManifold n) :
    IsChiralHomology.forget.{w} G ≫ (cubeFamilies n).ι =
      (CubeUnions n).fromPreimage _ ≫ (CubeUnions n).ι :=
  rfl

/-! ### Disjoint unions of cubes -/

/-- The empty union of cubes is the unit of the disjoint union. -/
theorem isCoCartesianEdge_unit_cubeFamilies :
    IsCoCartesianEdge (cubeFamilies.proj.{w} n)
      ⟨_, edge_mem_cubeFamilies (unitHom n) (fun i => i.elim0) (fun _ => ⟨0, rfl⟩)
        fun i => i.elim0⟩ :=
  isCoCartesianEdge_unitHom

/-! ### Two algebras in truth values -/

/-- The algebra `True`: a union of cubes goes to "has a cube". -/
noncomputable def trueAlgebra (n : ℕ) : (cubeFamilies.{w} n : SSet.{w}) ⟶ nerve PropFam.{w} :=
  (cubeFamilies n).ι ≫ FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
    fun _ _ e h => h.map e.comp

/-- The unit algebra `False`. -/
noncomputable def falseAlgebra (n : ℕ) : (cubeFamilies.{w} n : SSet.{w}) ⟶ nerve PropFam.{w} :=
  (cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h

/-- The algebra `True` is symmetric monoidal. -/
theorem isSymMonFunctor_trueAlgebra :
    IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w} (trueAlgebra n) :=
  isSymMonFunctor_cubeFamilies_cube

/-- The unit algebra is symmetric monoidal. -/
theorem isSymMonFunctor_falseAlgebra :
    IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w} (falseAlgebra n) :=
  isSymMonFunctor_cubeFamilies_false

/-! ### The homology of a manifold with values in truth values -/

variable (P : Piece n → Prop) (hP : ∀ ⦃Q R : Piece n⦄, Emb1 Q R → P Q → P R)

/-- The diagram on the cubes over a framed manifold is the start of the tautological cocone. -/
theorem forget_comp_eq_ι₀ (G : FramedManifold n) {V : SSet.{w}} (F : FrOp.{w} n ⟶ V) :
    IsChiralHomology.forget G ≫ (cubeFamilies n).ι ≫ F =
      ι₀ ≫ IsChiralHomology.cubesCocone G ≫ (underlying (FrOp.proj n)).ι ≫ F := by
  exact (congrArg (fun φ => φ ≫ F) (ι₀_cubesCocone.{w} G)).symm

/-- Truth values: the chiral homology of a framed manifold, for the algebra given by an
invariant `P`, is the disjunction of `P` over the unions of cubes embedded in the manifold. -/
theorem isChiralHomology_ofInvariant_iff (G : FramedManifold n)
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    IsChiralHomology PropFam.proj.{w} ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) G x ↔
      IsSymMonFunctor (cubeFamilies.proj n) PropFam.proj.{w}
          ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) ∧
        (PropFam.val x ↔
          ∃ k : ℕ, Nonempty (Emb1 (Sum.inl k : Piece n) (Sum.inr G)) ∧ P (Sum.inl k)) := by
  have key := FrOp.exists_isColimitCocone_start_iff P hP (CubeUnions n)
    FrOp.cubeUnions_le_underlying _ FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
    (IsChiralHomology.pieceVertex (Sum.inr G)) rfl x
  have hex : (∃ N : Piece n, (∃ k, N = Sum.inl k) ∧ Nonempty (Emb1 N (Sum.inr G)) ∧ P N) ↔
      ∃ k : ℕ, Nonempty (Emb1 (Sum.inl k : Piece n) (Sum.inr G)) ∧ P (Sum.inl k) :=
    ⟨fun ⟨_, ⟨k, hk⟩, hg, hN⟩ => ⟨k, hk ▸ hg, hk ▸ hN⟩,
      fun ⟨k, hg, hN⟩ => ⟨_, ⟨k, rfl⟩, hg, hN⟩⟩
  rw [← hex, ← key]
  exact ⟨fun h => h.2, fun h => ⟨PropFam.isSymmetricMonoidal_proj, h⟩⟩

/-- The chiral homology with coefficients in the algebra `True` is "contains a cube". -/
theorem isChiralHomology_trueAlgebra_iff (G : FramedManifold n)
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    IsChiralHomology PropFam.proj.{w} (trueAlgebra n) G x ↔
      (PropFam.val x ↔ Nonempty (Emb1 (Sum.inl 1 : Piece n) (Sum.inr G))) := by
  rw [trueAlgebra, isChiralHomology_ofInvariant_iff]
  refine (and_iff_right isSymMonFunctor_trueAlgebra).trans (iff_congr Iff.rfl ?_)
  exact ⟨fun ⟨_, ⟨g⟩, ⟨e⟩⟩ => ⟨g.comp e⟩, fun h => ⟨1, h, ⟨Emb1.id _⟩⟩⟩

/-- The empty framed manifold contains no cube. -/
theorem not_nonempty_emb1_cube_empty :
    ¬ Nonempty (Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.empty n))) := fun ⟨κ⟩ =>
  let y := κ.map ((0 : Fin 1), ⟨0, fun i => by simp⟩)
  FramedManifold.isEmpty_support_empty _ y.2

/-- Euclidean space with its standard framing contains a cube. -/
theorem nonempty_emb1_cube_lin :
    Nonempty (Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.lin 1))) :=
  ⟨⟨(linMap 1 fun _ => RectMap.one, rectPath fun _ => RectMap.one),
    isEmb1_inl_inr_iff.2 (isFramedEmbedding_linMap_one _)⟩⟩

/-- The chiral homology of Euclidean space is the algebra, and no other object is. -/
theorem isChiralHomology_trueAlgebra_lin_iff
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    IsChiralHomology PropFam.proj.{w} (trueAlgebra n) (FramedManifold.lin 1) x ↔ PropFam.val x :=
  (isChiralHomology_trueAlgebra_iff _ x).trans
    ⟨fun h => h.2 nonempty_emb1_cube_lin, fun h => iff_of_true h nonempty_emb1_cube_lin⟩

/-- The chiral homology of the empty manifold is the unit, and no other object is. -/
theorem isChiralHomology_trueAlgebra_empty_iff
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    IsChiralHomology PropFam.proj.{w} (trueAlgebra n) (FramedManifold.empty n) x ↔
      ¬ PropFam.val x :=
  (isChiralHomology_trueAlgebra_iff _ x).trans
    ⟨fun h hx => not_nonempty_emb1_cube_empty (h.1 hx),
      fun h => iff_of_false h not_nonempty_emb1_cube_empty⟩

/-- The chiral homology of the unit algebra is the unit on every framed manifold. -/
theorem isChiralHomology_falseAlgebra_iff (G : FramedManifold n)
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    IsChiralHomology PropFam.proj.{w} (falseAlgebra n) G x ↔ ¬ PropFam.val x := by
  rw [falseAlgebra, isChiralHomology_ofInvariant_iff]
  refine (and_iff_right isSymMonFunctor_falseAlgebra).trans ⟨fun h hx => ?_, fun h => ?_⟩
  · obtain ⟨_, _, hf⟩ := h.1 hx
    exact hf
  · exact iff_of_false h fun ⟨_, _, hf⟩ => hf

/-- Chiral homology is unique: two chiral homologies of one manifold with one algebra in truth
values are equal. -/
theorem eq_of_isChiralHomology_ofInvariant (G : FramedManifold n)
    {x y : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌}
    (hx : IsChiralHomology PropFam.proj.{w} ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) G x)
    (hy : IsChiralHomology PropFam.proj.{w} ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) G y) :
    x = y :=
  PropFam.vertex_ext ((((isChiralHomology_ofInvariant_iff P hP G x).1 hx).2).trans
    (((isChiralHomology_ofInvariant_iff P hP G y).1 hy).2).symm)

/-- The map constant at `True` is not an algebra: it does not send the empty union of cubes,
the unit, to the unit `False`. -/
theorem not_isChiralHomology_const_true (G : FramedManifold n)
    (x : (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) :
    ¬ IsChiralHomology PropFam.proj.{w}
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h) G x := by
  intro h
  have hsym := ((isChiralHomology_ofInvariant_iff _ _ G x).1 h).1
  have h1 : IsCoCartesianEdge PropFam.proj.{w}
      ((FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h).app _
        ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (unitHom n)))) :=
    hsym.2 _ isCoCartesianEdge_unitHom
  rw [FrOp.ofInvariant_app_edge, PropFam.isCoCartesianEdge_iff] at h1
  obtain ⟨a, -⟩ := (h1 (0 : Fin 1)).1 trivial
  exact a.elim0

/-! ### The functor -/

/-- Where `F` is topological chiral homology as a functor, its value at each framed manifold is
the chiral homology of this manifold: the notion for a single manifold. -/
theorem isChiralHomology_of_isChiralHomologyFunctor {V : SSet.{w}} {q : V ⟶ NFin.{w}}
    {𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶ V}
    {F : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying q : SSet.{w})}
    (h : IsChiralHomologyFunctor q 𝔸 F) (G : FramedManifold n) :
    IsChiralHomology q 𝔸 G (F.app _ (IsChiralHomology.pieceVertex (Sum.inr G))) := by
  refine ⟨h.1, h.2.1, _, ?_, h.2.2.2 G⟩
  have e : ι₀ ≫ IsChiralHomology.cubesCocone.{w} G =
      (CubeUnions n).fromPreimage _ ≫
        Subcomplex.homOfLE (show CubeUnions.{w} n ≤ underlying (FrOp.proj n) from inf_le_left) := by
    exact (cancel_mono (underlying (FrOp.proj n)).ι).1
      ((Category.assoc _ _ _).trans ((ι₀_cubesCocone G).trans rfl))
  calc ι₀ ≫ (IsChiralHomology.cubesCocone G ≫ F) ≫ (underlying q).ι
      = (ι₀ ≫ IsChiralHomology.cubesCocone G) ≫ F ≫ (underlying q).ι := by
        simp only [Category.assoc]
    _ = IsChiralHomology.forget G ≫ 𝔸 := by
        refine ((congrArg (· ≫ F ≫ (underlying q).ι) e).trans (Category.assoc _ _ _)).trans ?_
        exact (congrArg ((CubeUnions n).fromPreimage _ ≫ ·) h.2.2.1).trans
          (Category.assoc _ _ _).symm

/-- Truth values: "contains a cube" is topological chiral homology as a functor, with
coefficients in the algebra `True`. -/
theorem isChiralHomologyFunctor_true :
    IsChiralHomologyFunctor PropFam.proj.{w} (trueAlgebra n)
      (underlyingMap (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) (FrOp.ofInvariant_comp_proj _ _)) :=
  (isChiralHomologyFunctor_underlyingMap_iff _).2
  ⟨PropFam.isSymmetricMonoidal_proj, isSymMonFunctor_trueAlgebra, fun G =>
    (FrOp.exists_isColimitCocone_preimage_ofInvariant_iff _ _ (CubeUnions n) _
      FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
      (IsChiralHomology.pieceVertex (Sum.inr G)) rfl).2
        fun hG => ⟨_, ⟨1, rfl⟩, hG, ⟨Emb1.id _⟩⟩⟩

/-- Truth values: the map constant at the unit is topological chiral homology as a functor, with
coefficients in the unit algebra. -/
theorem isChiralHomologyFunctor_false :
    IsChiralHomologyFunctor PropFam.proj.{w} (falseAlgebra n)
      (underlyingMap (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h)
        (FrOp.ofInvariant_comp_proj _ _)) :=
  (isChiralHomologyFunctor_underlyingMap_iff _).2
  ⟨PropFam.isSymmetricMonoidal_proj, isSymMonFunctor_falseAlgebra, fun G =>
    (FrOp.exists_isColimitCocone_preimage_ofInvariant_iff _ _ (CubeUnions n) _
      FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr G)
      (IsChiralHomology.pieceVertex (Sum.inr G)) rfl).2 fun h => h.elim⟩

/-- Truth values: "contains a cube", the functor of the algebra `True`, is not the functor of
the unit algebra, although all its values are colimits over cubes: on the cubes it has to be
the algebra. -/
theorem not_isChiralHomologyFunctor_false_true :
    ¬ IsChiralHomologyFunctor PropFam.proj.{w} (falseAlgebra n)
      (underlyingMap (FrOp.ofInvariant (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q))
        fun _ _ e h => h.map e.comp) (FrOp.ofInvariant_comp_proj _ _)) := fun h => by
  let v : (CubeUnions.{w} n : SSet.{w}) _⦋0⦌ :=
    ⟨_, (FrOp.vertex_single_mem_cubeUnions_iff (Sum.inl 1 : Piece n)).2 ⟨1, rfl⟩⟩
  have e := congrArg (fun φ : (CubeUnions.{w} n : SSet.{w}) ⟶ nerve PropFam.{w} => φ.app _ v)
    h.2.2.1
  have hmem := ((underlyingMap (FrOp.ofInvariant
    (fun Q : Piece n => Nonempty (Emb1 (Sum.inl 1 : Piece n) Q)) fun _ _ e h => h.map e.comp)
      (FrOp.ofInvariant_comp_proj _ _)).app _ (IsChiralHomology.pieceVertex.{w} (Sum.inl 1))).2
  have ht := (FrOp.val_ofInvariant_app_vertex_single (fun Q : Piece n =>
    Nonempty (Emb1 (Sum.inl 1 : Piece n) Q)) (fun _ _ e h => h.map e.comp) (Sum.inl 1) hmem).2
      ⟨Emb1.id _⟩
  change (FrOp.ofInvariant _ _).app _ (FrOp.vertex (FrFam.single (Sum.inl 1))) =
    (FrOp.ofInvariant _ _).app _ (FrOp.vertex (FrFam.single (Sum.inl 1))) at e
  have hmem' : (FrOp.ofInvariant (fun _ : Piece n => False) fun _ _ _ h => h).app _
      (FrOp.vertex (FrFam.single.{w} (Sum.inl 1))) ∈
        (underlying PropFam.proj.{w}).obj (op ⦋0⦌) := e ▸ hmem
  refine (FrOp.val_ofInvariant_app_vertex_single (fun _ : Piece n => False) (fun _ _ _ h => h)
    (Sum.inl 1) hmem').1 ?_
  exact (congrArg PropFam.val (Subtype.ext e : (⟨_, hmem⟩ :
    (underlying PropFam.proj.{w} : SSet.{w}) _⦋0⦌) = ⟨_, hmem'⟩)).mp ht

/-- Truth values: two functors that are topological chiral homology with coefficients in the
algebra of one invariant have the same value at every framed manifold. -/
theorem app_eq_of_isChiralHomologyFunctor_ofInvariant
    {F F' : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶ (underlying PropFam.proj.{w} : SSet.{w})}
    (hF : IsChiralHomologyFunctor PropFam.proj.{w} ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) F)
    (hF' : IsChiralHomologyFunctor PropFam.proj.{w}
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant P hP) F') (G : FramedManifold n) :
    F.app _ (IsChiralHomology.pieceVertex (Sum.inr G)) =
      F'.app _ (IsChiralHomology.pieceVertex (Sum.inr G)) :=
  eq_of_isChiralHomology_ofInvariant P hP G (isChiralHomology_of_isChiralHomologyFunctor hF G)
    (isChiralHomology_of_isChiralHomologyFunctor hF' G)

/-- Truth values: the map constant at `True` is not topological chiral homology as a functor,
although each of its values is the disjunction over the cubes in the manifold: on the cubes it
is not an algebra. -/
theorem not_isChiralHomologyFunctor_const_true :
    ¬ IsChiralHomologyFunctor PropFam.proj.{w}
      ((cubeFamilies n).ι ≫ FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h)
      (underlyingMap (FrOp.ofInvariant (fun _ : Piece n => True) fun _ _ _ h => h)
        (FrOp.ofInvariant_comp_proj _ _)) := fun h =>
  not_isChiralHomology_const_true _ _
    (isChiralHomology_of_isChiralHomologyFunctor h (FramedManifold.empty _))

/-- Truth values: "has a compact open part" is not topological chiral homology as a functor,
although it agrees with an algebra on the unions of cubes: it is true on the circle and false
on every union of intervals, so its value at the circle is not the colimit of its values on the
intervals in the circle, also when disjoint unions go to disjunctions. -/
theorem not_isChiralHomologyFunctor_compactOpen :
    ¬ IsChiralHomologyFunctor PropFam.proj.{w}
      ((cubeFamilies 1).ι ≫ FrOp.ofInvariant (fun Q : Piece 1 => HasCompactOpen Q)
        fun _ _ e h => h.of_emb1 e)
      (underlyingMap (FrOp.ofInvariant (fun Q : Piece 1 => HasCompactOpen Q)
        fun _ _ e h => h.of_emb1 e) (FrOp.ofInvariant_comp_proj _ _)) := fun h => by
  obtain ⟨_, ⟨l, rfl⟩, -, hl⟩ :=
    (FrOp.exists_isColimitCocone_preimage_ofInvariant_iff _ _ (CubeUnions 1) _
      FrOp.vertex_single_mem_cubeUnions_iff (Sum.inr FramedManifold.circle)
      (IsChiralHomology.pieceVertex (Sum.inr FramedManifold.circle)) rfl).1
        (((isChiralHomologyFunctor_underlyingMap_iff _).1 h).2.2 FramedManifold.circle)
        hasCompactOpen_circle
  exact not_hasCompactOpen_inl l hl

/-- "Has a compact open part" sends disjoint unions of framed `1`-manifolds to disjunctions. -/
theorem isSymMonFunctor_compactOpen :
    IsSymMonFunctor (FrOp.proj.{w} 1) PropFam.proj.{w}
      (FrOp.ofInvariant (fun Q : Piece 1 => HasCompactOpen Q) fun _ _ e h => h.of_emb1 e) :=
  FrOp.isSymMonFunctor_ofInvariant_compactOpen

/-! ### A target that is not symmetric monoidal -/

/-- Two copies of the pointed finite sets are not a symmetric monoidal ∞-category, as they have
two units, so no object of them is the topological chiral homology of a framed manifold. -/
theorem not_isChiralHomology_two_copies (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶
      nerve ((Functor.const FinPtd.{w}).obj (ULift.{w} Bool)).Elements) (G : FramedManifold n)
    (x : (underlying (C := nerve ((Functor.const FinPtd.{w}).obj (ULift.{w} Bool)).Elements)
      (nerveMap (CategoryOfElements.π _)) : SSet.{w}) _⦋0⦌) :
    ¬ IsChiralHomology (nerveMap (CategoryOfElements.π _)) 𝔸 G x := fun h => by
  obtain ⟨F, hF, hE⟩ := h.1.segal 0
  have h0 := (bijective_of_isEquivalence_pi_lift _ (FinPtd.rho.{w} 0) F hF hE).1
  exact absurd (congrArg ULift.down (@h0 ⟨true⟩ ⟨false⟩ (funext fun i => i.elim0))) (by simp)

/-- No map to two copies of the pointed finite sets is topological chiral homology as a functor,
although the maps constant at one copy send every manifold to the colimit over its cubes. -/
theorem not_isChiralHomologyFunctor_two_copies (𝔸 : (cubeFamilies.{w} n : SSet.{w}) ⟶
      nerve ((Functor.const FinPtd.{w}).obj (ULift.{w} Bool)).Elements)
    (F : (underlying (FrOp.proj.{w} n) : SSet.{w}) ⟶
      (underlying (C := nerve ((Functor.const FinPtd.{w}).obj (ULift.{w} Bool)).Elements)
        (nerveMap (CategoryOfElements.π _)) : SSet.{w})) :
    ¬ IsChiralHomologyFunctor (nerveMap (CategoryOfElements.π _)) 𝔸 F := fun h =>
  not_isChiralHomology_two_copies _ _ _
    (isChiralHomology_of_isChiralHomologyFunctor h (FramedManifold.empty _))

/-! ### Commutative monoids in sets -/

/-- Sets: for a commutative monoid `A` the map that sends a framed manifold to the finitely
supported functions on its components with values in `A` is topological chiral homology as a
functor, with coefficients in `A`. -/
theorem isChiralHomologyFunctor_finsupp (A : Type) [AddCommMonoid A] :
    IsChiralHomologyFunctor TypeProd.proj (monoidAlgebra A n)
      (underlyingMap (monoidMap A n) (monoidMap_comp_proj A n)) :=
  isChiralHomologyFunctor_monoidMap A n

/-- Sets: the functor of a commutative monoid sends a framed open embedding of manifolds to the
pushforward of finitely supported functions along the induced map of components. -/
theorem finsupp_functor_app_embedding (A : Type) [AddCommMonoid A] {G G' : FramedManifold n}
    (e : Emb1 (Sum.inr G : Piece n) (Sum.inr G'))
    (E : (underlying (FrOp.proj.{1} n) : SSet.{1}) _⦋1⦌)
    (hE : E.1 = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{1} e))) :
    ((underlyingMap (monoidMap A n) (monoidMap_comp_proj A n)).app _ E).1 =
      (nerveMap TypeProd.single).app (op ⦋1⦌) (ComposableArrows.mk₁
        (↾(Finsupp.mapDomain (M := A) e.componentsMap) :
          (_root_.ConnectedComponents (Piece.pts (Sum.inr G : Piece n)) →₀ A) ⟶
            (_root_.ConnectedComponents (Piece.pts (Sum.inr G' : Piece n)) →₀ A))) := by
  rw [underlyingMap_app_val, hE]
  exact monoidMap_app_singleHom A e

/-- Sets: the chiral homology of a framed manifold `G` with coefficients in a commutative monoid
`A` is the set of the finitely supported functions on the components of `G` with values in `A`,
and exactly the sets in bijection with it. -/
theorem isChiralHomology_monoidAlgebra_iff (A : Type) [AddCommMonoid A] (G : FramedManifold n)
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj (monoidAlgebra A n) G x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃
        (_root_.ConnectedComponents (Piece.pts (Sum.inr G : Piece n)) →₀ A)) := by
  obtain ⟨c, x₀, hc, hx₀, hcol⟩ :=
    ((isChiralHomologyFunctor_underlyingMap_iff (monoidMap_comp_proj A n)).1
      (isChiralHomologyFunctor_monoidMap A n)).2.2 G
  have hstart : ι₀ ≫ c ≫ (underlying TypeProd.proj).ι =
      IsChiralHomology.forget G ≫ monoidAlgebra A n := by
    rw [hc, ← ι_comp_monoidMap, forget_comp_eq_ι₀]
  have hval : nerveEquiv (TypeProd.underlyingIso.inv.app _ x₀) =
      (_root_.ConnectedComponents (Piece.pts (Sum.inr G : Piece n)) →₀ A) := by
    rw [TypeProd.underlyingIso_inv_app_eq x₀ (nerveEquiv.symm
      (_root_.ConnectedComponents (Piece.pts (Sum.inr G : Piece n)) →₀ A))]
    · exact Equiv.apply_symm_apply _ _
    · rw [hx₀, monoidMap, FrOp.toNerve_app_vertex]
      exact ComposableArrows.ext₀ rfl
  have hcol' : IsColimitCocone (c ≫ TypeProd.underlyingIso.inv)
      (nerveEquiv.symm (nerveEquiv (TypeProd.underlyingIso.inv.app _ x₀))) := by
    exact (congrArg (IsColimitCocone _) (Equiv.symm_apply_apply nerveEquiv _)).mpr
      (hcol.comp_iso TypeProd.underlyingIso.symm)
  rw [← hval]
  constructor
  · rintro ⟨-, -, h, hh, hx⟩
    have e : ι₀ ≫ h = ι₀ ≫ c := by
      rw [← cancel_mono (underlying TypeProd.proj).ι, Category.assoc, Category.assoc, hh, hstart]
    have hx' : IsColimitCocone (h ≫ TypeProd.underlyingIso.inv)
        (nerveEquiv.symm (nerveEquiv (TypeProd.underlyingIso.inv.app _ x))) := by
      exact (congrArg (IsColimitCocone _) (Equiv.symm_apply_apply nerveEquiv _)).mpr
        (hx.comp_iso TypeProd.underlyingIso.symm)
    exact (IsColimitCocone.nonempty_iso_of_nerve hx' hcol'
      (by rw [← Category.assoc, ← Category.assoc, e])).map Iso.toEquiv
  · rintro ⟨e⟩
    obtain ⟨h, hh, hx⟩ := hcol'.exists_of_iso_nerve e.symm.toIso
    have hx' := hx.comp_iso TypeProd.underlyingIso
    replace hx' := (congrArg (IsColimitCocone _) ((congrArg (TypeProd.underlyingIso.hom.app _)
      (Equiv.symm_apply_apply nerveEquiv _)).trans
      (congrArg (fun φ : (underlying TypeProd.proj : SSet.{1}) ⟶ _ => φ.app _ x)
        TypeProd.underlyingIso.inv_hom_id))).mp hx'
    refine ⟨TypeProd.isSymmetricMonoidal_proj, isSymMonFunctor_monoidAlgebra A n, _, ?_, hx'⟩
    rw [← hstart, ← Category.assoc, ← Category.assoc, hh]
    simp

/-- Sets: the chiral homology of Euclidean space with coefficients in a monoid `A` is `A`, the
object of the algebra, and exactly the sets in bijection with it. -/
theorem isChiralHomology_monoidAlgebra_lin_iff (A : Type) [AddCommMonoid A]
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj (monoidAlgebra A n) (FramedManifold.lin 1) x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃ A) := by
  have : ConnectedSpace (Piece.pts (Sum.inr (FramedManifold.lin 1) : Piece n)) :=
    (FrGraph.linHomeomorph _).surjective.connectedSpace (FrGraph.linHomeomorph _).continuous
  have : Subsingleton (_root_.ConnectedComponents
      (Piece.pts (Sum.inr (FramedManifold.lin 1) : Piece n))) :=
    inferInstance
  have : Unique (_root_.ConnectedComponents
      (Piece.pts (Sum.inr (FramedManifold.lin 1) : Piece n))) :=
    uniqueOfSubsingleton (Classical.arbitrary _)
  let e := (Finsupp.equivFunOnFinite (α := _root_.ConnectedComponents
      (Piece.pts (Sum.inr (FramedManifold.lin 1) : Piece n))) (M := A)).trans (Equiv.funUnique _ A)
  exact (isChiralHomology_monoidAlgebra_iff A _ x).trans
    ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩

/-- Sets: the chiral homology of the empty manifold is the one-element set, the unit, for every
monoid, and no set with two elements is. -/
theorem isChiralHomology_monoidAlgebra_empty_iff (A : Type) [AddCommMonoid A]
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj (monoidAlgebra A n) (FramedManifold.empty n) x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃ PUnit.{1}) := by
  have : IsEmpty (Piece.pts (Sum.inr (FramedManifold.empty n) : Piece n)) :=
    ⟨fun p => FramedManifold.isEmpty_support_empty _ p.2⟩
  have : IsEmpty (_root_.ConnectedComponents
      (Piece.pts (Sum.inr (FramedManifold.empty n) : Piece n))) :=
    ConnectedComponents.surjective_coe.isEmpty
  let e : (_root_.ConnectedComponents (Piece.pts (Sum.inr (FramedManifold.empty n) : Piece n)) →₀ A)
      ≃ PUnit.{1} :=
    Equiv.ofUnique _ _
  exact (isChiralHomology_monoidAlgebra_iff A _ x).trans
    ⟨fun ⟨f⟩ => ⟨f.trans e⟩, fun ⟨f⟩ => ⟨f.trans e.symm⟩⟩

/-- Sets: the chiral homology of the empty manifold with coefficients in a monoid is not a set
with two elements, although sets with two elements are objects of the target. -/
theorem not_isChiralHomology_monoidAlgebra_empty_bool (A : Type) [AddCommMonoid A] :
    ¬ IsChiralHomology TypeProd.proj (monoidAlgebra A n) (FramedManifold.empty n)
      (TypeProd.underlyingIso.hom.app _ (nerveEquiv.symm Bool)) := fun h => by
  obtain ⟨f⟩ := (isChiralHomology_monoidAlgebra_empty_iff A _).1 h
  let y : (nerve Type) _⦋0⦌ := nerveEquiv.symm Bool
  have hy : nerveEquiv (TypeProd.underlyingIso.inv.app _ (TypeProd.underlyingIso.hom.app _ y)) =
      Bool :=
    (congrArg nerveEquiv (congrArg (fun φ : nerve Type ⟶ nerve Type => φ.app _ y)
      TypeProd.underlyingIso.hom_inv_id)).trans (Equiv.apply_symm_apply nerveEquiv _)
  exact Bool.false_ne_true (((Equiv.cast hy).symm.trans f).injective (Subsingleton.elim _ _))

/-- Sets: the functor of a commutative monoid is the restriction of a map of families that sends
disjoint unions of framed manifolds to products. -/
theorem exists_isSymMonFunctor_restrict_finsupp (A : Type) [AddCommMonoid A] :
    IsSymMonFunctor (FrOp.proj n) TypeProd.proj (monoidMap A n) ∧
      ∃ F : (underlying (FrOp.proj.{1} n) : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1}),
        F ≫ (underlying TypeProd.proj).ι = (underlying (FrOp.proj n)).ι ≫ monoidMap A n ∧
          IsChiralHomologyFunctor TypeProd.proj (monoidAlgebra A n) F :=
  ⟨isSymMonFunctor_monoidMap A n, _, underlyingMap_ι _ _, isChiralHomologyFunctor_monoidMap A n⟩

/-! ### A monoid that is not commutative -/

/-- Sets: in the algebra of first labels the product of two labelled intervals in an interval is
the label of the left one, so it is not commutative. -/
theorem firstLabel_algebra_not_commutative (φ : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1))
    (h : φ.IsRect) (hlt : FirstLabel.place φ 0 < FirstLabel.place φ 1) :
    (FirstLabel.cubesFunctor.map (FirstLabel.rectHom φ h)).map (0 : Fin 1)
        (fun _ _ => ![some true, some false]) ≠
      (FirstLabel.cubesFunctor.map (FirstLabel.rectHom φ h)).map (0 : Fin 1)
        (fun _ _ => ![some false, some true]) := fun he => by
  have h0 := congrFun ((FirstLabel.pushLabels_eq_cubesFunctor φ h _).symm.trans
    (he.trans (FirstLabel.pushLabels_eq_cubesFunctor φ h _))) 0
  rw [FirstLabel.pushLabels_two φ hlt, FirstLabel.pushLabels_two φ hlt] at h0
  exact Bool.noConfusion (Option.some.inj h0)

/-- Sets: there is topological chiral homology as a functor with coefficients in the monoid of
first labels, which is not commutative. -/
theorem exists_isChiralHomologyFunctor_firstLabel :
    ∃ F : (underlying (FrOp.proj.{1} 1) : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1}),
      IsChiralHomologyFunctor TypeProd.proj FirstLabel.algebra F :=
  ⟨_, FirstLabel.isChiralHomologyFunctor_homologyMap⟩

/-- Sets: the chiral homology of the interval with coefficients in the monoid of first labels is
the monoid, exactly the sets with three elements. -/
theorem isChiralHomology_firstLabel_cube_iff
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj FirstLabel.algebra (FramedManifold.cube 1) x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃ Option Bool) := by
  refine (isChiralHomology_iff_of_isChiralHomology (isChiralHomology_of_isChiralHomologyFunctor
    FirstLabel.isChiralHomologyFunctor_homologyMap (FramedManifold.cube 1)) x).trans ?_
  rw [FirstLabel.nerveEquiv_homologyMap]
  exact ⟨fun ⟨e⟩ => ⟨e.trans FirstLabel.cubeValueEquiv⟩,
    fun ⟨e⟩ => ⟨e.trans FirstLabel.cubeValueEquiv.symm⟩⟩

/-- Sets: the chiral homology of the circle with coefficients in the monoid of first labels is
the monoid modulo `a * b = b * a`, exactly the sets with two elements. -/
theorem isChiralHomology_firstLabel_circle_iff
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    IsChiralHomology TypeProd.proj FirstLabel.algebra FramedManifold.circle x ↔
      Nonempty (nerveEquiv (TypeProd.underlyingIso.inv.app _ x) ≃ Option Unit) := by
  refine (isChiralHomology_iff_of_isChiralHomology (isChiralHomology_of_isChiralHomologyFunctor
    FirstLabel.isChiralHomologyFunctor_homologyMap FramedManifold.circle) x).trans ?_
  rw [FirstLabel.nerveEquiv_homologyMap]
  exact ⟨fun ⟨e⟩ => ⟨e.trans FirstLabel.circleValueEquiv⟩,
    fun ⟨e⟩ => ⟨e.trans FirstLabel.circleValueEquiv.symm⟩⟩

/-- Sets: for the monoid of first labels the circle is not the interval: no set is the chiral
homology of both. -/
theorem not_isChiralHomology_firstLabel_circle_and_cube
    (x : (underlying TypeProd.proj : SSet.{1}) _⦋0⦌) :
    ¬ (IsChiralHomology TypeProd.proj FirstLabel.algebra FramedManifold.circle x ∧
      IsChiralHomology TypeProd.proj FirstLabel.algebra (FramedManifold.cube 1) x) := fun h => by
  obtain ⟨e⟩ := (isChiralHomology_firstLabel_circle_iff x).1 h.1
  obtain ⟨e'⟩ := (isChiralHomology_firstLabel_cube_iff x).1 h.2
  simpa using Fintype.card_congr (e.symm.trans e')

/-- Sets: every functor that is topological chiral homology with coefficients in the monoid of
first labels has a set with two elements as its value at the circle. -/
theorem card_app_circle_of_isChiralHomologyFunctor_firstLabel
    {F : (underlying (FrOp.proj.{1} 1) : SSet.{1}) ⟶ (underlying TypeProd.proj : SSet.{1})}
    (h : IsChiralHomologyFunctor TypeProd.proj FirstLabel.algebra F) :
    Nat.card (nerveEquiv (TypeProd.underlyingIso.inv.app _
      (F.app _ (IsChiralHomology.pieceVertex (Sum.inr FramedManifold.circle))))) = 2 := by
  obtain ⟨e⟩ := (isChiralHomology_firstLabel_circle_iff _).1
    (isChiralHomology_of_isChiralHomologyFunctor h FramedManifold.circle)
  rw [Nat.card_congr e]
  simp

end FactorizationHomology
