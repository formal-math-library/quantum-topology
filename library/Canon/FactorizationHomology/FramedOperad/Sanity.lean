import Canon.FactorizationHomology.FramedOperad
import Canon.FactorizationHomology.FramedPiece.Sanity
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.FramedEmbedding
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FactorizationHomology.FramedManifoldUnion
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian

/-!
# Tests for framed manifolds with little cubes

## The simplicial set `FrOp n`

* `bijective_vertex`, `existsUnique_hom_of_edge`, `subsingleton_hom_empty`: its vertices are
  the finite families of pieces, its edges the morphisms of families, and the empty family is a
  zero object.
* `isEmb1_cubes_iff`: the embeddings of cubes in a framed manifold are the framed embeddings.
* `exists_hom_cube_lin`, `exists_hom_translate`, `exists_hom_lin_cube`,
  `exists_hom_cube_manifold_inverse`: cubes map to `ℝ^n`, `ℝ^n` to itself by translations and
  onto the cube, and the cube as a framed manifold is isomorphic to the piece of one cube.
* `path_one_eq_fderiv`, `not_exists_emb1_negMap`,
  `not_exists_edge_negMap`: the homotopy of an embedding ends at the differential, so the
  reflection of the interval carries no edge.
* `exists_hom_lower_upper`, `exists_edge_over_fold`, `not_exists_hom_fold`: two disjoint cubes
  in a cube give a morphism and an edge over the active map, the fold of two cubes does not.
* `isEmb1_cubes_lin_iff`, `exists_edge_cube_lin`, `not_exists_emb1_cube_lin_neg`,
  `isEmb1_translation_lin_iff`: in framed manifolds the homotopy is read in the two framings.
* `continuous_emb1_iff`, `exists_two_simplex_translate`, `exists_edges_lin_not_homotopic`: the
  spaces of embeddings of and in framed manifolds.
* `existsUnique_hom_union_cubes`, `existsUnique_emb1_union_manifolds`,
  `exists_edge_over_fold_manifolds`: disjoint unions represent the operations.
* `not_exists_emb1_not_smooth`: an embedding that is only continuously differentiable is left out.
* `exists_joined_ofRect`, `exists_two_simplex_iff_joined`, `exists_two_simplex_ofRect`: the
  morphisms form a space, whose paths are carried by the simplices of dimension 2.
* `exists_two_simplex_singleHom_iff`: along such a path the map and the homotopy of framings
  vary jointly continuously.

## The structure map and the map from the nerve

* `proj_app_vertex_eq`, `proj_app_edge_eq`, `proj_app_edge_index`, `index_hom_lower_upper`,
  `proj_app_eq_pt_one_iff`: the values of the structure map.
* `exists_hom_over_projection`: every family maps to each of its members over `ρ^i`.
* `existsUnique_hom_points_iff`, `not_exists_edge_over_fold`: between families of points the
  morphisms are the partially defined injective maps.
* `bijOn_nerveMap_underlying`: the fibre over `⟨1⟩` is the nerve of the underlying topological
  category, that of pieces and framed embeddings.
* `injective_ofNerve_app`, `bijective_ofNerve_app_zero`, `bijective_ofNerve_app_one`,
  `δ_ofNerve_app_mk₁`, `family_vertex_eq`, `ofNerve_comp_proj_eq`: the map from the nerve.
* `simplexMap_ofNerve_app`, `not_surjective_ofNerve_app_two`: the coherence data are constant
  at the composites, and paths of embeddings give simplices that are missed.
* `mem_range_ofNerve_of_discreteTopology`, `mem_range_ofNerve_points`: where the spaces of
  morphisms are discrete the two nerves agree, as they do for families of points.

## Disjoint unions of cubes

* `vertex_mem_cubeUnions_iff`, `vertex_single_inl_mem_cubeUnions`,
  `vertex_single_inr_not_mem_cubeUnions`, `vertex_two_cubes_not_mem_cubeUnions`,
  `edge_mem_cubeUnions_iff`, `edge_toPoint_not_mem_cubeUnions`: vertices and edges.
* `exists_edge_not_mem_cubeUnions`, `exists_emb1_not_isRectilinear`: a framed embedding of a
  cube in itself with another path, or one that is not rectilinear, is left out.
* `existsUnique_emb1_of_mem_cubeUnions`, `existsUnique_edge_cubeUnions_of_isRectilinear`,
  `exists_edge_cubeUnions_zero_iff`, `exists_edge_lower_upper_mem_cubeUnions`: the edges are
  the rectilinear embeddings.
* `bijOn_nerveMap_cubeUnions`: the unions of cubes form the nerve of the topological category of
  cubes and rectilinear embeddings.
* `nonempty_homeomorph_cubeFam`: these embeddings in one cube are the operations of the little
  cubes operad, as spaces.
* `exists_two_simplex_cubeUnions_interval_iff`, `exists_edges_cubeUnions_not_homotopic`: two
  intervals in the interval are homotopic exactly when they are placed in the same order.
-/

namespace FactorizationHomology

universe w

open CategoryTheory Simplicial Opposite Topology InfinityCat
open scoped unitInterval ContDiff

variable {n : ℕ}

/-! ### The simplicial set of families of pieces -/

/-- The vertices of `FrOp n` are the finite families of pieces. -/
theorem bijective_vertex :
    Function.Bijective (FrOp.vertex : FrFam.{w} n → (FrOp.{w} n) _⦋0⦌) :=
  ⟨fun X Y h => by rw [← FrOp.family_vertex X, ← FrOp.family_vertex Y, h],
    fun v => ⟨FrOp.family v, FrOp.vertex_family v⟩⟩

/-- The edges of `FrOp n` are the morphisms of families: every edge is the edge of exactly one
morphism from the family of its source to the family of its target. -/
theorem existsUnique_hom_of_edge (e : (FrOp.{w} n) _⦋1⦌) :
    ∃! f : FrOp.family ((FrOp.{w} n).δ 1 e) ⟶ FrOp.family ((FrOp.{w} n).δ 0 e),
      e = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
  obtain ⟨f, hf⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ e (FrOp.vertex_family _).symm
    (FrOp.vertex_family _).symm
  exact ⟨f, hf, fun g hg => FrOp.ofNerve_app_mk₁_injective (hg.symm.trans hf)⟩

/-- A morphism from the empty family to any family is unique, and so is a morphism from any
family to the empty family: the empty family is a zero object. -/
theorem subsingleton_hom_empty (X : FrFam.{w} n) :
    Subsingleton (FrFam.of (Fin.elim0 : Fin 0 → Piece n) ⟶ X) ∧
      Subsingleton (X ⟶ FrFam.of (Fin.elim0 : Fin 0 → Piece n)) := by
  constructor
  · exact ⟨fun f g => Subtype.ext (funext fun i => Fin.elim0 i)⟩
  · refine ⟨fun f g => Subtype.ext (funext fun i => ?_)⟩
    rcases hf : f.1 i with u | ⟨j, e⟩
    · rcases hg : g.1 i with u' | ⟨j', e'⟩
      · rfl
      · exact j'.elim0
    · exact j.elim0

/-- The embeddings of a union of cubes in a framed manifold are exactly the framed embeddings:
an open embedding with a homotopy from the standard framing to the pulled back one. -/
theorem isEmb1_cubes_iff {k : ℕ} (M : FramedManifold n) (j : C(Fin k × Cube n, M.support))
    (γ : C((Fin k × Cube n) × I, GLn n)) :
    IsEmb1 (Sum.inl k) (Sum.inr M) j γ ↔ IsFramedEmbedding M j γ :=
  isEmb1_inl_iff

/-- A cube rectilinearly embedded in `ℝ^n` with its standard framing, as a framed embedding with
the path of diagonal matrices. -/
noncomputable def cubeInLin (ρ : RectMap n) :
    Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.lin 1)) :=
  ⟨(linMap ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) fun _ => ρ, rectPath fun _ => ρ),
    isEmb1_inl_iff.2 ⟨(isOpenEmbedding_linMap_iff _ _).2 (injective_linMap _ _), rectPath_zero (fun _ => ρ),
      fun c => linMap_chart ((1 : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (fun _ => ρ)
        (rectPath fun _ => ρ) c fun y v => rectPath_one_apply (fun _ => ρ) (c, y) v⟩⟩

/-- A cube has a framed embedding in `ℝ^n` with its standard framing, which gives a morphism
from the family of one cube to the family of this framed manifold. -/
theorem exists_hom_cube_lin (ρ : RectMap n) :
    ∃ f : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶ FrFam.single (Sum.inr (FramedManifold.lin 1)),
      FrFam.Hom.index f 0 = some 0 :=
  ⟨FrFam.singleHom (cubeInLin ρ), rfl⟩

/-- The translations of `ℝ^n` are morphisms from the family of `ℝ^n` to itself: framed
manifolds have more morphisms than inclusions. -/
theorem exists_hom_translate (c : Fin n → ℝ) :
    ∃ (f : FrFam.single.{w} (Sum.inr (FramedManifold.lin (1 : GLn n))) ⟶
        FrFam.single (Sum.inr (FramedManifold.lin 1)))
      (ε : Emb1 (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n)
        (Sum.inr (FramedManifold.lin 1))),
      f.1 0 = Sum.inr ⟨0, ε⟩ ∧ ∀ p, (ε.map p).1.2 = p.1.2 + c :=
  ⟨FrFam.singleHom (Emb1.translate c), Emb1.translate c, rfl, Emb1.translate_map_coe c⟩

/-- A framed manifold may be embedded in cubes: `ℝ^n` is embedded onto the cube. -/
theorem exists_hom_lin_cube :
    ∃ (f : FrFam.single.{w} (Sum.inr (FramedManifold.lin (1 : GLn n))) ⟶
        FrFam.single (Sum.inl 1))
      (ε : Emb1 (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n) (Sum.inl 1)),
      f.1 0 = Sum.inr ⟨0, ε⟩ ∧ Function.Surjective ε.map :=
  ⟨FrFam.singleHom (Emb1.squash n), Emb1.squash n, rfl, fun q =>
    ⟨FrGraph.linHomeomorph _ ((squashHomeomorph n).symm q.2),
      Prod.ext (Subsingleton.elim _ _) ((squashHomeomorph n).apply_symm_apply q.2)⟩⟩

/-- The open cube of `ℝ^n` as a framed manifold is isomorphic to the piece of one cube. -/
theorem exists_hom_cube_manifold_inverse :
    ∃ (f : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶
        FrFam.single (Sum.inr (FramedManifold.cube n)))
      (g : FrFam.single.{w} (Sum.inr (FramedManifold.cube n)) ⟶ FrFam.single (Sum.inl 1)),
      f ≫ g = 𝟙 _ ∧ g ≫ f = 𝟙 _ :=
  ⟨FrFam.singleHom (Emb1.cubeToManifold n), FrFam.singleHom (Emb1.manifoldToCube n),
    by rw [← FrFam.singleHom_comp, Emb1.manifoldToCube_comp_cubeToManifold, FrFam.singleHom_id],
    by rw [← FrFam.singleHom_comp, Emb1.cubeToManifold_comp_manifoldToCube, FrFam.singleHom_id]⟩

/-! ### Framed manifolds -/

/-- Cubes rectilinearly embedded in `ℝ^n` with a constant framing `A`: the embedding is framed
exactly when it is injective, the paths of matrices start at the identity and they end at the
differential followed by `A`, the coordinates being read in the framing of the target. -/
theorem isEmb1_cubes_lin_iff (A : GLn n) {k : ℕ} (ρ : Fin k → RectMap n)
    (γ : C((Fin k × Cube n) × I, GLn n)) :
    IsEmb1 (Sum.inl k) (Sum.inr (FramedManifold.lin A))
        (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ) γ ↔
      Function.Injective (linMap (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) ρ) ∧ (∀ p, γ (p, 0) = 1) ∧
        ∀ (c : Fin k) (y : Cube n) (v : Fin n → ℝ),
          (γ ((c, y), 1) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
            (A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (RectMap.diagCLM (ρ c).scale v) :=
  isEmb1_linMap_iff A ρ γ

/-- A path of invertible matrices from the identity to `A` gives an edge of `FrOp n` from the
cube to `ℝ^n` with the framing `A`, carried by a rectilinear map, whose homotopy ends at the
differential followed by `A`. -/
theorem exists_edge_cube_lin {A : GLn n} (p : Path (1 : GLn n) A) (ρ : RectMap n) :
    ∃ (e : (FrOp.{w} n) _⦋1⦌)
      (f : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶ FrFam.single (Sum.inr (FramedManifold.lin A)))
      (ε : Emb1 (Sum.inl 1 : Piece n) (Sum.inr (FramedManifold.lin A))),
      e = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧ f.1 0 = Sum.inr ⟨0, ε⟩ ∧
      ∀ q : Fin 1 × Cube n, (ε.map q : Inf n) = (0, ρ.affine q.2.1) ∧
        ε.path (q, 1) = A * ρ.twist 1 :=
  ⟨_, FrFam.singleHom (Emb1.cubesInLin p (fun _ => ρ) (injective_linMap _ _)),
    Emb1.cubesInLin p (fun _ => ρ) (injective_linMap _ _), rfl, rfl, fun q => ⟨rfl, by
      change p 1 * rectPath (fun _ : Fin 1 => ρ) (q, 1) = _
      rw [p.target, rectPath_apply]
      rfl⟩⟩

/-- The interval has no framed embedding in the line with the reversed framing that is a
rectilinear map: such a map keeps the direction of the line. -/
theorem not_exists_emb1_cube_lin_neg (ρ : RectMap 1) :
    ¬ ∃ ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inr (FramedManifold.lin (-1 : GLn 1))),
      ε.map = linMap ((-1 : GLn 1) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) fun _ => ρ := by
  rintro ⟨ε, hε⟩
  have h := ε.2
  change IsEmb1 _ _ ε.map ε.path at h
  rw [hε] at h
  obtain ⟨-, -, h1⟩ := (isEmb1_linMap_iff (-1 : GLn 1) _ _).1 h
  have hd := ε.det_path_one_pos ((0, Cube.const 0 (by norm_num)) : Fin 1 × Cube 1)
  have heq : ((ε.path ((0, Cube.const 0 (by norm_num)), 1) : GLn 1) :
      (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) = (-ρ.scale 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
    ContinuousLinearMap.ext fun v => funext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [h1 0 (Cube.const 0 (by norm_num)) v]
      simp
  rw [heq, ContinuousLinearMap.det] at hd
  simp at hd
  linarith [ρ.scale_pos 0]

/-- A translation between `ℝ^n` with the framing `A` and `ℝ^n` with the framing `B` is framed
exactly when the paths start at the identity and end at `B * A⁻¹`: the change of coordinates is
from the framing of the source to the framing of the target. -/
theorem isEmb1_translation_lin_iff (A B : GLn n) (c : Fin n → ℝ)
    (γ : C((FramedManifold.lin A).support × I, GLn n)) :
    IsEmb1 (Sum.inr (FramedManifold.lin A)) (Sum.inr (FramedManifold.lin B))
        (linShift A B c : C((FramedManifold.lin A).support, (FramedManifold.lin B).support)) γ ↔
      (∀ p, γ (p, 0) = 1) ∧ ∀ p, γ (p, 1) = B * A⁻¹ :=
  isEmb1_linShift_iff A B c γ

/-- The topology of the space of framed embeddings of one piece in another: a family is
continuous exactly when its maps and its paths of matrices are continuous in the parameter and
the point together. -/
theorem continuous_emb1_iff {X : Type*} [TopologicalSpace X] {P Q : Piece n}
    {h : X → Emb1 P Q} :
    Continuous h ↔ Continuous (fun q : X × P.pts => (h q.1).map q.2) ∧
      Continuous fun q : X × (P.pts × I) => (h q.1).path q.2 :=
  Emb1.continuous_iff

/-- Any two translations of `ℝ^n` give homotopic edges of `FrOp n`. -/
theorem exists_two_simplex_translate (c c' : Fin n → ℝ) :
    ∃ S : (FrOp.{w} n) _⦋2⦌,
      (FrOp.{w} n).δ 0 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁
        (𝟙 (FrFam.single.{w} (Sum.inr (FramedManifold.lin (1 : GLn n)) : Piece n)))) ∧
      (FrOp.{w} n).δ 1 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom (Emb1.translate c))) ∧
      (FrOp.{w} n).δ 2 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (FrFam.singleHom (Emb1.translate c'))) := by
  have hj : Joined (FrFam.singleHom.{w} (Emb1.translate c))
      (FrFam.singleHom (Emb1.translate c')) :=
    ⟨{ toFun := fun t => FrFam.singleHom (Emb1.translate ((1 - (t : ℝ)) • c + (t : ℝ) • c'))
       continuous_toFun := FrFam.continuous_singleHom.comp (Emb1.continuous_translate.comp
         (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
           (continuous_subtype_val.smul continuous_const)))
       source' := by simp
       target' := by simp }⟩
  exact (CoherentNerve.exists_two_simplex_iff (C := FrFam.{w} n) _ _).2
    (by rw [FrFam.homEquiv'_eq, FrFam.homEquiv'_eq]
        exact (exists_edge_toSSet_iff_joined (TopCat.of
          (FrFam.single.{w} (Sum.inr (FramedManifold.lin (1 : GLn n))) ⟶
            FrFam.single (Sum.inr (FramedManifold.lin (1 : GLn n))))) _ _).2 hj)

/-- The union of `k` cubes represents the operations from `k` cubes, whatever the target, a
union of cubes or a framed manifold: every morphism from the family of `k` cubes to a family
with one member `Q` over the active map factors through exactly one embedding of the union in
`Q`, by the morphism that puts the cube with the index `c` in place `c`. -/
theorem existsUnique_hom_union_cubes (k : ℕ) (Q : Piece n)
    (f : FrFam.of.{w} (fun _ : Fin k => (Sum.inl 1 : Piece n)) ⟶ FrFam.single Q)
    (hf : FrFam.Hom.index f = fun _ => some 0) :
    ∃! ε : Emb1 (Sum.inl k : Piece n) Q, ∀ (c : Fin k) (e : Emb1 (Sum.inl 1 : Piece n) Q),
      f.1 c = Sum.inr ⟨0, e⟩ →
        ε.comp (Emb1.inclCubes (Equiv.sigmaUnique (Fin k) fun _ => Fin 1) c) = e := by
  let eqv := Equiv.sigmaUnique (Fin k) fun _ => Fin 1
  have hg : ∀ c, ∃ e : Emb1 (Sum.inl 1 : Piece n) Q, f.1 c = Sum.inr ⟨0, e⟩ := fun c => by
    have h := congrFun hf c
    rcases hc : f.1 c with u | ⟨j, e⟩
    · rw [FrFam.Hom.index, hc] at h
      exact absurd h.symm (Option.some_ne_none _)
    · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      exact ⟨e, rfl⟩
  choose g hg using hg
  have hd : ∀ i i', i ≠ i' → Disjoint (Set.range (g i).map) (Set.range (g i').map) :=
    fun i i' h => f.2 i i' 0 _ _ h (hg i) (hg i')
  refine ⟨Emb1.glueCubes eqv g hd, fun c e he => ?_, fun ε hε => ?_⟩
  · obtain rfl : g c = e :=
      eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hg c).symm.trans he))).2
    exact Emb1.glueCubes_comp_inclCubes eqv g hd c
  · exact Emb1.eq_glueCubes eqv g hd ε fun c => hε c _ (hg c)

/-- The union of two disjoint open parts of a framed manifold represents the operations from
the two parts: embeddings of the parts with disjoint images are the restrictions of exactly one
embedding of the union. -/
theorem existsUnique_emb1_union_manifolds {M : FramedManifold n} {U V : Set (Inf n)}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : Disjoint U V) {Q : Piece n}
    (a : Emb1 (Sum.inr (M.restrict U hU) : Piece n) Q)
    (b : Emb1 (Sum.inr (M.restrict V hV) : Piece n) Q)
    (hab : Disjoint (Set.range a.map) (Set.range b.map)) :
    ∃! e : Emb1 (Sum.inr (M.restrict (U ∪ V) (hU.union hV)) : Piece n) Q,
      e.comp (Emb1.ofPart M hU (hU.union hV) Set.subset_union_left) = a ∧
        e.comp (Emb1.ofPart M hV (hU.union hV) Set.subset_union_right) = b :=
  Emb1.existsUnique_glueParts hUV a b hab

/-- The two open half-spaces of `ℝ^(n+1)`, framed manifolds, give an edge to the part of
`ℝ^(n+1)` over their union that lies over the active map from `⟨2⟩` to `⟨1⟩`. -/
theorem exists_edge_over_fold_manifolds :
    ∃ (M : Fin 2 → FramedManifold (n + 1)) (N : FramedManifold (n + 1))
      (e : (FrOp.{w} (n + 1)) _⦋1⦌),
      (∀ (i : Fin 2) (y : Inf (n + 1)),
        y ∈ (M i).support ↔ y.1 = 0 ∧ ![y.2 0 < 0, 0 < y.2 0] i) ∧
      (FrOp.{w} (n + 1)).δ 1 e = FrOp.vertex (FrFam.of fun i => (Sum.inr (M i) : Piece (n + 1))) ∧
      (FrOp.{w} (n + 1)).δ 0 e = FrOp.vertex (FrFam.single (Sum.inr N)) ∧
      (FrOp.proj (n + 1)).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1) fun _ => some 0 := by
  let L : FramedManifold (n + 1) := FramedManifold.lin 1
  let H : Fin 2 → Set (Inf (n + 1)) := ![{y | y.2 0 < 0}, {y | 0 < y.2 0}]
  have hc : Continuous fun y : Inf (n + 1) => y.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have hH : ∀ i, IsOpen (H i) :=
    Fin.forall_fin_two.2 ⟨isOpen_lt hc continuous_const, isOpen_lt continuous_const hc⟩
  let M : Fin 2 → FramedManifold (n + 1) := fun i => L.restrict (H i) (hH i)
  let W : Set (Inf (n + 1)) := H 0 ∪ H 1
  have hsub : ∀ i, H i ⊆ W :=
    Fin.forall_fin_two.2 ⟨Set.subset_union_left, Set.subset_union_right⟩
  let N : FramedManifold (n + 1) := L.restrict W ((hH 0).union (hH 1))
  have hdisj : Disjoint (H 0) (H 1) :=
    Set.disjoint_left.2 fun y (h0 : y.2 0 < 0) (h1 : 0 < y.2 0) => lt_asymm h0 h1
  have hd : ∀ i i' : Fin 2, i ≠ i' → Disjoint
      (Set.range (Emb1.ofPart L (hH i) ((hH 0).union (hH 1)) (hsub i)).map)
      (Set.range (Emb1.ofPart L (hH i') ((hH 0).union (hH 1)) (hsub i')).map) := by
    intro i i' hne
    have h : Disjoint (H i) (H i') := by
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hne
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hne
    rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    exact Set.disjoint_left.1 h ((L.mem_support_restrict_iff (hH i) _).1 x.2).2
      ((congrArg Subtype.val hx' :) ▸ ((L.mem_support_restrict_iff (hH i') _).1 x'.2).2)
  let f : FrFam.of.{w} (fun i => (Sum.inr (M i) : Piece (n + 1))) ⟶
      FrFam.single (Sum.inr N) :=
    ⟨fun i => Sum.inr ⟨0, Emb1.ofPart L (hH i) ((hH 0).union (hH 1)) (hsub i)⟩,
      fun i i' j e e' hne h h' => by
        obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
        obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2
        obtain rfl := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
        exact hd i i' hne⟩
  refine ⟨M, N, (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f), fun i y => ?_,
    FrOp.δ_one_ofNerve_app_mk₁ f, FrOp.δ_zero_ofNerve_app_mk₁ f, FrOp.proj_app_edge f⟩
  rw [L.mem_support_restrict_iff]
  refine and_congr FrGraph.mem_support_lin_iff ?_
  fin_cases i <;> exact Iff.rfl

/-- The homotopy of framings of an embedding of cubes in cubes ends at the differential. -/
theorem path_one_eq_fderiv {k l : ℕ} (ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l)) (c : Fin k)
    (g : (Fin n → ℝ) → Fin n → ℝ) (hg : Differentiable ℝ g)
    (h : ∀ x : Cube n, (ε.map (c, x)).2.1 = g x.1) (y : Cube n) :
    ((ε.path ((c, y), 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ g y.1 :=
  ContinuousLinearMap.ext fun v =>
    ε.path_one_apply_of_hasFDerivAt c y (hg y.1).hasFDerivAt h v

/-- The reflection of the interval is no embedding, whatever the homotopy: a framed embedding
preserves the orientation of the framings. -/
theorem not_exists_emb1_negMap :
    ¬ ∃ ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1), ε.map = negMap := by
  rintro ⟨ε, hε⟩
  have hd := ε.det_path_one_pos (0, Cube.const 0 (by norm_num))
  have h := path_one_eq_fderiv ε 0 (fun x => -x) (fun x => differentiableAt_id.neg)
    (fun x => by rw [hε]; rfl) (Cube.const 0 (by norm_num))
  rw [h] at hd
  have h2 : fderiv ℝ (fun x : Fin 1 → ℝ => -x) (Cube.const 0 (by norm_num) : Cube 1).1 =
      -ContinuousLinearMap.id ℝ (Fin 1 → ℝ) :=
    (hasFDerivAt_id _).neg.fderiv
  rw [h2, ContinuousLinearMap.det] at hd
  have h3 : ((-ContinuousLinearMap.id ℝ (Fin 1 → ℝ) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) :
      (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) = (-1 : ℝ) • LinearMap.id := by
    ext v i
    simp
  rw [h3, LinearMap.det_smul] at hd
  simp at hd
  linarith

/-- No edge of `FrOp 1` from the interval to itself is carried by the reflection `x ↦ -x`,
whatever its path of matrices: the reflection of the interval is an open embedding, but reverses
the framing. -/
theorem not_exists_edge_negMap :
    ¬ ∃ (e : (FrOp.{w} 1) _⦋1⦌)
      (f : FrFam.single.{w} (Sum.inl 1 : Piece 1) ⟶ FrFam.single (Sum.inl 1))
      (ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1)),
      e = (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        f.1 0 = Sum.inr ⟨0, ε⟩ ∧ ε.map = negMap :=
  fun ⟨_, _, ε, _, _, h⟩ => not_exists_emb1_negMap ⟨ε, h⟩

/-- Embeddings are smooth: a map of the interval into itself that is `x ↦ (2 x + x |x|) / 4`,
which has a continuous positive derivative but no second derivative at `0`, is no embedding,
whatever the homotopy. -/
theorem not_exists_emb1_not_smooth (j : C(Fin 1 × Cube 1, Fin 1 × Cube 1))
    (hj : ∀ p, (j p).2.1 0 = (2 * p.2.1 0 + p.2.1 0 * |p.2.1 0|) / 4) :
    ¬ ∃ ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1), ε.map = j := by
  rintro ⟨ε, rfl⟩
  obtain ⟨r, f, hf, hy⟩ := (isEmb1_inl_iff.1 ε.2).2.2 0
  let h : ℝ → ℝ := fun t => (f fun _ => t).2 0
  have hc : IsOpen (Set.Ioo (-1 : ℝ) 1) := isOpen_Ioo
  have hsm : ContDiffOn ℝ ∞ h (Set.Ioo (-1) 1) :=
    ((contDiff_apply ℝ ℝ (0 : Fin 1)).comp contDiff_snd).comp_contDiffOn
      (hf.comp (contDiff_pi.2 fun _ => contDiff_id).contDiffOn
        fun t ht _ => abs_lt.2 ⟨ht.1, ht.2⟩)
  have hval : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, h t = (2 * t + t * |t|) / 4 := fun t ht => by
    have h1 := (hy ⟨fun _ => t, fun _ => abs_lt.2 ⟨ht.1, ht.2⟩⟩).1
    exact (congrArg (fun z => z.2 0) h1).symm.trans (hj _)
  have h2 : DifferentiableAt ℝ (deriv h) 0 :=
    ((hsm.deriv_of_isOpen hc (m := 1) (WithTop.coe_le_coe.2 le_top)).contDiffAt
      (hc.mem_nhds (by norm_num))).differentiableAt one_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => t * |t|) (2 * |t|) t := fun t => by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).neg.congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds ht) fun x (hx : x < 0) => ?_)).congr_deriv ?_
      · simp [abs_of_neg hx]
      · simp [abs_of_neg ht]; ring
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      simp only [zero_add, abs_zero, mul_zero, sub_zero, smul_eq_mul]
      have h0 : Filter.Tendsto (fun x : ℝ => |x|) (𝓝[≠] 0) (𝓝 0) :=
        (continuous_abs.tendsto' 0 0 abs_zero).mono_left nhdsWithin_le_nhds
      exact h0.congr' (eventually_nhdsWithin_of_forall fun x hx => by
        change |x| = x⁻¹ * (x * |x|)
        rw [← mul_assoc, inv_mul_cancel₀ hx, one_mul])
    · refine (((hasDerivAt_id t).mul (hasDerivAt_id t)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds ht) fun x (hx : 0 < x) => ?_)).congr_deriv ?_
      · simp [abs_of_pos hx]
      · simp [abs_of_pos ht]; ring
  have hderiv : deriv h =ᶠ[𝓝 0] fun t => (1 + |t|) / 2 :=
    Filter.eventually_of_mem (hc.mem_nhds (by norm_num)) fun t ht => by
      have he : h =ᶠ[𝓝 t] fun t => (2 * t + t * |t|) / 4 :=
        Filter.eventually_of_mem (hc.mem_nhds ht) hval
      have hh : HasDerivAt (fun t : ℝ => (2 * t + t * |t|) / 4) ((2 * 1 + 2 * |t|) / 4) t :=
        (((hasDerivAt_id t).const_mul (2 : ℝ)).add (hd t)).div_const 4
      rw [he.deriv_eq, hh.deriv]
      ring
  have h3 := ((h2.congr_of_eventuallyEq hderiv.symm).const_mul (2 : ℝ)).sub_const (1 : ℝ)
  refine not_differentiableAt_abs_zero (h3.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_))
  ring

/-- The morphism from `k` copies of the cube to the cube given by rectilinear embeddings of
the cube with pairwise disjoint images. -/
noncomputable def rectHom {k : ℕ} (ρ : Fin k → RectMap n)
    (h : ∀ i i', i ≠ i' → Disjoint (Set.range (ρ i).apply) (Set.range (ρ i').apply)) :
    FrFam.of.{w} (fun _ : Fin k => (Sum.inl 1 : Piece n)) ⟶ FrFam.single (Sum.inl 1) :=
  ⟨fun i => Sum.inr ⟨0, Emb1.ofRect (ρ i)⟩, fun i i' j e e' hne h1 h2 => by
    obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) j 0
    obtain rfl : Emb1.ofRect (ρ i) = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h1)).2
    obtain rfl : Emb1.ofRect (ρ i') = e' := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h2)).2
    rw [Set.disjoint_left]
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact Set.disjoint_left.1 (h i i' hne) ⟨p.2, rfl⟩ ⟨q.2, congrArg Prod.snd hq⟩⟩

/-- The multiplication: the two halves `(-1, 0)^(n+1)` and `(0, 1)^(n+1)` of the diagonal of
the cube give a morphism from the family of two cubes to the family of one cube. -/
theorem exists_hom_lower_upper :
    ∃ f : FrFam.of.{w} (fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1))) ⟶
        FrFam.single (Sum.inl 1),
      ∀ i, f.1 i = Sum.inr ⟨0, Emb1.ofRect (![RectMap.lower, RectMap.upper] i)⟩ := by
  refine ⟨rectHom _ fun i i' hne => ?_, fun _ => rfl⟩
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨y', hy'⟩
  have h3 := congrArg (fun z : Cube (n + 1) => z.1 0) hy'
  have hl := RectMap.apply_lower_lt (n := n + 1)
  have hu := RectMap.apply_upper_pos (n := n + 1)
  fin_cases i <;> fin_cases i'
  · exact hne rfl
  · exact absurd h3.symm (ne_of_lt ((hl y 0).trans (hu y' 0)))
  · exact absurd h3 (ne_of_lt ((hl y' 0).trans (hu y 0)))
  · exact hne rfl

/-- The fold is not a morphism: no morphism from the family of two cubes to the family of one
cube embeds both cubes by the identity, as the images have to be disjoint. -/
theorem not_exists_hom_fold :
    ¬ ∃ f : FrFam.of.{w} (fun _ : Fin 2 => (Sum.inl 1 : Piece n)) ⟶ FrFam.single (Sum.inl 1),
      ∀ i, f.1 i = Sum.inr ⟨0, Emb1.id _⟩ := by
  rintro ⟨f, hf⟩
  have hd := f.2 0 1 0 (Emb1.id _) (Emb1.id _) (show (0 : Fin 2) ≠ 1 by decide) (hf 0) (hf 1)
  exact Set.disjoint_left.1 hd ⟨(0, Cube.const 0 (by norm_num)), rfl⟩
    ⟨(0, Cube.const 0 (by norm_num)), rfl⟩

/-- The morphisms of the one cube to itself given by any two rectilinear embeddings are joined
by a path in the space of morphisms. -/
theorem exists_joined_ofRect (ρ ρ' : RectMap n) :
    ∃ f g : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶ FrFam.single (Sum.inl 1),
      f.1 0 = Sum.inr ⟨0, Emb1.ofRect ρ⟩ ∧ g.1 0 = Sum.inr ⟨0, Emb1.ofRect ρ'⟩ ∧ Joined f g :=
  ⟨FrFam.singleHom (Emb1.ofRect ρ), FrFam.singleHom (Emb1.ofRect ρ'), rfl, rfl,
    ⟨{ toFun := fun t => FrFam.singleHom (Emb1.ofRect (RectMap.lerp ρ ρ' t))
       continuous_toFun := FrFam.continuous_singleHom.comp
         (Emb1.continuous_ofRect.comp (RectMap.continuous_lerp ρ ρ'))
       source' := by rw [RectMap.lerp_zero]
       target' := by rw [RectMap.lerp_one] }⟩⟩

/-- Two morphisms of families are homotopic edges of `FrOp n`, the faces of a 2-simplex whose
third face is the edge of an identity, exactly when a path joins them in the space of
morphisms: the simplices of dimension 2 carry the paths of the spaces of morphisms. -/
theorem exists_two_simplex_iff_joined {X Y : FrFam.{w} n} (f g : X ⟶ Y) :
    (∃ S : (FrOp.{w} n) _⦋2⦌,
        (FrOp.{w} n).δ 0 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 Y)) ∧
        (FrOp.{w} n).δ 1 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
        (FrOp.{w} n).δ 2 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g)) ↔
      Joined f g := by
  refine (CoherentNerve.exists_two_simplex_iff (C := FrFam.{w} n) f g).trans ?_
  rw [FrFam.homEquiv'_eq, FrFam.homEquiv'_eq]
  exact exists_edge_toSSet_iff_joined (TopCat.of (X ⟶ Y)) f g

/-- Two edges between families with one member are homotopic exactly when a deformation joins
the two embeddings whose maps and whose homotopies of framings are continuous in the parameter
and the point together: the space of embeddings is topologised on both coordinates. -/
theorem exists_two_simplex_singleHom_iff {P Q : Piece n} (ε ε' : Emb1 P Q) :
    (∃ S : (FrOp.{w} n) _⦋2⦌,
        (FrOp.{w} n).δ 0 S = (FrOp.ofNerve n).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (FrFam.single.{w} Q))) ∧
        (FrOp.{w} n).δ 1 S = (FrOp.ofNerve n).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε)) ∧
        (FrOp.{w} n).δ 2 S = (FrOp.ofNerve n).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε'))) ↔
      ∃ H : I → Emb1 P Q, H 0 = ε ∧ H 1 = ε' ∧
        Continuous (fun q : I × P.pts => (H q.1).map q.2) ∧
        Continuous fun q : I × (P.pts × I) => (H q.1).path q.2 := by
  refine (exists_two_simplex_iff_joined _ _).trans ⟨?_, ?_⟩
  · rintro ⟨p⟩
    have hidx : ∀ t, FrFam.Hom.index (p t) = FrFam.Hom.index (p 0) := fun t =>
      ((FrFam.isLocallyConstant_hom_index _ _).comp_continuous p.continuous).apply_eq_of_preconnectedSpace
        t 0
    have hmem : ∀ t, ∃ e : Emb1 P Q, FrFam.singleHom.{w} e = p t := fun t => by
      have h : ((p t).1 0).index = some 0 := by
        have h' := congrFun (hidx t) 0
        rw [p.source] at h'
        exact h'
      rcases hs : (p t).1 0 with u | ⟨j, e⟩
      · rw [hs] at h
        exact absurd h.symm (Option.some_ne_none _)
      · obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
        refine ⟨e, Subtype.ext (funext fun i => ?_)⟩
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hs.symm
    choose H hH using hmem
    have hc : Continuous H := FrFam.isEmbedding_singleHom.{w}.continuous_iff.2 <| by
      rw [show FrFam.singleHom.{w} ∘ H = ⇑p from funext hH]
      exact p.continuous
    exact ⟨H, FrFam.singleHom_injective ((hH 0).trans p.source),
      FrFam.singleHom_injective ((hH 1).trans p.target), Emb1.continuous_iff.1 hc⟩
  · rintro ⟨H, rfl, rfl, hH⟩
    exact ⟨⟨⟨fun t => FrFam.singleHom (H t),
      FrFam.continuous_singleHom.comp (Emb1.continuous_iff.2 hH)⟩, rfl, rfl⟩⟩

/-- The edges of `FrOp n` given by any two rectilinear embeddings of the cube in itself are
homotopic: they are the faces of a 2-simplex whose third face is the edge of the identity of
the cube.  So `FrOp n` has simplices that the nerve of the category of families lacks. -/
theorem exists_two_simplex_ofRect (ρ ρ' : RectMap n) :
    ∃ (f g : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶ FrFam.single (Sum.inl 1))
      (S : (FrOp.{w} n) _⦋2⦌),
      f.1 0 = Sum.inr ⟨0, Emb1.ofRect ρ⟩ ∧ g.1 0 = Sum.inr ⟨0, Emb1.ofRect ρ'⟩ ∧
      (FrOp.{w} n).δ 0 S = (FrOp.ofNerve n).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (𝟙 (FrFam.single.{w} (Sum.inl 1 : Piece n)))) ∧
      (FrOp.{w} n).δ 1 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∧
      (FrOp.{w} n).δ 2 S = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
  obtain ⟨f, g, hf, hg, hfg⟩ := exists_joined_ofRect.{w} ρ ρ'
  obtain ⟨S, h0, h1, h2⟩ := (exists_two_simplex_iff_joined f g).2 hfg
  exact ⟨f, g, S, hf, hg, h0, h1, h2⟩

/-! ### The structure map -/

/-- The structure map sends the vertex of a family to the pointed set of its indices. -/
theorem proj_app_vertex_eq (X : FrFam.{w} n) :
    (FrOp.proj n).app _ (FrOp.vertex X) = NFin.pt X.card :=
  FrOp.proj_app_vertex _

/-- The structure map sends the edge of a morphism of families to the edge of its index
map. -/
theorem proj_app_edge_eq {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.proj n).app (op ⦋1⦌) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ ((FrFam.indexFunctor n).map f) :=
  FrOp.proj_app_edge f

/-- The structure map sends the edge of a morphism to the map of pointed sets that takes `i` to
the index of the member in which the member `i` is embedded, or to the base point. -/
theorem proj_app_edge_index {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.proj n).app (op ⦋1⦌) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.card) (X₁ := FinPtd.of Y.card)
        (fun i => FrFam.Hom.index f i) :=
  FrOp.proj_app_edge f

/-- Over the map `ρ^i` from `⟨k⟩` to `⟨1⟩` that keeps only the point `i`, every family has an
edge to its member with the index `i`, which is the identity on this member. -/
theorem exists_hom_over_projection (X : FrFam.{w} n) (i : Fin X.card) :
    ∃ f : X ⟶ FrFam.single (X.piece i), f.1 i = Sum.inr ⟨0, Emb1.id _⟩ ∧
      (FrOp.proj n).app (op ⦋1⦌) ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        ComposableArrows.mk₁ (X₀ := FinPtd.of X.card) (X₁ := FinPtd.of 1)
          (fun i' => if i' = i then some 0 else none) := by
  let s : ∀ i' : Fin X.card, FrFam.Slot (X.piece i') (FrFam.single.{w} (X.piece i)) := fun i' =>
    if h : i' = i then Sum.inr ⟨0, h ▸ Emb1.id _⟩ else Sum.inl PUnit.unit
  have hs : FrFam.Slot.IsDisjoint (X := X) (Y := FrFam.single (X.piece i)) s :=
    fun a b j e e' hab ha hb => by
      have h1 : a = i := by
        by_contra h
        simp only [s, dif_neg h] at ha
        exact Sum.inl_ne_inr ha
      have h2 : b = i := by
        by_contra h
        simp only [s, dif_neg h] at hb
        exact Sum.inl_ne_inr hb
      exact absurd (h1.trans h2.symm) hab
  refine ⟨⟨s, hs⟩, dif_pos rfl, (proj_app_edge_index _).trans ?_⟩
  refine congrArg (fun g => ComposableArrows.mk₁ (X₀ := FinPtd.of.{w} X.card)
    (X₁ := FinPtd.of.{w} 1) g) (funext fun i' => ?_)
  change (s i').index = _
  by_cases h : i' = i
  · simp only [s, dif_pos h, if_pos h]
    rfl
  · simp only [s, dif_neg h, if_neg h]
    rfl

/-- The embeddings of a point in a point are all equal. -/
theorem subsingleton_emb1_point :
    Subsingleton (Emb1 (Sum.inl 1 : Piece 0) (Sum.inl 1)) := by
  have hc : Subsingleton (Cube 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
  exact ⟨fun e e' => Emb1.ext
    (ContinuousMap.ext fun p => show e.map p = (e'.map p : Fin 1 × Cube 0) from Subsingleton.elim _ _)
    (ContinuousMap.ext fun _ =>
      Units.ext (ContinuousLinearMap.ext fun _ => funext fun a => a.elim0))⟩

/-- Between families of points the morphisms over a map of pointed sets `α` are unique, and
there is one exactly when no two points other than those sent to the base point have the same
image: in dimension `0` the maps of pointed sets that occur are those with fibres of at most
one element away from the base point. -/
theorem existsUnique_hom_points_iff {k l : ℕ} (α : Fin k → Option (Fin l)) :
    (∃! f : FrFam.of.{w} (fun _ : Fin k => (Sum.inl 1 : Piece 0)) ⟶
        FrFam.of (fun _ : Fin l => (Sum.inl 1 : Piece 0)), FrFam.Hom.index f = α) ↔
      ∀ i i', α i ≠ none → α i = α i' → i = i' := by
  have hc : Subsingleton (Cube 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
  constructor
  · rintro ⟨f, rfl, -⟩ i i' hne heq
    by_contra hii'
    rcases hi : f.1 i with u | ⟨j, e⟩
    · exact hne (by rw [FrFam.Hom.index, hi]; rfl)
    rcases hi' : f.1 i' with u | ⟨j', e'⟩
    · rw [FrFam.Hom.index, FrFam.Hom.index, hi, hi'] at heq
      exact absurd heq (Option.some_ne_none _)
    obtain rfl : j = j' := by
      rw [FrFam.Hom.index, FrFam.Hom.index, hi, hi'] at heq
      exact Option.some_injective _ heq
    refine Set.disjoint_left.1 (f.2 i i' j e e' hii' hi hi') ⟨(0, Cube.const 0 (by norm_num)), rfl⟩
      ⟨(0, Cube.const 0 (by norm_num)), ?_⟩
    exact show (e'.map _ : Fin 1 × Cube 0) = e.map _ from Subsingleton.elim _ _
  · intro h
    let s : ∀ i : Fin k, FrFam.Slot (Sum.inl 1 : Piece 0)
        (FrFam.of.{w} fun _ : Fin l => (Sum.inl 1 : Piece 0)) := fun i =>
      FrFam.Slot.ofOption (α i) fun _ => some (Emb1.id _)
    have hd : FrFam.Slot.IsDisjoint (X := FrFam.of fun _ : Fin k => (Sum.inl 1 : Piece 0))
        (Y := FrFam.of.{w} fun _ : Fin l => (Sum.inl 1 : Piece 0)) s := by
      refine FrFam.Slot.isDisjoint_ofOption (X := FrFam.of fun _ : Fin k => (Sum.inl 1 : Piece 0))
        (Y := FrFam.of.{w} fun _ : Fin l => (Sum.inl 1 : Piece 0))
        α (fun _ _ => some (Emb1.id (Sum.inl 1 : Piece 0))) ?_
      intro i i' j _ _ hii' hi hi' _ _
      exact absurd (h i i' (fun h0 => Option.some_ne_none j (hi.symm.trans h0))
        (hi.trans hi'.symm)) hii'
    refine ⟨⟨s, hd⟩,
      funext fun i => FrFam.Slot.index_ofOption _ _ fun j _ => Option.some_ne_none _, ?_⟩
    intro f hf
    refine Subtype.ext (funext fun i => ?_)
    change f.1 i = FrFam.Slot.ofOption (α i) _
    have hi : (f.1 i).index = α i := congrFun hf i
    rcases hfi : f.1 i with u | ⟨j, e⟩
    · rw [hfi] at hi
      rw [← hi]
      rfl
    · rw [hfi] at hi
      rw [← hi]
      exact congrArg Sum.inr (congrArg (Sigma.mk j) (subsingleton_emb1_point.elim _ _))

/-- Two cubes of dimension `0`, which are points, do not have disjoint images in one cube: no
edge of `FrOp 0` from the family of two cubes to the family of one cube lies over the map of
pointed sets from `⟨2⟩` to `⟨1⟩` that sends both points to the point.  So the fold gives no
edge. -/
theorem not_exists_edge_over_fold :
    ¬ ∃ e : (FrOp.{w} 0) _⦋1⦌,
      (FrOp.{w} 0).δ 1 e = FrOp.vertex (FrFam.of fun _ : Fin 2 => (Sum.inl 1 : Piece 0)) ∧
      (FrOp.{w} 0).δ 0 e = FrOp.vertex (FrFam.single (Sum.inl 1)) ∧
      (FrOp.proj 0).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1) fun _ => some 0 := by
  rintro ⟨e, h₁, h₀, hp⟩
  obtain ⟨f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ e h₁ h₀
  rw [FrOp.proj_app_edge] at hp
  have hi : FrFam.Hom.index f = fun _ => some 0 :=
    (Arrow.mk_inj (FinPtd.of.{w} 2) (FinPtd.of 1) (f := (FrFam.indexFunctor 0).map f)
      (g := fun _ => some 0)).1 (congrArg ComposableArrows.arrowEquiv hp)
  rcases h0 : f.1 0 with u | ⟨j, e₀⟩
  · have h := congrFun hi 0
    rw [FrFam.Hom.index, h0] at h
    cases h
  rcases h1 : f.1 1 with u | ⟨j', e₁⟩
  · have h := congrFun hi 1
    rw [FrFam.Hom.index, h1] at h
    cases h
  obtain rfl : j = j' := Subsingleton.elim (α := Fin 1) _ _
  have hd := f.2 0 1 j e₀ e₁ (by decide) h0 h1
  have hs : Subsingleton (Fin 1 × Cube 0) := inferInstance
  exact Set.disjoint_left.1 hd ⟨(0, Cube.const 0 (by norm_num)), rfl⟩
    ⟨(0, Cube.const 0 (by norm_num)), hs.elim _ _⟩

/-- The index map of the multiplication sends both cubes to the one cube: the multiplication
lies over the active map from `⟨2⟩` to `⟨1⟩`. -/
theorem index_hom_lower_upper
    (f : FrFam.of.{w} (fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1))) ⟶ FrFam.single (Sum.inl 1))
    (hf : ∀ i, f.1 i = Sum.inr ⟨0, Emb1.ofRect (![RectMap.lower, RectMap.upper] i)⟩) :
    FrFam.Hom.index f = fun _ => some 0 :=
  funext fun i => by
    change (f.1 i).index = _
    rw [hf i]
    rfl

/-- The multiplication: in positive dimension an edge of `FrOp (n + 1)` goes from the family of
two cubes to the family of one cube over the map of pointed sets from `⟨2⟩` to `⟨1⟩` that sends
both points to the point. -/
theorem exists_edge_over_fold :
    ∃ e : (FrOp.{w} (n + 1)) _⦋1⦌,
      (FrOp.{w} (n + 1)).δ 1 e =
          FrOp.vertex (FrFam.of fun _ : Fin 2 => (Sum.inl 1 : Piece (n + 1))) ∧
      (FrOp.{w} (n + 1)).δ 0 e = FrOp.vertex (FrFam.single (Sum.inl 1)) ∧
      (FrOp.proj (n + 1)).app (op ⦋1⦌) e =
        ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1) fun _ => some 0 := by
  obtain ⟨f, hf⟩ := exists_hom_lower_upper.{w} (n := n)
  refine ⟨(FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ f),
    FrOp.δ_one_ofNerve_app_mk₁ f, FrOp.δ_zero_ofNerve_app_mk₁ f, ?_⟩
  rw [FrOp.proj_app_edge f]
  exact congrArg (fun a => ComposableArrows.mk₁ (X₀ := FinPtd.of 2) (X₁ := FinPtd.of 1) a)
    (index_hom_lower_upper f hf)

/-- A vertex of `FrOp n` lies over the pointed set `⟨1⟩` exactly when its family has one
member. -/
theorem proj_app_eq_pt_one_iff (v : (FrOp.{w} n) _⦋0⦌) :
    (FrOp.proj n).app _ v = NFin.pt 1 ↔ (FrOp.family v).card = 1 := by
  rw [FrOp.proj_app_vertex]
  exact ⟨fun h => congrArg ULift.down ((nerveEquiv (C := FinPtd.{w})).symm.injective h),
    fun h => by rw [h]⟩

/-- The fibre of `FrOp n` over `⟨1⟩` is the homotopy coherent nerve of the topological category
underlying the operad, the category of pieces and framed embeddings. -/
theorem bijOn_nerveMap_underlying (d : SimplexCategoryᵒᵖ) :
    Set.BijOn ((EmbClass.nerveMap.{w} (EmbClass.all n)).app d) Set.univ
      ((InfinityCat.underlying (FrOp.proj.{w} n)).obj d) := by
  rw [← range_nerveMap_all d, ← Set.image_univ]
  exact (EmbClass.nerveMap_app_injective _ d).injOn.bijOn_image

/-! ### Families and their morphisms -/

/-- The map from the nerve of the category of families is injective on simplices. -/
theorem injective_ofNerve_app (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((FrOp.ofNerve.{w} n).app d) :=
  FrOp.ofNerve_app_injective d

/-- The map from the nerve of the category of families is bijective on vertices. -/
theorem bijective_ofNerve_app_zero :
    Function.Bijective ((FrOp.ofNerve.{w} n).app (op ⦋0⦌)) :=
  ⟨FrOp.ofNerve_app_injective _, fun v => ⟨nerveEquiv.symm (FrOp.family v), FrOp.vertex_family v⟩⟩

/-- The map from the nerve of the category of families is bijective on edges. -/
theorem bijective_ofNerve_app_one :
    Function.Bijective ((FrOp.ofNerve.{w} n).app (op ⦋1⦌)) :=
  ⟨FrOp.ofNerve_app_injective _, fun e => by
    obtain ⟨X, Y, f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁ e
    exact ⟨_, rfl⟩⟩

/-- The edge of a morphism of families goes from the vertex of its source to the vertex of its
target. -/
theorem δ_ofNerve_app_mk₁ {X Y : FrFam.{w} n} (f : X ⟶ Y) :
    (FrOp.{w} n).δ 1 ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = FrOp.vertex X ∧
      (FrOp.{w} n).δ 0 ((FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
        FrOp.vertex Y :=
  ⟨FrOp.δ_one_ofNerve_app_mk₁ f, FrOp.δ_zero_ofNerve_app_mk₁ f⟩

/-- A family is the family of its vertex. -/
theorem family_vertex_eq (X : FrFam.{w} n) : FrOp.family (FrOp.vertex X) = X :=
  FrOp.family_vertex X

/-- Followed by the structure map, the map from the nerve of the category of families is the
nerve of the functor that sends a family to its index set. -/
theorem ofNerve_comp_proj_eq :
    FrOp.ofNerve.{w} n ≫ FrOp.proj n = nerveMap (FrFam.indexFunctor.{w} n) :=
  FrOp.ofNerve_comp_toNerve _

/-- In the simplex of a chain of morphisms of families every point of every simplex of the
coherence data from the place `i` to the place `j` is the composite of the chain from `i` to
`j`: the coherence data are constant. -/
theorem simplexMap_ofNerve_app {m : ℕ} (x : ComposableArrows (FrFam.{w} n) m)
    (i j : SimplicialThickening (ULift (Fin (m + 1)))) (h : i.as ≤ j.as) (d : SimplexCategoryᵒᵖ)
    (e : (i ⟶[SSet] j).obj d) (t : stdSimplex ℝ (Fin (d.unop.len + 1))) :
    FrFam.simplexMap
        ((((FrOp.ofNerve n).app (op ⦋m⦌) x :
          EnrichedFunctor SSet (SimplicialThickening (ULift (Fin (m + 1)))) (FrFam.{w} n)).map
            i j).app d e) t =
      x.map (homOfLE (show i.as.down ≤ j.as.down from h)) :=
  FrFam.simplexMap_constSimplex (x.map (homOfLE (show i.as.down ≤ j.as.down from h))) d t

/-- The map from the nerve is not onto the 2-simplices in positive dimension, whether the
members are cubes or framed manifolds: a path between two translations of `ℝ^(n+1)` is a
2-simplex that no chain of two morphisms gives. -/
theorem not_surjective_ofNerve_app_two :
    ¬ Function.Surjective ((FrOp.ofNerve.{w} (n + 1)).app (op ⦋2⦌)) := by
  intro hs
  obtain ⟨S, h0, h1, h2⟩ :=
    exists_two_simplex_translate.{w} (0 : Fin (n + 1) → ℝ) (fun _ => 1)
  obtain ⟨x, rfl⟩ := hs S
  have inj := FrOp.ofNerve_app_injective (n := n + 1) (op ⦋1⦌ : SimplexCategoryᵒᵖ)
  have hδ := fun k : Fin 3 => SSet.δ_naturality_apply (FrOp.ofNerve.{w} (n + 1)) k x
  have e0 := inj ((hδ 0).trans h0)
  have e1 := inj ((hδ 1).trans h1)
  have e2 := inj ((hδ 2).trans h2)
  have key := (nerve.nonempty_compStruct_iff _ _ _).1 ⟨⟨x, e2, e0, e1⟩⟩
  rw [Category.comp_id] at key
  have he := FrFam.singleHom_injective key
  let p : (FramedManifold.lin (1 : GLn (n + 1))).support :=
    FrGraph.linHomeomorph ((1 : GLn (n + 1)) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) 0
  have h3 := congrArg (fun ε => (Subtype.val (ε.map p)).2 0) he
  change (Subtype.val ((Emb1.translate fun _ => (1 : ℝ)).map p)).2 0 =
    (Subtype.val ((Emb1.translate 0).map p)).2 0 at h3
  rw [Emb1.translate_map_coe, Emb1.translate_map_coe] at h3
  exact one_ne_zero (add_left_cancel (a := p.1.2 0) (b := (1 : ℝ)) (c := 0) h3)

/-- The discrete case: a simplex of `FrOp n` between whose vertices the spaces of morphisms
are discrete comes from the nerve of the category of families. -/
theorem mem_range_ofNerve_of_discreteTopology (d : SimplexCategoryᵒᵖ) (S : (FrOp.{w} n).obj d)
    (h : ∀ i j, DiscreteTopology (S.obj i ⟶ S.obj j)) :
    S ∈ Set.range ((FrOp.ofNerve n).app d) :=
  CoherentNerve.exists_ofNerve_app_eq_of_discrete d S fun i j d' s => by
    have := h i j
    obtain ⟨f, hf⟩ := TopCat.toSSet_simplex_eq_const (TopCat.of (S.obj i ⟶ S.obj j)) d' s
    refine ⟨f, hf.trans ?_⟩
    unfold CoherentNerve.constSimplex
    rw [FrFam.homEquiv'_eq]
    rfl

/-- In dimension `0` the spaces of morphisms between families of unions of points are finite
and discrete, so the nerve of the category of families has all simplices between them. -/
theorem mem_range_ofNerve_points (d : SimplexCategoryᵒᵖ) (S : (FrOp.{w} 0).obj d)
    (hS : ∀ i k, ((S.obj i).piece k).isLeft) : S ∈ Set.range ((FrOp.ofNerve 0).app d) := by
  refine mem_range_ofNerve_of_discreteTopology d S fun i j => ?_
  have hc : Subsingleton (Cube 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
  have hg : Subsingleton (GLn 0) :=
    ⟨fun a b => Units.ext (ContinuousLinearMap.ext fun _ => funext fun i => i.elim0)⟩
  have key : ∀ P Q : Piece 0, P.isLeft → Q.isLeft → DiscreteTopology (Emb1 P Q) := by
    intro P Q hP hQ
    obtain ⟨k, rfl⟩ := Sum.isLeft_iff.1 hP
    obtain ⟨l, rfl⟩ := Sum.isLeft_iff.1 hQ
    have : Finite (Emb1 (Sum.inl k : Piece 0) (Sum.inl l)) :=
      Finite.of_injective (fun e => (⇑e.map : Fin k × Cube 0 → Fin l × Cube 0))
        fun e e' h => Emb1.ext (DFunLike.coe_injective h)
          (ContinuousMap.ext fun _ => Subsingleton.elim _ _)
    have : T1Space (Emb1 (Sum.inl k : Piece 0) (Sum.inl l)) :=
      inferInstanceAs (T1Space {e : C(Fin k × Cube 0, Fin l × Cube 0) ×
        C((Fin k × Cube 0) × I, GLn 0) // IsEmb1 (Sum.inl k) (Sum.inl l) e.1 e.2})
    infer_instance
  have h1 : ∀ a b, DiscreteTopology (Emb1 ((S.obj i).piece a) ((S.obj j).piece b)) := fun a b =>
    key _ _ (hS i a) (hS j b)
  exact inferInstanceAs (DiscreteTopology
    {f : ∀ a : Fin (S.obj i).card, FrFam.Slot ((S.obj i).piece a) (S.obj j) //
      FrFam.Slot.IsDisjoint f})

/-! ### Disjoint unions of cubes -/

/-- A family with one member determines its member. -/
theorem single_injective :
    Function.Injective (FrFam.single.{w} : Piece n → FrFam.{w} n) := fun _ _ h =>
  congrFun (eq_of_heq (Sigma.mk.inj h).2) 0

/-- The vertex of a family lies in the ∞-category of unions of cubes exactly when the family has one member,
which is a disjoint union of cubes. -/
theorem vertex_mem_cubeUnions_iff (X : FrFam.{w} n) :
    FrOp.vertex X ∈ (CubeUnions.{w} n).obj (op ⦋0⦌) ↔
      ∃ k : ℕ, X = FrFam.single (Sum.inl k) := by
  have hr : FrOp.vertex X ∈ (FrOp.rectilinearPart n).obj (op ⦋0⦌) ↔
      FrFam.Hom.IsRectilinear (𝟙 X) := by
    refine (FrOp.ofNerve_app_mem_rectilinearPart_iff _).trans
      ⟨fun h => ?_, fun h a b hab => ?_⟩
    · exact h 0 0 le_rfl
    · obtain rfl : a = b := Subsingleton.elim (α := Fin 1) a b
      exact h
  constructor
  · rintro ⟨h1, h2⟩
    have hc : X.card = 1 := (proj_app_eq_pt_one_iff _).1 ((vertex_mem_fibre_iff _ _ _).1 h1)
    obtain ⟨⟨m⟩, P⟩ := X
    obtain rfl : m = 1 := hc
    have h3 : (Emb1.id (P 0)).IsRect := hr.1 h2 0
    rcases hP : P 0 with k | M
    · refine ⟨k, congrArg (Sigma.mk (⟨1⟩ : ULift ℕ)) (funext fun i => ?_)⟩
      exact (congrArg P (Subsingleton.elim i 0)).trans hP
    · rw [hP] at h3
      exact h3.elim
  · rintro ⟨k, rfl⟩
    exact ⟨(vertex_mem_fibre_iff _ _ _).2 (FrOp.proj_vertex _),
      hr.2 fun _ => IsRectPair.id k⟩

/-- The disjoint union of `k` cubes is a vertex of the ∞-category of unions of cubes. -/
theorem vertex_single_inl_mem_cubeUnions (k : ℕ) :
    FrOp.vertex (FrFam.single.{w} (Sum.inl k : Piece n)) ∈ (CubeUnions.{w} n).obj (op ⦋0⦌) :=
  (vertex_mem_cubeUnions_iff _).2 ⟨k, rfl⟩

/-- A framed manifold is not a vertex of the ∞-category of unions of cubes. -/
theorem vertex_single_inr_not_mem_cubeUnions (M : FramedManifold n) :
    FrOp.vertex (FrFam.single.{w} (Sum.inr M)) ∉ (CubeUnions.{w} n).obj (op ⦋0⦌) := fun h => by
  obtain ⟨k, hk⟩ := (vertex_mem_cubeUnions_iff _).1 h
  exact Sum.inr_ne_inl (single_injective hk)

/-- The family of two cubes is not a vertex of the ∞-category of unions of cubes, whose vertices are families
with one member: there the two cubes are the one piece `Sum.inl 2`. -/
theorem vertex_two_cubes_not_mem_cubeUnions :
    FrOp.vertex (FrFam.of.{w} fun _ : Fin 2 => (Sum.inl 1 : Piece n)) ∉
      (CubeUnions.{w} n).obj (op ⦋0⦌) := fun h => by
  obtain ⟨k, hk⟩ := (vertex_mem_cubeUnions_iff _).1 h
  exact absurd (congrArg FrFam.card hk) (show (2 : ℕ) ≠ 1 by decide)

/-- The edge of a morphism between two families with one member lies in the ∞-category of unions of cubes
exactly when the two members are disjoint unions of cubes and the morphism embeds the first in
the second by a rectilinear embedding with its path of diagonal matrices. -/
theorem edge_mem_cubeUnions_iff {P Q : Piece n} (f : FrFam.single.{w} P ⟶ FrFam.single Q) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∈ (CubeUnions.{w} n).obj (op ⦋1⦌) ↔
      ∃ e : Emb1 P Q, f.1 0 = Sum.inr ⟨0, e⟩ ∧ e.IsRect := by
  have h1 : (NFin.{w}).map (SimplexCategory.σ (0 : Fin 1)).op (NFin.pt 1) =
      ComposableArrows.mk₁ (𝟙 (FinPtd.of.{w} 1)) :=
    ComposableArrows.ext₁ rfl rfl (by simp; rfl)
  constructor
  · rintro ⟨hu, hr⟩
    obtain ⟨ψ, hψ⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hu
    obtain rfl : ψ = SimplexCategory.σ (0 : Fin 1) := Subsingleton.elim _ _
    obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1
      (h1.symm.trans (hψ.trans (FrOp.proj_app_edge f)))
    have hidx : FrFam.Hom.index f 0 = some 0 :=
      (congrFun (hf.trans ((Category.id_comp _).trans (Category.comp_id _))) (0 : Fin 1)).symm
    have hrect : FrFam.Hom.IsRectilinear f :=
      (FrOp.ofNerve_app_mem_rectilinearPart_iff _).1 hr 0 1 (Fin.zero_le _)
    rcases hf0 : f.1 0 with u | ⟨j, e⟩
    · rw [FrFam.Hom.index, hf0] at hidx
      exact absurd hidx.symm (Option.some_ne_none _)
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      have := hrect 0
      rw [FrFam.Slot.IsRect, hf0] at this
      exact ⟨e, rfl, this⟩
  · rintro ⟨e, he, hr⟩
    obtain ⟨k, rfl⟩ : ∃ k, P = Sum.inl k := by
      rcases P with k | M
      · exact ⟨k, rfl⟩
      · exact hr.elim
    obtain ⟨l, rfl⟩ : ∃ l, Q = Sum.inl l := by
      rcases Q with l | M
      · exact ⟨l, rfl⟩
      · exact hr.elim
    refine ⟨(SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.σ (0 : Fin 1), ?_⟩,
      (FrOp.ofNerve_app_mem_rectilinearPart_iff _).2 fun a b hab => ?_⟩
    · have hidx : (FrFam.indexFunctor n).map f = 𝟙 (FinPtd.of.{w} 1) :=
        funext fun i : Fin 1 => by
          obtain rfl : i = 0 := Subsingleton.elim _ _
          change (f.1 0).index = some 0
          rw [he]
          rfl
      exact h1.trans ((congrArg ComposableArrows.mk₁ hidx.symm).trans (FrOp.proj_app_edge f).symm)
    · have hid : ∀ m, FrFam.Hom.IsRectilinear (𝟙 (FrFam.single.{w} (Sum.inl m : Piece n))) :=
        fun m _ => IsRectPair.id m
      have hf : FrFam.Hom.IsRectilinear f := fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [FrFam.Slot.IsRect, he]
        exact hr
      fin_cases a <;> fin_cases b
      · exact hid k
      · exact hf
      · exact absurd hab (by decide)
      · exact hid l

/-- The morphism that sends a cube to the base point is not an edge of the ∞-category of unions of cubes. -/
theorem edge_toPoint_not_mem_cubeUnions
    (f : FrFam.single.{w} (Sum.inl 1 : Piece n) ⟶ FrFam.single (Sum.inl 1))
    (hf : f.1 0 = Sum.inl PUnit.unit) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ f) ∉
      (CubeUnions.{w} n).obj (op ⦋1⦌) := fun h => by
  obtain ⟨e, he, -⟩ := (edge_mem_cubeUnions_iff f).1 h
  exact Sum.inl_ne_inr (hf.symm.trans he)

/-- The edge of a rectilinear embedding of cubes in cubes lies in the ∞-category of unions of cubes. -/
theorem edge_singleHom_mem_cubeUnions {k l : ℕ} {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l)}
    (h : ε.IsRect) :
    (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∈
      (CubeUnions.{w} n).obj (op ⦋1⦌) :=
  (edge_mem_cubeUnions_iff _).2 ⟨ε, rfl, h⟩

/-- An edge of `FrOp` between cubes whose map is the identity but whose path of matrices goes
out and back is not in the ∞-category of unions of cubes. -/
theorem exists_edge_not_mem_cubeUnions :
    ∃ ε : Emb1 (Sum.inl 1 : Piece (n + 1)) (Sum.inl 1), ε.map = ContinuousMap.id _ ∧
      (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∉
        (CubeUnions.{w} (n + 1)).obj (op ⦋1⦌) := by
  let γ : C((Fin 1 × Cube (n + 1)) × I, GLn (n + 1)) :=
    ⟨fun p => (RectMap.half : RectMap (n + 1)).twist ((p.2 : ℝ) * (1 - p.2)),
      RectMap.continuous_twist.comp (continuous_const.prodMk
        ((continuous_subtype_val.comp continuous_snd).mul
          (continuous_const.sub (continuous_subtype_val.comp continuous_snd))))⟩
  have h0 : ∀ p, γ (p, 0) = 1 := fun p => by
    change (RectMap.half : RectMap (n + 1)).twist ((0 : ℝ) * (1 - 0)) = 1
    rw [zero_mul, RectMap.twist_zero]
  have h1 : ∀ p, γ (p, 1) = 1 := fun p => by
    change (RectMap.half : RectMap (n + 1)).twist ((1 : ℝ) * (1 - 1)) = 1
    rw [sub_self, mul_zero, RectMap.twist_zero]
  let ε : Emb1 (Sum.inl 1 : Piece (n + 1)) (Sum.inl 1) :=
    ⟨(ContinuousMap.id _, γ), IsOpenEmbedding.id, h0, fun r _ f g _ hf hg =>
      ⟨r, f, hf, fun y => ⟨hg y, fun v w hw => by rw [h1]; exact hw⟩⟩⟩
  refine ⟨ε, rfl, fun h => ?_⟩
  obtain ⟨e, he, hr⟩ := (edge_mem_cubeUnions_iff _).1 h
  obtain rfl : ε = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
  have ht := hr.2 0 0 RectMap.one (fun y => by rw [RectMap.apply_one]; rfl)
    (Cube.const 0 (by norm_num)) ⟨1 / 2, by constructor <;> norm_num⟩
  have hv := congrArg (fun u : GLn (n + 1) =>
    (u : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) (fun _ => 1) 0) ht
  change (((RectMap.half : RectMap (n + 1)).twist ((1 / 2 : ℝ) * (1 - 1 / 2)) : GLn (n + 1)) :
    (Fin (n + 1) → ℝ) →L[ℝ] (Fin (n + 1) → ℝ)) _ 0 = _ at hv
  rw [RectMap.twist_one, RectMap.twist_val] at hv
  simp [RectMap.half, RectMap.scale_homothety] at hv
  linarith [Real.rpow_lt_one (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (show (2 : ℝ)⁻¹ < 1 by norm_num)
    (show (0 : ℝ) < 2⁻¹ * (1 - 2⁻¹) by norm_num)]

/-- There are framed embeddings of the interval in itself that are not rectilinear: the
standard inclusion in the line followed by its squashing onto the interval. -/
theorem exists_emb1_not_isRectilinear :
    ∃ ε : Emb1 (Sum.inl 1 : Piece 1) (Sum.inl 1), ¬ IsRectilinear ε.map := by
  refine ⟨(Emb1.squash 1).comp (cubeInLin RectMap.one), fun h => ?_⟩
  obtain ⟨c', ρ, hρ⟩ := h.exists_rectMap 0
  have hv : ∀ (t : ℝ) (ht : |t| < 1),
      t * invSqrt t = ρ.scale 0 * t + ρ.shift 0 := fun t ht => by
    let y : Cube 1 := Cube.const t ht
    have h1 : ((cubeInLin RectMap.one).map (0, y)).1.2 0 *
        invSqrt (((cubeInLin RectMap.one).map (0, y)).1.2 0) = (ρ.apply y).1 0 :=
      (Emb1.squash_map_apply 1 ((cubeInLin RectMap.one).map (0, y)) 0).symm.trans
        (congrArg (fun q : Fin 1 × Cube 1 => q.2.1 0) (hρ y))
    have h2 : ((cubeInLin RectMap.one).map (0, y)).1.2 = y.1 := RectMap.affine_one y.1
    rw [h2, RectMap.apply_coe] at h1
    exact h1
  have e0 := hv 0 (by norm_num)
  have e1 := hv (1 / 2) (by norm_num [abs_of_pos])
  have e2 := hv (1 / 4) (by norm_num [abs_of_pos])
  have h3 : invSqrt (1 / 2) = invSqrt (1 / 4) := by linarith
  have h4 : √(1 + (1 / 2 : ℝ) ^ 2) = √(1 + (1 / 4 : ℝ) ^ 2) := inv_injective h3
  rw [Real.sqrt_inj (by norm_num) (by norm_num)] at h4
  norm_num at h4

/-- An edge of the ∞-category of unions of cubes from the union of `k` cubes to the union of `l` cubes is the
edge of exactly one embedding of the first in the second, and this embedding is rectilinear. -/
theorem existsUnique_emb1_of_mem_cubeUnions {k l : ℕ} (e : (FrOp.{w} n) _⦋1⦌)
    (he : e ∈ (CubeUnions.{w} n).obj (op ⦋1⦌))
    (h1 : (FrOp.{w} n).δ 1 e = FrOp.vertex (FrFam.single (Sum.inl k)))
    (h0 : (FrOp.{w} n).δ 0 e = FrOp.vertex (FrFam.single (Sum.inl l))) :
    ∃! ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l), IsRectilinear ε.map ∧
      e = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ε)) := by
  obtain ⟨f, rfl⟩ := FrOp.exists_eq_ofNerve_app_mk₁_of_δ e h1 h0
  obtain ⟨ε, hε, hr⟩ := (edge_mem_cubeUnions_iff f).1 he
  have hf : f = FrFam.singleHom ε := Subtype.ext (funext fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hε)
  refine ⟨ε, ⟨hr.1, by rw [hf]⟩, fun ε' hε' => ?_⟩
  exact FrFam.singleHom_injective
    (FrOp.ofNerve_app_mk₁_injective (hε'.2.symm.trans (by rw [hf])))

/-- An edge of the ∞-category of unions of cubes from the union of `k` cubes to the union of `l` cubes is
determined by its rectilinear map: every rectilinear embedding of `k` cubes in `l` cubes is
the map of the embedding of exactly one edge of the ∞-category of unions of cubes. -/
theorem existsUnique_edge_cubeUnions_of_isRectilinear {k l : ℕ}
    {j : C(Fin k × Cube n, Fin l × Cube n)} (hj : IsRectilinear j) :
    ∃! e : (FrOp.{w} n) _⦋1⦌, e ∈ (CubeUnions.{w} n).obj (op ⦋1⦌) ∧
      ∃ ε : Emb1 (Sum.inl k : Piece n) (Sum.inl l), ε.map = j ∧
        e = (FrOp.ofNerve n).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ε)) := by
  obtain ⟨γ, hγ⟩ := exists_isRectPath hj
  have hp : IsRectPair j γ := ⟨hj, hγ⟩
  refine ⟨_, ⟨edge_singleHom_mem_cubeUnions (ε := ⟨(j, γ), hp.isEmb1⟩) hp, ⟨(j, γ), hp.isEmb1⟩,
    rfl, rfl⟩, ?_⟩
  rintro _ ⟨he, ε', hε', rfl⟩
  obtain ⟨e, h', hr⟩ := (edge_mem_cubeUnions_iff _).1 he
  obtain rfl : ε' = e := eq_of_heq (Sigma.mk.inj (Sum.inr.inj h')).2
  rw [Emb1.eq_of_isRect_of_map_eq (e := ε') (e' := ⟨(j, γ), hp.isEmb1⟩) hr hp hε']

/-- The multiplication of the little cubes: the two halves `(-1, 0)^(n+1)` and `(0, 1)^(n+1)`
of the diagonal of the cube are the images of the two cubes under an embedding whose edge, from
the union of two cubes to the cube, lies in the ∞-category of unions of cubes. -/
theorem exists_edge_lower_upper_mem_cubeUnions :
    ∃ ε : Emb1 (Sum.inl 2 : Piece (n + 1)) (Sum.inl 1),
      (∀ (c : Fin 2) (y : Cube (n + 1)),
        ε.map (c, y) = (0, (![RectMap.lower, RectMap.upper] c).apply y)) ∧
      (FrOp.ofNerve (n + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∈
        (CubeUnions.{w} (n + 1)).obj (op ⦋1⦌) :=
  ⟨Emb1.ofRectFamily _ injective_rectMap_lower_upper, fun _ _ => rfl,
    edge_singleHom_mem_cubeUnions (Emb1.isRect_ofRectFamily _ _)⟩

/-- In dimension `0`, where the cube is a point, every injective map from `k` cubes to `l`
cubes is the map of the embedding of exactly one edge of the ∞-category of unions of cubes. -/
theorem existsUnique_edge_cubeUnions_zero {k l : ℕ} {j : C(Fin k × Cube 0, Fin l × Cube 0)}
    (hj : Function.Injective j) :
    ∃! e : (FrOp.{w} 0) _⦋1⦌, e ∈ (CubeUnions.{w} 0).obj (op ⦋1⦌) ∧
      ∃ ε : Emb1 (Sum.inl k : Piece 0) (Sum.inl l), ε.map = j ∧
        e = (FrOp.ofNerve 0).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom ε)) :=
  existsUnique_edge_cubeUnions_of_isRectilinear ((isRectilinear_zero_iff j).2 hj)

/-- In dimension `0`, where the cube is a point, the ∞-category of unions of cubes have an edge from the union
of `k` cubes to the union of `l` cubes exactly when `k ≤ l`. -/
theorem exists_edge_cubeUnions_zero_iff (k l : ℕ) :
    (∃ e ∈ (CubeUnions.{w} 0).obj (op ⦋1⦌),
        (FrOp.{w} 0).δ 1 e = FrOp.vertex (FrFam.single (Sum.inl k)) ∧
        (FrOp.{w} 0).δ 0 e = FrOp.vertex (FrFam.single (Sum.inl l))) ↔ k ≤ l := by
  constructor
  · rintro ⟨e, he, h1, h0⟩
    obtain ⟨ε, ⟨hε, -⟩, -⟩ := existsUnique_emb1_of_mem_cubeUnions e he h1 h0
    have hinj : Function.Injective fun c : Fin k => (ε.map (c, Cube.const 0 (by norm_num))).1 :=
      fun c c' h => by
        have hs : Subsingleton (Cube 0) := ⟨fun a b => Subtype.ext (funext fun i => i.elim0)⟩
        exact congrArg Prod.fst (hε.1.injective (Prod.ext h (Subsingleton.elim _ _)))
    simpa using Fintype.card_le_of_injective _ hinj
  · intro h
    have hj : Function.Injective (rectMap (Fin.castLE h) fun _ => (RectMap.one : RectMap 0)) :=
      fun p q hpq => Prod.ext (Fin.castLE_injective h (congrArg Prod.fst hpq))
        (RectMap.one.apply_injective (congrArg Prod.snd hpq))
    obtain ⟨e, ⟨he, ε, -, rfl⟩, -⟩ := existsUnique_edge_cubeUnions_of_isRectilinear.{w}
      (isRectilinear_rectMap _ _ hj)
    exact ⟨_, he, (δ_ofNerve_app_mk₁ _).1, (δ_ofNerve_app_mk₁ _).2⟩

/-- The unions of cubes form the homotopy coherent nerve of the topological category of disjoint
unions of cubes and rectilinear embeddings. -/
theorem bijOn_nerveMap_cubeUnions (d : SimplexCategoryᵒᵖ) :
    Set.BijOn ((EmbClass.nerveMap.{w} (EmbClass.rect n)).app d) Set.univ
      ((CubeUnions.{w} n).obj d) := by
  rw [← range_nerveMap_rect d, ← Set.image_univ]
  exact (EmbClass.nerveMap_app_injective _ d).injOn.bijOn_image

/-- The space of rectilinear embeddings of `k` cubes in one cube is the space of the active
morphisms from `⟨k⟩` to `⟨1⟩` of the little cubes operad, each cube keeping its map. -/
theorem nonempty_homeomorph_cubeFam (k : ℕ) :
    ∃ Φ : {ε : Emb1 (Sum.inl k : Piece n) (Sum.inl 1) // ε.IsRect} ≃ₜ
        {f : CubeFam.Hom n k 1 // ∀ i, f.index i = some 0},
      ∀ ε c, ∃ r : RectEmb n, (Φ ε).1.1 c = Sum.inr ⟨0, r⟩ ∧
        ∀ y : Cube n, (ε.1.map (c, y)).2.1 = r.toFun y.1 := by
  refine ⟨rectHomeomorphCubeFam n k, fun ε c => ⟨_, rfl, fun y => ?_⟩⟩
  obtain ⟨ρ, h, he⟩ := Emb1.exists_eq_ofRectFamily ε.1 ε.2
  rw [rectCoeff_eq he, he]
  rfl

/-- The difference of the images of the centres of the two intervals under an embedding of the
union of two intervals in the interval: it is positive when the embedding places the first
interval to the left of the second, and negative when it places it to the right. -/
noncomputable def centreGap (ε : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1)) : ℝ :=
  (ε.map (1, Cube.const 0 (by norm_num))).2.1 0 - (ε.map (0, Cube.const 0 (by norm_num))).2.1 0

theorem continuous_centreGap : Continuous centreGap := by
  have h : ∀ p : Fin 2 × Cube 1, Continuous fun ε : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1) =>
      (ε.map p).2.1 0 := fun p =>
    (continuous_apply 0).comp (continuous_subtype_val.comp (continuous_snd.comp
      ((continuous_eval_const p).comp (Emb1.continuous_map _ _))))
  exact (h _).sub (h _)

/-- The images of the two centres are different. -/
theorem centreGap_ne_zero (ε : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1)) : centreGap ε ≠ 0 :=
  fun h => by
    have h1 : ε.map (1, Cube.const 0 (by norm_num)) = ε.map (0, Cube.const 0 (by norm_num)) :=
      Prod.ext (Subsingleton.elim _ _) (Subtype.ext (funext fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        exact sub_eq_zero.1 h))
    exact absurd (congrArg Prod.fst (ε.injective_map h1)) (by decide)

/-- The difference of the images of the two centres for a morphism from the family of the
union of two intervals to the family of the interval, and `1` for the morphism to the base
point. -/
noncomputable def homGap
    (f : FrFam.single.{w} (Sum.inl 2 : Piece 1) ⟶ FrFam.single (Sum.inl 1)) : ℝ :=
  Sum.elim (fun _ => 1)
    (fun s : Σ _ : Fin 1, Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1) => centreGap s.2) (f.1 0)

theorem continuous_homGap : Continuous homGap.{w} := by
  have h : Continuous (Sum.elim (fun _ : PUnit.{1} => (1 : ℝ))
      fun s : Σ _ : Fin 1, Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1) => centreGap s.2) :=
    continuous_sum_dom.2 ⟨continuous_const, continuous_sigma fun _ => continuous_centreGap⟩
  exact h.comp ((continuous_apply 0).comp continuous_subtype_val)

theorem homGap_ne_zero (f : FrFam.single.{w} (Sum.inl 2 : Piece 1) ⟶ FrFam.single (Sum.inl 1)) :
    homGap f ≠ 0 := by
  rw [homGap]
  rcases f.1 0 with u | ⟨j, e⟩
  · exact one_ne_zero
  · exact centreGap_ne_zero e

/-- Two embeddings of the union of two intervals in the interval whose morphisms are joined by
a path place the two intervals in the same order: the difference of the images of the centres
is continuous and has no zero on the space of morphisms. -/
theorem centreGap_pos_iff_of_joined {ε ε' : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1)}
    (h : Joined (FrFam.singleHom.{w} ε) (FrFam.singleHom ε')) : 0 < centreGap ε ↔ 0 < centreGap ε' := by
  obtain ⟨p⟩ := h
  have hc : Continuous fun t : I => homGap (p t) := continuous_homGap.comp p.continuous
  have h0 : homGap (p 0) = centreGap ε := by rw [p.source]; rfl
  have h1 : homGap (p 1) = centreGap ε' := by rw [p.target]; rfl
  constructor
  · intro hpos
    by_contra hcon
    obtain ⟨t, ht⟩ := intermediate_value_univ (1 : I) 0 hc
      (show (0 : ℝ) ∈ Set.Icc (homGap (p 1)) (homGap (p 0)) from
        ⟨by rw [h1]; exact not_lt.1 hcon, by rw [h0]; exact hpos.le⟩)
    exact homGap_ne_zero _ ht
  · intro hpos
    by_contra hcon
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc
      (show (0 : ℝ) ∈ Set.Icc (homGap (p 0)) (homGap (p 1)) from
        ⟨by rw [h0]; exact not_lt.1 hcon, by rw [h1]; exact hpos.le⟩)
    exact homGap_ne_zero _ ht

theorem centreGap_ofRectFamily (ρ : Fin 2 → RectMap 1)
    (h : Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ)) :
    centreGap (Emb1.ofRectFamily ρ h) = (ρ 1).shift 0 - (ρ 0).shift 0 := by
  change ((ρ 1).scale 0 * 0 + (ρ 1).shift 0) - ((ρ 0).scale 0 * 0 + (ρ 0).shift 0) = _
  ring

/-- Two rectilinear maps of the interval, the image of one to the left of the image of the
other, have disjoint images. -/
theorem injective_rectMap_of_le {ρ : Fin 2 → RectMap 1} {i i' : Fin 2} (hi : i ≠ i')
    (h : (ρ i).shift 0 + (ρ i).scale 0 ≤ (ρ i').shift 0 - (ρ i').scale 0) :
    Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ) := by
  have key : ∀ y y' : Cube 1, ((ρ i).apply y).1 0 < ((ρ i').apply y').1 0 := fun y y' => by
    have h1 := abs_lt.1 (y.2 0)
    have h2 := abs_lt.1 (y'.2 0)
    have h3 := (ρ i).scale_pos 0
    have h4 := (ρ i').scale_pos 0
    rw [RectMap.apply_coe, RectMap.apply_coe]
    nlinarith [mul_lt_mul_of_pos_left h1.2 h3, mul_lt_mul_of_pos_left h2.1 h4]
  rintro ⟨c, y⟩ ⟨d, y'⟩ hcd
  have h2 : (ρ c).apply y = (ρ d).apply y' := congrArg Prod.snd hcd
  by_cases hc : c = d
  · subst hc
    exact congrArg (Prod.mk c) ((ρ c).apply_injective h2)
  · have h3 := congrArg (fun z : Cube 1 => z.1 0) h2
    have hcases : (c = i ∧ d = i') ∨ (c = i' ∧ d = i) := by
      revert hi hc
      clear * -
      revert c d i i'
      decide
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd h3 (ne_of_lt (key y y'))
    · exact absurd h3.symm (ne_of_lt (key y' y))

/-- If two rectilinear maps of the interval have disjoint images and the centre of the image
of one lies to the left of the centre of the image of the other, then the whole image of the
one lies to the left of the image of the other. -/
theorem le_of_injective_rectMap {ρ : Fin 2 → RectMap 1}
    (hρ : Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ)) {i i' : Fin 2}
    (h : (ρ i).shift 0 < (ρ i').shift 0) :
    (ρ i).shift 0 + (ρ i).scale 0 ≤ (ρ i').shift 0 - (ρ i').scale 0 := by
  have hne : i ≠ i' := fun hii => by
    rw [hii] at h
    exact lt_irrefl _ h
  by_contra hcon
  rw [not_le] at hcon
  have ha := (ρ i).scale_pos 0
  have ha' := (ρ i').scale_pos 0
  set b := (ρ i).shift 0 with hb
  set a := (ρ i).scale 0 with ha_def
  set b' := (ρ i').shift 0 with hb'
  set a' := (ρ i').scale 0 with ha'_def
  set z : ℝ := (max b (b' - a') + min (b + a) b') / 2 with hz
  have hz1 : b < z := by
    have := le_max_left b (b' - a')
    have : b < min (b + a) b' := lt_min (by linarith) h
    linarith
  have hz2 : b' - a' < z := by
    have := le_max_right b (b' - a')
    have : b' - a' < min (b + a) b' := lt_min hcon (by linarith)
    linarith
  have hz3 : z < b + a := by
    have := min_le_left (b + a) b'
    have : max b (b' - a') < b + a := max_lt (by linarith) hcon
    linarith
  have hz4 : z < b' := by
    have := min_le_right (b + a) b'
    have : max b (b' - a') < b' := max_lt h (by linarith)
    linarith
  have hy : |(z - b) / a| < 1 := by
    rw [abs_lt]
    constructor
    · have : 0 < (z - b) / a := div_pos (by linarith) ha
      linarith
    · rw [div_lt_one ha]
      linarith
  have hy' : |(z - b') / a'| < 1 := by
    rw [abs_lt]
    constructor
    · rw [lt_div_iff₀ ha']
      linarith
    · have : (z - b') / a' < 0 := div_neg_of_neg_of_pos (by linarith) ha'
      linarith
  have heq : rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ (i, ⟨fun _ => (z - b) / a, fun _ => hy⟩) =
      rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ (i', ⟨fun _ => (z - b') / a', fun _ => hy'⟩) := by
    refine Prod.ext rfl (Subtype.ext (funext fun j => ?_))
    obtain rfl : j = 0 := Subsingleton.elim _ _
    change a * ((z - b) / a) + b = a' * ((z - b') / a') + b'
    rw [mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ ha'.ne']
    ring
  exact hne (congrArg Prod.fst (hρ heq))

/-- Two rectilinear embeddings of the union of two intervals in the interval that place the two
intervals in the same order are joined by a path of rectilinear embeddings: the convex
combinations of their coefficients are embeddings, as the one image stays to the left of the
other. -/
theorem joined_of_centreGap_pos_iff {ε ε' : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1)}
    (hr : ε.IsRect) (hr' : ε'.IsRect) (h : 0 < centreGap ε ↔ 0 < centreGap ε') :
    Joined (⟨ε, hr⟩ : {e : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1) // e.IsRect}) ⟨ε', hr'⟩ := by
  obtain ⟨ρ, hρ, rfl⟩ := Emb1.exists_eq_ofRectFamily ε hr
  obtain ⟨ρ', hρ', rfl⟩ := Emb1.exists_eq_ofRectFamily ε' hr'
  have hne := centreGap_ne_zero (Emb1.ofRectFamily ρ hρ)
  have hne' := centreGap_ne_zero (Emb1.ofRectFamily ρ' hρ')
  rw [centreGap_ofRectFamily] at h hne
  rw [centreGap_ofRectFamily] at h hne'
  have hex : ∃ i i' : Fin 2, i ≠ i' ∧ (ρ i).shift 0 < (ρ i').shift 0 ∧
      (ρ' i).shift 0 < (ρ' i').shift 0 := by
    by_cases hpos : 0 < (ρ 1).shift 0 - (ρ 0).shift 0
    · exact ⟨0, 1, by decide, by linarith, by linarith [h.1 hpos]⟩
    · have h1 : (ρ 1).shift 0 - (ρ 0).shift 0 < 0 := lt_of_le_of_ne (not_lt.1 hpos) hne
      have h2 : (ρ' 1).shift 0 - (ρ' 0).shift 0 < 0 :=
        lt_of_le_of_ne (not_lt.1 fun h' => hpos (h.2 h')) hne'
      exact ⟨1, 0, by decide, by linarith, by linarith⟩
  obtain ⟨i, i', hii', hlt, hlt'⟩ := hex
  have hle := le_of_injective_rectMap hρ hlt
  have hle' := le_of_injective_rectMap hρ' hlt'
  have H : ∀ t : I, Function.Injective
      (rectMap (fun _ : Fin 2 => (0 : Fin 1)) fun c => RectMap.lerp (ρ c) (ρ' c) t) := fun t => by
    refine injective_rectMap_of_le hii' ?_
    change ((1 - (t : ℝ)) * (ρ i).shift 0 + t * (ρ' i).shift 0) +
        ((1 - (t : ℝ)) * (ρ i).scale 0 + t * (ρ' i).scale 0) ≤
      ((1 - (t : ℝ)) * (ρ i').shift 0 + t * (ρ' i').shift 0) -
        ((1 - (t : ℝ)) * (ρ i').scale 0 + t * (ρ' i').scale 0)
    nlinarith [mul_le_mul_of_nonneg_left hle (sub_nonneg.2 t.2.2),
      mul_le_mul_of_nonneg_left hle' t.2.1]
  exact ⟨{ toFun := fun t => ⟨Emb1.ofRectFamily (fun c => RectMap.lerp (ρ c) (ρ' c) t) (H t),
             Emb1.isRect_ofRectFamily _ _⟩
           continuous_toFun := Continuous.subtype_mk
             (Emb1.continuous_ofRectFamily _ (fun c => RectMap.continuous_lerp (ρ c) (ρ' c)) H) _
           source' := Subtype.ext
             (Emb1.ofRectFamily_congr (H 0) hρ (funext fun c => RectMap.lerp_zero (ρ c) (ρ' c)))
           target' := Subtype.ext
             (Emb1.ofRectFamily_congr (H 1) hρ' (funext fun c => RectMap.lerp_one (ρ c) (ρ' c))) }⟩

/-- The two orders of two intervals in the interval: the edges of two rectilinear embeddings of
the union of two intervals in the interval are homotopic in the ∞-category of unions of cubes, the faces of a
2-simplex of the ∞-category of unions of cubes whose third face is the edge of the identity, exactly when the
two embeddings place the two intervals in the same order, the centre of the first to the left
of the centre of the second for both or for neither. -/
theorem exists_two_simplex_cubeUnions_interval_iff
    {ε ε' : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1)} (hr : ε.IsRect) (hr' : ε'.IsRect) :
    (∃ S ∈ (CubeUnions.{w} 1).obj (op ⦋2⦌),
        (FrOp.{w} 1).δ 0 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (FrFam.single.{w} (Sum.inl 1 : Piece 1)))) ∧
        (FrOp.{w} 1).δ 1 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε)) ∧
        (FrOp.{w} 1).δ 2 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε'))) ↔
      ((ε.map (0, Cube.const 0 (by norm_num))).2.1 0 <
          (ε.map (1, Cube.const 0 (by norm_num))).2.1 0 ↔
        (ε'.map (0, Cube.const 0 (by norm_num))).2.1 0 <
          (ε'.map (1, Cube.const 0 (by norm_num))).2.1 0) := by
  have key : ∀ e : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1),
      (e.map (0, Cube.const 0 (by norm_num))).2.1 0 <
        (e.map (1, Cube.const 0 (by norm_num))).2.1 0 ↔ 0 < centreGap e := fun e =>
    sub_pos.symm
  rw [key, key]
  constructor
  · rintro ⟨S, -, hS⟩
    exact centreGap_pos_iff_of_joined ((exists_two_simplex_iff_joined _ _).1 ⟨S, hS⟩)
  · intro h
    let a : EmbClass.Obj.{w} (EmbClass.rect 1) := ⟨⟨Sum.inl 2, IsRectPair.id 2⟩⟩
    let b : EmbClass.Obj.{w} (EmbClass.rect 1) := ⟨⟨Sum.inl 1, IsRectPair.id 1⟩⟩
    obtain ⟨S, hS, h0, h1, h2⟩ := (EmbClass.rect 1).exists_two_simplex_of_joined (a := a) (b := b)
      (f := ⟨ε, hr⟩) (g := ⟨ε', hr'⟩) (joined_of_centreGap_pos_iff hr hr' h)
    exact ⟨S, (range_nerveMap_rect _).le hS, h0, h1, h2⟩

/-- The two orders are not homotopic: the embedding of the union of two intervals in the
interval onto `(-1, 0)` and `(0, 1)` and the embedding onto `(0, 1)` and `(-1, 0)` give edges
of the ∞-category of unions of cubes that are not the faces of a 2-simplex whose third face is the edge of the
identity. -/
theorem exists_edges_cubeUnions_not_homotopic :
    ∃ ε ε' : Emb1 (Sum.inl 2 : Piece 1) (Sum.inl 1),
      (∀ (c : Fin 2) (y : Cube 1),
        ε.map (c, y) = (0, (![RectMap.lower, RectMap.upper] c).apply y)) ∧
      (∀ (c : Fin 2) (y : Cube 1),
        ε'.map (c, y) = (0, (![RectMap.upper, RectMap.lower] c).apply y)) ∧
      (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε)) ∈
        (CubeUnions.{w} 1).obj (op ⦋1⦌) ∧
      (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁ (FrFam.singleHom.{w} ε')) ∈
        (CubeUnions.{w} 1).obj (op ⦋1⦌) ∧
      ¬ ∃ S : (FrOp.{w} 1) _⦋2⦌,
        (FrOp.{w} 1).δ 0 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (𝟙 (FrFam.single.{w} (Sum.inl 1 : Piece 1)))) ∧
        (FrOp.{w} 1).δ 1 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε)) ∧
        (FrOp.{w} 1).δ 2 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε')) := by
  have hl := RectMap.apply_lower_lt (n := 1)
  have hu := RectMap.apply_upper_pos (n := 1)
  have h1 : Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      ![(RectMap.lower : RectMap 1), RectMap.upper]) := injective_rectMap_lower_upper
  have h2 : Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      ![(RectMap.upper : RectMap 1), RectMap.lower]) :=
    injective_rectMap_of_le (i := 1) (i' := 0) (by decide)
      (show (-(1 / 2) : ℝ) + 1 / 2 ≤ 1 / 2 - 1 / 2 by norm_num)
  refine ⟨Emb1.ofRectFamily _ h1, Emb1.ofRectFamily _ h2, fun _ _ => rfl, fun _ _ => rfl,
    edge_singleHom_mem_cubeUnions (Emb1.isRect_ofRectFamily _ h1),
    edge_singleHom_mem_cubeUnions (Emb1.isRect_ofRectFamily _ h2), fun hS => ?_⟩
  have h := centreGap_pos_iff_of_joined ((exists_two_simplex_iff_joined _ _).1 hS)
  rw [centreGap_ofRectFamily, centreGap_ofRectFamily] at h
  have h3 : (0 : ℝ) < 1 / 2 - -(1 / 2) := by norm_num
  have h4 : ¬ (0 : ℝ) < -(1 / 2) - 1 / 2 := by norm_num
  exact h4 (h.1 h3)

/-- Two orders of two intervals in the line, a framed manifold, give edges that are not
homotopic. -/
theorem exists_edges_lin_not_homotopic :
    ∃ ε ε' : Emb1 (Sum.inl 2 : Piece 1) (Sum.inr (FramedManifold.lin (1 : GLn 1))),
      (∀ (c : Fin 2) (y : Cube 1), (ε.map (c, y)).1.2 =
        ((![RectMap.lower, RectMap.upper] c).apply y).1) ∧
      (∀ (c : Fin 2) (y : Cube 1), (ε'.map (c, y)).1.2 =
        ((![RectMap.upper, RectMap.lower] c).apply y).1) ∧
      ¬ ∃ S : (FrOp.{w} 1) _⦋2⦌,
        (FrOp.{w} 1).δ 0 S = (FrOp.ofNerve 1).app (op ⦋1⦌) (ComposableArrows.mk₁
          (𝟙 (FrFam.single.{w} (Sum.inr (FramedManifold.lin (1 : GLn 1)) : Piece 1)))) ∧
        (FrOp.{w} 1).δ 1 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε)) ∧
        (FrOp.{w} 1).δ 2 S = (FrOp.ofNerve 1).app (op ⦋1⦌)
          (ComposableArrows.mk₁ (FrFam.singleHom ε')) := by
  have inj : ∀ ρ : Fin 2 → RectMap 1,
      Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1)) ρ) →
        Function.Injective (linMap ((1 : GLn 1) : (Fin 1 → ℝ) →L[ℝ] (Fin 1 → ℝ)) ρ) :=
    fun ρ h p q hpq => h (Prod.ext rfl (Subtype.ext (congrArg (fun z => (Subtype.val z).2) hpq)))
  have h2 : Function.Injective (rectMap (fun _ : Fin 2 => (0 : Fin 1))
      ![(RectMap.upper : RectMap 1), RectMap.lower]) :=
    injective_rectMap_of_le (i := 1) (i' := 0) (by decide)
      (show (-(1 / 2) : ℝ) + 1 / 2 ≤ 1 / 2 - 1 / 2 by norm_num)
  let ε := Emb1.cubesInLin (Path.refl (1 : GLn 1)) _
    (inj ![RectMap.lower, RectMap.upper] injective_rectMap_lower_upper)
  let ε' := Emb1.cubesInLin (Path.refl (1 : GLn 1)) _ (inj ![RectMap.upper, RectMap.lower] h2)
  refine ⟨ε, ε', fun _ _ => rfl, fun _ _ => rfl, fun hS => ?_⟩
  obtain ⟨p⟩ := (exists_two_simplex_iff_joined _ _).1 hS
  let q := FrFam.singleHom.{w} (Emb1.squash 1)
  have hj : Joined (FrFam.singleHom.{w} ((Emb1.squash 1).comp ε))
      (FrFam.singleHom ((Emb1.squash 1).comp ε')) := by
    rw [FrFam.singleHom_comp, FrFam.singleHom_comp]
    exact ⟨p.map ((FrFam.continuous_comp _ _ _).comp (continuous_id.prodMk
      (continuous_const (y := q))))⟩
  have h := centreGap_pos_iff_of_joined hj
  have hv : ∀ t : ℝ, 0 < t → 0 < t * invSqrt t ∧ (-t) * invSqrt (-t) < 0 := fun t ht =>
    ⟨mul_pos ht (invSqrt_pos t), mul_neg_of_neg_of_pos (neg_neg_of_pos ht) (invSqrt_pos _)⟩
  have h12 := hv (1 / 2) (by norm_num)
  have g1 : 0 < centreGap ((Emb1.squash 1).comp ε) := by
    change 0 < ((1 / 2) * 0 + 1 / 2 : ℝ) * invSqrt ((1 / 2) * 0 + 1 / 2) -
      ((1 / 2) * 0 + -(1 / 2)) * invSqrt ((1 / 2) * 0 + -(1 / 2))
    simp only [mul_zero, zero_add]
    linarith [h12.1, h12.2]
  have g2 : centreGap ((Emb1.squash 1).comp ε') < 0 := by
    change ((1 / 2) * 0 + -(1 / 2) : ℝ) * invSqrt ((1 / 2) * 0 + -(1 / 2)) -
      ((1 / 2) * 0 + 1 / 2) * invSqrt ((1 / 2) * 0 + 1 / 2) < 0
    simp only [mul_zero, zero_add]
    linarith [h12.1, h12.2]
  exact lt_asymm g2 (h.1 g1)

end FactorizationHomology
