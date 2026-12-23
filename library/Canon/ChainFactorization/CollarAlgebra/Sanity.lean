import Canon.ChainFactorization.CollarAlgebra
import Canon.ChainFactorization.CollarAlgebra.Witnesses.EuclideanDisks
import Canon.ChainFactorization.CubeNerve.Sanity
import Canon.InfinityCat.SymmetricMonoidal.Sanity
import Canon.InfinityCat.Adjunction.Sanity
import Canon.InfinityCat.Equivalence.Sanity
import Canon.FactorizationHomology.ChiralHomology.Sanity
import Canon.Lemmas.ChainFactorization.CollarUnion
import Canon.Lemmas.ChainFactorization.CubeHomology
import Canon.Lemmas.ChainFactorization.CubeMonoidalMaps
import Canon.Lemmas.ChainFactorization.NerveEdges
import Canon.Lemmas.ChainFactorization.TruthValueTheories
import Canon.Lemmas.FactorizationHomology.CubeUnion
import Canon.Lemmas.FactorizationHomology.FramedOperadCubes
import Canon.Lemmas.FactorizationHomology.Properties.Exact
import Canon.Lemmas.FactorizationHomology.Properties.PieceUnion
import Canon.Lemmas.InfinityCat.FunTensorEquivalent
import Canon.Lemmas.InfinityCat.FunTensorRestriction
import Canon.Lemmas.InfinityCat.MappingVertices
import Canon.Lemmas.InfinityCat.CoCartesianDegenerate
import Canon.Lemmas.FurtherTheory.CollarProduct
import Canon.Lemmas.FurtherTheory.CubeNerveEdges
import Canon.Lemmas.FurtherTheory.LinkManifold.Direction
import Canon.Lemmas.FurtherTheory.SingleCubeHom
import Canon.Models.FurtherTheory.SetHomology.FirstLabelValues
import Canon.Models.FurtherTheorems.FramedDisks

/-!
# Tests for collars as algebras, restriction and factorization homology as a functor

* The map from cubes to framed manifolds lies over pointed finite sets, sends `k` cubes to the
  collar over them and an embedding to its action on the collars, and sends disjoint unions of
  cubes to coCartesian edges, for every family and every map of pointed sets.
* Around the origin of the line the collar over a cube is `{x | e⁻¹ < |x| < e}`, two intervals;
  around `ℝ^n` itself it is empty, and around a proper subspace it has a point over every point
  of the cubes.
* The map from cubes to framed manifolds is a symmetric monoidal functor, so restriction along it
  takes every symmetric monoidal functor of framed manifolds to an algebra over `(d + 1)`-cubes.
* It comes from a symmetric monoidal functor to the framed manifolds over the link.  The map of a
  collar to the link is the direction from `ℝ^d`, the projection of `S^(k'-1) × ℝ^(d+1)` to the
  sphere `S^(k'-1)`, `k' = n - d`, and the embeddings keep it.  On the line it is the sign.
* The image of `k` cubes is `S^(k'-1) × ℝ^(d+1)`, once for each cube, the whole of the sphere; one
  of them is `ℝ^n ∖ ℝ^d`.  An edge is the embedding in the second factor and the identity of the
  sphere, and moving a cube up in its first coordinate moves towards `ℝ^d`.
* Restriction along a symmetric monoidal functor exists; on every simplex it is evaluation after
  the functor, and restrictions compose contravariantly.  In truth values restriction to cubes
  has a left adjoint, with invertible unit, given by the colimit over cubes.
* Restriction along the identity is the identity and only the identity; a functor restricted
  along `f` has the composite as its value, so that there is none along a map that moves `{*}`.
* A union of cubes has a framed embedding onto each union of framed disks, and onto no other
  manifold: Euclidean space is a framed disk, the circle is none.  Algebras over framed disks are
  `E_n`-algebras by restriction, so factorization homology is the left adjoint of restriction to
  the cubes.
* In the terminal symmetric monoidal ∞-category the constant functor is factorization homology.
* In truth values, with disjunction as tensor product, an algebra is a truth value `A`, and
  `A ↦ (M ↦ A ∧ (M contains a cube))` is factorization homology; it is computed by the colimit
  over cubes, and every factorization homology has the same values.  The functors constant at
  "contains a cube" and at the unit are none, and neither is the functor with the extra summand
  "has a compact open part", although it restricts to the identity.
* Restriction of algebras from framed disks, with all framed embeddings, to little cubes is an
  equivalence, and factorization homology is left adjoint to restriction to framed disks.
* In sets with the cartesian product every algebra has factorization homology.  At a commutative
  monoid `B` and a framed manifold `M` every factorization homology has the value `π₀ M →₀ B`.
  At the noncommutative monoid of first labels it has at the circle two elements, the classes of
  the monoid modulo `a * b = b * a`.
-/

noncomputable section

namespace ChainFactorization.CollarAlgebraSanity

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open InfinityCat FactorizationHomology TruthValueTheories FurtherTheory FurtherTheory.SetHomology
open RefinedNotions

variable {d n : ℕ}

theorem collarCubes_comp_proj (h : d ≤ n) :
    collarCubes h ≫ FrOp.proj.{1} n = cubeFamilies.proj (d + 1) :=
  (collarCubes h).2.1

theorem collarCubes_app_edge (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    (collarCubes h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
      (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Collar.famFunctor h).map F)) := by
  rw [collarCubes_val]
  refine (congrArg ((CoherentNerve.mapOfEnriched (Collar.enrichedFunctor h)).app _)
    (CubeNerveSanity.cubesAsNerve_edge F _)).trans ((mapOfEnriched_app_edge _ F).trans ?_)
  rw [Collar.underlying_enrichedFunctor_map]
  rfl

/-- A morphism of families of unions of cubes goes to the edge of a morphism of families of
collars, each embedding to its action. -/
theorem collarCubes_edge (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    ∃ G : Collar.famObj h X ⟶ Collar.famObj h Y,
      (collarCubes h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
          (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
        ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
          G.1 i = Sum.inr ⟨j, collarEmbedding h f.1⟩ := by
  refine ⟨(Collar.famFunctor h).map F, collarCubes_app_edge h F, fun i j f hf => ?_⟩
  change Collar.slotMap h (F.1 i) = _
  rw [hf]
  rfl

/-- The family of a vertex of cubes goes to the collars over its members. -/
theorem collarCubes_vertex (h : d ≤ n) (v : (cubeFamilies.{1} (d + 1) : SSet.{1}) _⦋0⦌) :
    FrOp.family ((collarCubes h).1.app _ v) =
      FrFam.of fun i => Sum.inr
        (collar h ((OperadicNerve.family ((cubesAsNerve (d + 1)).hom.app _ v)).2 i).down) :=
  rfl

variable {C D V : SSet.{1}} {p : C ⟶ NFin.{1}} {p' : D ⟶ NFin.{1}} {q : V ⟶ NFin.{1}}

theorem isRestrictionAlong_id_iff (R : (FunTensor p q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})) :
    IsRestrictionAlong p p q (𝟙 C) R ↔ R = 𝟙 _ := by
  rw [IsRestrictionAlong, MonoidalClosed.pre_id]
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  rw [← cancel_mono (FunTensor p q).ι, h]
  simp

theorem isRestrictionAlong_unique {f : C ⟶ D}
    {R R' : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}
    (h : IsRestrictionAlong p p' q f R) (h' : IsRestrictionAlong p p' q f R') : R = R' := by
  rw [← cancel_mono (FunTensor p q).ι, h, h']

/-- The value of a restriction at a functor is its composite. -/
theorem isRestrictionAlong_app {f : C ⟶ D}
    {R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}
    (h : IsRestrictionAlong p p' q f R) (F : D ⟶ V) (hF : IsSymMonFunctor p' q F) :
    (R.app _ ⟨_, (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff p' q F).2 hF⟩).1 =
      homVertexEquiv C V (f ≫ F) :=
  congr($(h).app _ ⟨_, (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff p' q F).2 hF⟩)

/-- Along a symmetric monoidal functor there is a restriction, into every target. -/
theorem exists_isRestrictionAlong {f : C ⟶ D} (hf : IsSymMonFunctor p p' f) :
    ∃ R, IsRestrictionAlong p p' q f R :=
  ⟨Subcomplex.lift _ (range_pre_le_funTensor hf q),
    Subcomplex.lift_ι _ (range_pre_le_funTensor hf q)⟩

/-- Collars send every coCartesian edge of cubes, not only the standard ones, to a coCartesian
edge: they form a symmetric monoidal functor. -/
theorem collarCubes_isSymMonFunctor (h : d ≤ n) :
    IsSymMonFunctor (cubeFamilies.proj (d + 1)) (FrOp.proj.{1} n) (collarCubes h) :=
  (collarCubes h).2

/-- A symmetric monoidal functor of framed manifolds restricts along the collars to an algebra
over `(d + 1)`-cubes, naturally in the functor. -/
theorem exists_restriction_collarCubes (h : d ≤ n) :
    ∃ R, IsRestrictionAlong (cubeFamilies.proj (d + 1)) (FrOp.proj.{1} n) q (collarCubes h) R :=
  exists_isRestrictionAlong (collarCubes_isSymMonFunctor h)

/-- Along the map constant at `{*}` there is no restriction of the endofunctors of `N(Fin_*)`. -/
theorem not_isRestrictionAlong_const :
    ∀ R, ¬ IsRestrictionAlong (𝟙 NFin.{1}) (𝟙 NFin.{1}) (𝟙 NFin.{1})
      (SSet.const (NFin.pt 0)) R := by
  intro R h
  have h₁ := isRestrictionAlong_app h (𝟙 NFin.{1})
    (InfinityCat.SymmetricMonoidalSanity.isSymMonFunctor_id _)
  have h₂ := (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_id_iff _).1 (R.app _
    ⟨_, (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
      (InfinityCat.SymmetricMonoidalSanity.isSymMonFunctor_id (𝟙 NFin.{1}))⟩).2
  rw [h₁] at h₂
  have h₃ := congrArg (fun G : NFin.{1} ⟶ NFin.{1} => G.app _ (NFin.pt 1))
    ((homVertexEquiv NFin.{1} NFin.{1}).injective h₂)
  exact absurd (NFin.pt_injective h₃) (by decide)

theorem mem_ofSimplex_of_funTensor_id (p : C ⟶ NFin.{1}) (k : SimplexCategoryᵒᵖ)
    (c : (FunTensor p (𝟙 NFin.{1}) : SSet.{1}).obj k) :
    c.1 ∈ (SSet.Subcomplex.ofSimplex (homVertexEquiv C NFin.{1} p)).obj k := by
  have := c.2.1
  rwa [fibre, CategoryTheory.Functor.map_id] at this

/-- A map with a strict retraction and a transformation from the composite in the other order,
constant on the image and under the retraction, is left adjoint to the retraction with invertible
unit. -/
theorem exists_adjunction_of_retraction {X Y : SSet.{1}} (hX : SSet.Quasicategory X)
    (hY : SSet.Quasicategory Y) (G : X ⟶ Y) (R : Y ⟶ X) (c : Y ⊗ Δ[1] ⟶ Y) (hGR : G ≫ R = 𝟙 X)
    (h₀ : ι₀ ≫ c = R ≫ G) (h₁ : ι₁ ≫ c = 𝟙 Y) (hG : G ▷ Δ[1] ≫ c = fst _ _ ≫ G)
    (hR : c ≫ R = fst _ _ ≫ R) :
    ∃ adj : Adjunction (C := ⟨X, hX⟩) (D := ⟨Y, hY⟩) (ObjectProperty.homMk G)
      (ObjectProperty.homMk R), IsInvertibleTransformation adj.unit :=
  ⟨{ unit := fst X Δ[1]
     counit := c
     ι₀_unit := ι₀_fst _
     ι₁_unit := (ι₁_fst _).trans hGR.symm
     ι₀_counit := h₀
     ι₁_counit := h₁
     left_triangle := ⟨fst _ _ ≫ G, whiskerLeft_fst_assoc _ _ _,
       (whiskerLeft_fst_assoc _ _ _).trans hG.symm, whiskerLeft_fst_assoc _ _ _⟩
     right_triangle := ⟨fst _ _ ≫ R,
       (whiskerLeft_fst_assoc _ _ _).trans (whiskerRight_fst _ _).symm,
       (whiskerLeft_fst_assoc _ _ _).trans hR.symm, whiskerLeft_fst_assoc _ _ _⟩ },
    InfinityCat.AdjunctionSanity.isInvertibleTransformation_fst X⟩

/-- The symmetric monoidal functors to `N(Fin_*)` over itself form at most a point. -/
theorem funTensor_id_subsingleton (p : C ⟶ NFin.{1}) (k : SimplexCategoryᵒᵖ) :
    Subsingleton ((FunTensor p (𝟙 NFin.{1}) : SSet.{1}).obj k) := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  obtain ⟨g₁, h₁⟩ :=
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (mem_ofSimplex_of_funTensor_id p k a)
  obtain ⟨g₂, h₂⟩ :=
    (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (mem_ofSimplex_of_funTensor_id p k b)
  rw [← h₁, ← h₂, Subsingleton.elim g₁ g₂]

theorem hom_funTensor_id_eq (p : C ⟶ NFin.{1}) {X : SSet.{1}}
    (f g : X ⟶ (FunTensor p (𝟙 NFin.{1}) : SSet.{1})) : f = g := by
  ext k x
  exact @Subsingleton.elim _ (funTensor_id_subsingleton p k) _ _

/-- A map over `N(Fin_*)` is symmetric monoidal to the identity of `N(Fin_*)`. -/
theorem isSymMonFunctor_to_id (p : C ⟶ NFin.{1}) : IsSymMonFunctor p (𝟙 NFin.{1}) p :=
  ⟨Category.comp_id p, fun e _ => isCoCartesianEdge_id (p.app _ e)⟩

/-- The underlying ∞-category of the terminal one is a point. -/
theorem hom_underlying_id_eq {X : SSet.{1}} (f g : X ⟶ (underlying (𝟙 NFin.{1}) : SSet.{1})) :
    f = g := by
  ext k x
  obtain ⟨g₁, h₁⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (f.app k x).2
  obtain ⟨g₂, h₂⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 (g.app k x).2
  exact Subtype.ext (h₁.symm.trans ((Subsingleton.elim g₁ g₂ ▸ rfl : _ = _).trans h₂))

/-- In the terminal symmetric monoidal ∞-category the functor constant at the structure map is
factorization homology. -/
theorem isFactorizationHomology_terminal (n : ℕ) :
    IsFactorizationHomology (𝟙 NFin.{1})
      (SSet.const ⟨_, (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
        (isSymMonFunctor_to_id (FrOp.proj.{1} n))⟩ :
          (FunTensor (cubeFamilies.proj.{1} n) (𝟙 NFin.{1}) : SSet.{1}) ⟶
            (FunTensor (FrOp.proj.{1} n) (𝟙 NFin.{1}) : SSet.{1})) := by
  refine isFactorizationHomology_iff.2 ⟨SSet.const ⟨_,
    (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
      (isSymMonFunctor_to_id (cubeFamilies.proj.{1} n))⟩, inferInstance, inferInstance, ?_, ?_⟩
  · ext k x
    obtain ⟨g, hg⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (mem_ofSimplex_of_funTensor_id _ k x)
    change _ = ((MonoidalClosed.pre (cubeFamilies.{1} n).ι).app NFin.{1}).app k x.1
    rw [← hg, NatTrans.naturality_apply]
    obtain ⟨g', hg'⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1
      (mem_ofSimplex_of_funTensor_id (cubeFamilies.proj.{1} n) k ((SSet.const
        (X := (FunTensor (FrOp.proj.{1} n) (𝟙 NFin.{1}) : SSet.{1}))
        (Y := (FunTensor (cubeFamilies.proj.{1} n) (𝟙 NFin.{1}) : SSet.{1})) ⟨_,
          (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
            (isSymMonFunctor_to_id (cubeFamilies.proj.{1} n))⟩).app k x))
    refine hg'.symm.trans ?_
    rw [Subsingleton.elim g' g]
    rfl
  · exact (exists_adjunction_of_retraction inferInstance inferInstance _ _ (fst _ _)
      (hom_funTensor_id_eq _ _ _) (hom_funTensor_id_eq _ _ _) (ι₁_fst _) (whiskerRight_fst _ _)
      rfl).nonempty

/-! ### Values of the map of collars -/

/-- A union of `k` cubes goes to `k` collars. -/
theorem collarCubes_cubesVertex (h : d ≤ n) {m : ℕ} (k : Fin m → ℕ) :
    (collarCubes h).1.app _ (cubesVertex k) =
      FrOp.vertex (FrFam.of fun i => (Sum.inr (collar h (k i)) : Piece n)) := by
  have e : OperadicNerve.family ((cubesAsNerve (d + 1)).hom.app _ (cubesVertex k)) =
      (⟨m, fun i => ULift.up (k i)⟩ : CubeObj.Families (d + 1)) :=
    CubeObj.toRect_injective (Subtype.ext
      ((CubeNerveSanity.cubesAsNerve_vertex (cubesVertex k)).symm.trans (FrOp.family_vertex _)))
  refine ((FrOp.vertex_family _).symm.trans (congrArg FrOp.vertex ?_))
  exact congrArg (Collar.famObj h) e

/-- Around `ℝ^n` itself a cube goes to a manifold without points. -/
theorem collarCubes_self_isEmpty (m : ℕ) (k : Fin m → ℕ) (i : Fin m) :
    (FrOp.family ((collarCubes (le_refl n)).1.app _ (cubesVertex k))).card = m ∧
      IsEmpty (Piece.pts (Sum.inr (collar (le_refl n) (k i)) : Piece n)) :=
  ⟨by rw [collarCubes_cubesVertex, FrOp.family_vertex],
    ⟨fun y => (Collar.mem_support_collar.1 y.2).2.1
      (funext fun i => by simp [SliceExtension.rest_apply])⟩⟩

/-- The map sends disjoint unions to disjoint unions: over every map of pointed sets and from
every family of unions of cubes there is a coCartesian edge with a coCartesian image. -/
theorem collarCubes_isCoCartesianEdge (h : d ≤ n) {m l : ℕ} (k : Fin m → ℕ)
    (α : Fin m → Option (Fin l)) :
    ∃ u : (cubeFamilies.{1} (d + 1) : SSet.{1}) _⦋1⦌,
      (cubeFamilies.{1} (d + 1) : SSet.{1}).δ 1 u = cubesVertex k ∧
      (cubeFamilies.proj (d + 1)).app _ u =
        ComposableArrows.mk₁ (α : FinPtd.of.{1} m ⟶ FinPtd.of l) ∧
      IsCoCartesianEdge (cubeFamilies.proj (d + 1)) u ∧
      IsCoCartesianEdge (FrOp.proj.{1} n) ((collarCubes h).1.app _ u) := by
  classical
  let e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃
      Fin (Nat.card (Σ i : {i // α i = some j}, Fin (k i))) := fun j => Finite.equivFin _
  let X : CubeObj.Families (d + 1) := ⟨m, fun i => ULift.up (k i)⟩
  let Y : CubeObj.Families (d + 1) :=
    ⟨l, fun j => ULift.up (Nat.card (Σ i : {i // α i = some j}, Fin (k i)))⟩
  let F : X ⟶ Y := CubeObj.ofRectHom (RectFam.unionHom e)
  have hF : CubeObj.toRectHom F = RectFam.unionHom e :=
    (CubeObj.homHomeomorph X Y).apply_symm_apply _
  refine ⟨⟨_, RectFam.unionHom_mem_cubeFamilies e⟩, Subtype.ext (FrOp.δ_one_ofNerve_app_mk₁ _),
    (FrOp.proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (RectFam.index_unionHom e)),
    RectFam.isCoCartesianEdge_unionHom e, ?_⟩
  have hc : (collarCubes h).1.app _ ⟨_, RectFam.unionHom_mem_cubeFamilies e⟩ =
      (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌)
        (ComposableArrows.mk₁ ((Collar.famFunctor h).map F)) := by
    refine (congrArg (fun x => (collarCubes h).1.app _ x) (Subtype.ext
      (congrArg (fun g => (FrOp.ofNerve (d + 1)).app (op ⦋1⦌) (ComposableArrows.mk₁ g.1)) hF.symm) :
        _ = (⟨_, CubeNerveSanity.edge_mem F⟩ :
          (cubeFamilies.{1} (d + 1) : SSet.{1}) _⦋1⦌))).trans ?_
    exact collarCubes_app_edge h F
  rw [hc]
  exact FrOp.isCoCartesianEdge_of_isExact (Collar.isExact_famFunctor_map_unionHom h e F hF)

/-- An edge of one cube to another moves the collar in the factor `ℝ^(d+1)` by the embedding and
fixes the direction in the sphere. -/
theorem collarCubes_edge_moves (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    ∃ G : Collar.famObj h X ⟶ Collar.famObj h Y,
      (collarCubes h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
          (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
        ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
          ∃ g : Emb1 (Sum.inr (collar h (X.2 i).down) : Piece n)
              (Sum.inr (collar h (Y.2 j).down)),
            G.1 i = Sum.inr ⟨j, g⟩ ∧ ∀ p : (collar h (X.2 i).down).support,
              Collar.cubePoint h _ (g.map p) = f.1.map (Collar.cubePoint h _ p) ∧
                Collar.direction d (Collar.val h _ (g.map p)) =
                  Collar.direction d (Collar.val h _ p) := by
  obtain ⟨G, hG, hv⟩ := collarCubes_edge h F
  exact ⟨G, hG, fun i j f hf => ⟨_, hv i j f hf, fun p =>
    ⟨Collar.cubePoint_map f.1.map p, Collar.direction_place _ (Collar.rest_val_ne_zero p)⟩⟩⟩

/-- Around the origin of the line one cube goes to the two intervals at distance between `e⁻¹`
and `e` from the origin. -/
theorem collarCubes_line (y : Fin 1 → ℝ) :
    (((0 : ℕ → ℝ), y) : Inf 1) ∈ (collar (Nat.zero_le 1) 1).support ↔
      Real.exp (-1) < |y 0| ∧ |y 0| < Real.exp 1 := by
  have hr : SliceExtension.rest 0 1 y = y := funext fun i => by
    simp [SliceExtension.rest_apply]
  have hl : ∀ hy : y 0 ≠ 0, Collar.logRadius 0 y = Real.log |y 0| := fun hy => by
    have e : Collar.radiusSq 0 y = |y 0| * |y 0| := by
      simp [Collar.radiusSq, Collar.normalInner, hr]
    rw [Collar.logRadius, e, Real.log_mul (abs_ne_zero.2 hy) (abs_ne_zero.2 hy)]
    ring
  refine Collar.mem_support_collar.trans ⟨fun ⟨_, hne, c, hc⟩ => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have hy : y 0 ≠ 0 := fun e => hne (hr.trans (funext fun i =>
      (congrArg y (Subsingleton.elim i 0)).trans e))
    have := hc 0
    rw [Subsingleton.elim c 0] at this
    simp [Collar.coords, Collar.shift, hl hy] at this
    obtain ⟨a, b⟩ := abs_lt.1 (show abs (Real.log |y 0|) < 1 by simpa [Real.log_abs] using this)
    constructor
    · calc Real.exp (-1) < Real.exp (Real.log |y 0|) := Real.exp_lt_exp.2 a
        _ = |y 0| := Real.exp_log (abs_pos.2 hy)
    · calc |y 0| = Real.exp (Real.log |y 0|) := (Real.exp_log (abs_pos.2 hy)).symm
        _ < Real.exp 1 := Real.exp_lt_exp.2 b
  · have hy : y 0 ≠ 0 := abs_pos.1 ((Real.exp_pos _).trans h1)
    refine ⟨rfl, fun e => hy (by rw [hr] at e; exact congrFun e 0), 0, fun j => ?_⟩
    rw [Subsingleton.elim (α := Fin 1) j 0]
    have a : -1 < Real.log |y 0| := (Real.lt_log_iff_exp_lt (abs_pos.2 hy)).2 h1
    have b : Real.log |y 0| < 1 := (Real.log_lt_iff_lt_exp (abs_pos.2 hy)).2 h2
    rw [Real.log_abs] at a b
    simpa [Collar.coords, Collar.shift, hl hy, abs_lt] using ⟨by linarith, by linarith⟩

/-- Around a proper subspace every cube goes to a manifold with a point at every place over it. -/
theorem collarCubes_exists_over (h : d < n) (k : ℕ) (c : Fin k) (a : Cube (d + 1)) :
    ∃ y : Fin n → ℝ, (((0 : ℕ → ℝ), y) : Inf n) ∈ (collar h.le k).support ∧
      Collar.coords h.le y = Collar.shift d (c : ℕ) + (a : Fin (d + 1) → ℝ) := by
  have he : SliceExtension.rest d n (Pi.single ⟨d, h⟩ (1 : ℝ)) ≠ 0 := fun e => by
    simpa [SliceExtension.rest_apply] using congrFun e ⟨d, h⟩
  refine ⟨_, Collar.mem_support_collar.2
    ⟨rfl, Collar.rest_place_ne_zero (Collar.shift d (c : ℕ) + (a : Fin (d + 1) → ℝ)) he, c, ?_⟩,
    Collar.coords_place h.le _ he⟩
  change Collar.coords h.le (Collar.place _ (Pi.single ⟨d, h⟩ (1 : ℝ))) - _ ∈ _
  rw [Collar.coords_place h.le _ he, add_sub_cancel_left]
  exact a.2

/-! ### Over the link -/

/-- A union of `k` cubes goes to `k` collars, with the direction from `ℝ^d` as the map to the
link. -/
theorem collarCubesOverLink_cubesVertex (h : d ≤ n) {m : ℕ} (k : Fin m → ℕ) :
    (collarCubesOverLink h).1.app _ (cubesVertex k) =
      OperadicNerve.vertex (⟨m, fun i => LinkManifold.offLinear (Sum.inr (collar h (k i)))
        Collar.rest_val_ne_zero⟩ : LinkManifold.Families d n) := by
  have e : OperadicNerve.family ((cubesAsNerve (d + 1)).hom.app _ (cubesVertex k)) =
      (⟨m, fun i => ULift.up (k i)⟩ : CubeObj.Families (d + 1)) :=
    CubeObj.toRect_injective (Subtype.ext
      ((CubeNerveSanity.cubesAsNerve_vertex (cubesVertex k)).symm.trans (FrOp.family_vertex _)))
  refine (OperadicNerve.vertex_family _).symm.trans (congrArg OperadicNerve.vertex ?_)
  exact congrArg (collarFamily h) e

/-- The collar over `k` cubes is `S^(n-d-1)` times `k` copies of `ℝ^(d+1)`, and its map to the link
is the projection to the sphere. -/
theorem linkHomeomorph_direction (h : d ≤ n) (k : ℕ) (p : (collar h k).support) :
    LinkManifold.linkHomeomorph h ((LinkManifold.offLinear (Sum.inr (collar h k))
        Collar.rest_val_ne_zero).toLink p) =
      (FurtherTheory.Collar.collarSphereHomeomorph h k p).1 :=
  rfl

/-- The collars over the members of a family, with their directions from `ℝ^d`. -/
def collarsOverLink (h : d ≤ n) (X : CubeObj.Families (d + 1)) : LinkManifold.Families d n :=
  ⟨X.1, fun i => LinkManifold.offLinear (Sum.inr (collar h (X.2 i).down)) Collar.rest_val_ne_zero⟩

/-- An embedding of cubes goes to its action on the collars, with a constant homotopy of maps to the
link: the action keeps the direction. -/
theorem collarCubesOverLink_edge (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    ∃ G : collarsOverLink h X ⟶ collarsOverLink h Y,
      (collarCubesOverLink h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ = OperadicNerve.edge G ∧
        ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ → ∃ e,
          G.1 i = Sum.inr ⟨j, LinkManifold.Hom.ofStrict (collarEmbedding h f.1) e⟩ := by
  refine ⟨collarFamilyMap h F, ?_, fun i j f hf => ⟨toLink_collarEmbedding h f.1, ?_⟩⟩
  · exact (congrArg ((CoherentNerve.mapOfEnriched (collarFamilies h)).app _)
      (CubeNerveSanity.cubesAsNerve_edge F _)).trans (operadicNerveMap_app_edge
        (keepsDisjoint_collarFunctor h) (continuous_collarFunctor_map h) F)
  · change componentMap (collarFunctor h) (F.1 i) = _
    rw [hf]
    rfl

/-- Around the origin of the line the map to the link, two points, is the sign. -/
theorem direction_line (k : ℕ) (p : (collar (Nat.zero_le 1) k).support) :
    ((LinkManifold.offLinear (Sum.inr (collar (Nat.zero_le 1) k))
      Collar.rest_val_ne_zero).toLink p).1 = fun _ => (p : Inf 1).2 0 / |(p : Inf 1).2 0| :=
  FurtherTheory.Collar.direction_line _

/-! ### The collars as products -/

/-- A union of `k` cubes goes to the whole of `S^(n-d-1) × ℝ^(d+1)`, once for each cube. -/
theorem collarCubes_cubesVertex_product (h : d ≤ n) {m : ℕ} (k : Fin m → ℕ) :
    (collarCubes h).1.app _ (cubesVertex k) =
        FrOp.vertex (FrFam.of fun i => (Sum.inr (collar h (k i)) : Piece n)) ∧
      ∀ i, Nonempty (Piece.pts (Sum.inr (collar h (k i)) : Piece n) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 ×
          (Fin (k i) × (Fin (d + 1) → ℝ))) :=
  ⟨collarCubes_cubesVertex h k, fun i => ⟨FurtherTheory.Collar.collarSphereHomeomorph h (k i)⟩⟩

/-- One cube goes to a copy of `ℝ^n ∖ ℝ^d`. -/
theorem collarCubes_one_complement (h : d ≤ n) :
    (collarCubes h).1.app _ (cubesVertex fun _ : Fin 1 => 1) =
        FrOp.vertex (FrFam.of fun _ : Fin 1 => (Sum.inr (collar h 1) : Piece n)) ∧
      Nonempty (Piece.pts (Sum.inr (collar h 1) : Piece n) ≃ₜ
        {x : Fin n → ℝ // SliceExtension.rest d n x ≠ 0}) :=
  ⟨collarCubes_cubesVertex h _, ⟨FurtherTheory.Collar.collarComplementHomeomorph h⟩⟩

/-- Every member of the image of a family of cubes is a product with the whole of the sphere. -/
theorem collarCubes_members_product (h : d ≤ n) {m : ℕ} (k : Fin m → ℕ) :
    ∀ i, ∃ j : Fin m, Nonempty
      (Piece.pts ((FrOp.family ((collarCubes h).1.app _ (cubesVertex k))).piece i) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n - d))) 1 ×
          (Fin (k j) × (Fin (d + 1) → ℝ))) := by
  rw [collarCubes_cubesVertex, FrOp.family_vertex]
  exact fun i => ⟨i, ⟨FurtherTheory.Collar.collarSphereHomeomorph h (k i)⟩⟩

/-- For links, a line in three-space: a cube goes to the circle times the plane, a connected
manifold, and around a hyperplane to two half spaces. -/
theorem collarCubes_members_link :
    (∀ i, Nonempty
      (Piece.pts ((FrOp.family ((collarCubes (d := 1) (n := 3) (by norm_num)).1.app _
          (cubesVertex fun _ : Fin 1 => 1))).piece i) ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × (Fin 1 × (Fin 2 → ℝ)))) ∧
      ∀ i, Nonempty
        (Piece.pts ((FrOp.family ((collarCubes (d := 2) (n := 3) (by norm_num)).1.app _
            (cubesVertex fun _ : Fin 1 => 1))).piece i) ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 × (Fin 1 × (Fin 3 → ℝ))) :=
  ⟨fun i => (collarCubes_members_product _ _ i).choose_spec,
    fun i => (collarCubes_members_product _ _ i).choose_spec⟩

/-- Every member of the image contains with each point its mirror image in `ℝ^d`, so it is on
no single side of it. -/
theorem collarCubes_members_antipode (h : d ≤ n) {m : ℕ} (k : Fin m → ℕ) :
    ∀ i, ∀ y ∈ Set.range
        (Piece.incl ((FrOp.family ((collarCubes h).1.app _ (cubesVertex k))).piece i)),
      (y.1, y.2 - (2 : ℝ) • SliceExtension.rest d n y.2) ∈ Set.range
        (Piece.incl ((FrOp.family ((collarCubes h).1.app _ (cubesVertex k))).piece i)) := by
  rw [collarCubes_cubesVertex, FrOp.family_vertex]
  rintro i _ ⟨p, rfl⟩
  obtain ⟨y, hy⟩ := p
  obtain ⟨h₀, hne, c, hc⟩ := Collar.mem_support_collar.1 hy
  have hr : SliceExtension.rest d n (y.2 - (2 : ℝ) • SliceExtension.rest d n y.2) =
      (-1 : ℝ) • SliceExtension.rest d n y.2 := by
    rw [map_sub, map_smul, SliceExtension.rest_rest]
    module
  have hco : Collar.coords h (y.2 - (2 : ℝ) • SliceExtension.rest d n y.2) =
      Collar.coords h y.2 := by
    simp [Collar.coords, Collar.logRadius, Collar.radiusSq, Collar.normalInner, hr,
      SliceExtension.restrict_rest]
  refine ⟨⟨(y.1, y.2 - (2 : ℝ) • SliceExtension.rest d n y.2), Collar.mem_support_collar.2
    ⟨h₀, ?_, c, ?_⟩⟩, rfl⟩
  · rw [hr]
    simpa using hne
  · rw [hco]
    exact hc

/-- Over each point of the cubes there is exactly one point in each unit normal direction. -/
theorem collarCubes_existsUnique (h : d ≤ n) (k : ℕ) {θ : Fin n → ℝ}
    (hθ : SliceExtension.rest d n θ = θ ∧ Collar.normalInner d θ θ = 1)
    (a : Fin k × Cube (d + 1)) :
    ∃! p : (collar h k).support,
      Collar.direction d (Collar.val h k p) = θ ∧ Collar.cubePoint h k p = a := by
  refine ⟨(FurtherTheory.Collar.collarHomeomorph h k).symm (⟨θ, hθ⟩, a), ?_, fun p hp => ?_⟩
  · have e := (FurtherTheory.Collar.collarHomeomorph h k).apply_symm_apply (⟨θ, hθ⟩, a)
    exact ⟨congrArg (fun z => (z.1 : Fin n → ℝ)) e, congrArg Prod.snd e⟩
  · exact (FurtherTheory.Collar.collarHomeomorph h k).eq_symm_apply.2
      (Prod.ext (Subtype.ext hp.1) hp.2)

/-- In the product of the sphere and the cubes an edge is the identity times the embedding. -/
theorem collarCubes_edge_product (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    ∃ G : Collar.famObj h X ⟶ Collar.famObj h Y,
      (collarCubes h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
          (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
        ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
          ∃ g : Emb1 (Sum.inr (collar h (X.2 i).down) : Piece n)
              (Sum.inr (collar h (Y.2 j).down)),
            G.1 i = Sum.inr ⟨j, g⟩ ∧ ∀ p : (collar h (X.2 i).down).support,
              FurtherTheory.Collar.collarHomeomorph h _ (g.map p) =
                Prod.map id f.1.map (FurtherTheory.Collar.collarHomeomorph h _ p) := by
  obtain ⟨G, hG, hv⟩ := collarCubes_edge h F
  exact ⟨G, hG, fun i j f hf => ⟨_, hv i j f hf, fun p =>
    FurtherTheory.Collar.collarHomeomorph_map f.1.map p⟩⟩

/-- A rectilinear map of one cube acts on minus the logarithm of the distance by its first
component and on the first `d` coordinates by the others. -/
theorem collarCubes_edge_coords (h : d ≤ n) (ρ : RectMap (d + 1)) :
    ∃ G : Collar.famObj h (FurtherTheory.oneCube (d + 1)) ⟶
        Collar.famObj h (FurtherTheory.oneCube (d + 1)),
      (collarCubes h).1.app _
          ⟨_, FurtherTheory.CubeNerveEdges.edge_mem (FurtherTheory.singleCubeHom ρ)⟩ =
          (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
        ∀ (i j : Fin 1) (g : Emb1 (Sum.inr (collar h 1) : Piece n) (Sum.inr (collar h 1))),
          G.1 i = Sum.inr ⟨j, g⟩ → ∀ p : (collar h 1).support,
            Collar.coords h (Collar.val h 1 (g.map p)) =
              ρ.affine (Collar.coords h (Collar.val h 1 p)) := by
  obtain ⟨G, hG, hv⟩ := collarCubes_edge h (FurtherTheory.singleCubeHom ρ)
  refine ⟨G, hG, fun i j g hg p => ?_⟩
  have e := Sum.inr.inj (hg.symm.trans (hv i i _ (FurtherTheory.singleCubeHom_apply ρ i)))
  obtain ⟨rfl, hge⟩ := Sigma.mk.inj e
  obtain rfl := eq_of_heq hge
  have h₀ : ∀ c : Fin 1, Collar.shift d (c : ℕ) = 0 := fun c => by
    rw [Fin.fin_one_eq_zero c]
    funext s
    induction s using Fin.cases <;> simp [Collar.shift]
  have hc : ∀ q : (collar h 1).support,
      Collar.coords h (Collar.val h 1 q) = ((Collar.cubePoint h 1 q).2 : Fin (d + 1) → ℝ) :=
    fun q => by rw [← Collar.shift_add_cubePoint q, h₀, zero_add]
  rw [hc, hc]
  exact congrArg (fun z => ((z.2 : Cube (d + 1)) : Fin (d + 1) → ℝ))
    (Collar.cubePoint_map (Emb1.ofRect ρ).map p)

/-- The homotopy of framings of an edge starts at the identity and rescales the vectors normal to
`ℝ^d` and to the direction, at the end by the quotient of the distances. -/
theorem collarCubes_edge_framing (h : d ≤ n) {X Y : CubeObj.Families (d + 1)} (F : X ⟶ Y) :
    ∃ G : Collar.famObj h X ⟶ Collar.famObj h Y,
      (collarCubes h).1.app _ ⟨_, CubeNerveSanity.edge_mem F⟩ =
          (CoherentNerve.ofNerve (FrFam.{1} n)).app (op ⦋1⦌) (ComposableArrows.mk₁ G) ∧
        ∀ i j (f : X.2 i ⟶ Y.2 j), F.1 i = Sum.inr ⟨j, f⟩ →
          ∃ g : Emb1 (Sum.inr (collar h (X.2 i).down) : Piece n)
              (Sum.inr (collar h (Y.2 j).down)),
            G.1 i = Sum.inr ⟨j, g⟩ ∧ ∀ (p : (collar h (X.2 i).down).support) (v : Fin n → ℝ),
              SliceExtension.rest d n v = v →
              Collar.normalInner d (Collar.direction d (Collar.val h _ p)) v = 0 →
                g.path (p, 0) = 1 ∧
                ((g.path (p, 1) : GLn n) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) v =
                  Real.exp (Collar.logRadius d (Collar.val h _ (g.map p)) -
                    Collar.logRadius d (Collar.val h _ p)) • v := by
  obtain ⟨G, hG, hv⟩ := collarCubes_edge h F
  refine ⟨G, hG, fun i j f hf => ⟨_, hv i j f hf, fun p v h₁ h₂ =>
    ⟨(collarEmbedding h f.1).path_zero p, ?_⟩⟩⟩
  refine (FurtherTheory.Collar.path_apply_normal f.1.map f.1.path p 1 h₁ h₂).trans ?_
  rw [Set.Icc.coe_one, one_mul]
  rfl

/-! ### Restriction -/

/-- A map is restriction along `f` exactly if at every simplex of functors and every simplex
`c` its value is the value at `f c`. -/
theorem isRestrictionAlong_iff_eval {f : C ⟶ D}
    (R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})) :
    IsRestrictionAlong p p' q f R ↔
      ∀ (m : SimplexCategoryᵒᵖ) (c : C.obj m) (x : (FunTensor p' q : SSet.{1}).obj m),
        (MonoidalClosed.uncurry (R ≫ (FunTensor p q).ι)).app m (c, x) =
          (MonoidalClosed.uncurry (FunTensor p' q).ι).app m (f.app m c, x) := by
  refine ⟨fun h m c x => ?_, fun h => ?_⟩
  · rw [IsRestrictionAlong] at h
    rw [h, MonoidalClosed.uncurry_pre_app]
    rfl
  · apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_pre_app]
    ext m z
    exact h m z.1 z.2

/-- Restriction along a composite is restriction along the first map after restriction along
the second. -/
theorem isRestrictionAlong_comp {E : SSet.{1}} {r : E ⟶ NFin.{1}} {f : C ⟶ D} {g : D ⟶ E}
    {R : (FunTensor p' q : SSet.{1}) ⟶ (FunTensor p q : SSet.{1})}
    {S : (FunTensor r q : SSet.{1}) ⟶ (FunTensor p' q : SSet.{1})}
    (hR : IsRestrictionAlong p p' q f R) (hS : IsRestrictionAlong p' r q g S) :
    IsRestrictionAlong p r q (f ≫ g) (S ≫ R) := by
  rw [IsRestrictionAlong] at hR hS ⊢
  rw [Category.assoc, hR, ← Category.assoc, hS, Category.assoc, MonoidalClosed.pre_map,
    NatTrans.comp_app]

/-- Restriction along a point takes every simplex of functors to its value at that point. -/
theorem isRestrictionAlong_point_apply {x : D _⦋0⦌}
    {R : (FunTensor p' q : SSet.{1}) ⟶
      (FunTensor (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{1}) ⟶ NFin.{1}) q : SSet.{1})}
    (h : IsRestrictionAlong (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{1}) ⟶ NFin.{1}) p' q
      (SSet.const x) R) :
    lift (SSet.const (yonedaEquiv (𝟙 Δ[0]))) R ≫
        MonoidalClosed.uncurry
          (FunTensor (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{1}) ⟶ NFin.{1}) q).ι =
      lift (SSet.const x) (𝟙 _) ≫ MonoidalClosed.uncurry (FunTensor p' q).ι := by
  ext m σ
  have := (isRestrictionAlong_iff_eval R).1 h m
    (((SSet.const (yonedaEquiv (𝟙 Δ[0]))) :
      (FunTensor p' q : SSet.{1}) ⟶ (Δ[0] : SSet.{1})).app m σ) σ
  rw [MonoidalClosed.uncurry_natural_left] at this
  exact this

/-- The symmetric monoidal functors from a point over `⟨1⟩` are, by their values, the underlying
∞-category, so restriction along a point is evaluation at it. -/
theorem exists_iso_funTensor_point (hq : InnerFibration q) :
    ∃ e : (FunTensor (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{1}) ⟶ NFin.{1}) q : SSet.{1}) ≅
        (underlying q : SSet.{1}),
      e.hom ≫ (underlying q).ι =
        lift (SSet.const (yonedaEquiv (𝟙 Δ[0]))) (𝟙 _) ≫ MonoidalClosed.uncurry
          (FunTensor (SSet.const (NFin.pt 1) : (Δ[0] : SSet.{1}) ⟶ NFin.{1}) q).ι := by
  let P : (Δ[0] : SSet.{1}) ⟶ NFin.{1} := SSet.const (NFin.pt 1)
  let T : SSet.{1} := (FunTensor P q : SSet.{1})
  let U : SSet.{1} := (underlying q : SSet.{1})
  let a : T ⟶ V := lift (SSet.const (yonedaEquiv (𝟙 Δ[0]))) (𝟙 _) ≫
    MonoidalClosed.uncurry (FunTensor P q).ι
  have ha : a ≫ q = SSet.const (NFin.pt 1) := by
    rw [Category.assoc, uncurry_ι_comp, lift_fst_assoc, SSet.const_comp]
    rfl
  let b : T ⟶ U := Subcomplex.lift a (range_le_fibre _ _ _ ha)
  have hb : b ≫ (underlying q).ι = a := Subcomplex.lift_ι _ _
  let g : (Δ[0] : SSet.{1}) ⊗ U ⟶ V := snd _ _ ≫ (underlying q).ι
  have hg : g ≫ q = fst _ _ ≫ P := by
    rw [Category.assoc, fibre_ι_comp, SSet.comp_const]
    simp [P, SSet.comp_const]
  have hS : ∀ (m : SimplexCategoryᵒᵖ) (y z : (Δ[0] : SSet.{1}).obj m), y = z := fun _ _ _ =>
    stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  let c : U ⟶ T := toFunTensor g hg fun x => by
    refine ⟨by rw [Category.assoc, hg, lift_fst_assoc, Category.id_comp], fun e _ => ?_⟩
    obtain ⟨z, rfl⟩ : ∃ z, (Δ[0] : SSet.{1}).σ 0 z = e :=
      ⟨yonedaEquiv (𝟙 Δ[0]), hS _ _ _⟩
    refine Eq.mpr (congrArg (IsCoCartesianEdge q)
      (NatTrans.naturality_apply (lift (𝟙 (Δ[0] : SSet.{1})) (SSet.const x) ≫ g)
        (SimplexCategory.σ 0).op z)) ?_
    exact isCoCartesianEdge_σ_zero hq _
  have hc : MonoidalClosed.uncurry (c ≫ (FunTensor P q).ι) = g :=
    (congrArg MonoidalClosed.uncurry (Subcomplex.lift_ι _ _)).trans
      (MonoidalClosed.uncurry_curry g)
  refine ⟨⟨b, c, ?_, ?_⟩, hb⟩
  · rw [← cancel_mono (FunTensor P q).ι, Category.id_comp, Category.assoc]
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_left, hc]
    ext m z
    change (b.app m z.2).1 = _
    rw [show (b.app m z.2).1 = a.app m z.2 from rfl]
    exact congrArg ((MonoidalClosed.uncurry (FunTensor P q).ι).app m)
      (Prod.ext (hS _ _ _) rfl)
  · rw [← cancel_mono (underlying q).ι, Category.id_comp, Category.assoc, hb]
    have hz : c ≫ lift (SSet.const (yonedaEquiv (𝟙 Δ[0]))) (𝟙 T) =
        lift (SSet.const (yonedaEquiv (𝟙 Δ[0]))) (𝟙 U) ≫ (Δ[0] : SSet.{1}) ◁ c := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hz, Category.assoc, ← MonoidalClosed.uncurry_natural_left, hc]
    simp [g]
    exact (Category.id_comp _).symm

/-! ### Framed disks -/

/-- A framed manifold is a union of framed disks exactly when a union of cubes has a framed
embedding onto it. -/
theorem single_mem_framedDisks_iff (M : Piece n) :
    FrOp.vertex (FrFam.single M) ∈ (framedDisks n).obj (op ⦋0⦌) ↔
      ∃ (k : ℕ) (e : Emb1 (Sum.inl k : Piece n) M), Function.Surjective e.map :=
  (vertex_mem_framedDisks_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- Euclidean space is a framed disk, although it is no union of cubes. -/
theorem lin_mem_framedDisks (n : ℕ) :
    FrOp.vertex (FrFam.single (Sum.inr (FramedManifold.lin 1))) ∈ (framedDisks n).obj (op ⦋0⦌) ∧
      FrOp.vertex (FrFam.single (Sum.inr (FramedManifold.lin 1))) ∉
        (cubeFamilies.{1} n).obj (op ⦋0⦌) :=
  ⟨(single_mem_framedDisks_iff _).2 ⟨1, exists_surjective_emb1_lin n⟩, fun h =>
    Sum.inr_ne_inl ((vertex_mem_cubeFamilies_iff _).1 h (0 : Fin 1)).choose_spec⟩

/-- The circle is not a union of framed disks. -/
theorem circle_notMem_framedDisks :
    FrOp.vertex (FrFam.single (Sum.inr FramedManifold.circle)) ∉
      (framedDisks 1).obj (op ⦋0⦌) := fun h => by
  obtain ⟨k, e, he⟩ := (single_mem_framedDisks_iff _).1 h
  obtain ⟨e', -⟩ := exists_inverse_of_surjective e.hasSmoothInverse_cubes he
  exact not_hasCompactOpen_inl k (hasCompactOpen_circle.of_emb1 e')

/-- Algebras over framed disks, with all their framed embeddings, are algebras over the unions of
cubes, with their rectilinear embeddings. -/
theorem exists_restriction_framedDisks_isEquivalence (n : ℕ) [InnerFibration q] :
    ∃ R, IsRestrictionAlong (cubeFamilies.proj n) (framedDisks.proj n) q
      (Subcomplex.homOfLE (cubeFamilies_le_framedDisks n)) R ∧ IsEquivalence R := by
  obtain ⟨R, -, hR, -⟩ := exists_framedDisks_restrictions n q
  exact ⟨R, hR, isEquivalence_framedDisks_restriction hR⟩

/-- Factorization homology is the left adjoint of restriction to the unions of cubes with their
rectilinear embeddings. -/
theorem isFactorizationHomology_iff_adjunction_cubes [InnerFibration q]
    {G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})} :
    IsFactorizationHomology q G ↔ ∃ res hC hD,
      IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) q (cubeFamilies n).ι res ∧
        Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk G)
          (ObjectProperty.homMk res)) :=
  isFactorizationHomology_iff

theorem exists_adjunction_truthFunctor {res : Theories n ⟶ Algebras n}
    (hres : IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) PropFam.proj
      (cubeFamilies n).ι res) :
    ∃ (hC : SSet.Quasicategory (Algebras n)) (hD : SSet.Quasicategory (Theories n))
      (adj : Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (truthFunctor n))
        (ObjectProperty.homMk res)), IsInvertibleTransformation adj.unit := by
  have : IsSymmetricMonoidal PropFam.proj.{1} := PropFam.isSymmetricMonoidal_proj
  have hGR : truthFunctor n ≫ res = 𝟙 _ := functorWith_comp_restriction _ _ _ (fun _ => id) hres
  let G₀ : Theories n ⊗ Δ[1] ⟶ Theories n := fst _ _ ≫ res ≫ truthFunctor n
  let G₁ : Theories n ⊗ Δ[1] ⟶ Theories n := fst _ _
  let E := fun φ : Theories n ⊗ Δ[1] ⟶ Theories n =>
    MonoidalClosed.uncurry (φ ≫ (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι)
  have hproj : ∀ φ, E φ ≫ PropFam.proj = fst _ _ ≫ FrOp.proj n := fun φ => by
    simp only [E, MonoidalClosed.uncurry_natural_left, Category.assoc, uncurry_ι_comp,
      whiskerLeft_fst_assoc]
  have hle : ∀ (v : (FrOp.{1} n ⊗ (Theories n ⊗ Δ[1])) _⦋0⦌)
      (a : Fin (((E G₀).app _ v).obj 0).card),
      (((E G₀).app _ v).obj 0).mem a → memAt (((E G₁).app _ v).obj 0) a := fun v => by
    simp only [E]
    rw [eval_vertex, eval_vertex]
    exact memAt_of_mem_truthFunctor hres v.2.1 v.1
  let b := between (E G₀) (E G₁) (snd _ _ ≫ snd _ _) ((hproj _).trans (hproj _).symm) hle
  have hb : ∀ (x : (Theories n ⊗ Δ[1]) _⦋0⦌),
      lift (𝟙 (FrOp.{1} n)) (SSet.const x) ≫ b = (homVertexEquiv _ _).symm
        ((if stdSimplex.obj₀Equiv x.2 = 0 then G₀ else G₁).app _ x).1 := fun x => by
    refine nerve_hom_ext ?_ fun w => ?_
    · rw [Category.assoc, between_comp_proj, hproj, lift_fst_assoc, Category.id_comp]
      exact (isSymMonFunctor_of_vertex _).1.symm
    · have hw : (lift (𝟙 (FrOp.{1} n)) (SSet.const x)).app _ w = (w, x) :=
        Prod.ext rfl (InfinityCat.const_app_vertex x w)
      change b.app _ ((lift (𝟙 (FrOp.{1} n)) (SSet.const x)).app _ w) = _
      rw [hw]
      split_ifs with ht
      · exact (between_of_zero _ _ _ _ _ _ ht).trans (eval_vertex G₀ (w, x))
      · exact (between_of_one _ _ _ _ _ _ ((Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left ht)).trans
          (eval_vertex G₁ (w, x))
  let c : Theories n ⊗ Δ[1] ⟶ Theories n := toFunTensor b ((between_comp_proj _ _ _ _ _).trans
    (hproj _)) fun x => by rw [hb]; exact isSymMonFunctor_of_vertex _
  have hc : ∀ x,
      c.app _ x = (if stdSimplex.obj₀Equiv x.2 = 0 then G₀ else G₁).app _ x := fun x => by
    refine Subtype.ext ((homVertexEquiv _ _).symm.injective ?_)
    refine (InfinityCat.homVertexEquiv_symm_app
      (c ≫ (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι) x).trans ?_
    have e : c ≫ (FunTensor (FrOp.proj.{1} n) PropFam.proj).ι = MonoidalClosed.curry b := rfl
    rw [e, MonoidalClosed.uncurry_curry]
    exact hb x
  refine ⟨inferInstance, inferInstance, exists_adjunction_of_retraction _ _ _ _ c hGR
    (funTensor_hom_ext fun M => ?_) (funTensor_hom_ext fun M => ?_)
    (funTensor_hom_ext fun x => ?_) (funTensor_hom_ext fun x => ?_)⟩
  · exact (hc _).trans (congrArg (fun φ : _ ⟶ Theories n => φ.app _ _) (if_pos rfl))
  · exact (hc _).trans (congrArg (fun φ : _ ⟶ Theories n => φ.app _ _)
      (if_neg (fun h => Fin.zero_ne_one (h.symm.trans
        (stdSimplex.obj₀Equiv.{1}.apply_symm_apply (1 : Fin 2))))))
  · have e : ∀ A : (Algebras n) _⦋0⦌, res.app _ ((truthFunctor n).app _ A) = A := fun A =>
      congrArg (fun φ : Algebras n ⟶ Algebras n => φ.app _ A) hGR
    refine (hc _).trans ?_
    split_ifs
    · exact congrArg ((truthFunctor n).app _) (e x.1)
    · rfl
  · have e : ∀ A : (Algebras n) _⦋0⦌, res.app _ ((truthFunctor n).app _ A) = A := fun A =>
      congrArg (fun φ : Algebras n ⟶ Algebras n => φ.app _ A) hGR
    refine (congrArg (res.app _) (hc x)).trans ?_
    split_ifs
    · exact e _
    · rfl

/-- In truth values factorization homology is `A ↦ (M ↦ A ∧ (M contains a cube))`. -/
theorem isFactorizationHomology_truthFunctor :
    IsFactorizationHomology PropFam.proj (truthFunctor n) := by
  have : IsSymmetricMonoidal PropFam.proj.{1} := PropFam.isSymmetricMonoidal_proj
  obtain ⟨res, hres⟩ := exists_restriction (n := n)
  obtain ⟨hC, hD, adj, -⟩ := exists_adjunction_truthFunctor hres
  exact isFactorizationHomology_iff.2 ⟨res, hC, hD, hres, ⟨adj⟩⟩

/-- In truth values factorization homology is computed by the colimit over cubes. -/
theorem isChiralHomologyFunctor_truthFunctor (A : (Algebras n) _⦋0⦌)
    (F : FrOp.{1} n ⟶ nerve PropFam.{1}) (hF : F ≫ PropFam.proj = FrOp.proj n)
    (hA : homVertexEquiv _ _ F = ((truthFunctor n).app _ A).1) :
    IsChiralHomologyFunctor PropFam.proj ((cubeFamilies n).ι ≫ F) (underlyingMap F hF) := by
  refine (functorWith_values_iff (fun _ : Piece n => False) (fun _ _ _ h => h)
    fun _ _ _ _ _ h => h.elim).2 ?_ A F hF hA
  intro A G P hP
  rcases hP with ⟨hA, hc⟩ | hf
  · exact ⟨1, hc, Or.inl ⟨hA, ⟨Emb1.id _⟩⟩⟩
  · exact hf.elim

/-- In truth values restriction to cubes has a left adjoint with invertible unit, and at each
algebra this left adjoint is the colimit over cubes. -/
theorem exists_leftAdjoint_restriction :
    ∃ (res : Theories n ⟶ Algebras n) (hC : SSet.Quasicategory (Algebras n))
      (hD : SSet.Quasicategory (Theories n)) (adj : Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩)
        (ObjectProperty.homMk (truthFunctor n)) (ObjectProperty.homMk res)),
      IsRestrictionAlong (cubeFamilies.proj n) (FrOp.proj n) PropFam.proj
          (cubeFamilies n).ι res ∧
        IsInvertibleTransformation adj.unit ∧
        ∀ (A : (Algebras n) _⦋0⦌) (F : FrOp.{1} n ⟶ nerve PropFam.{1})
          (hF : F ≫ PropFam.proj = FrOp.proj n),
          homVertexEquiv _ _ F = ((truthFunctor n).app _ A).1 →
            IsChiralHomologyFunctor PropFam.proj ((cubeFamilies n).ι ≫ F) (underlyingMap F hF) := by
  obtain ⟨res, hres⟩ := exists_restriction (n := n)
  obtain ⟨hC, hD, adj, hu⟩ := exists_adjunction_truthFunctor hres
  exact ⟨res, hC, hD, adj, hres, hu, isChiralHomologyFunctor_truthFunctor⟩

/-- The value of the functor of an algebra at a framed manifold: the algebra, if the manifold has
a point, and the unit otherwise. -/
theorem truthFunctor_value (A : (Algebras n) _⦋0⦌) (M : Piece n) :
    ((((homVertexEquiv _ _).symm ((truthFunctor n).app _ A).1).app _
      (FrOp.vertex (FrFam.single M))).obj 0).any ↔
        PropFam.val ((value n).app _ A) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M) := by
  rw [truthFunctor, functorWith_vertex, FrOp.ofInvariant_app_vertex]
  exact ⟨fun ⟨_, h⟩ => h.elim id False.elim, fun h => ⟨(0 : Fin 1), Or.inl h⟩⟩

/-- At Euclidean space the functor of an algebra is the algebra, at the empty manifold the
unit. -/
theorem truthFunctor_value_lin_empty (A : (Algebras n) _⦋0⦌) :
    let F := (homVertexEquiv _ _).symm ((truthFunctor n).app _ A).1
    (((F.app _ (FrOp.vertex (FrFam.single (Sum.inr (FramedManifold.lin 1))))).obj 0).any ↔
        PropFam.val ((value n).app _ A)) ∧
      ¬ ((F.app _ (FrOp.vertex (FrFam.single (Sum.inr (FramedManifold.empty n))))).obj 0).any :=
  ⟨(truthFunctor_value A _).trans (and_iff_left nonempty_emb1_cube_lin),
    fun h => not_nonempty_emb1_cube_empty ((truthFunctor_value A _).1 h).2⟩

theorem val_falseVertex : ¬ PropFam.val ((value n).app _ (falseVertex n)) := fun h => by
  rw [val_value, Equiv.symm_apply_apply] at h
  obtain ⟨_, h⟩ := h
  exact h

/-- The functor of an algebra at a manifold. -/
theorem anyAt_truthFunctor (A : (Algebras n) _⦋0⦌) (M : Piece n) :
    anyAt ((truthFunctor n).app _ A) M ↔
      PropFam.val ((value n).app _ A) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M) :=
  truthFunctor_value A M

/-- In truth values every factorization homology of an algebra has at a manifold the truth value
"`A` and contains a cube". -/
theorem anyAt_iff_of_isFactorizationHomology {G : Algebras n ⟶ Theories n}
    (hG : IsFactorizationHomology PropFam.proj G) (A : (Algebras n) _⦋0⦌) (M : Piece n) :
    anyAt (G.app _ A) M ↔
      PropFam.val ((value n).app _ A) ∧ Nonempty (Emb1 (Sum.inl 1 : Piece n) M) := by
  have : IsSymmetricMonoidal PropFam.proj.{1} := PropFam.isSymmetricMonoidal_proj
  obtain ⟨res, hC, hD, hres, ⟨adj⟩⟩ := isFactorizationHomology_iff.1 hG
  have e : res.app _ ((truthFunctor n).app _ A) = A :=
    congrArg (fun φ : Algebras n ⟶ Algebras n => φ.app _ A)
      (functorWith_comp_restriction _ _ _ (fun _ => id) hres)
  constructor
  · intro h
    rw [← anyAt_truthFunctor]
    have := any_of_transformation adj.counit ((truthFunctor n).app _ A) M
    rw [adj.ι₀_counit, adj.ι₁_counit] at this
    exact this ((congrArg (fun B => anyAt (G.app _ B) M) e :).symm ▸ h)
  · rintro ⟨hA, ⟨ε⟩⟩
    have hu : PropFam.val ((value n).app _ (res.app _ (G.app _ A))) := by
      have := val_of_transformation (adj.unit ≫ value n) A
      rw [← Category.assoc, ← Category.assoc, adj.ι₀_unit, adj.ι₁_unit] at this
      exact this hA
    have hT := memAt_of_mem_truthFunctor hres (G.app _ A) (FrOp.vertex (FrFam.single M))
    obtain ⟨a, ha⟩ := (anyAt_truthFunctor (res.app _ (G.app _ A)) M).2 ⟨hu, ⟨ε⟩⟩
    obtain ⟨b, -, hb⟩ := hT a ha
    exact ⟨b, hb⟩

/-- A functor that is factorization homology has no truth value at an algebra with the value
`False`; so "`A`, or has a compact open part" is none, although it restricts to the identity. -/
theorem not_isFactorizationHomology_compactOpen :
    ¬ IsFactorizationHomology PropFam.proj
      (functorWith (fun Q : Piece 1 => HasCompactOpen Q) (fun _ _ e h => h.of_emb1 e)
        fun _ _ f hf j hj => FrOp.exists_index_of_isCoCartesianEdge_of_compactOpen f hf j hj) := by
  intro hG
  refine val_falseVertex (n := 1)
    ((anyAt_iff_of_isFactorizationHomology hG (falseVertex 1) (Sum.inr FramedManifold.circle)).1
      ?_).1
  unfold anyAt
  rw [functorWith_vertex, FrOp.ofInvariant_app_vertex]
  exact ⟨(0 : Fin 1), Or.inr hasCompactOpen_circle⟩

/-- The functor constant at "contains a cube" is not factorization homology. -/
theorem not_isFactorizationHomology_const_true (n : ℕ) :
    ¬ IsFactorizationHomology PropFam.proj.{1}
      (SSet.const ⟨_, (InfinityCat.SymmetricMonoidalSanity.vertex_mem_funTensor_iff _ _ _).2
        FrOp.isSymMonFunctor_ofInvariant_cube⟩ :
          (FunTensor (cubeFamilies.proj.{1} n) PropFam.proj.{1} : SSet.{1}) ⟶
            (FunTensor (FrOp.proj.{1} n) PropFam.proj.{1} : SSet.{1})) := fun hG => by
  refine val_falseVertex (n := n)
    ((anyAt_iff_of_isFactorizationHomology hG (falseVertex n) (Sum.inl 1)).1 ?_).1
  refine (congrArg (fun T : (Theories n) _⦋0⦌ => anyAt T (Sum.inl 1)) (const_app_vertex
    (X := Algebras n) (K := Theories n) _ (falseVertex n)) :).symm ▸ ?_
  unfold anyAt
  rw [Equiv.symm_apply_apply, FrOp.ofInvariant_app_vertex]
  exact ⟨(0 : Fin 1), ⟨Emb1.id _⟩⟩


/-- The functor constant at the unit theory is not factorization homology, although it is left
adjoint to the functor constant at the algebra `True`: that functor is not restriction. -/
theorem not_isFactorizationHomology_const_false (n : ℕ) :
    ¬ IsFactorizationHomology PropFam.proj.{1}
      (SSet.const ((truthFunctor n).app _ (falseVertex n)) :
        Algebras n ⟶ Theories n) := fun hG => by
  have h := (anyAt_iff_of_isFactorizationHomology hG (trueVertex n) (Sum.inl 1)).2
    ⟨val_trueVertex, ⟨Emb1.id _⟩⟩
  replace h : anyAt ((truthFunctor n).app _ (falseVertex n)) (Sum.inl 1) :=
    (congrArg (fun T : (Theories n) _⦋0⦌ => anyAt T (Sum.inl 1)) (const_app_vertex
      (X := Algebras n) (K := Theories n) ((truthFunctor n).app _ (falseVertex n))
        (trueVertex n)) :).mp h
  exact val_falseVertex ((anyAt_truthFunctor _ _).1 h).1

theorem compactOpen_comp_restriction
    {res : (FunTensor (FrOp.proj.{1} 1) PropFam.proj : SSet.{1}) ⟶ Algebras 1}
    (hres : IsRestrictionAlong (cubeFamilies.proj 1) (FrOp.proj 1) PropFam.proj
      (cubeFamilies 1).ι res) :
    functorWith (fun Q : Piece 1 => HasCompactOpen Q) (fun _ _ e h => h.of_emb1 e)
      (fun _ _ f hf j hj => FrOp.exists_index_of_isCoCartesianEdge_of_compactOpen f hf j hj) ≫ res =
        𝟙 _ :=
  functorWith_comp_restriction _ _ _ not_hasCompactOpen_inl hres

/-! ### Framed disks -/

open FurtherTheorems.FramedDisks in
/-- **Factorization homology is left adjoint to restriction to framed disks.**  The disjoint unions
`diskFamilies n` of framed disks, with all their framed embeddings, are the full part of the framed
manifolds on the unions of cubes.  Restriction `R` of algebras from them to the little cubes is an
equivalence, and `G` is factorization homology exactly when, as a functor of algebras over framed
disks, it is left adjoint to restriction from framed manifolds to framed disks. -/
theorem isFactorizationHomology_iff_framedDisks [IsSymmetricMonoidal q]
    {R : (FunTensor (diskFamilies.proj n) q : SSet.{1}) ⟶
      (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1})}
    (hR : IsRestrictionAlong (cubeFamilies.proj n) (diskFamilies.proj n) q (cubesToDisks n) R)
    (G : (FunTensor (cubeFamilies.proj.{1} n) q : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) q : SSet.{1})) :
    IsEquivalence R ∧ (IsFactorizationHomology q G ↔
      ∃ (res : (FunTensor (FrOp.proj.{1} n) q : SSet.{1}) ⟶
          (FunTensor (diskFamilies.proj n) q : SSet.{1}))
        (hC : Quasicategory (FunTensor (diskFamilies.proj n) q : SSet.{1}))
        (hD : Quasicategory (FunTensor (FrOp.proj.{1} n) q : SSet.{1})),
        IsRestrictionAlong (diskFamilies.proj n) (FrOp.proj n) q (diskFamilies n).ι res ∧
          Nonempty (Adjunction (C := ⟨_, hC⟩) (D := ⟨_, hD⟩) (ObjectProperty.homMk (R ≫ G))
            (ObjectProperty.homMk res))) :=
  have : InnerFibration q := by
    first
      | infer_instance
      | exact ‹IsSymmetricMonoidal q›.1.1
      | exact ‹IsSymmetricMonoidal q›.1
  ⟨isEquivalence_of_isRestrictionAlong_cubesToDisks hR,
    isFactorizationHomology_iff.trans (isFactorizationHomology_iff_disks hR G)⟩

/-! ### Sets -/

/-- In sets with the cartesian product every algebra has factorization homology. -/
theorem exists_isFactorizationHomology_sets (n : ℕ) :
    ∃ G, IsFactorizationHomology (n := n) TypeProd.proj G :=
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  (exists_isFactorizationHomology n).imp fun _ => isFactorizationHomology_iff.2

/-- In sets every factorization homology has at a commutative monoid `B` and a framed manifold `M`
the set of finitely supported functions on `π₀ M` with values in `B`. -/
theorem isFactorizationHomology_commutative (B : Type) [AddCommMonoid B]
    {G : (FunTensor (cubeFamilies.proj.{1} n) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} n) TypeProd.proj : SSet.{1})}
    (hG : IsFactorizationHomology TypeProd.proj G) (M : FramedManifold n) :
    Nonempty (nerveEquiv (((homVertexEquiv _ _).symm (G.app _
        ⟨_, homVertexEquiv_mem_funTensor (isSymMonFunctor_monoidAlgebra B n)⟩).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr M)))) ≅
      TypeProd.single.obj (_root_.ConnectedComponents (Piece.pts (Sum.inr M : Piece n)) →₀ B)) :=
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  nonempty_iso_finsupp B (isFactorizationHomology_iff.1 hG)
    (a := ⟨_, homVertexEquiv_mem_funTensor (isSymMonFunctor_monoidAlgebra B n)⟩)
    (Equiv.symm_apply_apply (homVertexEquiv _ _) (monoidAlgebra B n)) M

/-- In sets every factorization homology of the noncommutative monoid of first labels has at the
circle the classes of the monoid modulo `a * b = b * a`, a set with two elements. -/
theorem isFactorizationHomology_circle
    {G : (FunTensor (cubeFamilies.proj.{1} 1) TypeProd.proj : SSet.{1}) ⟶
      (FunTensor (FrOp.proj.{1} 1) TypeProd.proj : SSet.{1})}
    (hG : IsFactorizationHomology TypeProd.proj G) :
    Nonempty (nerveEquiv (((homVertexEquiv _ _).symm (G.app _
        ⟨_, homVertexEquiv_mem_funTensor FirstLabel.isSymMonFunctor_algebra⟩).1).app _
          (FrOp.vertex (FrFam.single (Sum.inr FramedManifold.circle)))) ≅
      TypeProd.single.obj (Option Unit)) :=
  have : InnerFibration TypeProd.proj := TypeProd.isCoCartesianFibration_proj.1
  nonempty_iso_circle (isFactorizationHomology_iff.1 hG)
    (a := ⟨_, homVertexEquiv_mem_funTensor FirstLabel.isSymMonFunctor_algebra⟩)
    (Equiv.symm_apply_apply (homVertexEquiv _ _) FirstLabel.algebra)

end ChainFactorization.CollarAlgebraSanity

end
