import Canon.FactorizationHomology.SurfaceOperad.Sanity
import Canon.Lemmas.SharedLemmasB.GluedSurfaces
import Canon.Lemmas.FurtherTheory.GluedHomology.DisjointUnion
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Comparison
import Canon.Lemmas.FurtherTheory.GluedHomology.Witnesses.Conservative
import Canon.Lemmas.FurtherTheory.GluedManifold.SingleFamily
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.Class
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.InfiniteType
import Canon.Lemmas.FurtherTheory.GluedManifold.Witnesses.LowDimension
import Canon.Lemmas.InfinityCat.FullSubcomplex

/-!
# Tests for manifolds glued from disks

* Finitary manifolds: spheres, tori, products and finite disjoint unions are finitary; infinitely
  many copies of `ℝ^n`, the plane without the integers, and the closed interval are not.
* The ∞-category `Mfld_n`: its objects are the finite families of finitary manifolds, its edges the
  open embeddings of disjoint unions, its 2-simplices isotopies; the tensor product is the disjoint
  union and the unit the empty manifold.  In the dimensions zero and one it is the ∞-category of the
  manifolds with a finite good cover.
* Its full subcategory `Disk_n`: it contains the disjoint unions of finitely many copies of `ℝ^n`
  and no non-empty compact manifold of positive dimension; it is the ∞-category of the disks among
  the manifolds with a finite good cover.
* Forgetting the smooth structure and the framing or orientation is a map to these two
  ∞-categories from those of framed or oriented surfaces.
-/

namespace FurtherTheory

universe u

open CategoryTheory FactorizationHomology InfinityCat Opposite Set Simplicial Topology

section Manifolds

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]

/-- A finitary manifold of dimension `n` is a topological manifold of dimension `n`: it is
Hausdorff, second countable and locally homeomorphic to `ℝ^n`. -/
theorem isManifold_of_isGluedManifold (h : IsGluedManifold n M) : IsCollarGluing.IsManifold n M :=
  (isGluedClass_isGluedManifold n).isManifold h

/-- A space homeomorphic to a finitary manifold is a finitary manifold. -/
theorem IsGluedManifold.of_homeomorph (h : IsGluedManifold n M) (e : M ≃ₜ N) :
    IsGluedManifold n N :=
  (isGluedClass_isGluedManifold n).of_homeomorph h e

/-- Euclidean space `ℝ^n` is a finitary manifold of dimension `n`. -/
theorem isGluedManifold_euclidean (n : ℕ) : IsGluedManifold n (EuclideanSpace ℝ (Fin n)) :=
  .disks 1 (Homeomorph.uniqueProd (Fin 1) _).symm

/-- The empty space is a finitary manifold of every dimension. -/
theorem isGluedManifold_of_isEmpty (n : ℕ) [IsEmpty M] : IsGluedManifold n M :=
  .disks 0 Homeomorph.empty

/-- The disjoint union of two finitary manifolds is finitary. -/
theorem isGluedManifold_sum (hM : IsGluedManifold n M) (hN : IsGluedManifold n N) :
    IsGluedManifold n (M ⊕ N) :=
  (isGluedClass_isGluedManifold n).sum hM hN

/-- The product of finitary manifolds of dimensions `m` and `n` is a finitary manifold of
dimension `m + n`. -/
theorem IsGluedManifold.prod {m : ℕ} (hM : IsGluedManifold m M) (hN : IsGluedManifold n N) :
    IsGluedManifold (m + n) (M × N) :=
  (isGluedClass_isGluedManifold m).prod (isGluedClass_isGluedManifold n)
    (isGluedClass_isGluedManifold (m + n)) hM hN

/-- The sphere of dimension `n` is a finitary manifold. -/
theorem isGluedManifold_sphere (n : ℕ) :
    IsGluedManifold n (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  (isGluedClass_isGluedManifold n).of_homeomorph_sphere (Homeomorph.refl _)

/-- The torus of dimension `n` is a finitary manifold. -/
theorem isGluedManifold_torus (n : ℕ) : IsGluedManifold n (Fin n → Circle) :=
  (isGluedClass_isGluedManifold n).of_homeomorph_torus (Homeomorph.refl _)

/-- The finitary manifolds of dimension `0` are the finite discrete spaces. -/
theorem isGluedManifold_zero_iff : IsGluedManifold 0 M ↔ Finite M ∧ DiscreteTopology M :=
  (isGluedClass_isGluedManifold 0).iff_isFinitaryManifold_zero.trans isFinitaryManifold_zero_iff

/-- In dimension `1` the finitary manifolds are the manifolds with a finite good cover. -/
theorem isGluedManifold_one_iff : IsGluedManifold 1 M ↔ IsFinitaryManifold 1 M :=
  (isGluedClass_isGluedManifold 1).iff_isFinitaryManifold_one

/-- The integral homology of a finitary manifold is finitely generated, and zero in all but
finitely many degrees. -/
theorem IsGluedManifold.exists_isHomologyFinite (h : IsGluedManifold n M) :
    ∃ N, AlgebraicTopology.IsHomologyFinite M N :=
  (isGluedClass_isGluedManifold n).exists_isHomologyFinite h

/-- A finitary manifold has finitely many connected components: every discrete space onto which it
maps is finite. -/
theorem IsGluedManifold.finite_of_surjective (h : IsGluedManifold n M) {T : Type*}
    [TopologicalSpace T] [DiscreteTopology T] {g : M → T} (hg : Continuous g)
    (hs : Function.Surjective g) : Finite T :=
  let ⟨_, hN⟩ := h.exists_isHomologyFinite
  GluedManifold.finite_of_isHomologyFinite hN hg hs

/-- Non-example. The disjoint union of infinitely many copies of `ℝ^n` is not finitary. -/
theorem not_isGluedManifold_nat_prod_euclidean (n : ℕ) :
    ¬ IsGluedManifold n (ℕ × EuclideanSpace ℝ (Fin n)) :=
  (isGluedClass_isGluedManifold n).not_of_homeomorph_nat_prod (Homeomorph.refl _)

/-- Non-example. The plane without the integers, a connected open subset of the plane, is not
finitary. -/
theorem not_isGluedManifold_compl_int : ¬ IsGluedManifold 2 ↥(range ((↑) : ℤ → ℂ))ᶜ :=
  (isGluedClass_isGluedManifold 2).not_of_homeomorph_compl_int (Homeomorph.refl _)

/-- Non-example. A connected surface glued from two finitary pieces along a collar that is not
finitary need not be finitary. -/
theorem exists_isCollarGluing_not_isGluedManifold :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ConnectedSpace M) (f : C(M, ℝ)),
      IsCollarGluing 2 f ∧ IsGluedManifold 2 (f ⁻¹' Ico (-1 : ℝ) 1) ∧
        IsGluedManifold 2 (f ⁻¹' Ioc (-1 : ℝ) 1) ∧ ¬ IsGluedManifold 2 ((f ⁻¹' {(0 : ℝ)}) × ℝ) ∧
        ¬ IsGluedManifold 2 M :=
  (isGluedClass_isGluedManifold 2).exists_isCollarGluing_not

/-- Non-example. The closed interval `[0, 1]`, a manifold with boundary, is not finitary. -/
theorem not_isGluedManifold_one_Icc : ¬ IsGluedManifold 1 (Icc (0 : ℝ) 1) := fun h =>
  not_isFinitaryManifold_one_Icc (isGluedManifold_one_iff.1 h)

/-- Non-example. A point is not a finitary manifold of dimension `1`. -/
theorem not_isGluedManifold_one_punit : ¬ IsGluedManifold 1 PUnit.{u + 1} := fun h =>
  not_isFinitaryManifold_one_punit (isGluedManifold_one_iff.1 h)

end Manifolds

section Operad

variable {n : ℕ}

namespace GluedMfld

/-- An embedding of one finitary manifold in another of the same dimension is open. -/
theorem isOpenEmbedding {M N : GluedMfld.{u} n} (f : M ⟶ N) : IsOpenEmbedding f.1 :=
  (gluedClass n).isOpenEmbedding_of_injective M.2 N.2 f.1.continuous f.2.injective

/-- The disjoint union is not the coproduct: when two copies of a non-empty manifold `A` are
embedded in `S` with disjoint images, no embedding of `S` in `A` restricts to the identity of both.
-/
theorem isEmpty_isColimit_binaryCofan {A S : GluedMfld.{u} n} [Nonempty A] (f g : A ⟶ S)
    (h : Disjoint (range f.1) (range g.1)) :
    IsEmpty (Limits.IsColimit (Limits.BinaryCofan.mk f g)) := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨r, hf, hg⟩ := Limits.BinaryCofan.IsColimit.desc' hc (𝟙 A) (𝟙 A)
  obtain ⟨a⟩ := ‹Nonempty A›
  refine disjoint_left.1 h ⟨a, rfl⟩ ⟨a, r.2.injective ?_⟩
  exact congrArg (fun k : A ⟶ A => k.1 a) (hg.trans hf.symm)

/-- The objects of `Mfld_0` are finite sets. -/
theorem finite_forget_obj (M : GluedMfld.{u} 0) : Finite ((forget 0).obj M) :=
  (isGluedManifold_zero_iff.1 M.2).1

/-- The space of embeddings carries the compact-open topology: it is a subspace of the space of
continuous maps. -/
theorem isEmbedding_val (M N : GluedMfld.{u} n) : IsEmbedding fun f : M ⟶ N => f.1 :=
  ⟨⟨rfl⟩, Subtype.val_injective⟩

end GluedMfld

namespace GluedMfldOp

open OperadicNerve

/-- The vertices of `Mfld_n` are the finite families of finitary manifolds. -/
theorem bijective_family :
    Function.Bijective (family : (GluedMfldOp.{u} n).1 _⦋0⦌ → Σ k : ℕ, (Fin k → GluedMfld.{u} n)) :=
  ⟨fun S T h => (vertex_family S).symm.trans ((congrArg vertex h).trans (vertex_family T)),
    fun X => ⟨vertex X, rfl⟩⟩

/-- A family of `k` finitary manifolds lies over the pointed set `⟨k⟩`. -/
theorem proj_app_eq (S : (GluedMfldOp.{u} n).1 _⦋0⦌) :
    (GluedMfldOp.{u} n).2.app _ S = NFin.pt (family S).1 :=
  (congrArg _ (vertex_family S).symm).trans (proj_app_vertex _)

/-- An embedding `φ` of the disjoint union of a finite family of finitary manifolds in a finitary
manifold `N` is an edge from the family to `N` over the map `⟨k⟩ → ⟨1⟩` that sends every index
`i < k` to the point: the edge of the morphism of families whose components are the restrictions
of `φ` to the members. -/
theorem exists_edge_of_isEmbedding {k : ℕ} (X : Fin k → GluedMfld.{u} n) (N : GluedMfld.{u} n)
    (φ : C(Σ i, (X i : Type u), N)) (hφ : IsEmbedding φ) :
    ∃ F : Fam.ofFn (GluedMfld.forget.{u} n) GluedMfld.continuous_comp X ⟶ Fam.singleObj _ _ N,
      (∀ i, ∃ g : X i ⟶ N, F.1 i = Sum.inr ⟨0, g⟩ ∧ ∀ x, g.1 x = φ ⟨i, x⟩) ∧
        (GluedMfldOp.{u} n).2.app _ (edge F) = (NFin.fold k).edge := by
  let g : ∀ i, X i ⟶ N := fun i =>
    ⟨⟨fun x => φ ⟨i, x⟩, φ.continuous.comp continuous_sigmaMk⟩, hφ.comp .sigmaMk⟩
  refine ⟨Fam.Hom.ofIndexed (fun _ => 0) g (fun i => (g i).2.injective) fun i i' hii' x y h => ?_,
    fun i => ⟨g i, rfl, fun _ => rfl⟩,
    (proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => rfl))⟩
  have h : φ ⟨i, x⟩ = φ ⟨i', y⟩ := eq_of_heq (Sigma.mk.inj_iff.1 h).2
  exact hii'.ne (Sigma.mk.inj_iff.1 (hφ.injective h)).1

/-- Every edge from a finite family of finitary manifolds to a finitary manifold `N` over the map
`⟨k⟩ → ⟨1⟩` that sends every index to the point comes from an open embedding of the disjoint union
of the family in `N`. -/
theorem exists_isOpenEmbedding_of_edge {k : ℕ} (X : Fin k → GluedMfld.{u} n) (N : GluedMfld.{u} n)
    (e : (GluedMfldOp.{u} n).1 _⦋1⦌)
    (h₁ : (GluedMfldOp.{u} n).1.δ 1 e = vertex (Fam.ofFn _ _ X))
    (h₀ : (GluedMfldOp.{u} n).1.δ 0 e = vertex (Fam.singleObj _ _ N))
    (hp : (GluedMfldOp.{u} n).2.app _ e = (NFin.fold k).edge) :
    ∃ (φ : C(Σ i, (X i : Type u), N)) (F : Fam.ofFn (GluedMfld.forget.{u} n)
        GluedMfld.continuous_comp X ⟶ Fam.singleObj _ _ N), IsOpenEmbedding φ ∧ e = edge F ∧
      ∀ i, ∃ g : X i ⟶ N, F.1 i = Sum.inr ⟨0, g⟩ ∧ ∀ x, g.1 x = φ ⟨i, x⟩ := by
  obtain ⟨X', Y, F, rfl⟩ := exists_edge_eq e
  obtain rfl := vertex_injective ((δ_one_edge F).symm.trans h₁)
  obtain rfl := vertex_injective ((δ_zero_edge F).symm.trans h₀)
  have hi := mk₁_injective ((proj_app_edge F).symm.trans hp)
  choose g hg using fun i : Fin k => Fam.Hom.exists_of_index_eq_some F (congrFun hi i)
  refine ⟨⟨fun p => (g p.1).1 p.2, continuous_sigma fun i => (g i).1.continuous⟩, F, ?_, rfl,
    fun i => ⟨g i, hg i, fun _ => rfl⟩⟩
  refine .of_continuous_injective_isOpenMap (continuous_sigma fun i => (g i).1.continuous) ?_
    (isOpenMap_sigma.2 fun i => (GluedMfld.isOpenEmbedding (g i)).isOpenMap)
  rintro ⟨i, x⟩ ⟨j, y⟩ h
  obtain rfl : i = j := by
    by_contra hij
    exact disjoint_left.1 (F.2.2 i j 0 (g i) (g j) hij (hg i) (hg j)) ⟨x, rfl⟩ ⟨y, h.symm⟩
  exact congrArg (Sigma.mk i) ((g i).2.injective h)

/-- The edge of an embedding of one finitary manifold in another is homotopic to that of a second
one exactly when the two embeddings are isotopic: a 2-simplex whose third face is an identity joins
the two edges if and only if a path joins the embeddings in the space of embeddings with the
compact-open topology. -/
theorem exists_two_simplex_iff_joined {M N : GluedMfld.{u} n} (f g : M ⟶ N) :
    (∃ σ : (GluedMfldOp.{u} n).1 _⦋2⦌,
        (GluedMfldOp.{u} n).1.δ 0 σ = edge (𝟙 (Fam.singleObj _ _ N)) ∧
        (GluedMfldOp.{u} n).1.δ 1 σ = edge ((Fam.single GluedMfld.injective_forget_map).map f) ∧
        (GluedMfldOp.{u} n).1.δ 2 σ = edge ((Fam.single GluedMfld.injective_forget_map).map g)) ↔
      Joined (X := Emb M N) f g :=
  (OperadicNerve.exists_two_simplex_iff_joined
    ((Fam.single GluedMfld.injective_forget_map).map f : Fam.singleObj (GluedMfld.forget.{u} n)
      GluedMfld.continuous_comp M ⟶ Fam.singleObj _ _ N) _).trans (joined_single_map_iff _ f g)

/-- The translation of a copy of `ℝ^n` by a vector is isotopic to the identity. -/
theorem joined_translation {E : GluedMfld.{u} n} (e : E ≃ₜ EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) {τ : E ⟶ E} (hτ : ∀ x, e (τ.1 x) = e x + v) :
    Joined (X := Emb E E) (𝟙 E) τ := by
  let F : ℝ → Emb E E := fun t =>
    let h := (e.trans (Homeomorph.addRight (t • v))).trans e.symm
    ⟨⟨h, h.continuous⟩, h.isEmbedding⟩
  have hF : Continuous F := Emb.continuous_of_continuous_uncurry F (by
    change Continuous fun p : ℝ × E => e.symm (e p.2 + p.1 • v)
    fun_prop)
  refine ⟨⟨⟨fun t : unitInterval => F t, hF.comp continuous_subtype_val⟩, ?_, ?_⟩⟩
  · refine Subtype.ext (ContinuousMap.ext fun x => ?_)
    change e.symm (e x + (0 : ℝ) • v) = x
    simp
  · refine Subtype.ext (ContinuousMap.ext fun x => e.injective ?_)
    change e (e.symm (e x + (1 : ℝ) • v)) = e (τ.1 x)
    simp [hτ]

/-- Example. The edge of the translation of a copy of `ℝ^n` by a vector is homotopic to that of the
identity. -/
theorem exists_two_simplex_translation {E : GluedMfld.{u} n} (e : E ≃ₜ EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) {τ : E ⟶ E} (hτ : ∀ x, e (τ.1 x) = e x + v) :
    ∃ σ : (GluedMfldOp.{u} n).1 _⦋2⦌,
      (GluedMfldOp.{u} n).1.δ 0 σ = edge (𝟙 (Fam.singleObj _ _ E)) ∧
      (GluedMfldOp.{u} n).1.δ 1 σ = edge ((Fam.single GluedMfld.injective_forget_map).map (𝟙 E)) ∧
      (GluedMfldOp.{u} n).1.δ 2 σ = edge ((Fam.single GluedMfld.injective_forget_map).map τ) :=
  (exists_two_simplex_iff_joined (𝟙 E) τ).2 (joined_translation e v hτ)

/-- Non-example. The edge of the reflection `x ↦ -x` of a line is not homotopic to that of the
identity: along a path of embeddings of the line in itself the difference of the values at two
points keeps its sign. -/
theorem not_exists_two_simplex_reflection {E : GluedMfld.{u} 1} (e : E ≃ₜ ℝ) {ρ : E ⟶ E}
    (hρ : ∀ x, e (ρ.1 x) = -e x) :
    ¬ ∃ σ : (GluedMfldOp.{u} 1).1 _⦋2⦌,
      (GluedMfldOp.{u} 1).1.δ 0 σ = edge (𝟙 (Fam.singleObj _ _ E)) ∧
      (GluedMfldOp.{u} 1).1.δ 1 σ = edge ((Fam.single GluedMfld.injective_forget_map).map (𝟙 E)) ∧
      (GluedMfldOp.{u} 1).1.δ 2 σ = edge ((Fam.single GluedMfld.injective_forget_map).map ρ) := by
  rw [exists_two_simplex_iff_joined]
  rintro ⟨γ⟩
  have hev (x : E) : Continuous fun t => e ((γ t).1 x) :=
    e.continuous.comp ((continuous_eval_const x).comp (continuous_subtype_val.comp γ.continuous))
  have h₀ : e ((γ 0).1 (e.symm 1)) - e ((γ 0).1 (e.symm 0)) = 1 := by
    rw [γ.source]
    change e (e.symm 1) - e (e.symm 0) = 1
    simp
  have h₁ : e ((γ 1).1 (e.symm 1)) - e ((γ 1).1 (e.symm 0)) = -1 := by
    rw [γ.target]
    simp [hρ]
  obtain ⟨t, ht⟩ := intermediate_value_univ (1 : unitInterval) 0
    ((hev (e.symm 1)).sub (hev (e.symm 0)))
    ⟨h₁.trans_le (by norm_num), zero_le_one.trans_eq h₀.symm⟩
  exact one_ne_zero (e.symm.injective ((γ t).2.injective (e.injective (sub_eq_zero.1 ht))))

/-- In positive dimension `Mfld_n` is not the nerve of the ordinary category of families of
manifolds: the 2-simplex of a translation of `ℝ^n` is not that of a chain of two embeddings. -/
theorem not_surjective_ofNerve_app_two {E : GluedMfld.{u} (n + 1)}
    (e : E ≃ₜ EuclideanSpace ℝ (Fin (n + 1))) :
    ¬ Function.Surjective ((CoherentNerve.ofNerve (Fam (GluedMfld.forget.{u} (n + 1))
      GluedMfld.continuous_comp)).app (op ⦋2⦌)) := by
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let h := (e.trans (Homeomorph.addRight v)).trans e.symm
  let τ : E ⟶ E := ⟨⟨h, h.continuous⟩, h.isEmbedding⟩
  have hτ x : e (τ.1 x) = e x + v := e.apply_symm_apply _
  refine not_surjective_ofNerve_app_two_of_joined (fun he => ?_)
    ((joined_single_map_iff GluedMfld.injective_forget_map (𝟙 E) τ).2 (joined_translation e v hτ))
  have h₁ := (isEmbedding_single_map GluedMfld.injective_forget_map E E).injective he
  have h₂ := congrArg (fun f : E ⟶ E => e (f.1 (e.symm 0)) 0) h₁
  change e (e.symm 0) 0 = e (τ.1 (e.symm 0)) 0 at h₂
  simp [hτ, v] at h₂

/-- With disjoint union, the finitary manifolds are a symmetric monoidal ∞-category. -/
instance isSymmetricMonoidal : IsSymmetricMonoidal (GluedMfldOp.{u} n).2 :=
  GluedHomology.isSymmetricMonoidal_proj (gluedClass n)

/-- The unit is the empty manifold: the edge from the empty family to an empty manifold lies over
the map `⟨0⟩ → ⟨1⟩` and is coCartesian. -/
theorem isCoCartesianEdge_edge_ofEmpty (E : GluedMfld.{u} n) [IsEmpty E] :
    (GluedMfldOp.{u} n).2.app _ (edge (Fam.Hom.ofEmpty (Fam.singleObj (GluedMfld.forget.{u} n)
        GluedMfld.continuous_comp E))) = (NFin.fold 0).edge ∧
      IsCoCartesianEdge (GluedMfldOp.{u} n).2 (edge (Fam.Hom.ofEmpty (Fam.singleObj
        (GluedMfld.forget.{u} n) GluedMfld.continuous_comp E))) :=
  ⟨proj_app_edge_ofEmpty E, isCoCartesianEdge_edge_of_isEmpty ‹IsEmpty E›
    (fun Z => GluedHomology.Mfld.nonempty_unique_hom_of_isEmpty (P := gluedClass n) E Z) _⟩

/-- The tensor product is the disjoint union: the edge from the family `(A, B)` to the disjoint
union `A ⊔ B` whose components are the two inclusions lies over the map `⟨2⟩ → ⟨1⟩` that sends both
points to the point and is coCartesian. -/
theorem exists_isCoCartesianEdge_edge_sum (A B : GluedMfld.{u} n) :
    ∃ (inl : A ⟶ ⟨TopCat.of (A ⊕ B), isGluedManifold_sum A.2 B.2⟩)
      (inr : B ⟶ ⟨TopCat.of (A ⊕ B), isGluedManifold_sum A.2 B.2⟩)
      (F : Fam.pair (GluedMfld.forget.{u} n) GluedMfld.continuous_comp A B ⟶ Fam.singleObj _ _
        ⟨TopCat.of (A ⊕ B), isGluedManifold_sum A.2 B.2⟩),
      (∀ a, inl.1 a = Sum.inl a) ∧ (∀ b, inr.1 b = Sum.inr b) ∧
        F.1 0 = Sum.inr ⟨0, inl⟩ ∧ F.1 1 = Sum.inr ⟨0, inr⟩ ∧
        (GluedMfldOp.{u} n).2.app _ (edge F) = (NFin.fold 2).edge ∧
        IsCoCartesianEdge (GluedMfldOp.{u} n).2 (edge F) :=
  have h := GluedHomology.Mfld.isBinaryDisjointUnion_sum (P := gluedClass n) A B
  ⟨_, _, Fam.Hom.ofPair _ _ h.1.1 h.1.2 h.2.1, fun _ => rfl, fun _ => rfl, rfl, rfl,
    proj_app_edge_ofPair _ _ _ _ _, isCoCartesianEdge_edge_ofPair h⟩

/-- In the dimensions zero and one, where the finitary manifolds are the manifolds with a finite
good cover, `Mfld_n` is the symmetric monoidal ∞-category of the latter. -/
theorem exists_iso_mfldOp (hn : n ≤ 1) :
    ∃ e : MfldOp.{u} n ≅ (GluedMfldOp.{u} n).1, e.hom ≫ (GluedMfldOp n).2 = MfldOp.proj n :=
  ⟨gluedMfldIso hn, gluedMfldIso_hom_comp hn⟩

end GluedMfldOp

namespace GluedDiskOp

open OperadicNerve

/-- The disks are a full part of `Mfld_n`: a simplex belongs to `Disk_n` as soon as its vertices
do. -/
theorem mem_iff_forall_vertex {d : SimplexCategoryᵒᵖ} (σ : (GluedMfldOp.{u} n).1.obj d) :
    σ ∈ (GluedDiskOp n).obj d ↔
      ∀ v : ⦋0⦌ ⟶ d.unop, (GluedMfldOp.{u} n).1.map v.op σ ∈ (GluedDiskOp n).obj (op ⦋0⦌) :=
  forall_congr' fun _ => (vertex_mem_fullSubcomplex_iff _).symm

/-- A family of finitary manifolds belongs to `Disk_n` exactly when each of its members is a
disjoint union of finitely many copies of `ℝ^n`. -/
theorem vertex_mem_iff {k : ℕ} (X : Fin k → GluedMfld.{u} n) :
    vertex (Fam.ofFn (GluedMfld.forget n) GluedMfld.continuous_comp X) ∈
        (GluedDiskOp n).obj (op ⦋0⦌) ↔
      ∀ i, ∃ m : ℕ, Nonempty (X i ≃ₜ Fin m × EuclideanSpace ℝ (Fin n)) :=
  vertex_mem_fullSubcomplex_iff _

/-- A finitary manifold is an object of `Disk_n` exactly when it is a disjoint union of finitely
many copies of `ℝ^n`. -/
theorem pt_mem_iff (M : GluedMfld.{u} n) :
    OperadicNerve.pt (GluedMfld.forget n) GluedMfld.continuous_comp M ∈
        (GluedDiskOp n).obj (op ⦋0⦌) ↔
      ∃ k : ℕ, Nonempty (M ≃ₜ Fin k × EuclideanSpace ℝ (Fin n)) :=
  (vertex_mem_fullSubcomplex_iff _).trans ⟨fun h => h (0 : Fin 1), fun h _ => h⟩

/-- Example. A copy of `ℝ^n` is an object of `Disk_n`. -/
theorem pt_mem_of_homeomorph {E : GluedMfld.{u} n} (e : E ≃ₜ EuclideanSpace ℝ (Fin n)) :
    OperadicNerve.pt (GluedMfld.forget n) GluedMfld.continuous_comp E ∈
      (GluedDiskOp n).obj (op ⦋0⦌) :=
  (pt_mem_iff E).2 ⟨1, ⟨e.trans (Homeomorph.uniqueProd (Fin 1) _).symm⟩⟩

/-- Example. The empty manifold is an object of `Disk_n`. -/
theorem pt_mem_of_isEmpty (E : GluedMfld.{u} n) [IsEmpty E] :
    OperadicNerve.pt (GluedMfld.forget n) GluedMfld.continuous_comp E ∈
      (GluedDiskOp n).obj (op ⦋0⦌) :=
  (pt_mem_iff E).2 ⟨0, ⟨Homeomorph.empty⟩⟩

/-- Non-example. A compact manifold of positive dimension with a point, such as a sphere, is no
object of `Disk_n`. -/
theorem pt_not_mem_of_compactSpace (M : GluedMfld.{u} (n + 1)) [CompactSpace M] [Nonempty M] :
    OperadicNerve.pt (GluedMfld.forget (n + 1)) GluedMfld.continuous_comp M ∉
      (GluedDiskOp (n + 1)).obj (op ⦋0⦌) := by
  rw [pt_mem_iff]
  rintro ⟨k, ⟨e⟩⟩
  obtain ⟨x⟩ := ‹Nonempty M›
  have := e.compactSpace
  have h := (isCompact_univ (X := Fin k × EuclideanSpace ℝ (Fin (n + 1)))).image continuous_snd
  rw [image_univ, range_eq_univ.2 fun v => ⟨((e x).1, v), rfl⟩] at h
  exact (NormedSpace.noncompactSpace ℝ (EuclideanSpace ℝ (Fin (n + 1)))).noncompact_univ h

/-- The set of connected components detects equivalences: the edge of an embedding between disjoint
unions of finitely many copies of `ℝ^n` is invertible in `Disk_n` exactly when the embedding is
bijective on connected components.  In particular every embedding of `ℝ^n` in itself has an inverse
up to isotopy. -/
theorem isInvertibleEdge_iff {D N : GluedMfld.{u} n} (g : D ⟶ N)
    (hg : edge ((Fam.single GluedMfld.injective_forget_map).map g) ∈
      (GluedDiskOp n).obj (op ⦋1⦌)) :
    IsInvertibleEdge (SSet.Edge.mk' (X := (GluedDiskOp.{u} n : SSet)) ⟨_, hg⟩) ↔
      Function.Bijective g.1.continuous.connectedComponentsMap :=
  GluedHomology.isInvertibleEdge_diskOp_iff (P := gluedClass n) g hg

/-- With disjoint union, the disks are a symmetric monoidal ∞-category. -/
instance isSymmetricMonoidal : IsSymmetricMonoidal ((GluedDiskOp.{u} n).ι ≫ (GluedMfldOp n).2) :=
  GluedHomology.isSymmetricMonoidal_diskOp (gluedClass n)

/-- The disks among the finitary manifolds are those among the manifolds with a finite good
cover. -/
theorem exists_iso_diskOp (n : ℕ) :
    ∃ e : (DiskOp.{u} n : SSet.{u + 1}) ≅ (GluedDiskOp.{u} n : SSet.{u + 1}),
      e.hom ≫ (GluedDiskOp n).ι ≫ (GluedMfldOp n).2 = (DiskOp n).ι ≫ MfldOp.proj n :=
  ⟨gluedDiskIso n, gluedDiskIso_hom_comp⟩

end GluedDiskOp

/-- The topological surfaces under smooth ones.  Forgetting the smooth structure and the framing or
orientation is a map to `Mfld_2` from the part of the ∞-category `Mfld2Op s` on the surfaces that
are glued from disks: it lies over the nerve of pointed finite sets, and a family of surfaces goes
to the family of their spaces.  The disks `Disk2Op s false` belong to this part and go to
`Disk_2`. -/
theorem exists_forget_mfld2Op (s : Bool) :
    ∃ φ : (fullSubcomplex (Mfld2Op.{u} s).1
        {S | ∀ i, IsGluedManifold 2 ((OperadicNerve.family S).2 i)} : SSet.{u + 1}) ⟶
          (GluedMfldOp.{u} 2).1,
      φ ≫ (GluedMfldOp 2).2 = (fullSubcomplex _ _).ι ≫ (Mfld2Op s).2 ∧
        (∀ S, OperadicNerve.family (φ.app _ S) = ⟨(OperadicNerve.family S.1).1, fun i =>
          ⟨TopCat.of ((OperadicNerve.family S.1).2 i),
            (vertex_mem_fullSubcomplex_iff _).1 S.2 i⟩⟩) ∧
        ∀ d, ∀ σ ∈ (Disk2Op.{u} s false).obj d, ∃ h, φ.app d ⟨σ, h⟩ ∈ (GluedDiskOp 2).obj d := by
  obtain ⟨φ, ⟨h₁, h₂, -⟩, -⟩ := SharedLemmasB.GluedSurfaces.existsUnique_forget.{u} s
  refine ⟨φ, h₁, h₂, fun d σ hσ => ?_⟩
  have h : σ ∈ (SharedLemmasB.GluedSurfaces.gluedPart s).obj d := fun v i =>
    let ⟨k, ⟨e⟩⟩ := SharedLemmasB.GluedSurfaces.exists_homeomorph_of_isDiskUnion (hσ v i)
    .disks k e
  refine ⟨h, fun v => mem_of_eq_of_mem (NatTrans.naturality_apply φ v.op ⟨σ, h⟩).symm ?_⟩
  exact (congrArg (fun X : Σ k : ℕ, (Fin k → GluedMfld.{u} 2) => ∀ i, ∃ k : ℕ,
    Nonempty (X.2 i ≃ₜ Fin k × EuclideanSpace ℝ (Fin 2))) (h₂ _)).mpr fun i =>
      SharedLemmasB.GluedSurfaces.exists_homeomorph_of_isDiskUnion (hσ v i)

end Operad

end FurtherTheory
