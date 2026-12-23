import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Canon.FactorizationHomology.MfldOperad

/-!
# Lemmas on the symmetric monoidal ∞-category of finitary manifolds

* `CoherentNerve.mk₁_comp`: the image of a chain with one map under a functor.
* `CoherentNerve.eq_id_of_δ_eq`: in the nerve of a category, a 2-simplex two of whose faces are
  the edge of an identity has the edge of this identity as its third face.
* `MfldOp.Fam.continuous_hom_of_uncurry`: a criterion for the continuity of a family of morphisms of
  families of manifolds.
* `MfldOp.ofNerve_comp_proj`: the comparison map from the nerve of the ordinary category of
  finitary manifolds and embeddings to `MfldOp n` lands in the fibre of the structure map over
  the vertex `⟨1⟩`.
* `exists_edge_toSSet_iff_joined`: two points of a space are the ends of an edge of its singular
  simplicial set if and only if they are joined by a path.
-/

universe u

open CategoryTheory Simplicial

namespace CoherentNerve

/-- The image of the chain with the one map `f` under a functor `G` is the chain with the one
map `G.map f`. -/
theorem mk₁_comp {C D : Type*} [Category C] [Category D] {X Y : C} (f : X ⟶ Y) (G : C ⥤ D) :
    ComposableArrows.mk₁ f ⋙ G = ComposableArrows.mk₁ (G.map f) :=
  ComposableArrows.ext₁ rfl rfl (by
    change G.map f = 𝟙 _ ≫ G.map f ≫ 𝟙 _
    rw [Category.id_comp, Category.comp_id])

/-- In the nerve of a category, if the faces of a 2-simplex opposite to the vertices `0` and
`1` are the edge of the identity of `X`, then so is its face opposite to `2`: the face
opposite to `1` is the composite of the two others. -/
theorem eq_id_of_δ_eq {C : Type*} [Category C] {X : C} (t : X ⟶ X) (σ : ComposableArrows C 2)
    (h0 : (nerve C).δ 0 σ = ComposableArrows.mk₁ (𝟙 X))
    (h1 : (nerve C).δ 1 σ = ComposableArrows.mk₁ (𝟙 X))
    (h2 : (nerve C).δ 2 σ = ComposableArrows.mk₁ t) : t = 𝟙 X := by
  obtain ⟨X₀, X₁, X₂, a, b, rfl⟩ := ComposableArrows.mk₂_surjective σ
  rw [nerve.δ₀_mk₂_eq] at h0
  rw [nerve.δ₁_mk₂_eq] at h1
  rw [nerve.δ₂_mk₂_eq] at h2
  obtain rfl : X₀ = X := congrArg (fun F : ComposableArrows C 1 => F.obj 0) h2
  obtain rfl : X₁ = X₀ := congrArg (fun F : ComposableArrows C 1 => F.obj 1) h2
  obtain rfl : X₂ = X₁ := congrArg (fun F : ComposableArrows C 1 => F.obj 1) h0
  have key : ∀ {f g : X₂ ⟶ X₂}, ComposableArrows.mk₁ f = ComposableArrows.mk₁ g → f = g :=
    fun hfg => (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv hfg)
  rw [← key h2, ← key h1, key h0, Category.comp_id]

end CoherentNerve

namespace FactorizationHomology

/-- Two points of a space are the ends of an edge of its singular simplicial set if and only if
they are joined by a path. -/
theorem exists_edge_toSSet_iff_joined (T : TopCat.{u}) (x y : T) :
    (∃ e : (TopCat.toSSet.obj T) _⦋1⦌,
        (TopCat.toSSet.obj T).δ 1 e = TopCat.toSSetObj₀Equiv.symm x ∧
        (TopCat.toSSet.obj T).δ 0 e = TopCat.toSSetObj₀Equiv.symm y) ↔ Joined x y := by
  constructor
  · rintro ⟨e, h1, h0⟩
    exact ⟨TopCat.pathEquiv (TopCat.toSSetObjEdgeEquiv (SSet.Edge.mk e h1 h0))⟩
  · rintro ⟨γ⟩
    exact ⟨(TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).edge,
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).src_eq,
      (TopCat.toSSetObjEdgeEquiv.symm (TopCat.pathEquiv.symm γ)).tgt_eq⟩

namespace MfldOp.Fam

variable {n : ℕ}

/-- A family of morphisms of families of manifolds parametrised by a space is continuous as soon
as the maps between the pointed disjoint unions are jointly continuous in the parameter and the
point and the index maps are locally constant. -/
theorem continuous_hom_of_uncurry {T : Type*} [TopologicalSpace T] {X Y : MfldOp.Fam.{u} n}
    {F : T → (X ⟶ Y)} (h₁ : Continuous fun p : T × X.pointed => (F p.1).1.2 p.2)
    (h₂ : IsLocallyConstant fun t => (F t).1.1) : Continuous F :=
  continuous_hom_of (ContinuousMap.continuous_of_continuous_uncurry _ h₁) h₂

end MfldOp.Fam

namespace MfldOp

/-- The composite of the comparison map from the nerve of manifolds and embeddings with the
structure map of `MfldOp n` is constant at the vertex `⟨1⟩` of the nerve of pointed finite
sets. -/
theorem ofNerve_comp_proj (n : ℕ) :
    ofNerve.{u} n ≫ proj n = SSet.const (InfinityCat.NFin.pt 1) := by
  ext d x
  change CoherentNerve.toNerveApp (MfldOp.Fam.isConstantOnEdges_indexFunctor n) d.unop.len
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ (x ⋙ MfldOp.Fam.single n))) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun i j h => heq_of_eq ?_)
  rfl

end MfldOp

end FactorizationHomology
