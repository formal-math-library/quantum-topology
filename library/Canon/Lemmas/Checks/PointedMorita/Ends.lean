import Canon.Lemmas.Checks.PointedMorita.Morphisms
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.SSet.DiscreteOfNullSpheres
import Canon.TensorCat.TC.Presentation.MoritaTC

/-!
# The ends of the 1-morphisms of a Morita category

Let a chain of 1-morphisms of a Morita category be given by an algebra of shape `([N], [0], …, [0])`.
Then its objects are given by the restrictions of this algebra to the vertices of `[N]`.  So the source
and the target of the 1-morphism of a bimodule are the two algebras that act on it.

## Main definitions and results

* `Checks.PointedMorita.vertexMap`: the vertices of a multi-index.
* `Checks.PointedMorita.exists_object_of_chain`: the objects of a chain of 1-morphisms.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityCat HigherCat NUpleSimplicialSpace TensorCat
open ComparisonTheorems.TCPresentation (firstAlgebra)

namespace Checks.PointedMorita

variable {m n N : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}

/-- The value at a vertex of the first component of a family of maps is natural. -/
theorem lift_const_uncurry_fst {A A' G V W N : SSet.{u}} (v : G _⦋0⦌) (θ : A ⟶ A') (φ : V ⟶ W)
    (z : A' ⟶ (ihom G).obj V ⊗ N) : lift (SSet.const v) (𝟙 A) ≫
      MonoidalClosed.uncurry ((θ ≫ z ≫ (ihom G).map φ ▷ N) ≫ fst _ _) =
        θ ≫ (lift (SSet.const v) (𝟙 A') ≫ MonoidalClosed.uncurry (z ≫ fst _ _)) ≫ φ := by
  have e : (θ ≫ z ≫ (ihom G).map φ ▷ N) ≫ fst _ _ = θ ≫ (z ≫ fst _ _) ≫ (ihom G).map φ := by
    simp only [Category.assoc, whiskerRight_fst]
  rw [e, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right]
  simp only [← Category.assoc]
  refine congrArg (fun z => (z ≫ _) ≫ _) ?_
  exact CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)

/-- The family of maps that a chain has at a vertex of its last direction. -/
noncomputable def vertexFamily {K : Fin (n + 1 + m) → SimplexCategory}
    (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
    (v : (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌) :
    NDelta.over.{u} ((initFunctor n).obj ((takeFunctor (n + 1) m).obj K)) ⟶
      (ihom (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma)))).obj
        (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗ NDelta.{u} n :=
  (homVertexEquiv _ ((ihom (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma)))).obj
    (𝒱.obj (op ((dropFunctor (n + 1) m).obj K))) ⊗ NDelta.{u} n)).symm
      (((homVertexEquiv _ _).symm y).app (op ⦋0⦌) v)

/-- The family of maps at a vertex is natural for maps of multi-indices. -/
theorem vertexFamily_map {K K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K')) _⦋0⦌)
    (v : (stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌) :
    vertexFamily ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map g.op).app (op ⦋0⦌) x) v =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        vertexFamily x ((stdSimplex.{u}.map
          ((takeFunctor (n + 1) m).map g (Fin.last n))).app (op ⦋0⦌) v) ≫
        (ihom (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma)))).map
          (𝒱.map ((dropFunctor (n + 1) m).map g).op) ▷ NDelta.{u} n :=
  rfl

/-- The first algebra of a chain is natural for maps of multi-indices that keep the first algebra. -/
theorem firstAlgebra_map {K K' : Fin (n + 1 + m) → SimplexCategory} (g : K ⟶ K')
    (hg : ((takeFunctor (n + 1) m).map g (Fin.last n)).toOrderHom 0 = 0)
    (x : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op K')) _⦋0⦌) :
    firstAlgebra ((((rowsAmbient 𝒱 n).obj (1 : ℕ)).map g.op).app _ x) =
      (NDelta.overFunctor.{u} n).map ((initFunctor n).map ((takeFunctor (n + 1) m).map g)) ≫
        firstAlgebra x ≫ 𝒱.map ((dropFunctor (n + 1) m).map g).op := by
  obtain ⟨v, h₁⟩ : ∃ v : (gammaUnder.{u}.obj (op ((1 : ℕ) : SegalGamma))) _⦋0⦌,
      ∀ (L : Fin (n + 1 + m) → SimplexCategory)
        (y : (((rowsAmbient 𝒱 n).obj (1 : ℕ)).obj (op L)) _⦋0⦌),
        firstAlgebra y = lift (SSet.const v) (𝟙 _) ≫ MonoidalClosed.uncurry
          (vertexFamily y (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) ≫ fst _ _) :=
    ⟨_, fun _ _ => rfl⟩
  have h₂ : (stdSimplex.{u}.map ((takeFunctor (n + 1) m).map g (Fin.last n))).app (op ⦋0⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)) =
        stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (by ext i; exact congrArg Fin.val hg))
  rw [h₁, h₁, vertexFamily_map, h₂]
  exact lift_const_uncurry_fst _ _ _ _

/-- The vertex `j` of a multi-index, in every direction: the last vertex where there are fewer. -/
def vertexMap (j : ℕ) {a : ℕ} (K : Fin a → SimplexCategory) : zeroIndex a ⟶ K :=
  fun i => SimplexCategory.const ⦋0⦌ (K i) ⟨min j (K i).len, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The first algebra of a vertex of a chain. -/
theorem firstAlgebra_vertex (hn : 0 < n) {X : NUpleSimplicialSpace.{u} (n + 1 + m)}
    (κ : X ⟶ (rowsAmbient 𝒱 n).obj (1 : ℕ)) (y : (X.obj (op (chainIndex N (n + 1 + m)))) _⦋0⦌)
    {A : NDelta.over.{u} (chainIndex N n) ⟶ 𝒱.obj (op (zeroIndex m))}
    (hy : firstAlgebra ((κ.app _).app (op ⦋0⦌) y) = A ≫ 𝒱.map (toZero _).op) (j : ℕ) :
    firstAlgebra (objMap κ ((X.map (vertexMap j _).op).app (op ⦋0⦌) y)) =
      (NDelta.overFunctor.{u} n).map (vertexMap j (chainIndex N n)) ≫ A := by
  have e₁ : objMap κ ((X.map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌) y) =
      (((rowsAmbient 𝒱 n).obj (1 : ℕ)).map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌)
        ((κ.app _).app (op ⦋0⦌) y) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) y) (κ.naturality (vertexMap j _).op)
  rw [e₁, firstAlgebra_map, hy]
  · have e₂ : 𝒱.map (toZero ((dropFunctor (n + 1) m).obj (chainIndex N (n + 1 + m)))).op ≫
        𝒱.map ((dropFunctor (n + 1) m).map (vertexMap j (chainIndex N (n + 1 + m)))).op = 𝟙 _ := by
      rw [← 𝒱.map_comp, ← op_comp, ← 𝒱.map_id, ← op_id]
      exact congrArg (fun g => 𝒱.map (Quiver.Hom.op g)) (hom_zeroIndex_ext _ _)
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (A ≫ ·) e₂).trans (Category.comp_id A)))
  · have e₂ : (takeFunctor (n + 1) m).obj (chainIndex N (n + 1 + m)) (Fin.last n) = ⦋0⦌ :=
      if_neg hn.ne'
    exact Fin.ext (Nat.lt_one_iff.1 ((Fin.is_lt _).trans_eq
      (congrArg (fun k => SimplexCategory.len k + 1) e₂)))

/-- The objects of a chain of 1-morphisms that is given by an algebra `M` are given by the restrictions
of `M` to the vertices.  Here `κ` sends the chains of `X` to their algebras, and `i` is any map from `X`,
such as its completion to a Morita category.  The chain `f` and its objects are given up to paths. -/
theorem exists_object_of_chain (hn : 0 < n) {X B : NUpleSimplicialSpace.{u} (n + 1 + m)}
    (κ : X ⟶ (rowsAmbient 𝒱 n).obj (1 : ℕ)) (i : X ⟶ B)
    (y : (X.obj (op (chainIndex N (n + 1 + m)))) _⦋0⦌)
    {M : NDelta.over.{u} (chainIndex N n) ⟶ 𝒱.obj (op (zeroIndex m))}
    (hy : firstAlgebra ((κ.app _).app (op ⦋0⦌) y) = M ≫ 𝒱.map (toZero _).op)
    {f : (B.obj (op (chainIndex N (n + 1 + m)))) _⦋0⦌}
    (hf : SSet.π₀.mk ((i.app (op (chainIndex N (n + 1 + m)))).app (op ⦋0⦌) y) = SSet.π₀.mk f)
    (j : ℕ) {a : NDelta.{u} n ⟶ 𝒱.obj (op (zeroIndex m))}
    (ha : NDelta.overProj.{u} (zeroIndex n) ≫ a =
      (NDelta.overFunctor.{u} n).map (vertexMap j (chainIndex N n)) ≫ M) :
    ∃ x : (X.obj (op (zeroIndex (n + 1 + m)))) _⦋0⦌,
      firstAlgebra (objMap κ x) = NDelta.overProj.{u} (zeroIndex n) ≫ a ∧
        SSet.π₀.mk ((i.app (op (zeroIndex (n + 1 + m)))).app (op ⦋0⦌) x) =
          SSet.π₀.mk ((B.map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌) f) := by
  refine ⟨(X.map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌) y,
    (firstAlgebra_vertex hn κ y hy j).trans ha.symm, ?_⟩
  have e₁ : (i.app (op (zeroIndex (n + 1 + m)))).app (op ⦋0⦌)
      ((X.map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌) y) =
      (B.map (vertexMap j (chainIndex N (n + 1 + m))).op).app (op ⦋0⦌)
        ((i.app (op (chainIndex N (n + 1 + m)))).app (op ⦋0⦌) y) :=
    congrArg (fun φ => φ.app (op ⦋0⦌) y)
      (i.naturality (vertexMap j (chainIndex N (n + 1 + m))).op)
  refine (congrArg SSet.π₀.mk e₁).trans ?_
  exact congrArg (SSet.mapπ₀ (B.map (vertexMap j (chainIndex N (n + 1 + m))).op)) hf

end Checks.PointedMorita
