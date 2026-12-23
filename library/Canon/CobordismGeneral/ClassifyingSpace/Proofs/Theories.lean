import Canon.Bordism.Higher.PointEvaluation
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.ConstantTargets
import Canon.CobordismGeneral.ClassifyingSpace.Proofs.Setting
import Canon.Lemmas.HigherCat.CoherentNat

/-!
# Field theories from maps of classifying diagonals

A map from the classifying diagonals of a `Γ`-object `A` of `n`-uple simplicial spaces to a
`Γ`-object `G` of simplicial sets gives a homotopy coherent map from `A` to the target that is
constant at `G` in every direction: on a chain of multi-indices a simplex is pulled back to the
diagonal along the first vertices of the multi-indices of the chain.

## Main results

* `CobordismGeneral.diagonalTheory β`: the coherent map given by a map `β` of diagonals.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace CobordismGeneral

open HigherCat HigherBord

variable {n m : ℕ}

/-- The first vertices of the multi-indices of a chain, read in the first of them. -/
def firstVertices (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m) (i : Fin n) :
    Fin (m + 1) →o Fin ((σ.left.2.unop i).len + 1) where
  toFun a := ((σ.map (homOfLE (Fin.zero_le a))).2.unop i).toOrderHom 0
  monotone' a b hab := by
    have h := congrArg (fun f => (f.2.unop i).toOrderHom 0)
      (σ.map_comp (homOfLE (Fin.zero_le a)) (homOfLE hab))
    exact le_of_le_of_eq (((σ.map (homOfLE (Fin.zero_le a))).2.unop i).toOrderHom.monotone
      (Fin.zero_le (((σ.map (homOfLE hab)).2.unop i).toOrderHom 0))) h.symm

/-- The map of multi-indices from `(q, …, q)` to the first multi-index of a chain that follows
the first vertices along a simplex `t` of the chain. -/
def chainIndex (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m)
    {q : SimplexCategory} (t : q ⟶ ⦋m⦌) : (fun _ : Fin n => q) ⟶ σ.left.2.unop :=
  fun i => SimplexCategory.Hom.mk ((firstVertices σ i).comp t.toOrderHom)

/-- Degenerating or facing a simplex of a chain does the same to its index. -/
theorem chainIndex_comp (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m)
    {q q' : SimplexCategory} (f : q' ⟶ q) (t : q ⟶ ⦋m⦌) :
    chainIndex σ (f ≫ t) = (fun _ : Fin n => f) ≫ chainIndex σ t :=
  rfl

/-- The first vertices of a subchain, carried to the first multi-index of the chain. -/
theorem chainIndex_map {k : ℕ} (σ : ComposableArrows (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ) m)
    (θ : ⦋k⦌ ⟶ ⦋m⦌) {q : SimplexCategory} (t : q ⟶ ⦋k⦌) :
    chainIndex ((nerve _).map θ.op σ) t ≫
        (σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))).2.unop =
      chainIndex σ (t ≫ θ) := by
  funext i
  ext a : 3
  exact (congrArg (fun f => (f.2.unop i).toOrderHom 0)
    (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
      (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (t.toOrderHom a)))))).symm

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} {G G' : SegalGamma ⥤ SSet.{u}}

/-- The maps of the coherent transformation given by a map of classifying diagonals: a simplex
over a chain is pulled back along the first vertices and mapped to `G`. -/
def diagonalFamily (β : A ⋙ classifyingDiagonalFunctor n ⟶ G) (K : SSet.{u}) :
    CoherentFamily (Functor.uncurry.obj A) (Functor.uncurry.obj (constTarget n G)) K :=
  fun m σ =>
    { app := fun q => ↾fun x => (G.map σ.hom.1).app q ((β.app σ.left.1).app q
        (((A.obj σ.left.1).map (chainIndex σ (SSet.stdSimplex.objEquiv x.2.1)).op).app q x.1))
      naturality := fun q q' f => by
        ext ⟨a, t, u⟩
        let M := (A.obj σ.left.1).map (chainIndex σ (SSet.stdSimplex.objEquiv t)).op
        have h1 : M.app q' (((A.obj σ.left.1).obj σ.left.2).map f a) =
            ((A.obj σ.left.1).obj (op fun _ => q.unop)).map f (M.app q a) :=
          ConcreteCategory.congr_hom (M.naturality f) a
        let x := M.app q a
        have h2 := ConcreteCategory.congr_hom ((β.app σ.left.1).naturality f) x
        have h3 := ConcreteCategory.congr_hom ((G.map σ.hom.1).naturality f)
          ((β.app σ.left.1).app q x)
        change (G.map σ.hom.1).app q' ((β.app σ.left.1).app q'
            (((A.obj σ.left.1).map (chainIndex σ (f.unop ≫ SSet.stdSimplex.objEquiv t)).op).app q'
              (((A.obj σ.left.1).obj σ.left.2).map f a))) = _
        refine Eq.trans (congrArg _ (Eq.trans (congrArg _ ?_) h2)) h3
        rw [chainIndex_comp, op_comp, Functor.map_comp]
        exact (congrArg _ h1).trans (ConcreteCategory.congr_hom
          (((A.obj σ.left.1).map (Quiver.Hom.op fun _ : Fin n => f.unop)).naturality f) x) }

/-- Pulling a simplex back to the diagonal and mapping it to `G` commutes with the morphisms
of `Γ`. -/
theorem map_app_diagonal (β : A ⋙ classifyingDiagonalFunctor n ⟶ G) {j₀ j₁ j₂ j₃ : SegalGamma}
    (f : j₀ ⟶ j₁) (g₁ : j₁ ⟶ j₂) (g₂ : j₂ ⟶ j₃) {q : SimplexCategoryᵒᵖ}
    {K L : (Fin n → SimplexCategory)ᵒᵖ} (v : K ⟶ L) (P : L ⟶ op fun _ : Fin n => q.unop)
    (a : ((A.obj j₀).obj K).obj q) :
    (G.map g₂).app q ((G.map g₁).app q ((β.app j₁).app q
        (((A.obj j₁).map P).app q (((A.obj j₁).map v).app q (((A.map f).app K).app q a))))) =
      (G.map (f ≫ g₁ ≫ g₂)).app q ((β.app j₀).app q (((A.obj j₀).map (v ≫ P)).app q a)) := by
  rw [Functor.map_comp, Functor.map_comp]
  refine congrArg ((G.map g₂).app q) (congrArg ((G.map g₁).app q) ?_)
  refine Eq.trans (congrArg _ ?_)
    (ConcreteCategory.congr_hom (congr_app (β.naturality f) q) _)
  refine Eq.trans ?_
    (ConcreteCategory.congr_hom (congr_app ((A.map f).naturality (v ≫ P)) q) a).symm
  rw [Functor.map_comp]
  rfl

/-- The maps given by a map of classifying diagonals form a coherent family. -/
theorem diagonalFamily_isCoherent (β : A ⋙ classifyingDiagonalFunctor n ⟶ G) (K : SSet.{u}) :
    (diagonalFamily β K).IsCoherent := by
  intro k m θ σ
  ext q ⟨a, t, u⟩
  let d₀ := σ.map (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
  let d₁ := ((nerve _).map θ.op σ).hom
  let d₂ := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  let P := (chainIndex ((nerve _).map θ.op σ) (SSet.stdSimplex.objEquiv t)).op
  have h1 := congrArg Quiver.Hom.op (chainIndex_map σ θ (SSet.stdSimplex.objEquiv t))
  have h2 : σ.hom.1 = d₀.1 ≫ d₁.1 ≫ d₂.1 :=
    (congrArg Prod.fst (σ.map_comp _ _)).trans (congrArg (fun z => d₀.1 ≫ z)
      (congrArg Prod.fst (σ.map_comp (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (Fin.last k))))
        (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k)))))))
  change (G.map d₂.1).app q ((G.map d₁.1).app q ((β.app (σ.obj (θ.toOrderHom 0)).1).app q
      (((A.obj (σ.obj (θ.toOrderHom 0)).1).map P).app q
        (((A.obj (σ.obj (θ.toOrderHom 0)).1).map d₀.2).app q
          (((A.map d₀.1).app σ.left.2).app q a))))) =
    (G.map σ.hom.1).app q ((β.app σ.left.1).app q
      (((A.obj σ.left.1).map
        (chainIndex σ (SSet.stdSimplex.objEquiv t ≫ θ)).op).app q a))
  refine Eq.trans ?_ (congrArg (fun Q => (G.map σ.hom.1).app q ((β.app σ.left.1).app q
    (((A.obj σ.left.1).map Q).app q a))) h1)
  rw [h2]
  exact map_app_diagonal β d₀.1 d₁.1 d₂.1 d₀.2 P a

/-- The coherent map to a constant target given by a map of classifying diagonals, as an object
of the symmetric monoidal functors. -/
def diagonalTheory (β : A ⋙ classifyingDiagonalFunctor n ⟶ G) :
    (symmMonoidalFun A (constTarget n G)).Obj :=
  ⟨(diagonalFamily β _).precomp (fst _ _), (diagonalFamily_isCoherent β _).precomp _⟩

end CobordismGeneral
