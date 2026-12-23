/-
The powers of a symmetric monoidal infinity-category and their composite algebras.
-/
import Canon.HigherCat.AlgUple
import Canon.HigherCat.Gamma
import Canon.InfinityCat.DeltaCut
import Canon.InfinityCat.FinPointedSmash

/-!
# The `Γ`-object of composite algebras of a symmetric monoidal infinity-category

A symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` has powers, which are
infinity-categories with `n` compatible tensor products, strictly functorial in `⟨m⟩`.  The
uple spaces of composite algebras of the powers form a functor on Segal's category `Γ`: the
`Γ`-object of composite algebras of `q`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {n : ℕ} {C V : SSet.{u}}

/-- The map from the product of the nerves of two categories to the nerve of their product:
a pair of chains is sent to the chain of pairs. -/
def nerveProd (A B : Type u) [Category.{0} A] [Category.{0} B] :
    nerve A ⊗ nerve B ⟶ nerve (A × B) where
  app j := ↾fun στ => Functor.prod' στ.1 στ.2
  naturality j j' φ := by
    refine ConcreteCategory.hom_ext _ _ fun στ => ?_
    rfl

/-- The functor sending `⟨m⟩` to the nerve of the category of pointed finite sets under
`⟨m⟩`, contravariant in `⟨m⟩`. -/
def gammaUnder : HigherCat.SegalGammaᵒᵖ ⥤ SSet.{u} :=
  FinPtd.ofGamma.{u}.op ⋙ Under.mapFunctor FinPtd.{u} ⋙ nerveFunctor

/-- The map from the product of the nerve of the pointed finite sets under `⟨m⟩` and the nerve
of the opposite of `Δⁿ` to the nerve of the pointed finite sets, which sends a map
`⟨m⟩ ⟶ ⟨k⟩` and an object `I` to the smash product of `⟨k⟩` and the pointed set of cells of
`I`. -/
def gammaBase (n : ℕ) (m : HigherCat.SegalGamma) :
    gammaUnder.{u}.obj (op m) ⊗ NDelta.{u} n ⟶ NFin.{u} :=
  nerveProd (Under (FinPtd.ofGamma.{u}.obj m)) (DeltaN.{u} n)ᵒᵖ ≫
    nerveMap ((Under.forget (FinPtd.ofGamma.{u}.obj m)).prod (DeltaN.cut.{u} n) ⋙
      FinPtd.smash)

/-- The simplices of a simplicial set on which two maps agree. -/
def eqLocus {X Z : SSet.{u}} (f g : X ⟶ Z) : X.Subcomplex where
  obj j := {x | f.app j x = g.app j x}
  map {j j'} φ x hx := by
    show f.app j' (X.map φ x) = g.app j' (X.map φ x)
    have hf := NatTrans.naturality_apply f φ x
    have hg := NatTrans.naturality_apply g φ x
    rw [hf, hg]
    exact congrArg _ hx

/-- The *`m`-th power* of a symmetric monoidal infinity-category `q : V ⟶ N(Fin_*)` as an
infinity-category with `n` compatible tensor products, in a form that is strictly functorial
in `⟨m⟩`: a simplex is a simplex `t` of the nerve of the opposite of `Δⁿ` together with a
simplex of the simplicial set of maps from the nerve of the pointed finite sets under `⟨m⟩` to
`V` that lies over the map sending `⟨m⟩ ⟶ ⟨k⟩` to the smash product of `⟨k⟩` with the cells of
`t`, and all of whose vertices send every edge to a `q`-coCartesian edge.  So an object over
`I` is a family of objects of `V`, one over each smash product of a pointed set under `⟨m⟩`
with the cells of `I`, related by coCartesian edges; it is determined up to equivalence by its
member at `⟨m⟩` itself, an `m`-tuple of families indexed by the cells of `I`. -/
noncomputable def deltaPower (q : V ⟶ NFin.{u}) (n : ℕ) (m : HigherCat.SegalGamma) :
    ((ihom (gammaUnder.{u}.obj (op m))).obj V ⊗ NDelta.{u} n).Subcomplex :=
  eqLocus (fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op m))).map q)
      (snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n m)) ⊓
    (fullSubcomplex ((ihom (gammaUnder.{u}.obj (op m))).obj V)
      {x | ∀ e : (gammaUnder.{u}.obj (op m)) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)}).preimage (fst _ _)

/-- The projection from the `m`-th power of a symmetric monoidal infinity-category to the
nerve of the opposite of `Δⁿ`. -/
noncomputable def deltaPower.proj (q : V ⟶ NFin.{u}) (n : ℕ) (m : HigherCat.SegalGamma) :
    (deltaPower q n m : SSet.{u}) ⟶ NDelta.{u} n :=
  (deltaPower q n m).ι ≫ snd _ _

end InfinityCat

namespace HigherCat

open InfinityCat

variable {n : ℕ} {V : SSet.{u}}

/-- The functor sending `⟨m⟩` to the `(n + 1)`-uple simplicial space of all maps from the
nerves of the opposites of the categories `Δⁿ_{/I}` to the simplicial set that contains the
`m`-th power of a symmetric monoidal infinity-category with total space `V`. -/
noncomputable def gammaAmbient (V : SSet.{u}) (n : ℕ) :
    SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1) :=
  gammaUnder.{u}.rightOp ⋙ MonoidalClosed.internalHom.flip.obj V ⋙
    tensorRight (NDelta.{u} n) ⋙ algAmbient n

/-- A functor `Y` from Segal's category `Γ` to `(n + 1)`-uple simplicial spaces *is the
`Γ`-object of composite algebras* of the symmetric monoidal infinity-category
`q : V ⟶ N(Fin_*)` if there is a natural, levelwise injective map from `Y` to the `Γ`-object of
all maps into the simplicial sets containing the powers of `q`, whose image at `⟨m⟩` and at the
level `(I, [j])` is the space of chains of `j` composable maps of composite algebras of shape `I`
in the `m`-th power of `q`.  So `Y⟨m⟩` is the uple space of composite algebras of the `m`-th
power of `q`, and the maps of `Y` are induced by the maps between the powers of `q`. -/
def IsAlgGamma (q : V ⟶ NFin.{u}) (n : ℕ)
    (Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)) : Prop :=
  ∃ ι : Y ⟶ gammaAmbient V n, ∀ (m : SegalGamma) (K : Fin (n + 1) → SimplexCategory),
    Mono ((ι.app m).app (op K)) ∧
      Subcomplex.range ((ι.app m).app (op K)) =
        (algLevel (deltaPower.proj q n m) ((initFunctor n).obj K) (K (Fin.last n))).image
          (((algAmbient n).map (deltaPower q n m).ι).app (op K))

end HigherCat
