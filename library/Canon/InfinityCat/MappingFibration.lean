import Canon.AlgebraicTopology.Quasicategory.Colimit
import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-!
# Mapping objects of simplicial sets over a base

For simplicial sets `N` and `W` over `S` we construct a simplicial set over `S` whose fibre over a
point `s` is the simplicial set of maps over `S` from the product of `N` with the arrows out of `s`
to `W`. When `N` and `W` are left fibrations and `S` is a quasicategory, the arrows out of `s` are
the left fibration corepresented by `s`, so this is the mapping object of the functors to spaces
that `N` and `W` classify; the construction makes no choices and is strictly functorial.

## Main definitions

* `InfinityCat.arrowsOut N`: the functor sending `K ⟶ S` to the triples of a point of `K`, an arrow
  out of its image and a point of `N` over the end of the arrow.
* `InfinityCat.mappingFibration N W`: the mapping object.
* `InfinityCat.mappingFibration.eval`, `InfinityCat.mappingFibration.uncurry`: evaluation at the
  constant arrows and composition with it.
* `InfinityCat.mappingFibration.uncurryMap`: composition with evaluation, on spaces of maps.
* `InfinityCat.mappingFibration.comap`: restriction along a square over a map of bases.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat

variable {S : SSet.{u}}

/-- The source of an arrow of `S`. -/
def arrowSource (S : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj S ⟶ S :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫
    (ihom.ev (Δ[1] : SSet.{u})).app S

/-- The end of an arrow of `S`. -/
def arrowTarget (S : SSet.{u}) : (ihom (Δ[1] : SSet.{u})).obj S ⟶ S :=
  lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
    (ihom.ev (Δ[1] : SSet.{u})).app S

/-- The source of an arrow as evaluation at the first end. -/
lemma arrowSource_eq (S : SSet.{u}) :
    arrowSource S = SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm 0) := rfl

/-- The end of an arrow as evaluation at the last end. -/
lemma arrowTarget_eq (S : SSet.{u}) :
    arrowTarget S = SSet.evalAt S (SSet.stdSimplex.obj₀Equiv.symm 1) := rfl

/-- The constant arrow at each point of `S`. -/
def constantArrows (S : SSet.{u}) : S ⟶ (ihom (Δ[1] : SSet.{u})).obj S :=
  MonoidalClosed.curry (snd _ _)

@[simp, reassoc]
lemma constantArrows_evalAt (S : SSet.{u}) (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    constantArrows S ≫ SSet.evalAt S i = 𝟙 S := by
  rw [SSet.evalAt, comp_lift_assoc]
  trans lift (SSet.const i) (𝟙 S) ≫
      (Δ[1] ◁ constantArrows S) ≫ (ihom.ev (Δ[1] : SSet.{u})).app S
  · rw [lift_whiskerLeft_assoc, SSet.comp_const, Category.comp_id, Category.id_comp]
  · rw [← MonoidalClosed.uncurry_eq, constantArrows, MonoidalClosed.uncurry_curry, lift_snd]

/-- The source of a constant arrow. -/
@[simp, reassoc]
lemma constantArrows_arrowSource (S : SSet.{u}) : constantArrows S ≫ arrowSource S = 𝟙 S :=
  constantArrows_evalAt S _

/-- The end of a constant arrow. -/
@[simp, reassoc]
lemma constantArrows_arrowTarget (S : SSet.{u}) : constantArrows S ≫ arrowTarget S = 𝟙 S :=
  constantArrows_evalAt S _

/-- The simplicial set over `S` corepresented by `σ : K ⟶ S`: the pairs of a point of `K` and an
arrow out of its image, over the end of the arrow. -/
abbrev outgoingArrows (S : SSet.{u}) : Over S ⥤ Over S :=
  Over.pullback (arrowSource S) ⋙ Over.map (arrowTarget S)

/-- The functor that sends `σ : K ⟶ S` to the triples of a point of `K`, an arrow out of its
image and a point of `N` over the end of the arrow, lying over the end of the arrow. -/
abbrev arrowsOut (N : Over S) : Over S ⥤ Over S :=
  outgoingArrows S ⋙ Over.pullback N.hom ⋙ Over.map N.hom

/-- A pair of a point of `K` and a point of `N` over the same point of `S`, as the triple whose
arrow is constant. -/
def constantTriple (N : Over S) {K : SSet.{u}} (σ : K ⟶ S) :
    pullback σ N.hom ⟶ pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom :=
  pullback.lift
    (pullback.lift (pullback.fst σ N.hom) (pullback.fst σ N.hom ≫ σ ≫ constantArrows S)
      (by simp))
    (pullback.snd σ N.hom)
    (by
      erw [pullback.lift_snd_assoc]
      simp [pullback.condition])

/-- The map of triples induced by a map `t : K' ⟶ K`, over the same points of `S`. -/
def triplesMap (N : Over S) {K K' : SSet.{u}} (t : K' ⟶ K) (σ : K ⟶ S) :
    pullback (pullback.snd (t ≫ σ) (arrowSource S) ≫ arrowTarget S) N.hom ⟶
      pullback (pullback.snd σ (arrowSource S) ≫ arrowTarget S) N.hom :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.lift (pullback.fst _ _ ≫ t) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition]))
    (pullback.snd _ _) (by rw [Category.assoc, pullback.lift_snd_assoc, pullback.condition])

lemma arrowsOut_map_left (N : Over S) {K K' : SSet.{u}} (t : K' ⟶ K) (σ : K ⟶ S) :
    ((arrowsOut N).map (Over.homMk (U := Over.mk (t ≫ σ)) (V := Over.mk σ) t rfl)).left =
      triplesMap N t σ :=
  rfl

/-- A simplex of the mapping object over an `n`-simplex `base` of `S`: a map over `S` out of the
triples of a point of `Δ[n]`, an arrow out of its image and a point of `N` over its end. -/
abbrev MappingSimplex (N W : Over S) (n : SimplexCategoryᵒᵖ) : Type u :=
  Σ base : SSet.stdSimplex.obj n.unop ⟶ S, ((arrowsOut N).obj (Over.mk base) ⟶ W)

namespace MappingSimplex

variable {N W : Over S} {n m : SimplexCategoryᵒᵖ}

/-- The simplex of the base. -/
abbrev base (x : MappingSimplex N W n) : SSet.stdSimplex.obj n.unop ⟶ S :=
  Sigma.fst x

/-- The map out of the triples over it. -/
abbrev map (x : MappingSimplex N W n) : (arrowsOut N).obj (Over.mk x.base) ⟶ W :=
  Sigma.snd x

/-- A simplex of the mapping object from its base and its map. -/
abbrev mk (base : SSet.stdSimplex.obj n.unop ⟶ S)
    (map : (arrowsOut N).obj (Over.mk base) ⟶ W) : MappingSimplex N W n :=
  ⟨base, map⟩

/-- Restriction of a simplex of the mapping object along an operator. -/
def restrict (θ : n ⟶ m) (x : MappingSimplex N W n) : MappingSimplex N W m :=
  mk (SSet.stdSimplex.map θ.unop ≫ x.base) ((arrowsOut N).map
    (Over.homMk (V := Over.mk x.base) (SSet.stdSimplex.map θ.unop) rfl) ≫ x.map)

lemma eq_of_map_eq {x y : MappingSimplex N W n} (h : x.base = y.base)
    (h' : x.map = (arrowsOut N).map
      (Over.homMk (U := Over.mk x.base) (V := Over.mk y.base) (𝟙 _) (by simp [h])) ≫ y.map) :
    x = y := by
  obtain ⟨b, f⟩ := x
  obtain ⟨b', g⟩ := y
  obtain rfl : b = b' := h
  exact congrArg (mk _)
    (h'.trans ((congrArg (· ≫ g) ((arrowsOut N).map_id (Over.mk b))).trans (Category.id_comp g)))

end MappingSimplex

/-- The *mapping object* of `N` and `W` over `S`, read as functors from `S` to spaces. Its fibre
over a vertex `s` is the simplicial set of maps over `S` to `W` from the product of `N` with the
arrows out of `s`, and these arrows are the functor that `s` corepresents. It serves the mapping
prestacks of Arinkin and Gaitsgory, *Singular support of coherent sheaves*, B.1.1: over animated
algebras, the points of `Maps(Z, W)` over an algebra `A` are the maps `Spec A × Z ⟶ W`.

An `n`-simplex over `σ : Δ[n] ⟶ S` is a map over `S` to `W` from the triples `(t, a, z)` of a point
`t` of `Δ[n]`, an arrow `a` out of `σ t` and a point `z` of `N` over the end of `a`, this end being
the image of the triple in `S`. So the mapping object is the exponential of simplicial sets over
`S`, whose simplices are maps out of `Δ[n] ×_S N`, pulled back along the ends of arrows and pushed
forward along their starts. The exponential of left fibrations need not be a left fibration; over a
quasicategory the mapping object is one, and up to equivalence maps into it from a left fibration
are maps out of the product over `S`.

See more: Lurie, Higher Topos Theory, Proposition 3.2.2.12; standard
Convention: `N`, `W` and `S` are arbitrary simplicial sets; for left fibrations over a quasicategory this is the internal mapping object of the classified functors to spaces. It is not the exponential over `S`: the cited construction is applied to the arrows that end under `N`, fibred by their starts. -/
def mappingFibration (N W : Over S) : Over S :=
  Over.mk (Y :=
    { obj := MappingSimplex N W
      map θ := ↾MappingSimplex.restrict θ
      map_id n := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        refine MappingSimplex.eq_of_map_eq ?_ ?_
        · exact (congrArg (· ≫ x.base) (CategoryTheory.Functor.map_id SSet.stdSimplex _)).trans
            (Category.id_comp _)
        · refine congrArg (fun f ↦ (arrowsOut N).map f ≫ x.map) (Over.OverMorphism.ext ?_)
          exact CategoryTheory.Functor.map_id SSet.stdSimplex _
      map_comp {n₁ n₂ n₃} θ θ' := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        have h := CategoryTheory.Functor.map_comp SSet.stdSimplex θ'.unop θ.unop
        refine MappingSimplex.eq_of_map_eq
          ((congrArg (· ≫ x.base) h).trans (Category.assoc _ _ _)) ?_
        let e := Over.homMk
          (U := Over.mk (SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ≫ x.base))
          (V := Over.mk (SSet.stdSimplex.map θ'.unop ≫ SSet.stdSimplex.map θ.unop ≫ x.base))
          (𝟙 _) ((Category.id_comp _).trans
            ((congrArg (· ≫ x.base) h).trans (Category.assoc _ _ _)).symm)
        let a := Over.homMk (U := Over.mk (SSet.stdSimplex.map θ'.unop ≫
            SSet.stdSimplex.map θ.unop ≫ x.base)) (V := Over.mk (SSet.stdSimplex.map θ.unop ≫ x.base))
          (SSet.stdSimplex.map θ'.unop) rfl
        let b := Over.homMk (U := Over.mk (SSet.stdSimplex.map θ.unop ≫ x.base))
          (V := Over.mk x.base) (SSet.stdSimplex.map θ.unop) rfl
        let c := Over.homMk (U := Over.mk (SSet.stdSimplex.map (θ'.unop ≫ θ.unop) ≫ x.base))
          (V := Over.mk x.base) (SSet.stdSimplex.map (θ'.unop ≫ θ.unop)) rfl
        change (arrowsOut N).map c ≫ x.map =
          (arrowsOut N).map e ≫ (arrowsOut N).map a ≫ (arrowsOut N).map b ≫ x.map
        have k : c = e ≫ a ≫ b := Over.OverMorphism.ext (h.trans (Category.id_comp _).symm)
        simp only [k, Functor.map_comp, Category.assoc] })
    { app n := ↾fun x ↦ SSet.yonedaEquiv x.base
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact (SSet.yonedaEquiv_naturality θ.unop x.base).symm }

namespace mappingFibration

variable {N N' W W' T : Over S}

/-- Post-composition with a map `W ⟶ W'` over `S`. -/
def postcomp (N : Over S) (g : W ⟶ W') : mappingFibration N W ⟶ mappingFibration N W' :=
  Over.homMk
    { app n := ↾fun x : MappingSimplex N W n ↦ (⟨x.base, x.map ≫ g⟩ : MappingSimplex N W' n)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact congrArg (MappingSimplex.mk _) (Category.assoc _ _ _) }

/-- The map of triples induced by a map `N' ⟶ N` over `S`. -/
def arrowsOutMap (g : N' ⟶ N) : arrowsOut N' ⟶ arrowsOut N where
  app K := Over.homMk
    (pullback.lift (pullback.fst ((outgoingArrows S).obj K).hom N'.hom)
      (pullback.snd _ _ ≫ g.left) (by rw [Category.assoc, Over.w g]; exact pullback.condition))
    (by
      change pullback.lift _ _ _ ≫ pullback.snd _ _ ≫ N.hom = pullback.snd _ _ ≫ N'.hom
      rw [pullback.lift_snd_assoc, Category.assoc, Over.w g])
  naturality K K' f := by
    ext1
    refine pullback.hom_ext ?_ ?_
    · change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ N.hom =
        (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.fst _ N.hom
      simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc]
    · change (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ N.hom =
        (pullback.lift _ _ _ ≫ pullback.lift _ _ _) ≫ pullback.snd _ N.hom
      simp only [Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]

/-- Pre-composition with a map `N' ⟶ N` over `S`. -/
def precomp (g : N' ⟶ N) (W : Over S) : mappingFibration N W ⟶ mappingFibration N' W :=
  Over.homMk
    { app n := ↾fun x : MappingSimplex N W n ↦
        (⟨x.base, (arrowsOutMap g).app _ ≫ x.map⟩ : MappingSimplex N' W n)
      naturality n m θ := by
        refine ConcreteCategory.hom_ext _ _ fun x ↦ ?_
        exact congrArg (MappingSimplex.mk _)
          ((arrowsOutMap g).naturality_assoc _ _).symm }

/-- The value of a simplex of the mapping object at a simplex of `N` over the same simplex of
`S`: the map out of the triples, at the constant arrows. -/
def evalSimplex {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    W.left.obj n :=
  SSet.yonedaEquiv
    (pullback.lift (𝟙 _) z (by simp [hz]) ≫ constantTriple N x.base ≫ x.map.left)

@[reassoc]
lemma constantTriple_natural {K K' : SSet.{u}} (τ : K' ⟶ K) (σ : K ⟶ S) :
    pullback.lift (pullback.fst (τ ≫ σ) N.hom ≫ τ) (pullback.snd (τ ≫ σ) N.hom)
        (by rw [Category.assoc, pullback.condition]) ≫ constantTriple N σ =
      constantTriple N (τ ≫ σ) ≫
        ((arrowsOut N).map (Over.homMk (U := Over.mk (τ ≫ σ)) (V := Over.mk σ) τ rfl)).left := by
  rw [arrowsOut_map_left]
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
    simp only [constantTriple, triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc]

lemma evalSimplex_restrict {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : MappingSimplex N W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    evalSimplex (x.restrict θ) (SSet.stdSimplex.map θ.unop ≫ z)
        (by rw [Category.assoc, hz]; rfl) = W.left.map θ (evalSimplex x z hz) := by
  refine Eq.trans (congrArg SSet.yonedaEquiv ?_)
    (SSet.yonedaEquiv_naturality θ.unop _).symm
  dsimp only [MappingSimplex.restrict, MappingSimplex.mk, MappingSimplex.base, MappingSimplex.map,
    Over.comp_left]
  rw [← Category.assoc (constantTriple N _), ← constantTriple_natural]
  simp only [← Category.assoc]
  refine congrArg (fun f ↦ (f ≫ constantTriple N x.base) ≫ x.map.left) ?_
  refine pullback.hom_ext ?_ ?_
  all_goals
    repeat' first
      | rfl
      | erw [pullback.lift_fst]
      | erw [pullback.lift_snd]
      | erw [pullback.lift_fst_assoc]
      | erw [pullback.lift_snd_assoc]
      | simp only [Category.assoc, ]

lemma evalSimplex_hom {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N.left) (hz : z ≫ N.hom = x.base) :
    W.hom.app n (evalSimplex x z hz) = N.hom.app n (SSet.yonedaEquiv z) := by
  rw [evalSimplex, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  refine congrArg SSet.yonedaEquiv ?_
  simp only [Category.assoc, Over.w x.map]
  erw [pullback.lift_snd_assoc, pullback.lift_snd_assoc]
  rfl

/-- The simplex of the mapping object in a simplex of its product with `N` over `S`. -/
abbrev pairLeft {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) : MappingSimplex N W n :=
  (pullback.fst (mappingFibration N W).hom N.hom).app n p

/-- The simplex of `N` in a simplex of its product with the mapping object, as a map. -/
abbrev pairRight {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) :
    SSet.stdSimplex.obj n.unop ⟶ N.left :=
  SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom N.hom).app n p)

lemma pairRight_hom {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) :
    pairRight p ≫ N.hom = (pairLeft p).base :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (pullback.condition (f := (mappingFibration N W).hom)
        (g := N.hom)) n) p).symm)

lemma evalSimplex_congr {n : SimplexCategoryᵒᵖ} {x y : MappingSimplex N W n}
    {z z' : SSet.stdSimplex.obj n.unop ⟶ N.left} (hx : x = y) (hz : z = z')
    {h : z ≫ N.hom = x.base} {h' : z' ≫ N.hom = y.base} :
    evalSimplex x z h = evalSimplex y z' h' := by
  subst hx hz; rfl

lemma pairLeft_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) :
    pairLeft ((pullback (mappingFibration N W).hom N.hom).map θ p) = (pairLeft p).restrict θ :=
  NatTrans.naturality_apply (pullback.fst (mappingFibration N W).hom N.hom) θ p

lemma pairRight_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) :
    pairRight ((pullback (mappingFibration N W).hom N.hom).map θ p) =
      SSet.stdSimplex.map θ.unop ≫ pairRight p := by
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact NatTrans.naturality_apply (pullback.snd _ N.hom) θ p

lemma evalSimplex_map {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : (pullback (mappingFibration N W).hom N.hom).obj n) :
    evalSimplex (pairLeft ((pullback (mappingFibration N W).hom N.hom).map θ p))
        (pairRight ((pullback (mappingFibration N W).hom N.hom).map θ p)) (pairRight_hom _) =
      W.left.map θ (evalSimplex (pairLeft p) (pairRight p) (pairRight_hom p)) :=
  (evalSimplex_congr (pairLeft_map θ p) (pairRight_map θ p)).trans
    (evalSimplex_restrict θ (pairLeft p) (pairRight p) (pairRight_hom p))

/-- The underlying map of the evaluation. -/
def evalMap (N W : Over S) : pullback (mappingFibration N W).hom N.hom ⟶ W.left where
  app n := ↾fun p ↦ evalSimplex (pairLeft p) (pairRight p) (pairRight_hom p)
  naturality _ _ θ := by
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    simp only [ConcreteCategory.comp_apply]
    exact evalSimplex_map θ p

lemma evalMap_hom (N W : Over S) :
    evalMap N W ≫ W.hom = pullback.snd (mappingFibration N W).hom N.hom ≫ N.hom := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun p ↦ ?_)
  refine (evalSimplex_hom _ _ (pairRight_hom p)).trans ?_
  rw [Equiv.apply_symm_apply]
  rfl

/-- The evaluation `mappingFibration N W ×_S N ⟶ W`. -/
def eval (N W : Over S) :
    Over.mk (pullback.snd (mappingFibration N W).hom N.hom ≫ N.hom) ⟶ W :=
  Over.homMk (evalMap N W) (evalMap_hom N W)

/-- The map `T ×_S N ⟶ W` of a map from `T` to the mapping object: composition with evaluation. -/
def uncurry (f : T ⟶ mappingFibration N W) :
    Over.mk (pullback.snd T.hom N.hom ≫ N.hom) ⟶ W :=
  Over.homMk (U := Over.mk (pullback.snd T.hom N.hom ≫ N.hom))
    (V := Over.mk (pullback.snd (mappingFibration N W).hom N.hom ≫ N.hom))
    (pullback.lift (pullback.fst T.hom N.hom ≫ f.left) (pullback.snd T.hom N.hom)
      (by rw [Category.assoc, Over.w f, pullback.condition]))
    (pullback.lift_snd_assoc _ _ _ _) ≫ eval N W

section UncurryMap

/-- The simplex of the product of the mapping object with `N` over `S` that a simplex of the
mapping object and a simplex of `N` over the same simplex of `S` form. -/
def pair {n : SimplexCategoryᵒᵖ} (x : (mappingFibration N W).left.obj n) (z : N.left.obj n)
    (h : (mappingFibration N W).hom.app n x = N.hom.app n z) :
    (pullback (mappingFibration N W).hom N.hom).obj n :=
  SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm x) (SSet.yonedaEquiv.symm z)
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
        Equiv.apply_symm_apply, h])))

lemma pair_natural {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (x : (mappingFibration N W).left.obj n) (z : N.left.obj n)
    (h : (mappingFibration N W).hom.app n x = N.hom.app n z)
    (h' : (mappingFibration N W).hom.app m ((mappingFibration N W).left.map θ x) =
      N.hom.app m (N.left.map θ z)) :
    (pullback (mappingFibration N W).hom N.hom).map θ (pair x z h) =
      pair ((mappingFibration N W).left.map θ x) (N.left.map θ z) h' := by
  refine (SSet.yonedaEquiv_naturality θ.unop _).trans (congrArg SSet.yonedaEquiv ?_)
  refine pullback.hom_ext ?_ ?_ <;>
    rw [Category.assoc] <;>
    simp only [pullback.lift_fst, pullback.lift_snd] <;>
    apply SSet.yonedaEquiv.injective <;>
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply, Equiv.apply_symm_apply] <;>
    rfl

lemma pair_congr {n : SimplexCategoryᵒᵖ} {x x' : (mappingFibration N W).left.obj n}
    {z z' : N.left.obj n} (hx : x = x') (hz : z = z')
    {h : (mappingFibration N W).hom.app n x = N.hom.app n z}
    {h' : (mappingFibration N W).hom.app n x' = N.hom.app n z'} : pair x z h = pair x' z' h' := by
  subst hx hz; rfl

lemma overSHom_hom {m : SimplexCategoryᵒᵖ} (σ : (SSet.overSHom T (mappingFibration N W)).obj m)
    {n : SimplexCategoryᵒᵖ} (f : m ⟶ n) (t : T.left.obj n) :
    (mappingFibration N W).hom.app n (σ.1.app n f t) = T.hom.app n t :=
  ConcreteCategory.congr_hom (σ.2 n f) t

lemma pullback_app_eq {n : SimplexCategoryᵒᵖ} (p : (pullback T.hom N.hom).obj n) :
    T.hom.app n ((pullback.fst T.hom N.hom).app n p) =
      N.hom.app n ((pullback.snd T.hom N.hom).app n p) :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (pullback.condition (f := T.hom) (g := N.hom)) n) p

lemma pair_snd {n : SimplexCategoryᵒᵖ} (x : (mappingFibration N W).left.obj n)
    (z : N.left.obj n) (h : (mappingFibration N W).hom.app n x = N.hom.app n z) :
    (pullback.snd (mappingFibration N W).hom N.hom).app n (pair x z h) = z := by
  rw [pair, ← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- The value at a simplex of `T ×_S N` of the composite of a simplex of the space of maps from
`T` to the mapping object with evaluation. -/
def uncurryValue {m : SimplexCategoryᵒᵖ} (σ : (SSet.overSHom T (mappingFibration N W)).obj m)
    {n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (p : (pullback T.hom N.hom).obj n) : W.left.obj n :=
  (evalMap N W).app n (pair (σ.1.app n f ((pullback.fst T.hom N.hom).app n p))
    ((pullback.snd T.hom N.hom).app n p)
    ((overSHom_hom σ f _).trans (pullback_app_eq p)))

lemma uncurryValue_natural {m : SimplexCategoryᵒᵖ}
    (σ : (SSet.overSHom T (mappingFibration N W)).obj m) {n n' : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (φ : n ⟶ n') (p : (pullback T.hom N.hom).obj n) :
    uncurryValue σ (f ≫ φ) ((pullback T.hom N.hom).map φ p) =
      W.left.map φ (uncurryValue σ f p) := by
  have hx : σ.1.app n' (f ≫ φ) ((pullback.fst T.hom N.hom).app n'
      ((pullback T.hom N.hom).map φ p)) =
      (mappingFibration N W).left.map φ
        (σ.1.app n f ((pullback.fst T.hom N.hom).app n p)) :=
    (congrArg (σ.1.app n' (f ≫ φ))
      (NatTrans.naturality_apply (pullback.fst T.hom N.hom) φ p)).trans
      (ConcreteCategory.congr_hom (σ.1.naturality φ f) ((pullback.fst T.hom N.hom).app n p))
  have hz := NatTrans.naturality_apply (pullback.snd T.hom N.hom) φ p
  rw [uncurryValue, uncurryValue, ← NatTrans.naturality_apply (evalMap N W) φ]
  exact congrArg ((evalMap N W).app n')
    ((pair_congr hx hz).trans (pair_natural φ _ _ _ (by
      rw [← hx, ← hz]
      exact (overSHom_hom σ (f ≫ φ) _).trans (pullback_app_eq _))).symm)

lemma uncurryValue_hom {m : SimplexCategoryᵒᵖ}
    (σ : (SSet.overSHom T (mappingFibration N W)).obj m) {n : SimplexCategoryᵒᵖ}
    (f : m ⟶ n) (p : (pullback T.hom N.hom).obj n) :
    W.hom.app n (uncurryValue σ f p) =
      N.hom.app n ((pullback.snd T.hom N.hom).app n p) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (evalMap_hom N W) n) _).trans
    (congrArg (N.hom.app n) (pair_snd _ _ _))

/-- Currying for the mapping object: composition with evaluation, as a map from the space of maps
over `S` from `T` to the mapping object to the space of maps over `S` from `T ×_S N` to `W`. It is
strictly natural in `T`, `N` and `W`, and for left fibrations over a quasicategory it is an
equivalence. On maps it is restriction to the constant arrows, followed by currying for the
exponential of simplicial sets over `S`.

See more: Lurie, Higher Topos Theory, Proposition 3.2.2.12; standard
Convention: the map is defined for all simplicial sets over `S`; that it is an equivalence is no part of the definition. -/
def uncurryMap (T N W : Over S) :
    SSet.overSHom T (mappingFibration N W) ⟶
      SSet.overSHom (Over.mk (pullback.snd T.hom N.hom ≫ N.hom)) W where
  app _ := ↾fun σ ↦
    ⟨{ app := fun _ f ↦ ↾fun p ↦ uncurryValue σ f p
       naturality := fun φ f ↦ ConcreteCategory.hom_ext _ _ fun p ↦
        uncurryValue_natural σ f φ p },
      fun _ f ↦ ConcreteCategory.hom_ext _ _ fun p ↦ uncurryValue_hom σ f p⟩
  naturality _ _ _ := rfl

end UncurryMap

section Comap

variable {S' : SSet.{u}} (s : S' ⟶ S) {N₁ : Over S'}

lemma map_evalAt {X Y : SSet.{u}} (f : X ⟶ Y) (i : (Δ[1] : SSet.{u}) _⦋0⦌) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ SSet.evalAt Y i = SSet.evalAt X i ≫ f := by
  have h := ((ihom.ev (Δ[1] : SSet.{u}))).naturality f
  dsimp at h
  rw [SSet.evalAt, SSet.evalAt, Category.assoc, ← h, lift_whiskerLeft_assoc, comp_lift_assoc,
    SSet.comp_const, Category.comp_id, Category.id_comp]

/-- The source of arrows is natural. -/
lemma map_arrowSource {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowSource Y = arrowSource X ≫ f :=
  map_evalAt f _

/-- The end of arrows is natural. -/
lemma map_arrowTarget {X Y : SSet.{u}} (f : X ⟶ Y) :
    (ihom (Δ[1] : SSet.{u})).map f ≫ arrowTarget Y = arrowTarget X ≫ f :=
  map_evalAt f _

/-- The map of triples along a square over a map of bases, over a simplex of the new base. -/
def triplesAlong (g : (Over.map s).obj N₁ ⟶ N) {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S)
    (h : σ ≫ s = τ) :
    pullback (pullback.snd σ (arrowSource S') ≫ arrowTarget S') N₁.hom ⟶
      pullback (pullback.snd τ (arrowSource S) ≫ arrowTarget S) N.hom :=
  pullback.lift
    (pullback.fst _ _ ≫ pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ (ihom (Δ[1] : SSet.{u})).map s)
      (by rw [Category.assoc, map_arrowSource, ← pullback.condition_assoc, h]))
    (pullback.snd _ _ ≫ g.left)
    (by
      simp only [Category.assoc, pullback.lift_snd_assoc, map_arrowTarget]
      erw [Over.w g]
      exact pullback.condition_assoc _)

lemma triplesAlong_hom (g : (Over.map s).obj N₁ ⟶ N) {K : SSet.{u}} (σ : K ⟶ S') (τ : K ⟶ S)
    (h : σ ≫ s = τ) :
    triplesAlong s g σ τ h ≫ pullback.snd _ _ ≫ N.hom = (pullback.snd _ _ ≫ N₁.hom) ≫ s := by
  simp only [triplesAlong, pullback.lift_snd_assoc, Category.assoc]
  erw [Over.w g]
  rfl

lemma triplesAlong_natural (g : (Over.map s).obj N₁ ⟶ N) {K K' : SSet.{u}} (t : K' ⟶ K)
    (σ : K ⟶ S') (τ : K ⟶ S) (h : σ ≫ s = τ) :
    triplesMap N₁ t σ ≫ triplesAlong s g σ τ h =
      triplesAlong s g (t ≫ σ) (t ≫ τ) (by rw [Category.assoc, h]) ≫ triplesMap N t τ := by
  refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
    simp only [triplesAlong, triplesMap, Category.assoc, pullback.lift_fst, pullback.lift_snd,
      pullback.lift_fst_assoc, pullback.lift_snd_assoc]

/-- Restriction of a simplex of the mapping object along a square over a map of bases. -/
def comapSimplex (g : (Over.map s).obj N₁ ⟶ N) {n : SimplexCategoryᵒᵖ}
    (σ : SSet.stdSimplex.obj n.unop ⟶ S') (x : MappingSimplex N W n) (h : σ ≫ s = x.base) :
    MappingSimplex N₁ ((Over.pullback s).obj W) n :=
  MappingSimplex.mk σ <| Over.homMk
    (pullback.lift (triplesAlong s g σ x.base h ≫ x.map.left) (pullback.snd _ _ ≫ N₁.hom)
      (by rw [Category.assoc, Over.w x.map]; exact triplesAlong_hom s g σ x.base h))
    (pullback.lift_snd _ _ _)

lemma comapSimplex_restrict (g : (Over.map s).obj N₁ ⟶ N) {n m : SimplexCategoryᵒᵖ}
    (θ : n ⟶ m) (σ : SSet.stdSimplex.obj n.unop ⟶ S') (x : MappingSimplex N W n)
    (h : σ ≫ s = x.base) :
    comapSimplex s g (SSet.stdSimplex.map θ.unop ≫ σ) (x.restrict θ)
        (by rw [Category.assoc, h]; rfl) = (comapSimplex s g σ x h).restrict θ := by
  refine congrArg (MappingSimplex.mk _) (Over.OverMorphism.ext (pullback.hom_ext ?_ ?_))
  · refine (pullback.lift_fst _ _ _).trans ?_
    change _ = (triplesMap N₁ (SSet.stdSimplex.map θ.unop) σ ≫ pullback.lift _ _ _) ≫
      pullback.fst _ _
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_fst _ _ _)).symm
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine Eq.trans ?_ (congrArg (· ≫ x.map.left)
      (triplesAlong_natural s g (SSet.stdSimplex.map θ.unop) σ x.base h)).symm
    exact (Category.assoc _ _ _).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    change _ = (triplesMap N₁ (SSet.stdSimplex.map θ.unop) σ ≫ pullback.lift _ _ _) ≫
      pullback.snd _ _
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    refine Eq.trans ?_ (congrArg _ (pullback.lift_snd _ _ _)).symm
    exact (pullback.lift_snd_assoc _ _ _ _).symm

lemma pairBase_comp {n : SimplexCategoryᵒᵖ}
    (p : (pullback (mappingFibration N W).hom s).obj n) :
    SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p) ≫ s =
      MappingSimplex.base (N := N) (W := W)
        ((pullback.fst (mappingFibration N W).hom s).app n p) :=
  SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := (mappingFibration N W).hom) (g := s)) n) p).symm)

lemma comapSimplex_congr (g : (Over.map s).obj N₁ ⟶ N) {n : SimplexCategoryᵒᵖ}
    {σ σ' : SSet.stdSimplex.obj n.unop ⟶ S'} {x y : MappingSimplex N W n}
    (hσ : σ = σ') (hx : x = y) {h : σ ≫ s = x.base} {h' : σ' ≫ s = y.base} :
    comapSimplex s g σ x h = comapSimplex s g σ' y h' := by
  subst hσ hx; rfl

lemma comapSimplex_map (g : (Over.map s).obj N₁ ⟶ N) {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (p : (pullback (mappingFibration N W).hom s).obj n) :
    comapSimplex s g _ _ (pairBase_comp s ((pullback (mappingFibration N W).hom s).map θ p)) =
      (comapSimplex s g _ _ (pairBase_comp s p)).restrict θ := by
  have hx : (pullback.fst (mappingFibration N W).hom s).app m
      ((pullback (mappingFibration N W).hom s).map θ p) =
      MappingSimplex.restrict θ ((pullback.fst (mappingFibration N W).hom s).app n p) :=
    NatTrans.naturality_apply (pullback.fst (mappingFibration N W).hom s) θ p
  refine (comapSimplex_congr s g
    (σ' := SSet.stdSimplex.map θ.unop ≫
      SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p)) ?_ hx).trans
    (comapSimplex_restrict s g θ
      (SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom s).app n p))
      ((pullback.fst (mappingFibration N W).hom s).app n p) (pairBase_comp s p))
  refine SSet.yonedaEquiv.injective ((Equiv.apply_symm_apply _ _).trans ?_)
  rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
  exact NatTrans.naturality_apply (pullback.snd _ s) θ p

/-- Restriction along a map of bases `s : S' ⟶ S` and a square from `N₁` over `S'` to `N` over
`S`: the pullback to `S'` of the mapping object of `N` and `W` maps to that of `N₁` and the
pullback of `W`. -/
def comap (g : (Over.map s).obj N₁ ⟶ N) (W : Over S) :
    (Over.pullback s).obj (mappingFibration N W) ⟶
      mappingFibration N₁ ((Over.pullback s).obj W) :=
  Over.homMk
    { app _ := ↾fun p ↦ comapSimplex s g _ _ (pairBase_comp s p)
      naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun p ↦ comapSimplex_map s g θ p }
    (NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦
      Equiv.apply_symm_apply _ _))

end Comap

end mappingFibration

end InfinityCat
