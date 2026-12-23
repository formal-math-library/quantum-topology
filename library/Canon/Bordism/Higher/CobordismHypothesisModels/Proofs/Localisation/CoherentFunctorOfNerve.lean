import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentDiagrams
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.Localisation.SimplicialCategory
import Canon.Lemmas.CobordismGeneral.Localisation.DiagramFunctor
import Mathlib.AlgebraicTopology.SimplicialNerve

/-!
# Coherent functors from maps into a coherent nerve

A map from the nerve of a category `P` to the coherent nerve of the simplicial category of
diagrams of simplicial sets gives a coherent functor on `P`: a chain of arrows goes to a functor
on the simplicial thickening of a finite linear order, whose simplices of maps are the chains of
paths.  In families, a map `N J × X ⟶ N_hc` gives a map from `X` to the coherent `J`-diagrams.

## Main definitions

* `CobordismGeneral.CoherentLimits.CoherentFunctor.ofNerve`: the coherent functor of a map of
  nerves.
* `CobordismGeneral.CoherentLimits.toCoherentDiagrams`: the map to coherent diagrams, in families.

## Main results

* `CobordismGeneral.CoherentLimits.CoherentFunctor.restrict_ofNerve`: compatibility with
  restriction.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory

universe u

open CobordismGeneral.Models

namespace CobordismGeneral.CoherentLimits

/-! ### Chains of paths in the simplicial thickening -/

variable {m m' k : ℕ} {i j l : Fin (m + 1)}

/-- A path, as a path of the simplicial thickening. -/
def Paths.toThickening (p : Paths i j) :
    SimplicialThickening.Path (ULift.up.{u} i) (ULift.up.{u} j) where
  I := ULift.down ⁻¹' p.1
  left := p.2.1
  right := p.2.2.1
  left_le _ h := (p.2.2.2 h).1
  le_right _ h := (p.2.2.2 h).2

/-- A chain of paths, as a simplex of the maps of the simplicial thickening. -/
def thickeningChain (p : Fin (k + 1) →o Paths i j) :
    ComposableArrows
      ((⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (m + 1)))) ⟶ ⟨⟨j⟩⟩) k where
  obj t := (p t).toThickening
  map h := ⟨⟨⟨fun _ hx ↦ p.monotone (leOfHom h) hx⟩⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Chains of paths of the thickening with equal underlying sets are equal. -/
theorem thickeningChain_ext {a b : SimplicialThickening (ULift.{u} (Fin (m + 1)))}
    {F G : ComposableArrows (a ⟶ b) k} (h : ∀ t, (F.obj t).I = (G.obj t).I) : F = G :=
  CategoryTheory.Functor.ext (fun t ↦ SimplicialThickening.Path.ext (h t))
    fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)

/-- The constant chain at the path without steps is the identity of the thickening. -/
theorem thickeningChain_refl :
    thickeningChain (k := k) (constChain (Paths.refl i)) =
      (Functor.const _).obj (𝟙 (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (m + 1))))) := by
  refine thickeningChain_ext fun t ↦ ?_
  ext x
  exact ⟨fun h ↦ ULift.ext _ _ h, fun h ↦ congrArg ULift.down h⟩

/-- Composition of chains of paths is composition in the thickening. -/
theorem thickeningChain_comp (p : Fin (k + 1) →o Paths i j) (p' : Fin (k + 1) →o Paths j l) :
    thickeningChain (compChain p p') =
      (thickeningChain p).prod' (thickeningChain p') ⋙
        SimplicialThickening.compFunctor (J := ULift.{u} (Fin (m + 1))) ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨l⟩⟩ :=
  thickeningChain_ext fun _ ↦ rfl

/-- The image of a chain of paths is its image in the thickening. -/
theorem thickeningChain_map (θ : Fin (m' + 1) →o Fin (m + 1)) {i j : Fin (m' + 1)}
    (p : Fin (k + 1) →o Paths i j) :
    thickeningChain (mapChain θ p) =
      thickeningChain p ⋙ SimplicialThickening.functorMap θ.uliftMap ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ := by
  refine thickeningChain_ext fun t ↦ ?_
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact ⟨⟨y⟩, hy, ULift.ext _ _ hxy⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.down, hy, rfl⟩

/-! ### Coherent functors of compatible families of simplices -/

variable {I : Type} [SmallCategory I] {q : SimplexCategoryᵒᵖ}

/-- The functors on the simplicial thickening of `[m]` with values in diagrams. -/
abbrev DiagramSimplex (I : Type) [SmallCategory I] (m : ℕ) : Type (u + 1) :=
  EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (m + 1)))) (SpaceDiagram I)

/-- Simplices of maps along equalities of the source and of the target. -/
def castHom {X Y X' Y' : SpaceDiagram I} (hX : X = X') (hY : Y = Y')
    (φ : (SimplicialCategory.sHom X Y).obj q) : (SimplicialCategory.sHom X' Y').obj q :=
  cast (by rw [hX, hY]) φ

/-- Transport commutes with simplicial operators. -/
theorem castHom_map {X Y X' Y' : SpaceDiagram I} (hX : X = X') (hY : Y = Y')
    {q' : SimplexCategoryᵒᵖ} (θ : q ⟶ q') (φ : (SimplicialCategory.sHom X Y).obj q) :
    castHom hX hY ((SimplicialCategory.sHom X Y).map θ φ) =
      (SimplicialCategory.sHom X' Y').map θ (castHom hX hY φ) := by
  subst hX hY
  rfl

/-- Transport of the identity. -/
theorem castHom_id {X X' : SpaceDiagram I} (hX : X = X') :
    castHom hX hX ((eId SSet.{u} X).app q PUnit.unit) = (eId SSet.{u} X').app q PUnit.unit := by
  subst hX
  rfl

/-- Transport of a composite. -/
theorem castHom_comp {X Y Z X' Y' Z' : SpaceDiagram I} (hX : X = X') (hY : Y = Y') (hZ : Z = Z')
    (φ : (SimplicialCategory.sHom X Y).obj q) (ψ : (SimplicialCategory.sHom Y Z).obj q) :
    castHom hX hZ ((SimplicialCategory.sHomComp X Y Z).app q (φ, ψ)) =
      (SimplicialCategory.sHomComp X' Y' Z').app q (castHom hX hY φ, castHom hY hZ ψ) := by
  subst hX hY hZ
  rfl

/-- The simplex of maps between given objects through which a chain of paths acts. -/
def DiagramSimplex.hom (S : DiagramSimplex I m) {X Y : SpaceDiagram I} (hX : S.obj ⟨⟨i⟩⟩ = X)
    (hY : S.obj ⟨⟨j⟩⟩ = Y) (p : Fin (q.unop.len + 1) →o Paths i j) :
    (SimplicialCategory.sHom X Y).obj q :=
  castHom hX hY ((S.map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩).app q (thickeningChain p))

/-- Equal functors act by equal simplices. -/
theorem DiagramSimplex.hom_congr {S S' : DiagramSimplex I m} (h : S = S') {X Y : SpaceDiagram I}
    (hX : S.obj ⟨⟨i⟩⟩ = X) (hY : S.obj ⟨⟨j⟩⟩ = Y) (p : Fin (q.unop.len + 1) →o Paths i j) :
    S.hom hX hY p = S'.hom (h ▸ hX) (h ▸ hY) p := by
  subst h
  rfl

variable {P : Type} [SmallCategory P]

/-- The coherent functor of a family of simplices of the coherent nerve indexed by the chains of
arrows, compatible with monotone maps, with given vertices. -/
def CoherentFunctor.ofSimplices (o : P → SpaceDiagram I)
    (S : ∀ m, ComposableArrows P m → DiagramSimplex I m)
    (ho : ∀ m c i, (S m c).obj ⟨⟨i⟩⟩ = o (c.obj i))
    (hS : ∀ m' m (θ : Fin (m' + 1) →o Fin (m + 1)) c,
      S m' (θ.monotone.functor ⋙ c) =
        (SimplicialThickening.functor θ.uliftMap).comp SSet.{u} (S m c)) :
    CoherentFunctor P I where
  obj x := (o x).diagram
  act {m} c i j d :=
    { app := fun q ↦ ↾fun (x : (Fin (q.unop.len + 1) →o Paths i j) ×
          ((o (c.obj i)).diagram.obj d).obj q) ↦
        evalSimplex ((S m c).hom (ho m c i) (ho m c j) x.1) d x.2
      naturality := fun q q' θ ↦ by
        ext ⟨(p : Fin (q.unop.len + 1) →o Paths i j), a⟩
        refine Eq.trans ?_ (evalSimplex_map _ d θ a)
        refine congrArg (fun φ ↦ evalSimplex φ d _) ?_
        exact (congrArg (castHom _ _)
          (NatTrans.naturality_apply ((S m c).map ⟨⟨i⟩⟩ ⟨⟨j⟩⟩) θ (thickeningChain p))).trans
            (castHom_map _ _ θ _) }
  act_natural {m} c i j {d d'} f := by
    refine SSet.hom_ext fun q ↦ ?_
    ext ⟨(p : Fin (q.unop.len + 1) →o Paths i j), a⟩
    exact evalSimplex_natural _ f a
  act_refl {m} c i d q a := by
    refine Eq.trans (congrArg (fun φ ↦ evalSimplex φ d a) ?_) (evalSimplex_id d a)
    refine Eq.trans (congrArg (castHom _ _) ?_) (castHom_id (ho m c i))
    rw [thickeningChain_refl]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app ((S m c).map_id ⟨⟨i⟩⟩) q) PUnit.unit
  act_comp {m} c i j l d q p p' a := by
    refine Eq.trans ?_ (congrArg (fun φ ↦ evalSimplex φ d a) (?_ :
      (SimplicialCategory.sHomComp _ _ _).app q
        ((S m c).hom (ho m c i) (ho m c j) p, (S m c).hom (ho m c j) (ho m c l) p') =
      (S m c).hom (ho m c i) (ho m c l) (compChain p p')))
    · exact (evalSimplex_comp _ _ d a).symm
    · refine (castHom_comp (ho m c i) (ho m c j) (ho m c l) _ _).symm.trans (congrArg _ ?_)
      rw [thickeningChain_comp]
      have h := NatTrans.congr_app ((S m c).map_comp ⟨⟨i⟩⟩ ⟨⟨j⟩⟩ ⟨⟨l⟩⟩) q
      have h' := fun (x : (SimplicialCategory.sHom
            (⟨⟨i⟩⟩ : SimplicialThickening (ULift.{u} (Fin (m + 1)))) ⟨⟨j⟩⟩).obj q ×
          (SimplicialCategory.sHom
            (⟨⟨j⟩⟩ : SimplicialThickening (ULift.{u} (Fin (m + 1)))) ⟨⟨l⟩⟩).obj q) ↦
        ConcreteCategory.congr_hom h x
      exact (h' (thickeningChain p, thickeningChain p')).symm
  act_map {m' m} θ c i j d q p a := by
    refine congrArg (fun φ ↦ evalSimplex φ d a) ?_
    refine (DiagramSimplex.hom_congr (hS m' m θ c) _ _ p).trans ?_
    refine congrArg (castHom _ _) ?_
    rw [thickeningChain_map]
    rfl

namespace CoherentFunctor

variable {o o' : P → SpaceDiagram I} {S S' : ∀ m, ComposableArrows P m → DiagramSimplex I m}
  {ho : ∀ m c i, (S m c).obj ⟨⟨i⟩⟩ = o (c.obj i)}
  {ho' : ∀ m c i, (S' m c).obj ⟨⟨i⟩⟩ = o' (c.obj i)}
  {hS : ∀ m' m (θ : Fin (m' + 1) →o Fin (m + 1)) c,
    S m' (θ.monotone.functor ⋙ c) = (SimplicialThickening.functor θ.uliftMap).comp SSet.{u} (S m c)}
  {hS' : ∀ m' m (θ : Fin (m' + 1) →o Fin (m + 1)) c,
    S' m' (θ.monotone.functor ⋙ c) =
      (SimplicialThickening.functor θ.uliftMap).comp SSet.{u} (S' m c)}

/-- Equal families give equal coherent functors. -/
theorem ofSimplices_congr (h : o = o') (h' : S = S') :
    ofSimplices o S ho hS = ofSimplices o' S' ho' hS' := by
  subst h h'
  rfl

/-- Restriction of the coherent functor of a family. -/
theorem restrict_ofSimplices {Q : Type} [SmallCategory Q] (g : Q ⥤ P) :
    (ofSimplices o S ho hS).restrict g =
      ofSimplices (fun x ↦ o (g.obj x)) (fun m c ↦ S m (c ⋙ g))
        (fun m c i ↦ ho m (c ⋙ g) i) (fun m' m θ c ↦ hS m' m θ (c ⋙ g)) :=
  rfl

end CoherentFunctor

/-! ### Maps of nerves -/

open CobordismGeneral.Localisation (bigNerve bigNerveMap)

/-- The simplex of a chain of arrows under a map of nerves. -/
def chainSimplex (f : bigNerve.{u} P ⟶ SimplicialNerve (SpaceDiagram I)) (m : ℕ)
    (c : ComposableArrows P m) : DiagramSimplex I m :=
  f.app (op ⦋m⦌) (c ⋙ AsSmall.up)

/-- The diagram of an object under a map of nerves. -/
def vertexDiagram (f : bigNerve.{u} P ⟶ SimplicialNerve (SpaceDiagram I)) (x : P) :
    SpaceDiagram I :=
  (chainSimplex f 0 (ComposableArrows.mk₀ x)).obj ⟨⟨0⟩⟩

variable (f : bigNerve.{u} P ⟶ SimplicialNerve (SpaceDiagram I))

/-- Simplices of chains are compatible with monotone maps. -/
theorem chainSimplex_comp (m' m : ℕ) (θ : Fin (m' + 1) →o Fin (m + 1))
    (c : ComposableArrows P m) :
    chainSimplex f m' (θ.monotone.functor ⋙ c) =
      (SimplicialThickening.functor θ.uliftMap).comp SSet.{u} (chainSimplex f m c) :=
  NatTrans.naturality_apply f (SimplexCategory.mkHom θ).op
    (c ⋙ AsSmall.up)

/-- The objects of the simplex of a chain are the diagrams of its vertices. -/
theorem chainSimplex_obj (m : ℕ) (c : ComposableArrows P m) (i : Fin (m + 1)) :
    (chainSimplex f m c).obj ⟨⟨i⟩⟩ = vertexDiagram f (c.obj i) := by
  have h := congrArg (fun T : DiagramSimplex I 0 ↦ T.obj ⟨⟨0⟩⟩)
    (chainSimplex_comp f 0 m ⟨fun _ ↦ i, fun _ _ _ ↦ le_rfl⟩ c)
  refine Eq.trans h.symm (congrArg (fun c' ↦ (chainSimplex f 0 c').obj ⟨⟨0⟩⟩) ?_)
  exact ComposableArrows.ext₀ rfl

/-- The coherent functor of a map of nerves. -/
def CoherentFunctor.ofNerve : CoherentFunctor P I :=
  .ofSimplices (vertexDiagram f) (chainSimplex f) (chainSimplex_obj f) (chainSimplex_comp f)

/-- Restriction of the coherent functor of a map of nerves. -/
theorem CoherentFunctor.restrict_ofNerve {Q : Type} [SmallCategory Q] (g : Q ⥤ P) :
    (CoherentFunctor.ofNerve f).restrict g = CoherentFunctor.ofNerve (bigNerveMap g ≫ f) := by
  refine restrict_ofSimplices g |>.trans (ofSimplices_congr (funext fun x ↦ ?_) rfl)
  refine congrArg (fun c : (bigNerve.{u} P) _⦋0⦌ ↦
    (f.app (op ⦋0⦌) c : DiagramSimplex I 0).obj ⟨⟨0⟩⟩) ?_
  exact ComposableArrows.ext₀ rfl

/-! ### Families -/

variable {J : Type} [SmallCategory J] {X : SSet.{u + 1}} {Δ Δ' : SimplexCategoryᵒᵖ}

/-- The map of finite linear orders of a chain of arrows in `J × [m]`. -/
def chainVertices {e : SimplexCategoryᵒᵖ}
    (c : (bigNerve.{u} (J × Fin (Δ.unop.len + 1))).obj e) : e.unop ⟶ Δ.unop :=
  SimplexCategory.mkHom (n := e.unop.len) (m := Δ.unop.len)
    ⟨fun i ↦ (ULift.down (c.obj i)).2, fun _ _ h ↦ leOfHom (ULift.down (c.map (homOfLE h))).2⟩

/-- The map of nerves of a simplex of `X`: a chain in `J × [m]` goes to its chain in `J` with
the image of the simplex along its chain in `[m]`. -/
def simplexPairing (J : Type) [SmallCategory J] (x : X.obj Δ) :
    bigNerve.{u} (J × Fin (Δ.unop.len + 1)) ⟶ bigNerve.{u} J ⊗ X where
  app e := ↾fun c ↦ ((c ⋙ AsSmall.down ⋙ CategoryTheory.Prod.fst _ _ ⋙ AsSmall.up, X.map
    (chainVertices c).op x) :
      (bigNerve.{u} J).obj e × X.obj e)
  naturality e e' θ := by
    ext c
    refine Prod.ext rfl ?_
    refine Eq.trans ?_ (Functor.map_comp_apply X _ θ x)
    rfl

/-- The map of nerves of the image of a simplex. -/
theorem simplexPairing_map (θ : Δ ⟶ Δ') (x : X.obj Δ) :
    simplexPairing J (X.map θ x) = bigNerveMap (prodOp J θ.unop) ≫ simplexPairing J x := by
  refine SSet.hom_ext fun e ↦ ?_
  ext c
  refine Prod.ext rfl ?_
  refine (Functor.map_comp_apply X θ _ x).symm.trans ?_
  rfl

/-- The map to coherent `J`-diagrams of a family parametrised by `X` over the nerve of `J`. -/
noncomputable def toCoherentDiagrams (h : bigNerve.{u} J ⊗ X ⟶ SimplicialNerve (SpaceDiagram I)) :
    X ⟶ coherentDiagrams J I where
  app Δ := ↾fun x ↦ CoherentFunctor.ofNerve (simplexPairing J x ≫ h)
  naturality Δ Δ' θ := by
    ext x
    change CoherentFunctor.ofNerve (simplexPairing J (X.map θ x) ≫ h) =
      (CoherentFunctor.ofNerve (simplexPairing J x ≫ h)).restrict (prodOp J θ.unop)
    rw [CoherentFunctor.restrict_ofNerve, simplexPairing_map, Category.assoc]

end CobordismGeneral.CoherentLimits
