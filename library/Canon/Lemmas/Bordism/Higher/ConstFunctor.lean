import Canon.HigherCat.MonoidalFun
import Canon.Lemmas.Bordism.Higher.CircleLoop
import Canon.Lemmas.HigherCat.CoherentNat
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Constant symmetric monoidal functors

For a simplicial set `K`, the functor from Segal's category that is constant at the constant
n-uple simplicial space on `K` receives from every `Γ`-object `A` the constant functors
`HigherCat.symmMonoidalFun.constObj A v` at the vertices `v` of `K`: the value of
`constObj A v` at every cell is `v`, and an edge of `K` from `v` to `v'` gives an edge from
`constObj A v` to `constObj A v'` in the space of symmetric monoidal functors.  The last point
rests on the map `HigherCat.coherentNat.constMap` from `K` to the homotopy coherent natural
transformations into a diagram under `K`.

The structured bordisms have the empty bordism `HigherBord.PBordStrGamma.emptyObj` as an
object, at which such functors can be evaluated.
-/

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

universe u

namespace HigherCat

open NUpleSimplicialSpace

variable {n : ℕ} {D : Type} [SmallCategory D]

/-! ### Evaluation -/

/-- The functor of a natural transformation `F` takes at a cell `p` of any multi-index the
value `F p`. -/
theorem symmMonoidalFun.evalAt_ofNatTrans {A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (F : A ⟶ B) (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) (symmMonoidalFun.ofNatTrans F) =
      ((F.app (1 : ℕ)).app k).app (op ⦋0⦌) p :=
  coherentNat.evalAt_ofNatTrans _ _ _

/-! ### Families that are constant in the source -/

/-- The family of a cone `c` from a simplicial set `K` to the diagram `G` and a map `y` from
the parameter object to `K`: on every chain it forgets the first two coordinates and applies
`y` and the cone. -/
def CoherentFamily.ofCone (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}} {K K' : SSet.{u}}
    (c : (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) : CoherentFamily F G K' :=
  fun m σ => snd (F.obj σ.left) (Δ[m] ⊗ K') ≫ snd Δ[m] K' ≫ y ≫ c.app σ.right

set_option backward.isDefEq.respectTransparency false in
/-- The family of a cone is coherent. -/
theorem CoherentFamily.ofCone_isCoherent (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}}
    {K K' : SSet.{u}} (c : (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) :
    (CoherentFamily.ofCone F c y).IsCoherent := by
  intro k m θ σ
  simp only [CoherentFamily.ofCone, Category.assoc]
  erw [whiskerRight_snd_assoc, whiskerLeft_snd_assoc, whiskerRight_snd_assoc]
  congr 3
  exact ((c.naturality _).symm.trans (Category.id_comp _))

/-- Reparametrising the family of a cone composes the map to `K`. -/
theorem CoherentFamily.ofCone_comap (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}}
    {K K' K'' : SSet.{u}} (c : (Functor.const D).obj K ⟶ G) (y : K' ⟶ K) (κ : K'' ⟶ K') :
    (CoherentFamily.ofCone F c y).comap κ = CoherentFamily.ofCone F c (κ ≫ y) := by
  funext m σ
  simp only [CoherentFamily.ofCone, CoherentFamily.comap, Category.assoc]
  rw [whiskerLeft_snd_assoc, whiskerLeft_snd_assoc]

/-- The map from a simplicial set `K` to the homotopy coherent natural transformations from `F`
to `G` given by a cone `c` from `K` to `G`: a simplex of `K` goes to the family of the cone and
of the simplex. -/
def coherentNat.constMap (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (c : (Functor.const D).obj K ⟶ G) : K ⟶ coherentNat F G where
  app q := ↾fun x => ⟨CoherentFamily.ofCone F c (SSet.yonedaEquiv.symm x),
    CoherentFamily.ofCone_isCoherent F c _⟩
  naturality q q' f := by
    refine ConcreteCategory.hom_ext _ _ fun x => Subtype.ext ?_
    refine Eq.trans ?_ (CoherentFamily.ofCone_comap F c _ _).symm
    exact congrArg (CoherentFamily.ofCone F c)
      (SSet.yonedaEquiv_symm_naturality_left f.unop x).symm

/-- The natural transformation from a diagram `F` to the constant diagram at `K` that is
constant at a vertex `v` of `K`. -/
def constNatTrans (F : D ⥤ SSet.{u}) {K : SSet.{u}} (v : K _⦋0⦌) :
    F ⟶ (Functor.const D).obj K where
  app _ := SSet.const v

/-- At a vertex `v` of `K`, the map of a cone `c` is the vertex of the natural transformation
that is constant at `v`, followed by the cone. -/
theorem coherentNat.constMap_app_zero (F : D ⥤ SSet.{u}) {G : D ⥤ SSet.{u}} {K : SSet.{u}}
    (c : (Functor.const D).obj K ⟶ G) (v : K _⦋0⦌) :
    (coherentNat.constMap F c).app (op ⦋0⦌) v =
      coherentNat.ofNatTrans (constNatTrans F v ≫ c) := by
  refine Subtype.ext ?_
  funext m σ
  change snd _ _ ≫ snd _ _ ≫ SSet.yonedaEquiv.symm v ≫ c.app σ.right =
    fst _ _ ≫ F.map σ.hom ≫ SSet.const v ≫ c.app σ.right
  rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp, SSet.comp_const, SSet.comp_const]
  refine Eq.symm ((congrArg (fun g => fst (F.obj σ.left) (Δ[m] ⊗ Δ[0]) ≫ F.map σ.hom ≫ g)
    (SSet.const_comp (X := F.obj σ.right) v (c.app σ.right))).trans ?_)
  exact (congrArg (fun g => fst (F.obj σ.left) (Δ[m] ⊗ Δ[0]) ≫ g) (SSet.comp_const _ _)).trans
    (SSet.comp_const _ _)

/-! ### Constant functors -/

/-- The functor from Segal's category that is constant at the constant n-uple simplicial space
on a simplicial set `K`. -/
abbrev constSSetGamma (n : ℕ) (K : SSet.{u}) : SegalGamma ⥤ NUpleSimplicialSpace.{u} n :=
  (Functor.const _).obj (NUpleSimplicialSpace.const n K)

/-- The natural transformation from `A` to the constant functor at `K` that sends every cell
to the vertex `v` of `K`. -/
def constSSetGammaTrans (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {K : SSet.{u}}
    (v : K _⦋0⦌) : A ⟶ constSSetGamma n K where
  app _ := { app := fun _ => SSet.const v }

/-- The constant functor at a vertex `v` of `K`: the object of the n-uple simplicial space of
symmetric monoidal functors from `A` to the constant functor at `K` that sends every cell of
`A` to `v`. -/
def symmMonoidalFun.constObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {K : SSet.{u}}
    (v : K _⦋0⦌) : (symmMonoidalFun A (constSSetGamma n K)).Obj :=
  symmMonoidalFun.ofNatTrans (constSSetGammaTrans A v)

/-- The value of the constant functor at `v` at every cell is `v`. -/
theorem symmMonoidalFun.evalAt_constObj (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {K : SSet.{u}} (v : K _⦋0⦌) (k : (Fin n → SimplexCategory)ᵒᵖ)
    (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt (constSSetGamma n K) k p).app (op ⦋0⦌)
      (symmMonoidalFun.constObj A v) = v :=
  (symmMonoidalFun.evalAt_ofNatTrans (constSSetGammaTrans A v) k p).trans
    ((congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ => K.map f.op v)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans
      (congrArg (fun g => g v) (K.map_id _) |>.trans rfl))

/-- The constant functors at two vertices are different objects when the vertices are, as
soon as the source has an object. -/
theorem symmMonoidalFun.constObj_injective {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}
    (p : (A.obj (1 : ℕ)).Obj) {K : SSet.{u}} {v v' : K _⦋0⦌}
    (h : symmMonoidalFun.constObj A v = symmMonoidalFun.constObj A v') : v = v' :=
  (symmMonoidalFun.evalAt_constObj A v (op (zeroIndex n)) p).symm.trans
    ((congrArg (fun Z => (symmMonoidalFun.evalAt (constSSetGamma n K) (op (zeroIndex n)) p).app
      (op ⦋0⦌) Z) h).trans (symmMonoidalFun.evalAt_constObj A v' (op (zeroIndex n)) p))

/-- The map from `K` to the space of symmetric monoidal functors from `A` to the constant
functor at `K` whose vertices are the constant functors. -/
def symmMonoidalFun.constMap (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) (K : SSet.{u}) :
    K ⟶ (symmMonoidalFun A (constSSetGamma n K)).obj (op (zeroIndex n)) :=
  coherentNat.constMap _ { app := fun _ => 𝟙 K }

/-- The map from `K` to the space of symmetric monoidal functors sends a vertex to the
constant functor at it. -/
theorem symmMonoidalFun.constMap_app_zero (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    {K : SSet.{u}} (v : K _⦋0⦌) :
    (symmMonoidalFun.constMap A K).app (op ⦋0⦌) v = symmMonoidalFun.constObj A v := by
  refine (coherentNat.constMap_app_zero _ _ v).trans ?_
  unfold symmMonoidalFun.constObj symmMonoidalFun.ofNatTrans
  congr 1

/-- An edge of `K` from `v` to `v'` gives an edge from the constant functor at `v` to the
constant functor at `v'` in the space of symmetric monoidal functors. -/
def symmMonoidalFun.constEdge (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) {K : SSet.{u}}
    {v v' : K _⦋0⦌} (e : SSet.Edge v v') :
    SSet.Edge (X := (symmMonoidalFun A (constSSetGamma n K)).obj (op (zeroIndex n)))
      (symmMonoidalFun.constObj A v) (symmMonoidalFun.constObj A v') :=
  (symmMonoidalFun.constMap_app_zero A v) ▸ (symmMonoidalFun.constMap_app_zero A v') ▸
    e.map (symmMonoidalFun.constMap A K)

end HigherCat

namespace HigherBord

open HigherCat Bundle

variable {X : Type} [TopologicalSpace X] (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]
  (E : X → Type) [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The empty bordism with an `(X, E)`-structure, with the interval from `0` to `1` in every
direction: an object of the value at `⟨1⟩` of the `Γ`-object of structured bordisms. -/
def PBordStrGamma.emptyObj (n d : ℕ) :
    NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ)) :=
  StableStrTuple.empty F E n 1 fun _ => IntSimplex.unitFamily 0 0

end HigherBord
