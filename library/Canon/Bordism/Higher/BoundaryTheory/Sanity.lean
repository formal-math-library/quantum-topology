import Canon.Bordism.Higher.BoundaryTheory
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.DwyerKan.Sanity
import Canon.HigherCat.MonoidalFun.Sanity
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctor
import Canon.Lemmas.Bordism.Higher.FramedPoint
import Canon.Lemmas.Bordism.Higher.NonemptyTheory
import Canon.Lemmas.Bordism.Higher.TrivialFixedPoint
import Canon.Lemmas.HigherCat.GammaMonoid

/-!
# Tests for boundary theories

* Restriction of symmetric monoidal functors along a map of `Γ`-objects
  (`HigherCat.symmMonoidalFun.precomp`) is functorial, sends the functor of a natural
  transformation `G` to the functor of the composite with `G`, and the value of a restricted
  functor at a cell is the value of the functor at the image of the cell; at every multi-index
  the restriction of a cell of functors takes at an object the value at the image of the object.
* Restriction commutes with the change of the target and comes before the functor: for
  commutative monoids, along the swap of two summands the projection to the first becomes the
  projection to the second, and along the inclusion of the first summand the second is lost.
* Every symmetric monoidal functor on the bordisms with coloured boundary is a boundary theory
  of its restriction to the structured bordisms and of no other field theory; the identity
  functor of the bordisms with coloured boundary is a boundary theory of the inclusion.
* A boundary theory has the values of its field theory: at every bordism without coloured
  boundary, an object or a cell of any multi-index of the structured bordisms, the value of a
  boundary theory of `Z` is the value of `Z`; and its restriction is equivalent to `Z` as an
  object of the symmetric monoidal functors.
* The constant functors at two vertices of a simplicial set are a boundary theory and its field
  theory exactly when the two vertices agree: with the truth values, the functor constant at
  `true` is no boundary theory of the functor constant at `false`.
* The relation is an equation, the extension being on the nose, not an equivalence: with
  values in the interval `Δ[1]`, the functor constant at one end is no boundary theory of the
  functor constant at the other end, though its restriction is equivalent to that functor and
  lies in its path component.
* The setting of the source, a symmetric monoidal complete target, with functors that are not
  constant: a commutative monoid `M` is a symmetric monoidal complete Segal space with no
  direction, the bordisms with no direction are the closed manifolds and the compact manifolds
  with boundary, and for `c + c = c` the functor sending the non-empty manifolds with boundary
  to `c` is a boundary theory of the functor sending the non-empty closed manifolds to `c`, and
  of the functor of `c'` only when `c = c'`; for the points and `⊤` in `ℕ∞` it is no boundary
  theory of the unit field theory.

The examples are on the oriented one-dimensional bordisms, the bordisms with the structure of a
point with the line `ℝ`, the classifying space of `SO(1)` with its tautological bundle.
-/

namespace HigherBord

namespace BoundaryTheorySanity

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Bundle
open HigherCat HigherCat.NUpleSimplicialSpace

universe u

/-! ### Restriction of symmetric monoidal functors -/

section Precomp

variable {n : ℕ} {A A' A'' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n}

/-- Restriction along the identity is the identity. -/
theorem precomp_id (A B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.precomp (𝟙 A) B = 𝟙 (symmMonoidalFun A B) := by
  ext k : 2
  change coherentNat.precomp (Functor.uncurry.map (𝟙 A) ▷ _) _ = 𝟙 _
  rw [CategoryTheory.Functor.map_id, MonoidalCategory.id_whiskerRight, coherentNat.precomp_id]

/-- Restriction along a composite is the composite of the restrictions. -/
theorem precomp_comp (ι : A ⟶ A') (ι' : A' ⟶ A'')
    (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    symmMonoidalFun.precomp (ι ≫ ι') B =
      symmMonoidalFun.precomp ι' B ≫ symmMonoidalFun.precomp ι B := by
  ext k : 2
  change coherentNat.precomp (Functor.uncurry.map (ι ≫ ι') ▷ _) _ =
    coherentNat.precomp (Functor.uncurry.map ι' ▷ _) _ ≫
      coherentNat.precomp (Functor.uncurry.map ι ▷ _) _
  rw [CategoryTheory.Functor.map_comp, MonoidalCategory.comp_whiskerRight,
    coherentNat.precomp_comp]

/-- The restriction along `ι` of the functor of a natural transformation `G` is the functor of
the composite of `ι` and `G`. -/
theorem objMap_precomp_ofNatTrans {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (ι : A ⟶ A')
    (G : A' ⟶ B) :
    objMap (symmMonoidalFun.precomp ι B) (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (ι ≫ G) := by
  refine (coherentNat.precomp_ofNatTrans _ _).trans ?_
  unfold symmMonoidalFun.ofNatTrans
  congr 1

/-- At every multi-index `k`, the restriction along `ι` of a strict cell, a natural transformation
`H` out of the product of `A'` with the walking cell of multi-index `k`, is the strict cell of `H`
preceded by `ι` times the identity of the walking cell. -/
theorem precomp_app_ofNatTrans {B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (ι : A ⟶ A')
    (k : (Fin n → SimplexCategory)ᵒᵖ)
    (H : Functor.uncurry.obj A' ⊗ (CategoryTheory.Prod.snd SegalGamma
      (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj k.unop) ⟶
        Functor.uncurry.obj B) :
    ((symmMonoidalFun.precomp ι B).app k).app (op ⦋0⦌) (coherentNat.ofNatTrans H) =
      coherentNat.ofNatTrans ((Functor.uncurry.map ι ▷ _) ≫ H) :=
  coherentNat.precomp_ofNatTrans _ _

/-- The value of the restriction of `Z` along `ι` at a cell `p` of any multi-index is the value
of `Z` at the image of `p` under `ι`. -/
theorem evalAt_objMap_precomp (ι : A ⟶ A') (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (k : (Fin n → SimplexCategory)ᵒᵖ) (p : ((A.obj (1 : ℕ)).obj k) _⦋0⦌)
    (Z : (symmMonoidalFun A' B).Obj) :
    (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι B) Z) =
      (symmMonoidalFun.evalAt B k (((ι.app (1 : ℕ)).app k).app (op ⦋0⦌) p)).app (op ⦋0⦌) Z :=
  congrArg (fun t => t.app (op ⦋0⦌) Z) (MonoidalFunSanity.precomp_evalAt ι k p)

/-- The value of the restriction of `Z` along `ι` at an object `x` is the value of `Z` at the
image of `x` under `ι`. -/
theorem evalObj_objMap_precomp (ι : A ⟶ A') (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (x : (A.obj (1 : ℕ)).Obj) (Z : (symmMonoidalFun A' B).Obj) :
    (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) (objMap (symmMonoidalFun.precomp ι B) Z) =
      (symmMonoidalFun.evalObj B (objMap (ι.app (1 : ℕ)) x)).app (op ⦋0⦌) Z := by
  rw [MonoidalFunSanity.evalObj_eq_evalAt, MonoidalFunSanity.evalObj_eq_evalAt]
  exact evalAt_objMap_precomp ι B (op (zeroIndex n)) x Z

/-- The restriction of the constant functor at a vertex `v` is the constant functor at `v`. -/
theorem objMap_precomp_constObj (ι : A ⟶ A') {K : SSet.{u}} (v : K _⦋0⦌) :
    objMap (symmMonoidalFun.precomp ι (constSSetGamma n K)) (symmMonoidalFun.constObj A' v) =
      symmMonoidalFun.constObj A v :=
  objMap_precomp_ofNatTrans ι _

/-- On the spaces of objects, restriction along `ι` is precomposition of homotopy coherent
transformations with `ι`, the restriction used for the invertible field theories. -/
theorem precomp_app_zeroIndex (ι : A ⟶ A') (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n) :
    (symmMonoidalFun.precomp ι B).app (op (zeroIndex n)) =
      (coherentNat.precomp (Functor.uncurry.map ι ▷ _) _ :
        (symmMonoidalFun A' B).core ⟶ (symmMonoidalFun A B).core) :=
  rfl

/-- At every multi-index `K`, the value at an object `p` of the restriction of a cell of
functors is the value of the cell at the image of `p`. -/
theorem component_eval_precomp (ι : A ⟶ A') (B : SegalGamma ⥤ NUpleSimplicialSpace.{u} n)
    (p : (A.obj (1 : ℕ)).Obj) (K : (Fin n → SimplexCategory)ᵒᵖ) :
    (symmMonoidalFun.precomp ι B).app K ≫ coherentNat.component (symmMonoidalFun.eval B p) K =
      coherentNat.component (symmMonoidalFun.eval B (objMap (ι.app (1 : ℕ)) p)) K := by
  have hv : (((Functor.uncurry.map ι ▷ (CategoryTheory.Prod.snd SegalGamma
        (Fin n → SimplexCategory)ᵒᵖ ⋙ (NUpleSimplicialSpace.cell.{u} n).obj K.unop)).app
          (((1 : ℕ), K) : SegalGamma × _)).app (op ⦋0⦌)) (symmMonoidalFun.evalVertex A p K) =
      symmMonoidalFun.evalVertex A' (objMap (ι.app (1 : ℕ)) p) K :=
    Prod.ext (congrArg (fun g => g.app _ p) ((ι.app (1 : ℕ)).naturality (toZero K.unop).op)) rfl
  ext q Z
  exact congrArg (fun v => (Z.1 0 ((ComposableArrows.mk₀ K) ⋙
      Prod.sectR (C := SegalGamma) (1 : ℕ) (Fin n → SimplexCategory)ᵒᵖ)).app q
      ⟨v, (SSet.const (X := SSet.stdSimplex.obj q.unop) (SSet.stdSimplex.obj₀Equiv.symm 0)).app q
        (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)), SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)⟩)
    (congrArg (fun g => g.app q (SSet.stdSimplex.objEquiv.symm (𝟙 q.unop)))
      ((SSet.const_comp (X := SSet.stdSimplex.obj q.unop) _ _).trans (congrArg SSet.const hv)))

/-- At every multi-index, restriction along `ι` commutes with a change `G` of the target. -/
theorem precomp_app_postcomp {B B' : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (ι : A ⟶ A')
    (G : B ⟶ B') (K : (Fin n → SimplexCategory)ᵒᵖ) :
    coherentNat.postcomp _ (Functor.uncurry.map G) ≫ (symmMonoidalFun.precomp ι B').app K =
      (symmMonoidalFun.precomp ι B).app K ≫ coherentNat.postcomp _ (Functor.uncurry.map G) :=
  coherentNat.precomp_postcomp _ (Functor.uncurry.map G)

/-- Restriction comes before the functor. Along the swap of two summands the functor of the
projection to the first summand becomes the functor sending `(a, b)` to `(b, 0)`; the composite
in the other order would send it to `(0, a)`. -/
theorem precomp_swap_fst (n a b : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj
        (AddCommMonCat.of (ℕ × ℕ))) (gammaConst.ofElement n (op (zeroIndex n)) (a, b))).app (op ⦋0⦌)
      (objMap
        (symmMonoidalFun.precomp ((gammaConst n).map (AddCommMonCat.ofHom
          ((AddMonoidHom.snd ℕ ℕ).prod (AddMonoidHom.fst ℕ ℕ)))) _)
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map
          (AddCommMonCat.ofHom ((AddMonoidHom.fst ℕ ℕ).prod (0 : ℕ × ℕ →+ ℕ))))))) = (b, 0) := by
  rw [objMap_precomp_ofNatTrans]
  exact congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)

/-- Along the inclusion of `ℕ` as the first of two summands, the restriction of the functor of
`(a, b) ↦ i * a + j * b` is multiplication by `i`, whatever `j` is. -/
theorem precomp_inl (n i j a : ℕ) :
    gammaConst.toElement ((symmMonoidalFun.evalObj ((gammaConst n).obj (AddCommMonCat.of ℕ))
        (gammaConst.ofElement n (op (zeroIndex n)) a)).app (op ⦋0⦌)
      (objMap
        (symmMonoidalFun.precomp ((gammaConst n).map
          (AddCommMonCat.ofHom (AddMonoidHom.inl ℕ ℕ))) _)
        (symmMonoidalFun.ofNatTrans ((gammaConst n).map (AddCommMonCat.ofHom
          ((AddMonoidHom.mulLeft i).coprod (AddMonoidHom.mulLeft j))))))) = i * a := by
  rw [objMap_precomp_ofNatTrans]
  refine (congrArg gammaConst.toElement (MonoidalFunSanity.evalObj_ofNatTrans _ _)).trans ?_
  show i * a + j * 0 = i * a
  simp

end Precomp

/-! ### Boundary theories -/

section Relation

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ} {B : SegalGamma ⥤ NUpleSimplicialSpace.{0} d}

/-- Every symmetric monoidal functor on the bordisms with coloured boundary is a boundary
theory of its restriction to the bordisms without coloured boundary. -/
theorem isBoundaryTheory_objMap_precomp
    (Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj) :
    IsBoundaryTheory Zb
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) :=
  rfl

/-- A boundary theory determines its field theory: a symmetric monoidal functor on the
bordisms with coloured boundary is a boundary theory of at most one field theory. -/
theorem IsBoundaryTheory.unique {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z Z' : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsBoundaryTheory Zb Z)
    (h' : IsBoundaryTheory Zb Z') : Z = Z' :=
  h.symm.trans h'

/-- The functor of a natural transformation `G` on the bordisms with coloured boundary is a
boundary theory of the functor of the composite of the inclusion and `G`. -/
theorem isBoundaryTheory_ofNatTrans (G : PBordStrBdryGamma F E n d ⟶ B) :
    IsBoundaryTheory (symmMonoidalFun.ofNatTrans G)
      (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.inclusion F E n d ≫ G)) :=
  objMap_precomp_ofNatTrans _ G

/-- **The tautological boundary theory**: with values in the bordisms with coloured boundary
themselves, the identity functor is a boundary theory of the inclusion of the bordisms without
coloured boundary. -/
theorem isBoundaryTheory_id :
    IsBoundaryTheory (symmMonoidalFun.ofNatTrans (𝟙 (PBordStrBdryGamma F E n d)))
      (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.inclusion F E n d)) := by
  have h := isBoundaryTheory_ofNatTrans (𝟙 (PBordStrBdryGamma F E n d))
  rwa [Category.comp_id] at h

/-- Values. A boundary theory of `Z` takes at a bordism without coloured boundary of any
multi-index, a cell `p` of the structured bordisms regarded as a bordism with coloured
boundary, the value of `Z` at `p`. -/
theorem IsBoundaryTheory.evalAt_eq
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsBoundaryTheory Zb Z)
    (k : (Fin d → SimplexCategory)ᵒᵖ)
    (p : (((PBordStrGamma F E n d).obj (1 : ℕ)).obj k) _⦋0⦌) :
    (symmMonoidalFun.evalAt B k
        ((((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)).app k).app (op ⦋0⦌) p)).app
        (op ⦋0⦌) Zb =
      (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) Z :=
  (evalAt_objMap_precomp _ B k p Zb).symm.trans
    (congrArg (fun t => (symmMonoidalFun.evalAt B k p).app (op ⦋0⦌) t) h)

/-- Values at objects. A boundary theory of `Z` takes at an object `x` of the structured
bordisms, regarded as a bordism with coloured boundary, the value of `Z` at `x`. -/
theorem IsBoundaryTheory.evalObj_eq
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsBoundaryTheory Zb Z)
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n d).obj (1 : ℕ))) :
    (symmMonoidalFun.evalObj B
        (objMap ((PBordStrBdryGamma.inclusion F E n d).app (1 : ℕ)) x)).app (op ⦋0⦌) Zb =
      (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) Z :=
  (evalObj_objMap_precomp _ B x Zb).symm.trans
    (congrArg (fun t => (symmMonoidalFun.evalObj B x).app (op ⦋0⦌) t) h)

/-- The restriction of a boundary theory of `Z` is equivalent to `Z` as an object of the n-uple
simplicial space of symmetric monoidal functors from the structured bordisms to the target. -/
theorem IsBoundaryTheory.isEquivalentObj
    {Zb : (symmMonoidalFun (PBordStrBdryGamma F E n d) B).Obj}
    {Z : (symmMonoidalFun (PBordStrGamma F E n d) B).Obj} (h : IsBoundaryTheory Zb Z) :
    IsEquivalentObj (symmMonoidalFun (PBordStrGamma F E n d) B)
      (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion F E n d) B) Zb) Z :=
  h ▸ IsEquivalentObj.refl _ _

end Relation

/-! ### Constant functors: a boundary theory must have the values of its field theory -/

section Constant

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n d : ℕ}

/-- The constant functor at a vertex `v` takes the value `v` at every object. -/
theorem evalObj_constObj {m : ℕ} (A : SegalGamma ⥤ NUpleSimplicialSpace.{u} m) {K : SSet.{u}}
    (v : K _⦋0⦌) (x : (A.obj (1 : ℕ)).Obj) :
    (symmMonoidalFun.evalObj (constSSetGamma m K) x).app (op ⦋0⦌)
      (symmMonoidalFun.constObj A v) = v := by
  rw [MonoidalFunSanity.evalObj_eq_evalAt]
  exact symmMonoidalFun.evalAt_constObj A v _ x

/-- The constant framed field theories with values in the truth values, used for the tests of
the evaluation at the point, are constant functors in the sense of these tests. -/
theorem constTheory_eq_constObj (m : ℕ) (b : Bool) :
    PBordFrGamma.constTheory m b =
      symmMonoidalFun.constObj (PBordFrGamma m m) (K := discrete.obj Bool) b :=
  rfl

/-- With values in a simplicial set `K`, constant in all directions, the functor on the
bordisms with coloured boundary that is constant at a vertex `v` is a boundary theory of the
functor on the structured bordisms that is constant at `v'` exactly when `v = v'`: the values
at the empty bordism tell them apart. -/
theorem isBoundaryTheory_constObj_iff {K : SSet.{0}} (v v' : K _⦋0⦌) :
    IsBoundaryTheory (symmMonoidalFun.constObj (PBordStrBdryGamma F E n d) v)
        (symmMonoidalFun.constObj (PBordStrGamma F E n d) v') ↔
      v = v' := by
  constructor
  · intro h
    have h1 := IsBoundaryTheory.evalObj_eq (B := constSSetGamma d K) h
      (PBordStrGamma.emptyObj F E n d)
    rwa [evalObj_constObj, evalObj_constObj] at h1
  · rintro rfl
    exact objMap_precomp_constObj (PBordStrBdryGamma.inclusion F E n d) v

/-- Non-example. For the oriented one-dimensional bordisms and the discrete space of the truth
values, the functor on the bordisms with coloured boundary that is constant at `true` is no
boundary theory of the field theory that is constant at `false`. -/
theorem not_isBoundaryTheory_constObj_bool :
    ¬ IsBoundaryTheory
      (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := discrete.obj Bool) false) :=
  fun h => Bool.noConfusion ((isBoundaryTheory_constObj_iff (K := discrete.obj Bool) true false).1 h)

/-- Example. For the oriented one-dimensional bordisms and the discrete space of the truth
values, the functor on the bordisms with coloured boundary that is constant at `true` is a
boundary theory of the field theory that is constant at `true`. -/
theorem isBoundaryTheory_constObj_bool :
    IsBoundaryTheory
      (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := discrete.obj Bool) true)
      (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := discrete.obj Bool) true) :=
  (isBoundaryTheory_constObj_iff (K := discrete.obj Bool) true true).2 rfl

/-- An equation, not an equivalence. For the oriented one-dimensional bordisms and the interval
`Δ[1]`, the functor on the bordisms with coloured boundary that is constant at the vertex `0`
is no boundary theory of the field theory that is constant at the vertex `1`. -/
theorem not_isBoundaryTheory_constObj_interval :
    ¬ IsBoundaryTheory
      (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := (Δ[1] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 0))
      (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1) (K := (Δ[1] : SSet.{0}))
        (SSet.stdSimplex.obj₀Equiv.symm 1)) := fun h =>
  absurd (SSet.stdSimplex.obj₀Equiv.symm.injective
    ((isBoundaryTheory_constObj_iff (K := (Δ[1] : SSet.{0})) _ _).1 h)) (by decide)

/-- In the example of the interval the restriction of the functor constant at the vertex `0`
lies in the path component of the field theory constant at the vertex `1`, in the space of the
field theories on the oriented one-dimensional bordisms, and the two are equivalent field
theories: the relation still fails. -/
theorem isEquivalentObj_objMap_precomp_constObj_interval :
    SSet.π₀.mk (X := (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (constSSetGamma 1 (Δ[1] : SSet.{0}))).core)
        (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (constSSetGamma 1 (Δ[1] : SSet.{0})))
          (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
            (SSet.stdSimplex.obj₀Equiv.symm 0))) =
        SSet.π₀.mk (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (SSet.stdSimplex.obj₀Equiv.symm 1)) ∧
      IsEquivalentObj (symmMonoidalFun (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (constSSetGamma 1 (Δ[1] : SSet.{0})))
        (objMap (symmMonoidalFun.precomp (PBordStrBdryGamma.inclusion (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (constSSetGamma 1 (Δ[1] : SSet.{0})))
          (symmMonoidalFun.constObj (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
            (SSet.stdSimplex.obj₀Equiv.symm 0)))
        (symmMonoidalFun.constObj (PBordStrGamma (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1)
          (SSet.stdSimplex.obj₀Equiv.symm 1)) := by
  rw [objMap_precomp_constObj]
  obtain ⟨e⟩ := (stdSimplex_nonempty_edge_iff (n := 1) 0 1).2 (by decide)
  exact ⟨SSet.π₀.sound (symmMonoidalFun.constEdge _ e),
    isEquivalentObj_of_edge _ (symmMonoidalFun.constEdge _ e)⟩

end Constant

/-! ### The setting of the source: a commutative monoid as target, functors not constant -/

section Nonempty

variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n : ℕ} {M : Type} [AddCommMonoid M]

/-- Example in the setting of the source. The target is a commutative monoid `M`, a symmetric
monoidal complete Segal space with no direction; the bordisms with no direction are the closed
manifolds of dimension `n` with an `(X, E)`-structure and the compact manifolds with boundary.
For an element `c` with `c + c = c`, the symmetric monoidal functor that sends a compact
manifold with boundary to `c` when it is not empty and to `0` when it is empty is a boundary
theory of the field theory that sends a closed manifold to `c` when it is not empty and to `0`
when it is empty. -/
theorem isBoundaryTheory_nonemptyTrans (c : M) (hc : c + c = c) :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of M)) ∧
      IsBoundaryTheory (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c hc)) :=
  ⟨SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst 0 M, by
    rw [← PBordStrBdryGamma.inclusion_comp_nonemptyTrans]
    exact isBoundaryTheory_ofNatTrans _⟩

/-- As soon as there is a closed manifold `x` with an `(X, E)`-structure that is not empty, the
functor that records by `c` the compact manifolds with boundary that are not empty is a
boundary theory of the field theory that records by `c'` the closed manifolds that are not
empty exactly when `c = c'`: the values at `x` tell the field theories apart. -/
theorem isBoundaryTheory_nonemptyTrans_iff (c c' : M) (hc : c + c = c) (hc' : c' + c' = c')
    (x : NUpleSimplicialSpace.Obj ((PBordStrGamma F E n 0).obj (1 : ℕ)))
    (hx : (x.1.2 0).Nonempty) :
    IsBoundaryTheory (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans F E n c hc))
        (symmMonoidalFun.ofNatTrans (PBordStrGamma.nonemptyTrans F E n c' hc')) ↔
      c = c' := by
  constructor
  · intro h
    have h1 := IsBoundaryTheory.evalObj_eq h x
    rw [MonoidalFunSanity.evalObj_ofNatTrans, MonoidalFunSanity.evalObj_ofNatTrans] at h1
    exact (if_pos (Set.image_nonempty.2 hx)).symm.trans ((congrFun h1 0).trans (if_pos hx))
  · rintro rfl
    exact (isBoundaryTheory_nonemptyTrans c hc).2

/-- Non-example in the setting of the source. For the framed manifolds of dimension zero, the
finite sets of points, and the commutative monoid `ℕ∞`, the functor that sends a finite set of
points with boundary to `⊤` when it is not empty and to `0` when it is empty is no boundary
theory of the unit field theory, the zero functor: the values at the point differ. -/
theorem not_isBoundaryTheory_nonemptyTrans_top_zeroTrans :
    ¬ IsBoundaryTheory
      (symmMonoidalFun.ofNatTrans (PBordStrBdryGamma.nonemptyTrans (EuclideanSpace ℝ (Fin 0))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 (⊤ : ℕ∞) (top_add ⊤)))
      (symmMonoidalFun.ofNatTrans (gammaMonoid.zeroTrans
        (PBordStrGamma (EuclideanSpace ℝ (Fin 0))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 0))) 0 0)
        ((Functor.const _).obj (AddCommMonCat.of ℕ∞)))) := by
  rw [← PBordStrGamma.nonemptyTrans_zero]
  exact fun h => ENat.top_ne_zero ((isBoundaryTheory_nonemptyTrans_iff (⊤ : ℕ∞) 0 (top_add ⊤)
    (add_zero 0) (PBordFrGamma.point 0)
    ⟨(((0, 0, ExtSimplex.vertex 0), (0, 0)), ⟨PUnit.unit, WithLp.toLp 2 0⟩),
      (PBordFrGamma.mem_point_graph 0 _).2 ⟨rfl, fun i => i.elim0, rfl, rfl⟩⟩).1 h)

end Nonempty

end BoundaryTheorySanity

end HigherBord
