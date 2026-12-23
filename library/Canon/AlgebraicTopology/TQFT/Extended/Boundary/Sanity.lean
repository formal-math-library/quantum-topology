import Canon.AlgebraicTopology.TQFT.Extended.Boundary
import Canon.Bordism.Higher.Stabilisation.Sanity
import Canon.HigherCat.Extension.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.TrivialTheory.Sanity

/-!
# Tests for the truncation of a fully extended framed field theory

The stabilisation, which regards the `n`-framed bordisms inside the `(n + 1)`-framed bordisms.

* It is the stabilisation in the sense of `HigherBord.PBordFrGamma.IsStabilisation`, and the
  only map that is: every simplex goes to its product with the open unit interval, with the
  intervals kept in the first `n` directions, the interval from `0` to `1` in the last
  direction and the framing of the factor followed by the coordinate of the interval.
* It sends the framed point of dimension `n` to the framed point of dimension `n + 1` and the
  empty bordism to the empty bordism.
* It is injective on the simplices of every level, so that the `n`-framed bordisms lie inside
  the `(n + 1)`-framed bordisms, and it is not surjective: the framed cube over the intervals
  from `0` to `2` is not in its image.
* Its source is constant in the last direction, and on its image the structure maps do not
  depend on what they do in the last direction: the bordisms of dimension `n + 1` between
  `n`-framed bordisms are identities.

The truncation.

* The truncation of `F` is a restriction of `F` in the sense of
  `HigherBord.PBordFrGamma.IsRestriction`, and every theory equivalent to the composite of `F`
  with a map that is the stabilisation is equivalent to it; equivalent field theories have equivalent truncations.
* Values: the truncation of `F` takes at every cell of the `n`-framed bordisms the value of `F`
  at the product of the cell with the interval; at the `n`-framed point it takes the value of
  `F` at the `(n + 1)`-framed point.
* Example: the truncation of the functor of a natural transformation `G` is the functor of the
  composite of the stabilisation and `G`.  The truncation of the tautological field theory, the
  identity functor of the `(n + 1)`-framed bordisms, is the functor of the stabilisation: its
  value at a bordism is the product of the bordism with the interval, which is not constant.
* The truncation of a constant functor is the constant functor at the same vertex, so that the
  functors constant at two different vertices have different truncations: in the dimension of
  the source, for the truth values, the truncations of the functors constant at `true` and at
  `false` differ.
* The truncation of a trivial field theory is the trivial field theory of dimension `n` at the
  same unit.
* The setting of the source, a symmetric monoidal complete fold Segal space as target: every
  such target has a framed field theory, the trivial one at a unit object, and its truncation
  takes the unit object as its value at every object.  In dimension `3`, with values in a
  commutative monoid, the truncation `τ_{≤2} F` takes at the `2`-framed point the value of `F`
  at the `3`-framed point, and the truncation of the trivial field theory takes the value `0`
  at every object.
-/

namespace Bordism.TruncationSanity

open CategoryTheory Opposite Bundle Simplicial HigherCat HigherCat.NUpleSimplicialSpace HigherBord

/-! ### The stabilisation -/

/-- The stabilisation is the stabilisation of framed bordisms in the sense of
`PBordFrGamma.IsStabilisation`: the image of every simplex has the intervals of the simplex in
the first `n` directions and the interval from `0` to `1` in the last direction, and the graph
of each of its entries consists of the triples of a point `(x, t)`, a vector `(w, τ)` and the
value `(e, τ)`, for a triple `(x, w, e)` of the graph of the same entry of the simplex, a
number `t` strictly between `0` and `1` and a real number `τ`. -/
theorem isStabilisation_stabilisation (n : ℕ) :
    PBordFrGamma.IsStabilisation (PBordFrGamma.stabilisation n) := by
  intro m L l p
  have h := StableStrTuple.timesInterval_I_last (K := fun i => (L i).len) 0 1 one_pos
    (PBordFrGamma.frameSnoc n) p
  exact ⟨fun i => StableStrTuple.timesInterval_I_castSucc (K := fun i => (L i).len) 0 1 one_pos
      (PBordFrGamma.frameSnoc n) p i,
    fun j s => ⟨congrArg (fun I => I.a j s) h, congrArg (fun I => I.b j s) h⟩, fun β => rfl⟩

/-- A map of `Γ`-objects that is the stabilisation is the stabilisation of this file: there is
no choice in it. -/
theorem eq_stabilisation_of_isStabilisation {n : ℕ}
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (h : PBordFrGamma.IsStabilisation ι) :
    ι = PBordFrGamma.stabilisation n :=
  StabilisationSanity.unique h (isStabilisation_stabilisation n)

/-- The stabilisation sends the framed point of dimension `n`, the open unit cube of `ℝ^n`
framed by the coordinates, to the framed point of dimension `n + 1`. -/
theorem stabilisation_app_point (n : ℕ) :
    (((PBordFrGamma.stabilisation n).app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
      (PBordFrGamma.point n) = PBordFrGamma.point (n + 1) :=
  StabilisationSanity.app_point (isStabilisation_stabilisation n)

/-- The image of the framed point of dimension `n` under the stabilisation, as an object, is
the framed point of dimension `n + 1`. -/
theorem objMap_stabilisation_point (n : ℕ) :
    objMap ((PBordFrGamma.stabilisation n).app (1 : ℕ)) (PBordFrGamma.point n) =
      PBordFrGamma.point (n + 1) :=
  stabilisation_app_point n

/-- The stabilisation sends the empty framed bordism of dimension `n` to the empty framed
bordism of dimension `n + 1`. -/
theorem objMap_stabilisation_emptyObj (n : ℕ) :
    objMap ((PBordFrGamma.stabilisation n).app (1 : ℕ))
        (PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin n))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) n n) =
      PBordStrGamma.emptyObj (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) := by
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · exact StableStrTuple.timesInterval_I_last (K := fun _ => 0) 0 1 one_pos _ _
    · exact StableStrTuple.timesInterval_I_castSucc (K := fun _ => 0) 0 1 one_pos _ _ i
  · refine Set.eq_empty_of_forall_notMem ?_
    rintro z ⟨z₀, hz₀, -⟩
    exact hz₀

/-- A subset of the graph space is recovered from its product with an open interval: a triple
lies in the subset exactly when its product with the midpoint of the interval and the vector
`0` of the line lies in the product. -/
theorem timesInterval_injective {n d l : ℕ}
    (g : (EuclideanSpace ℝ (Fin n) × ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) {a b : ℝ}
    (hab : a < b) :
    Function.Injective (GraphInf.timesInterval (d := d) (l := l) g a b) := by
  have key : ∀ (G : Set (GraphInf (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) d l)) z,
      z ∈ G ↔ GraphInf.timesPoint g z ((a + b) / 2) 0 ∈ GraphInf.timesInterval g a b G := by
    intro G z
    constructor
    · intro hz
      exact ⟨z, hz, (a + b) / 2, ⟨by linarith, by linarith⟩, 0, rfl⟩
    · rintro ⟨z₀, hz₀, t, -, τ, h⟩
      have h1 : z.1.1.1 = z₀.1.1.1 := congrArg (fun y => y.1.1.1) h
      have h2 : (Fin.snoc (α := fun _ => ℝ) z.1.1.2.1 ((a + b) / 2) : Fin (d + 1) → ℝ) =
          Fin.snoc (α := fun _ => ℝ) z₀.1.1.2.1 t := congrArg (fun y => y.1.1.2.1) h
      have h3 : z.1.1.2.2 = z₀.1.1.2.2 := congrArg (fun y => y.1.1.2.2) h
      have h4 : z.1.2.1 = z₀.1.2.1 := congrArg (fun y => y.1.2.1) h
      have h5 : (Fin.snoc (α := fun _ => ℝ) z.1.2.2 0 : Fin (d + 1) → ℝ) =
          Fin.snoc (α := fun _ => ℝ) z₀.1.2.2 τ := congrArg (fun y => y.1.2.2) h
      have h6 : g (TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z.2, 0) =
          g (TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z₀.2, τ) :=
        congrArg (fun y : GraphInf (EuclideanSpace ℝ (Fin (n + 1)))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (d + 1) l => y.2.snd) h
      have h2' : z.1.1.2.1 = z₀.1.1.2.1 := by
        have := congrArg (Fin.init (α := fun _ => ℝ)) h2
        simpa using this
      have h5' : z.1.2.2 = z₀.1.2.2 := by
        have := congrArg (Fin.init (α := fun _ => ℝ)) h5
        simpa using this
      have h6' : TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z.2 =
          TotalSpace.trivialSnd PUnit (EuclideanSpace ℝ (Fin n)) z₀.2 :=
        congrArg Prod.fst (g.injective h6)
      have hz : z = z₀ := by
        obtain ⟨⟨⟨v, t', s⟩, ⟨u, w⟩⟩, ⟨x, e⟩⟩ := z
        obtain ⟨⟨⟨v₀, t₀, s₀⟩, ⟨u₀, w₀⟩⟩, ⟨x₀, e₀⟩⟩ := z₀
        dsimp only at h1 h2' h3 h4 h5' h6'
        subst h1 h2' h3 h4 h5'
        have : e = e₀ := h6'
        subst this
        rfl
      exact hz ▸ hz₀
  intro G G' h
  ext z
  rw [key G z, key G' z, h]

/-- The stabilisation is injective on the simplices of every level of every value: the framed
bordisms of dimension `n` are regarded inside those of dimension `n + 1`. -/
theorem stabilisation_app_injective (n m : ℕ) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (L : SimplexCategoryᵒᵖ) :
    Function.Injective ((((PBordFrGamma.stabilisation n).app m).app K).app L) := by
  intro p p' h
  refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun β => ?_))
  · have h1 := congrArg (fun q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m
        (fun i => (K.unop i).len) L.unop.len => q.1.1 i.castSucc) h
    exact (StableStrTuple.timesInterval_I_castSucc (K := fun i => (K.unop i).len) 0 1 one_pos
      (PBordFrGamma.frameSnoc n) p i).symm.trans (h1.trans
        (StableStrTuple.timesInterval_I_castSucc (K := fun i => (K.unop i).len) 0 1 one_pos
          (PBordFrGamma.frameSnoc n) p' i))
  · have h1 := congrArg (fun q : StableStrTuple (EuclideanSpace ℝ (Fin (n + 1)))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (n + 1)))) (n + 1) (n + 1) m
        (fun i => (K.unop i).len) L.unop.len => q.1.2 β) h
    exact timesInterval_injective (PBordFrGamma.frameSnoc n) one_pos h1

/-- Non-example. The framed cube of dimension `n + 1` over the intervals from `0` to `2` is
not the image of an object under the stabilisation: in the last direction the intervals of an
image are the interval from `0` to `1`.  So the stabilisation is not surjective. -/
theorem stabilisation_app_ne_cube_two (n : ℕ)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj
      (op fun _ => ⦋0⦌)) _⦋0⦌) :
    (((PBordFrGamma.stabilisation n).app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) p ≠
      FramedPointSanity.cube (n + 1) fun _ => StabilisationSanity.twoInterval := by
  intro h
  have h1 := ((isStabilisation_stabilisation n 1 (fun _ => ⦋0⦌) 0 p).2.1 0
    (ExtSimplex.vertex 0)).2
  rw [h] at h1
  have h2 : (2 : ℝ) = 1 := h1
  norm_num at h2

/-- The source of the stabilisation, the framed bordisms of dimension `n` extended by a
constant last direction, is constant in the last direction: its slice in that direction, at
any multi-index, is a constant simplicial space, so that all its morphisms in the last
direction are identities. -/
theorem extension_slice_last (n m : ℕ) (k : Fin (n + 1) → SimplexCategory) :
    ((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).slice (Fin.last n) k =
      (Functor.const SimplexCategoryᵒᵖ).obj (((PBordFrGamma n n).obj m).obj (op (Fin.init k))) :=
  extensionFunctor_obj_slice_last _ k

/-- On the image of the stabilisation the structure maps of the framed bordisms of dimension
`n + 1` do not depend on what they do in the last direction: two maps of multi-indices that
agree in the first `n` directions act in the same way.  In particular a cell of the image has
the same source and target in the last direction: between `n`-framed bordisms the bordisms of
dimension `n + 1` of the image are identities. -/
theorem map_stabilisation_eq_of_castSucc_eq (n m : ℕ) {K K' : Fin (n + 1) → SimplexCategory}
    (f g : K' ⟶ K) (h : ∀ i : Fin n, f i.castSucc = g i.castSucc) (L : SimplexCategoryᵒᵖ)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj m).obj (op K)).obj
      L) :
    (((PBordFrGamma (n + 1) (n + 1)).obj m).map f.op).app L
        ((((PBordFrGamma.stabilisation n).app m).app (op K)).app L p) =
      (((PBordFrGamma (n + 1) (n + 1)).obj m).map g.op).app L
        ((((PBordFrGamma.stabilisation n).app m).app (op K)).app L p) := by
  have hfg : (initFunctor n).map f = (initFunctor n).map g := funext fun i => h i
  have nat : ∀ e : K' ⟶ K, (((PBordFrGamma (n + 1) (n + 1)).obj m).map e.op).app L
      ((((PBordFrGamma.stabilisation n).app m).app (op K)).app L p) =
      (((PBordFrGamma.stabilisation n).app m).app (op K')).app L
        ((((PBordFrGamma n n).obj m).map ((initFunctor n).map e).op).app L p) := fun e =>
    (congrArg (fun t => (ConcreteCategory.hom (t.app L)) p)
      (((PBordFrGamma.stabilisation n).app m).naturality e.op)).symm
  rw [nat f, nat g, hfg]

/-! ### The truncation -/

section Truncation

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (n + 1)}

/-- The map from the lifted `Γ`-object of framed bordisms, in the same universe, to the
`Γ`-object itself that forgets the lift. -/
def downMap (n : ℕ) :
    PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} ⟶
      PBordFrGamma n n where
  app _ := { app := fun _ => { app := fun _ => ↾ULift.down } }

/-- The truncation of `F` is the restriction of `F`, in the sense of
`PBordFrGamma.IsRestriction`, which lifts the bordisms to the universe of the target: the field
theory `F` of dimension `n + 1` extends its truncation. -/
theorem isRestriction_truncation (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    PBordFrGamma.IsRestriction (objMap (symmMonoidalFun.precomp (downMap (n + 1)) C) F)
      (objMap (symmMonoidalFun.precomp
        (Functor.whiskerRight (downMap n) (NUpleSimplicialSpace.extensionFunctor n)) C)
        (ExtendedTFT.truncation F)) := by
  refine ⟨_, isStabilisation_stabilisation n, ?_⟩
  let ι' : (PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0}) ⋙
        NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1) ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0} :=
    Functor.whiskerRight (PBordFrGamma.stabilisation n)
      ((Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{0, 0})
  have e : ι' ≫ downMap (n + 1) =
      Functor.whiskerRight (downMap n) (NUpleSimplicialSpace.extensionFunctor n) ≫
        PBordFrGamma.stabilisation n :=
    rfl
  have h1 := congrArg (fun f => objMap (symmMonoidalFun.precomp f C) F) e
  simp only [BoundaryTheorySanity.precomp_comp] at h1
  change IsEquivalentObj _ (objMap (symmMonoidalFun.precomp ι' C)
    (objMap (symmMonoidalFun.precomp (downMap (n + 1)) C) F)) _
  have h2 : objMap (symmMonoidalFun.precomp ι' C)
      (objMap (symmMonoidalFun.precomp (downMap (n + 1)) C) F) =
      objMap (symmMonoidalFun.precomp
        (Functor.whiskerRight (downMap n) (NUpleSimplicialSpace.extensionFunctor n)) C)
        (ExtendedTFT.truncation F) := h1
  rw [h2]
  exact IsEquivalentObj.refl _ _

/-- Every theory equivalent to the composite of `F` with a map that is the stabilisation is
equivalent to the truncation of `F`, as a symmetric monoidal functor on the `n`-framed
bordisms. -/
theorem isEquivalentObj_truncation_of_isStabilisation
    {ι : PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶
      PBordFrGamma (n + 1) (n + 1)} (hι : PBordFrGamma.IsStabilisation ι)
    {F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj}
    {Z : (symmMonoidalFun (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C).Obj}
    (h : IsEquivalentObj _ (objMap (symmMonoidalFun.precomp ι C) F) Z) :
    IsEquivalentObj
      (symmMonoidalFun (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C)
      (ExtendedTFT.truncation F) Z := by
  obtain rfl := eq_stabilisation_of_isStabilisation hι
  exact h

/-- Equivalent field theories have equivalent truncations. -/
theorem isEquivalentObj_truncation
    {F F' : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj}
    (h : IsEquivalentObj (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C) F F') :
    IsEquivalentObj
      (symmMonoidalFun (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C)
      (ExtendedTFT.truncation F) (ExtendedTFT.truncation F') :=
  IsEquivalentObj.map _ h

/-- Values. The truncation of `F` takes at a cell `p` of the `n`-framed bordisms, of any
multi-index, the value of `F` at the image of `p` under the stabilisation, the product of `p`
with the open unit interval. -/
theorem evalAt_truncation (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj k)
      _⦋0⦌)
    (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    (symmMonoidalFun.evalAt C k p).app (op ⦋0⦌) (ExtendedTFT.truncation F) =
      (symmMonoidalFun.evalAt C k
        ((((PBordFrGamma.stabilisation n).app (1 : ℕ)).app k).app (op ⦋0⦌) p)).app (op ⦋0⦌) F :=
  BoundaryTheorySanity.evalAt_objMap_precomp _ C k p F

/-- The truncation of `F` takes at an object `x` of the `n`-framed bordisms the value of `F`
at the image of `x` under the stabilisation. -/
theorem evalObj_truncation
    (x : NUpleSimplicialSpace.Obj
      ((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)))
    (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    (symmMonoidalFun.evalObj C x).app (op ⦋0⦌) (ExtendedTFT.truncation F) =
      (symmMonoidalFun.evalObj C
        (objMap ((PBordFrGamma.stabilisation n).app (1 : ℕ)) x)).app (op ⦋0⦌) F :=
  BoundaryTheorySanity.evalObj_objMap_precomp _ C x F

/-- The value at the point. The truncation of `F` takes at the `n`-framed point the value of
`F` at the `(n + 1)`-framed point. -/
theorem evalObj_truncation_point
    (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj) :
    (symmMonoidalFun.evalObj C (PBordFrGamma.point n :
        NUpleSimplicialSpace.Obj
          ((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)))).app
        (op ⦋0⦌) (ExtendedTFT.truncation F) =
      (symmMonoidalFun.evalObj C (PBordFrGamma.point (n + 1))).app (op ⦋0⦌) F :=
  (evalObj_truncation _ F).trans
    (congrArg (fun x => (symmMonoidalFun.evalObj C x).app (op ⦋0⦌) F)
      (objMap_stabilisation_point n))

/-- Example. The truncation of the functor of a natural transformation `G` from the
`(n + 1)`-framed bordisms is the functor of the composite of the stabilisation and `G`. -/
theorem truncation_ofNatTrans (G : PBordFrGamma (n + 1) (n + 1) ⟶ C) :
    ExtendedTFT.truncation (symmMonoidalFun.ofNatTrans G) =
      symmMonoidalFun.ofNatTrans (PBordFrGamma.stabilisation n ≫ G) :=
  BoundaryTheorySanity.objMap_precomp_ofNatTrans _ G

/-- The truncation of a constant functor is the constant functor at the same vertex. -/
theorem truncation_constObj {K : SSet.{0}} (v : K _⦋0⦌) :
    ExtendedTFT.truncation (symmMonoidalFun.constObj (PBordFrGamma (n + 1) (n + 1)) v) =
      symmMonoidalFun.constObj (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) v :=
  BoundaryTheorySanity.objMap_precomp_constObj _ v

/-- The truncation tells the functors constant at different vertices apart: their truncations
take different values at the `n`-framed point. -/
theorem truncation_constObj_injective {K : SSet.{0}} {v v' : K _⦋0⦌}
    (h : ExtendedTFT.truncation (n := n)
        (symmMonoidalFun.constObj (PBordFrGamma (n + 1) (n + 1)) v) =
      ExtendedTFT.truncation (symmMonoidalFun.constObj (PBordFrGamma (n + 1) (n + 1)) v')) :
    v = v' := by
  rw [truncation_constObj, truncation_constObj] at h
  exact symmMonoidalFun.constObj_injective
    (A := PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n)
    (PBordFrGamma.point n : NUpleSimplicialSpace.Obj ((PBordFrGamma n n).obj (1 : ℕ))) h

/-- The truncation of the trivial field theory at a unit `u`, the functor that is constant at
the unit cells of `u`, is the trivial field theory of dimension `n` at `u`. -/
theorem truncation_unitObj (u : (C.obj (0 : ℕ)).Obj) :
    ExtendedTFT.truncation (symmMonoidalFun.unitObj (PBordFrGamma (n + 1) (n + 1)) C u) =
      symmMonoidalFun.unitObj (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C
        u := by
  have h := truncation_ofNatTrans (unitTransFrom (PBordFrGamma (n + 1) (n + 1)) C u)
  rwa [comp_unitTransFrom] at h

/-- The truncation of a trivial field theory of dimension `n + 1` is trivial. -/
theorem isTrivialTheory_truncation {F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj}
    (hF : symmMonoidalFun.IsTrivialTheory F) :
    symmMonoidalFun.IsTrivialTheory (ExtendedTFT.truncation F) := by
  obtain ⟨u, hu⟩ := (TrivialTheorySanity.isTrivialTheory_iff F).1 hF
  refine (TrivialTheorySanity.isTrivialTheory_iff _).2 ⟨u, ?_⟩
  rw [← truncation_unitObj u]
  -- equivalent field theories have equivalent truncations
  first
    | exact isEquivalentObj_truncation hu
    | exact truncation_isEquivalentObj hu
    | exact hu.truncation
    | exact truncation_congr hu
    | exact hu.map _
    | exact hu.objMap _
    | (apply isEquivalentObj_truncation; exact hu)
    | (apply IsEquivalentObj.map; exact hu)
    | (apply IsEquivalentObj.objMap; exact hu)
    | (apply isEquivalentObj_objMap; exact hu)
    | (apply isEquivalentObj_map; exact hu)
    | (apply objMap_isEquivalentObj; exact hu)
    | (obtain ⟨φ, hφ⟩ : ∃ φ : symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C ⟶
          symmMonoidalFun (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n) C,
          ∀ G, ExtendedTFT.truncation G = objMap φ G := ⟨_, fun _ => rfl⟩
       rw [hφ, hφ]
       obtain ⟨i⟩ := hu
       exact ⟨(hoCat.map φ).mapIso i⟩)

/-- The setting of the source.  Every symmetric monoidal complete `(n + 1)`-fold Segal space
`C` is the target of a framed field theory of dimension `n + 1`, the trivial one at an object
`u` of the weakly contractible space `C⟨0⟩`; its truncation is the trivial field theory of
dimension `n` at `u`, which takes at every object of the `n`-framed bordisms the unit object
of `C` that is the image of `u` in `C⟨1⟩`. -/
theorem exists_truncation_of_isSymmetricMonoidalComplete
    (hC : IsSymmetricMonoidalComplete C) :
    ∃ (u : (C.obj (0 : ℕ)).Obj) (F : (symmMonoidalFun (PBordFrGamma (n + 1) (n + 1)) C).Obj),
      ExtendedTFT.truncation F =
          symmMonoidalFun.unitObj (PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n)
            C u ∧
        ∀ x, (symmMonoidalFun.evalObj C x).app (op ⦋0⦌) (ExtendedTFT.truncation F) =
          gammaBase C u (1 : ℕ) := by
  have hw := GammaCompleteSanity.isWeakEquivalence_obj_zero_to_stdSimplex_zero hC
    (op (zeroIndex (n + 1))) (SSet.stdSimplex.isTerminalObj₀.from _)
  obtain ⟨c, -⟩ := hw.bijective_mapπ₀.2 (SSet.π₀.mk (SSet.stdSimplex.obj₀Equiv.symm 0))
  obtain ⟨u, -⟩ := SSet.π₀.mk_surjective c
  exact ⟨u, symmMonoidalFun.unitObj (PBordFrGamma (n + 1) (n + 1)) C u, truncation_unitObj u,
    fun x => (congrArg (fun Z => (symmMonoidalFun.evalObj C x).app (op ⦋0⦌) Z)
      (truncation_unitObj u)).trans (TrivialTheorySanity.evalObj_unitObj _ C u x)⟩

end Truncation

/-! ### The tautological field theory -/

/-- Example. The truncation of the tautological field theory, the identity functor of the
`(n + 1)`-framed bordisms, is the functor of the stabilisation. -/
theorem truncation_ofNatTrans_id (n : ℕ) :
    ExtendedTFT.truncation (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 1) (n + 1)))) =
      symmMonoidalFun.ofNatTrans (PBordFrGamma.stabilisation n) := by
  rw [truncation_ofNatTrans, Category.comp_id]

/-- The truncation of the tautological field theory takes at a cell `p` of the `n`-framed
bordisms the product of `p` with the open unit interval as its value. -/
theorem evalAt_truncation_ofNatTrans_id (n : ℕ) (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj k)
      _⦋0⦌) :
    (symmMonoidalFun.evalAt (PBordFrGamma (n + 1) (n + 1)) k p).app (op ⦋0⦌)
        (ExtendedTFT.truncation
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 1) (n + 1))))) =
      (((PBordFrGamma.stabilisation n).app (1 : ℕ)).app k).app (op ⦋0⦌) p := by
  rw [truncation_ofNatTrans_id]
  exact MonoidalFunSanity.evalAt_ofNatTrans _ k p

/-- The truncation of the tautological field theory is not constant: it takes different values
at different cells of one multi-index, and at the `n`-framed point and at the empty bordism it
takes the `(n + 1)`-framed point and the empty bordism. -/
theorem evalAt_truncation_ofNatTrans_id_injective (n : ℕ)
    (k : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Function.Injective fun p : (((PBordFrGamma n n ⋙
        NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj k) _⦋0⦌ =>
      (symmMonoidalFun.evalAt (PBordFrGamma (n + 1) (n + 1)) k p).app (op ⦋0⦌)
        (ExtendedTFT.truncation
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 1) (n + 1))))) := by
  intro p p' h
  refine stabilisation_app_injective n 1 k (op ⦋0⦌) ?_
  exact (evalAt_truncation_ofNatTrans_id n k p).symm.trans
    (h.trans (evalAt_truncation_ofNatTrans_id n k p'))

/-- The framing and the intervals of a value. At a cell `p` the truncation of the tautological
field theory takes as its value the product of `p` with the open unit interval in the sense of
`PBordFrGamma.IsStabilisation.IsProduct`: the new interval runs from `0` to `1` and its
coordinate vector is the last vector of the frame, with the positive sign. -/
theorem isProduct_evalAt_truncation_ofNatTrans_id (n : ℕ)
    (L : Fin (n + 1) → SimplexCategory)
    (p : (((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)).obj
      (op L)) _⦋0⦌) :
    PBordFrGamma.IsStabilisation.IsProduct p
      ((symmMonoidalFun.evalAt (PBordFrGamma (n + 1) (n + 1)) (op L) p).app (op ⦋0⦌)
        (ExtendedTFT.truncation
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 1) (n + 1)))))) := by
  rw [evalAt_truncation_ofNatTrans_id]
  exact isStabilisation_stabilisation n 1 L 0 p

/-- The truncation of the tautological field theory sends the `n`-framed point, the open unit
cube framed by its coordinates, to the `(n + 1)`-framed point. -/
theorem evalObj_truncation_ofNatTrans_id_point (n : ℕ) :
    (symmMonoidalFun.evalObj (PBordFrGamma (n + 1) (n + 1)) (PBordFrGamma.point n :
        NUpleSimplicialSpace.Obj
          ((PBordFrGamma n n ⋙ NUpleSimplicialSpace.extensionFunctor n).obj (1 : ℕ)))).app
        (op ⦋0⦌) (ExtendedTFT.truncation
          (symmMonoidalFun.ofNatTrans (𝟙 (PBordFrGamma (n + 1) (n + 1))))) =
      PBordFrGamma.point (n + 1) := by
  refine (evalObj_truncation_point _).trans ?_
  rw [symmMonoidalFun.evalObj_eq]
  exact coherentNat.evalAt_ofNatTrans _ _ _

/-! ### The dimension of the source -/

/-- In the dimension of the source, for the `3`-framed bordisms and the discrete space of the
truth values, the truncations `τ_{≤2}` of the functors constant at `true` and at `false` are
different field theories of dimension `2`. -/
theorem truncation_constObj_true_ne_false :
    ExtendedTFT.truncation (n := 2)
        (symmMonoidalFun.constObj (PBordFrGamma 3 3) (K := discrete.obj Bool) true) ≠
      ExtendedTFT.truncation
        (symmMonoidalFun.constObj (PBordFrGamma 3 3) (K := discrete.obj Bool) false) :=
  fun h => Bool.noConfusion (truncation_constObj_injective h)

/-- In the dimension and the setting of the source.  A commutative monoid `M`, as a symmetric
monoidal `3`-fold category with only identity morphisms, is a symmetric monoidal complete
`3`-fold Segal space.  With values in it, the truncation `τ_{≤2} F` of a `3`-framed field
theory `F` takes at the `2`-framed point the value of `F` at the `3`-framed point, an element
of `M`, and the truncation of the trivial field theory takes the value `0` at every object. -/
theorem truncation_monoidGamma_three (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete (monoidGamma 3 M) ∧
      (∀ F : (symmMonoidalFun (PBordFrGamma 3 3) (monoidGamma 3 M)).Obj,
        (symmMonoidalFun.evalObj (monoidGamma 3 M) (PBordFrGamma.point 2 :
            NUpleSimplicialSpace.Obj
              ((PBordFrGamma 2 2 ⋙ NUpleSimplicialSpace.extensionFunctor 2).obj (1 : ℕ)))).app
            (op ⦋0⦌) (ExtendedTFT.truncation F) =
          (symmMonoidalFun.evalObj (monoidGamma 3 M) (PBordFrGamma.point 3)).app (op ⦋0⦌) F) ∧
      ∀ x, (symmMonoidalFun.evalObj (monoidGamma 3 M) x).app (op ⦋0⦌)
          (ExtendedTFT.truncation (symmMonoidalFun.unitObj (PBordFrGamma 3 3) (monoidGamma 3 M)
            fun i : Fin 0 => i.elim0)) = fun _ : Fin 1 => (0 : M) :=
  ⟨GammaCompleteSanity.isSymmetricMonoidalComplete_monoidGamma 3 M,
    fun F => evalObj_truncation_point F,
    fun x => TrivialTheorySanity.evalObj_eq_zero_of_isTrivialTheory_monoidGamma M
      (isTrivialTheory_truncation (TrivialTheorySanity.isTrivialTheory_unitObj _ _ _)) x⟩

end Bordism.TruncationSanity
