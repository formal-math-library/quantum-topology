import Canon.Bordism.Higher.HomBord
import Canon.Bordism.Higher.EmptyBordism.Sanity
import Canon.HigherCat.GammaComplete.Sanity
import Canon.HigherCat.SymmMonoidalFunctor.Sanity
import Canon.Lemmas.Bordism.Higher.ConstFunctorSpace
import Canon.Lemmas.Bordism.Higher.NonemptyClosed
import Canon.Lemmas.Bordism.Higher.PointCountClosed
import Canon.Lemmas.HigherCat.CoherentIntoCodiscrete
import Canon.Lemmas.HigherCat.CoherentYoneda
import Canon.Lemmas.HigherCat.DualizableExamples
import Canon.Lemmas.HigherCat.OrderedMonoidNerve

/-!
# Tests for the higher category of field theories

* The objects of `Hom(Bord_n, C)` are the symmetric monoidal functors from the bordisms to `C`,
  and the commutative monoids used as targets below are symmetric monoidal complete `n`-fold
  Segal spaces: symmetric monoidal `(∞, n)`-categories with only identity morphisms.
* Examples. Every strict map of `Γ`-objects out of the bordisms is a field theory, whose value
  at a bordism is its image; the identity is the tautological field theory with values in the
  bordism category, with value `W` at `W`; and every commutative monoid receives the trivial
  field theory, with value `0` at every bordism.
* A field theory with values in a commutative monoid is additive under disjoint union, at the
  cells of every multi-index, and its value at the empty bordism is `0`.  For instance its value
  at the disjoint union of the cup and a line, two bordisms of dimension one, is the sum of its
  values at the cup and at the line.  In dimension one the tautological theory has different
  values at the cup and at the line.
* A field theory that is not the zero theory, in dimension zero.  The bordisms of dimension
  zero are the closed manifolds of dimension zero embedded in `ℝ^∞`, and an idempotent element
  `c` of a commutative monoid gives the field theory with the value `c` at every such manifold
  that is not empty and `0` at the empty one.  With values in the extended natural numbers and
  `c = ⊤`, its value at the point at the origin is `⊤`, so a field theory need not take the same
  value at all bordisms.
* The field theory that counts points, in dimension zero: every element `c` of a commutative
  monoid gives the field theory sending `k` points to `k • c`, so with values in the natural
  numbers there is one with the value `1` at a point.
* Non-examples. The assignment of `1` to every bordism is not a field theory with values in the
  natural numbers, and there is no field theory with values in a target without objects.
* Morphisms. When the objects of the target form a space with only constant paths, the
  evaluation at an object of the bordism category is strictly compatible with the maps from the
  cells of a multi-index to the objects.  Hence all the corners of a cell of `Hom(Bord_n, C)`,
  in particular the source and the target of a natural transformation, have the same value at
  every object when `C` is a commutative monoid, which has only identity morphisms.
* In every dimension every field theory has identity cells of every multi-index.
* Natural transformations, in dimension one.  The cells of multi-index `(1)` of `Hom(Bord_1, C)`
  are the natural transformations between field theories, from the corner at `0` to the corner
  at `1`, and every field theory has its identity transformation.  A partially ordered
  commutative monoid `M`, with a morphism from `a` to `b` exactly when `a ≤ b`, is a symmetric
  monoidal complete Segal space whose morphisms need not be identities.  With values in it, the
  component at an object `W` of a transformation from `Z₀` to `Z₁` is a morphism from `Z₀(W)`
  to `Z₁(W)`: so `Z₀(W) ≤ Z₁(W)`, and two field theories joined by transformations in both
  directions have the same values.
* Transformations whose components are not identities.  With values in the nerve of a preorder
  `P`, placed constantly in the direction of Segal's category (a target that is not symmetric
  monoidal), the field theories constant at `x` and at `y` are joined by a transformation from
  the first to the second exactly when `x ≤ y`.
* Field theories are homotopy coherent, not strict.  With values in the contractible groupoid on
  two objects, a symmetric monoidal `(∞, n)`-category equivalent to the trivial one, some field
  theory of dimension zero takes one value at the point and the other at the empty manifold,
  although every strict map of `Γ`-objects takes one value at both; and two field theories of
  dimension one with different values at the empty manifold are joined by a transformation,
  whose components are isomorphisms that are not identities, as in an `(∞, n)`-category with
  isomorphic objects they have to be allowed to be.
-/

namespace HigherBord

namespace HomBordSanity

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat

open homBord

variable {n : ℕ}

/-! ### Objects -/

/-- The objects of `Hom(Bord_n, C)` are the symmetric monoidal functors from the `Γ`-object of
`n`-dimensional bordisms to `C`. -/
theorem obj_eq_symmMonoidalFunctor (n : ℕ) (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n) :
    (homBord n C).Obj = SymmMonoidalFunctor (PBordGamma n n) C :=
  rfl

/-- The commutative monoids used as targets below are symmetric monoidal complete `n`-fold Segal
spaces, so that the field theories with values in them are of the kind the source speaks of. -/
theorem isSymmetricMonoidalComplete_target (n : ℕ) (M : Type) [AddCommMonoid M] :
    IsSymmetricMonoidalComplete ((gammaConst n).obj (AddCommMonCat.of M)) :=
  SymmMonoidalFunctorSanity.isSymmetricMonoidalComplete_gammaConst n M

/-! ### Examples -/

/-- Every strict map `F` of `Γ`-objects from the bordisms to `C` is a field theory, whose value
at a bordism `p` is the image of `p` under `F`. -/
theorem value_ofNatTrans {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (F : PBordGamma n n ⟶ C)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : (((PBordGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value (C := C) (symmMonoidalFun.ofNatTrans F) K p =
      ((F.app (1 : ℕ)).app K).app (op ⦋0⦌) p :=
  MonoidalFunSanity.evalAt_ofNatTrans F K p

/-- The tautological field theory, with values in the bordism category itself: the identity
functor has the value `p` at every bordism `p`. -/
theorem value_id (K : (Fin n → SimplexCategory)ᵒᵖ)
    (p : (((PBordGamma n n).obj (1 : ℕ)).obj K) _⦋0⦌) :
    value (C := PBordGamma n n) (symmMonoidalFun.ofNatTrans (𝟙 (PBordGamma n n))) K p = p :=
  MonoidalFunSanity.evalAt_ofNatTrans_id (PBordGamma n n) K p

/-- The strict map of `Γ`-objects from the bordisms to a commutative monoid with all components
zero. -/
def zeroTrans (n : ℕ) (M : Type) [AddCommMonoid M] :
    PBordGamma n n ⟶ (gammaConst n).obj (AddCommMonCat.of M) where
  app m :=
    { app := fun K =>
        { app := fun q => ↾fun _ => (fun _ => 0 : Fin m → M)
          naturality := fun _ _ _ => rfl }
      naturality := fun _ _ _ => rfl }
  naturality m m' f := by
    ext K q x
    funext j
    change (0 : M) = gammaPush f.hom.toFun (fun _ => (0 : M)) j
    simp [gammaPush]

/-- Every commutative monoid receives the trivial field theory, whose value at every bordism is
`0`. -/
theorem exists_value_zero (n : ℕ) (M : Type) [AddCommMonoid M] :
    ∃ Z : (homBord n ((gammaConst n).obj (AddCommMonCat.of M))).Obj,
      ∀ K p, gammaConst.toElement (value Z K p) = 0 :=
  ⟨symmMonoidalFun.ofNatTrans (zeroTrans n M), fun K p =>
    congrArg gammaConst.toElement (value_ofNatTrans (zeroTrans n M) K p)⟩

/-- In dimension zero, an idempotent element `c` of a commutative monoid `M` gives a field
theory with values in `M`: its value at a closed manifold of dimension zero embedded in `ℝ^∞`
is `c` when the manifold is not empty and `0` when it is empty. -/
theorem exists_value_nonempty {M : Type} [AddCommMonoid M] (c : M) (hc : c + c = c) :
    ∃ Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of M))).Obj,
      ∀ p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)),
        gammaConst.toElement (value Z (op (zeroIndex 0)) p) =
          open Classical in if (PBordGamma.total p 0).Nonempty then c else 0 :=
  ⟨symmMonoidalFun.ofNatTrans (PBordGamma.nonemptyTrans 0 c hc), fun p =>
    congrArg gammaConst.toElement (value_ofNatTrans (PBordGamma.nonemptyTrans 0 c hc) _ p)⟩

/-- A field theory that is not the zero theory.  With values in the extended natural numbers,
a symmetric monoidal complete target, there is a field theory of dimension zero whose value at
the point at the origin of `ℝ^∞` is `⊤`, while its value at the empty bordism is `0`. -/
theorem exists_value_point_eq_top :
    ∃ (Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of ℕ∞))).Obj)
      (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ))),
      PBordGamma.total p 0 = {x | x.1 = 0} ∧
        gammaConst.toElement (value Z (op (zeroIndex 0)) p) = ⊤ ∧
        gammaConst.toElement (value Z (op (zeroIndex 0)) (PBordGamma.empty 0 0 1)) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_nonempty (⊤ : ℕ∞) (top_add _)
  obtain ⟨p, hp⟩ := (PBordGammaSanity.exists_point_iff 0 (op (zeroIndex 0))).2 rfl
  refine ⟨Z, p, hp, (hZ p).trans (if_pos ?_), (hZ _).trans (if_neg ?_)⟩
  · rw [hp]
    exact ⟨(0, 0, ExtSimplex.vertex 0), rfl⟩
  · exact fun ⟨z, hz⟩ => hz

/-- A field theory need not take the same value at all bordisms: in dimension zero, with
values in the extended natural numbers, some field theory has different values at some bordism
and at the empty bordism. -/
theorem exists_value_ne_value_empty :
    ∃ (Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of ℕ∞))).Obj)
      (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ))),
      gammaConst.toElement (value Z (op (zeroIndex 0)) p) ≠
        gammaConst.toElement (value Z (op (zeroIndex 0)) (PBordGamma.empty 0 0 1)) := by
  obtain ⟨Z, p, -, h1, h0⟩ := exists_value_point_eq_top
  exact ⟨Z, p, by rw [h1, h0]; exact ENat.top_ne_zero⟩

/-! ### Values in a commutative monoid -/

section Monoid

variable {M : Type} [AddCommMonoid M]

/-- A field theory with values in a commutative monoid is additive under disjoint union, at the
cells of every multi-index: for a pair `p` of disjoint bordisms, its value at their union, the
image of `p` under the fold map of Segal's category, is the sum of its values at the two
entries of `p`, the images of `p` under the two Segal morphisms. -/
theorem value_union (Z : (homBord n ((gammaConst n).obj (AddCommMonCat.of M))).Obj)
    (K : (Fin n → SimplexCategory)ᵒᵖ) (p : (((PBordGamma n n).obj (2 : ℕ)).obj K) _⦋0⦌) :
    gammaConst.toElement
        (value Z K ((((PBordGamma n n).map SegalGamma.fold).app K).app (op ⦋0⦌) p)) =
      gammaConst.toElement (value Z K
        ((((PBordGamma n n).map (SegalGamma.segalMorphism 2 0)).app K).app (op ⦋0⦌) p)) +
      gammaConst.toElement (value Z K
        ((((PBordGamma n n).map (SegalGamma.segalMorphism 2 1)).app K).app (op ⦋0⦌) p)) := by
  have key : ∀ γ : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ), _ :=
    fun γ => MonoidalFunSanity.evalAt_map_apply γ K (hasConstantPaths_discrete _) p Z
  have e : ∀ β : Fin 2, gammaConst.toElement (value Z K
      ((((PBordGamma n n).map (SegalGamma.segalMorphism 2 β)).app K).app (op ⦋0⦌) p)) = _ :=
    fun β => (congrArg gammaConst.toElement (key (SegalGamma.segalMorphism 2 β))).trans
      (congrFun (gammaConst_map_segalMorphism 2 β _ _ _) 0)
  exact ((congrArg gammaConst.toElement (key SegalGamma.fold)).trans
    (congrFun (gammaConst_map_fold _ _ _) 0)).trans (congrArg₂ (· + ·) (e 0).symm (e 1).symm)

/-- The value at the empty bordism of a field theory with values in a commutative monoid is
`0`. -/
theorem value_empty (Z : (homBord n ((gammaConst n).obj (AddCommMonCat.of M))).Obj) :
    gammaConst.toElement (value Z (op (zeroIndex n)) (PBordGamma.empty n n 1)) = 0 := by
  have key := MonoidalFunSanity.evalAt_map_apply SegalGamma.fromZero (op (zeroIndex n))
    (hasConstantPaths_discrete _) (PBordGamma.empty n n 0) Z
  exact (congrArg (fun q => gammaConst.toElement (value Z (op (zeroIndex n)) q))
      (EmptyBordismSanity.map_empty n n SegalGamma.fromZero).symm).trans
    ((congrArg gammaConst.toElement key).trans (congrFun (gammaConst_map_fromZero _ _ _) 0))

end Monoid

/-- The value of a field theory of dimension one with values in a commutative monoid at the
disjoint union of the cup and a vertical line beside it is the sum of its values at the cup and
at the line. -/
theorem exists_value_cup_line {M : Type} [AddCommMonoid M]
    (Z : (homBord 1 ((gammaConst 1).obj (AddCommMonCat.of M))).Obj) :
    ∃ W₀ W₁ W : (((PBordGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
      PBordGamma.total W₀ 0 =
        {x | (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} ∧
      PBordGamma.total W₁ 0 =
        {x | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} ∧
      PBordGamma.total W 0 = PBordGamma.total W₀ 0 ∪ PBordGamma.total W₁ 0 ∧
      gammaConst.toElement (value Z _ W) =
        gammaConst.toElement (value Z _ W₀) + gammaConst.toElement (value Z _ W₁) := by
  obtain ⟨p, h0, h1⟩ := PBordGammaSanity.exists_cup_pair
  have e0 := PBordGammaSanity.map_segalMorphism p 0
  have e1 := PBordGammaSanity.map_segalMorphism p 1
  exact ⟨_, _, _, e0.trans h0, e1.trans h1,
    ((PBordGammaSanity.map_fold p).2.trans (congrArg₂ (· ∪ ·) e0.symm e1.symm) :),
    value_union Z _ p⟩

/-- A field theory of dimension one can have different values at two morphisms of the bordism
category: the tautological theory, with values in the bordism category itself, sends the cup and
the vertical line beside it to different cells. -/
theorem exists_value_cup_ne_value_line :
    ∃ (Z : (homBord 1 (PBordGamma 1 1)).Obj)
      (W₀ W₁ : (((PBordGamma 1 1).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌),
      PBordGamma.total W₀ 0 =
          {x | (x.2.1 0 = 1 / 2 + 2 * x.1 0 ^ 2 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} ∧
        PBordGamma.total W₁ 0 =
          {x | (x.1 0 = 1 ∧ 0 < x.2.1 0 ∧ x.2.1 0 < 1) ∧ ∀ i ≥ 1, x.1 i = 0} ∧
        value Z _ W₀ ≠ value Z _ W₁ := by
  obtain ⟨W₀, W₁, -, h₀, h₁, -, -⟩ := exists_value_cup_line
    (symmMonoidalFun.ofNatTrans (zeroTrans 1 ℕ))
  refine ⟨symmMonoidalFun.ofNatTrans (𝟙 _), W₀, W₁, h₀, h₁, fun h => ?_⟩
  rw [value_id, value_id] at h
  have hm : ((0 : ℕ → ℝ), ((fun _ => 1 / 2 : Fin 1 → ℝ), ExtSimplex.vertex 0)) ∈
      PBordGamma.total W₀ 0 := by
    rw [h₀]
    exact ⟨⟨by norm_num, by norm_num⟩, fun i _ => rfl⟩
  rw [h, h₁] at hm
  exact absurd hm.1.1 (by norm_num)

/-! ### The field theory that counts points -/

/-- In dimension zero every element `c` of a commutative monoid gives the field theory that counts
points: a manifold of dimension zero has finitely many points, and the value at it is the
multiple of `c` by their number. -/
theorem exists_value_eq_card_nsmul {M : Type} [AddCommMonoid M] (c : M) :
    ∃ Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of M))).Obj,
      ∀ p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)),
        (PBordGamma.total p 0).Finite ∧
          gammaConst.toElement (value Z (op (zeroIndex 0)) p) =
            (PBordGamma.total p 0).ncard • c := by
  refine ⟨symmMonoidalFun.ofNatTrans (PBordGamma.countTrans c), fun p => ?_⟩
  have hs : TotalInf.vertexSlice (PBordGamma.total p 0) = PBordGamma.total p 0 := by
    exact Set.inter_eq_left.2 fun z _ => Subsingleton.elim (α := ExtSimplex 0) _ _
  refine ⟨hs ▸ StablePBordTuple.finite_vertexSlice p 0, ?_⟩
  rw [← hs]
  exact congrArg gammaConst.toElement (value_ofNatTrans (PBordGamma.countTrans c) _ p)

/-- The standard example: for every element `c` of a commutative monoid, such as `1` in the
natural numbers or `-1` in the integers, some field theory has the value `c` at the point at
the origin, and then `0` at the empty bordism. -/
theorem exists_value_point_eq {M : Type} [AddCommMonoid M] (c : M) :
    IsSymmetricMonoidalComplete ((gammaConst 0).obj (AddCommMonCat.of M)) ∧
      ∃ (Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of M))).Obj)
        (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ))),
        PBordGamma.total p 0 = {x | x.1 = 0} ∧
          gammaConst.toElement (value Z (op (zeroIndex 0)) p) = c ∧
          gammaConst.toElement (value Z (op (zeroIndex 0)) (PBordGamma.empty 0 0 1)) = 0 := by
  obtain ⟨Z, hZ⟩ := exists_value_eq_card_nsmul c
  obtain ⟨p, hp⟩ := (PBordGammaSanity.exists_point_iff 0 (op (zeroIndex 0))).2 rfl
  refine ⟨isSymmetricMonoidalComplete_target 0 M, Z, p, hp, ?_, value_empty Z⟩
  have h : PBordGamma.total p 0 =
      {((0 : ℕ → ℝ), (fun i => i.elim0), ExtSimplex.vertex 0)} := by
    rw [hp]
    ext x
    constructor
    · intro hx
      exact Prod.ext hx
        (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim (α := ExtSimplex 0) _ _))
    · rintro rfl
      rfl
  rw [(hZ p).2, h, Set.ncard_singleton, one_smul]

/-- The theory that counts points separates from the theories of idempotents: with values in the
natural numbers some field theory of dimension zero has the value `1` at a point. -/
theorem exists_value_point_eq_one_nat :
    ∃ (Z : (homBord 0 ((gammaConst 0).obj (AddCommMonCat.of ℕ))).Obj)
      (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ))),
      PBordGamma.total p 0 = {x | x.1 = 0} ∧
        gammaConst.toElement (value Z (op (zeroIndex 0)) p) = 1 := by
  obtain ⟨-, Z, p, hp, h1, -⟩ := exists_value_point_eq (1 : ℕ)
  exact ⟨Z, p, hp, h1⟩

/-! ### Non-examples -/

/-- The assignment of `1` to every bordism is not a field theory with values in the natural
numbers: the empty bordism, the unit of disjoint union, has to go to `0`. -/
theorem not_exists_value_one (n : ℕ) :
    ¬ ∃ Z : (homBord n ((gammaConst n).obj (AddCommMonCat.of ℕ))).Obj,
      ∀ K p, gammaConst.toElement (value Z K p) = 1 :=
  fun ⟨Z, h⟩ => absurd ((h _ _).symm.trans (value_empty Z)) one_ne_zero

/-- There is no field theory with values in the `Γ`-object without objects: the empty bordism
would have a value. -/
theorem isEmpty_obj_empty (n : ℕ) :
    IsEmpty (homBord n ((Functor.const SegalGamma).obj
      (NUpleSimplicialSpace.const n (discrete.obj PEmpty)))).Obj :=
  ⟨fun Z => PEmpty.elim (value Z (op (zeroIndex n)) (PBordGamma.empty n n 1))⟩

/-! ### Morphisms -/

/-- When the objects of the target form a space with only constant paths, the evaluation at
an object `p` of the bordism category is strictly compatible with a map `f` from the cells of
a multi-index `K` to the objects: the value at `p` of the corner of a cell picked by `f` is the
corner picked by `f` of the value of the cell at `p` under the evaluation functor. -/
theorem map_comp_evalObj {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (hC : HasConstantPaths ((C.obj (1 : ℕ)).obj (op (zeroIndex n))))
    (p : NUpleSimplicialSpace.Obj ((PBordGamma n n).obj (1 : ℕ))) {K : (Fin n → SimplexCategory)ᵒᵖ}
    (f : K ⟶ op (zeroIndex n)) :
    (homBord n C).map f ≫ symmMonoidalFun.evalAt C (op (zeroIndex n)) p =
      coherentNat.component (symmMonoidalFun.eval C p) K ≫ (C.obj (1 : ℕ)).map f := by
  obtain ⟨H, h0, h1⟩ := MonoidalFunSanity.component_eval_homotopy C p f
  have hc := hC.lift_const_comp_eq ((β_ _ _).hom ≫ H)
    (SSet.stdSimplex.obj₀Equiv.symm 1) (SSet.stdSimplex.obj₀Equiv.symm 0)
  rw [← Category.assoc, ← Category.assoc, lift_braiding_hom, lift_braiding_hom] at hc
  rw [← MonoidalFunSanity.evalObj_eq_evalAt]
  exact h1.symm.trans (hc.trans h0)

/-- All the corners of a cell of the higher category of field theories with values in a
commutative monoid have the same value at every object: in particular a natural transformation
between two such field theories exists only if they agree on objects, the target having only
identity morphisms. -/
theorem value_corner_eq {M : Type} [AddCommMonoid M] (K : (Fin n → SimplexCategory)ᵒᵖ)
    (η : ((homBord n ((gammaConst n).obj (AddCommMonCat.of M))).obj K) _⦋0⦌)
    (f g : K ⟶ op (zeroIndex n)) (p : NUpleSimplicialSpace.Obj ((PBordGamma n n).obj (1 : ℕ))) :
    gammaConst.toElement (value
        (((homBord n ((gammaConst n).obj (AddCommMonCat.of M))).map f).app (op ⦋0⦌) η)
        (op (zeroIndex n)) p) =
      gammaConst.toElement (value
        (((homBord n ((gammaConst n).obj (AddCommMonCat.of M))).map g).app (op ⦋0⦌) η)
        (op (zeroIndex n)) p) := by
  have key : ∀ f : K ⟶ op (zeroIndex n), _ := fun f => congrArg
    (fun φ => gammaConst.toElement (φ.app (op ⦋0⦌) η))
    (map_comp_evalObj (hasConstantPaths_discrete _) p f)
  exact (key f).trans (key g).symm

/-! ### Natural transformations -/

/-- The source of a natural transformation `η` between field theories of dimension one
with values in `C`, a cell of multi-index `(1)` of `Hom(Bord_1, C)`: the field theory at its
corner `0`. -/
def source {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (η : ((homBord 1 C).obj (op fun _ => ⦋1⦌)) _⦋0⦌) : (homBord 1 C).Obj :=
  ((homBord 1 C).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).app (op ⦋0⦌) η

/-- The target of a natural transformation `η` between field theories of dimension one
with values in `C`: the field theory at its corner `1`. -/
def target {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (η : ((homBord 1 C).obj (op fun _ => ⦋1⦌)) _⦋0⦌) : (homBord 1 C).Obj :=
  ((homBord 1 C).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).app (op ⦋0⦌) η

/-- In every dimension `n` every field theory `Z` has its identity cell of every multi-index
`K`: a cell of `Hom(Bord_n, C)` all of whose corners are `Z`.  For `n = 2` this gives the identity
2-morphism of multi-index `(1, 1)` of every field theory. -/
theorem exists_forall_corner_eq {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}
    (Z : (homBord n C).Obj) (k : Fin n → SimplexCategory) :
    ∃ η : ((homBord n C).obj (op k)) _⦋0⦌,
      ∀ f : op k ⟶ op (zeroIndex n), ((homBord n C).map f).app (op ⦋0⦌) η = Z := by
  refine ⟨((homBord n C).map (toZero k).op).app (op ⦋0⦌) Z, fun f => ?_⟩
  have key : (homBord n C).map (toZero k).op ≫ (homBord n C).map f = 𝟙 _ := by
    rw [← Functor.map_comp, ← (homBord n C).map_id]
    exact congrArg _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  exact congrArg (fun φ => φ.app (op ⦋0⦌) Z) key

/-- Every field theory `Z` of dimension one has its identity transformation: the degenerate
cell of multi-index `(1)` at `Z` has source `Z` and target `Z`. -/
theorem exists_source_eq_target {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1}
    (Z : (homBord 1 C).Obj) :
    ∃ η : ((homBord 1 C).obj (op fun _ => ⦋1⦌)) _⦋0⦌, source η = Z ∧ target η = Z := by
  have key : ∀ i : Fin 2, ((homBord 1 C).map (toZero fun _ : Fin 1 => ⦋1⦌).op ≫
      (homBord 1 C).map (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i)) = 𝟙 _ :=
    fun i => by
      rw [← Functor.map_comp, ← (homBord 1 C).map_id]
      exact congrArg _ (Quiver.Hom.unop_inj (funext fun _ => Subsingleton.elim _ _))
  exact ⟨((homBord 1 C).map (toZero fun _ : Fin 1 => ⦋1⦌).op).app (op ⦋0⦌) Z,
    congrArg (fun φ => φ.app (op ⦋0⦌) Z) (key 0), congrArg (fun φ => φ.app (op ⦋0⦌) Z) (key 1)⟩

section Ordered

variable {M : Type} [CommMonoid M] [PartialOrder M] [MulLeftMono M]

/-- A target of the source's kind whose morphisms need not be identities: a partially ordered
commutative monoid `M`, as the symmetric monoidal category with a morphism from `a` to `b`
exactly when `a ≤ b`, is a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_orderedGamma (M : Type) [CommMonoid M] [PartialOrder M]
    [MulLeftMono M] : IsSymmetricMonoidalComplete (orderedGamma M) :=
  (GammaCompleteSanity.isSymmetricMonoidalComplete_orderedGamma_iff M).2 fun _ _ => le_antisymm

/-- The end at the vertex `i` of a morphism of a partially ordered commutative monoid,
a cell of multi-index `(1)`, is the entry `i` of the chain of two elements that the morphism
is. -/
theorem element_map_const
    (c : (((orderedGamma M).obj (1 : ℕ)).obj (op fun _ => ⦋1⦌)) _⦋0⦌) (i : Fin 2) :
    orderedGamma.element ((((orderedGamma M).obj (1 : ℕ)).map
        (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app (op ⦋0⦌) c) =
      ((show Fin 2 →o MonoidChain M 1 from c) i).1 0 1 :=
  rfl

/-- With values in a partially ordered commutative monoid, the component at an object `p` of a
natural transformation `η` between field theories is a morphism from the value of the source
of `η` at `p` to the value of its target at `p`: the first value is at most the second. -/
theorem element_value_source_le_target
    (η : ((homBord 1 (orderedGamma M)).obj (op fun _ => ⦋1⦌)) _⦋0⦌)
    (p : NUpleSimplicialSpace.Obj ((PBordGamma 1 1).obj (1 : ℕ))) :
    orderedGamma.element (value (source η) (op (zeroIndex 1)) p) ≤
      orderedGamma.element (value (target η) (op (zeroIndex 1)) p) := by
  have key : ∀ f : (op fun _ : Fin 1 => ⦋1⦌) ⟶ op (zeroIndex 1), _ := fun f => congrArg
    (fun φ => φ.app (op ⦋0⦌) η)
    (map_comp_evalObj (C := orderedGamma M) (hasConstantPaths_discrete _) p f)
  refine ((congrArg orderedGamma.element (key _)).trans (element_map_const _ 0)).trans_le
    (le_of_le_of_eq ?_ ((congrArg orderedGamma.element (key _)).trans (element_map_const _ 1)).symm)
  exact (MonoidChain.le_iff_one _ _).1 (OrderHom.monotone _ (Fin.zero_le 1))

/-- With values in a partially ordered commutative monoid, two field theories joined by natural
transformations in both directions have the same value at every object. -/
theorem element_value_source_eq_target
    (η η' : ((homBord 1 (orderedGamma M)).obj (op fun _ => ⦋1⦌)) _⦋0⦌)
    (h : source η' = target η) (h' : target η' = source η)
    (p : NUpleSimplicialSpace.Obj ((PBordGamma 1 1).obj (1 : ℕ))) :
    orderedGamma.element (value (source η) (op (zeroIndex 1)) p) =
      orderedGamma.element (value (target η) (op (zeroIndex 1)) p) :=
  le_antisymm (element_value_source_le_target η p)
    (h ▸ h' ▸ element_value_source_le_target η' p)

end Ordered

/-- The nerve of a preorder `P`, a simplicial space with discrete levels, placed
constantly in the direction of Segal's category.  This target is not a symmetric monoidal
category; its objects are the elements of `P` and its morphisms the pairs `a ≤ b`. -/
def orderTarget (P : Type) [Preorder P] : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  (Functor.const SegalGamma).obj (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P))

/-- The field theory of dimension one with values in the nerve of a preorder `P` that
is constant at `x`: the strict map of `Γ`-objects sending every bordism to the object `x`. -/
def constTheory {P : Type} [Preorder P] (x : P) : (homBord 1 (orderTarget P)).Obj :=
  symmMonoidalFun.ofNatTrans (constObjTrans (PBordGamma 1 1)
    (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) (orderNerve.vertex x))

/-- Natural transformations whose components are not identities.  With values in the nerve of a
preorder `P`, the field theories of dimension one constant at `x` and at `y` are the source and
the target of a natural transformation exactly when `x ≤ y`: the transformation constant at the
morphism from `x` to `y`, and conversely the component of a transformation at the empty bordism
is a morphism from `x` to `y`. -/
theorem exists_transformation_const_iff (P : Type) [Preorder P] (x y : P) :
    (∃ η : ((homBord 1 (orderTarget P)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
        source η = constTheory x ∧ target η = constTheory y) ↔ x ≤ y := by
  constructor
  · rintro ⟨η, h0, h1⟩
    have key : ∀ f : (op fun _ : Fin 1 => ⦋1⦌) ⟶ op (zeroIndex 1), _ := fun f => congrArg
      (fun φ => φ.app (op ⦋0⦌) η)
      (map_comp_evalObj (C := (Functor.const SegalGamma).obj
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P))) (hasConstantPaths_discrete _)
        (PBordGamma.empty 1 1 1) f)
    have e : ∀ z : P, value (symmMonoidalFun.ofNatTrans (constObjTrans (PBordGamma 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) (orderNerve.vertex z)))
        (op (zeroIndex 1)) (PBordGamma.empty 1 1 1) = orderNerve.vertex z := fun z =>
      symmMonoidalFun.evalAt_ofNatTrans_constObjTrans (PBordGamma 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) (orderNerve.vertex z)
        (PBordGamma.empty 1 1 1)
    have e0 := (e x).symm.trans ((congrArg (fun Z => value Z (op (zeroIndex 1))
      (PBordGamma.empty 1 1 1)) h0).symm.trans (key _))
    have e1 := (e y).symm.trans ((congrArg (fun Z => value Z (op (zeroIndex 1))
      (PBordGamma.empty 1 1 1)) h1).symm.trans (key _))
    exact (congrArg orderNerve.pt e0).trans_le ((OrderHom.monotone
      (show Fin 2 →o P from (coherentNat.component (symmMonoidalFun.eval
        ((Functor.const SegalGamma).obj (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)))
        (PBordGamma.empty 1 1 1)) (op fun _ => ⦋1⦌)).app (op ⦋0⦌) η) (Fin.zero_le 1)).trans_eq
      (congrArg orderNerve.pt e1).symm)
  · intro h
    have key : ∀ f : (op fun _ : Fin 1 => ⦋1⦌) ⟶ op (zeroIndex 1), _ := fun f =>
      (congrArg (fun φ => φ.app (op ⦋0⦌) (orderNerve.edge x y h))
        ((symmMonoidalFun.constFunctorMap (PBordGamma 1 1)
          (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P))).naturality f)).symm
    exact ⟨((symmMonoidalFun.constFunctorMap (PBordGamma 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P))).app (op fun _ => ⦋1⦌)).app
          (op ⦋0⦌) (orderNerve.edge x y h),
      (key _).trans (symmMonoidalFun.objMap_constFunctorMap (PBordGamma 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) (orderNerve.vertex x)),
      (key _).trans (symmMonoidalFun.objMap_constFunctorMap (PBordGamma 1 1)
        (NUpleSimplicialSpace.ofSimplicial.obj (orderSpace P)) (orderNerve.vertex y))⟩

/-! ### Coherent field theories -/

/-- The nerve of the contractible groupoid on two objects, constant in all directions
and in the direction of Segal's category: a symmetric monoidal `(∞, n)`-category equivalent to
the trivial one, with two isomorphic objects. -/
def pairTarget (n : ℕ) : SegalGamma ⥤ NUpleSimplicialSpace.{0} n :=
  (Functor.const SegalGamma).obj
    (NUpleSimplicialSpace.const n (nerve (Codiscrete (ULift.{0} Bool))))

/-- The diagram of `pairTarget` is constant. -/
def pairTargetHom (n : ℕ) :
    (Functor.const (SegalGamma × (Fin n → SimplexCategory)ᵒᵖ)).obj
        (nerve (Codiscrete (ULift.{0} Bool))) ⟶ Functor.uncurry.obj (pairTarget n) where
  app _ := 𝟙 _
  naturality := by
    rintro ⟨m, l⟩ ⟨m', l'⟩ ⟨γ, θ⟩
    simp [Functor.uncurry, pairTarget, NUpleSimplicialSpace.const]

/-- The truth value of a vertex of `pairTarget`. -/
def pairBit {n : ℕ} {K : (Fin n → SimplexCategory)ᵒᵖ}
    (v : (((pairTarget n).obj (1 : ℕ)).obj K) _⦋0⦌) : Bool :=
  ((show ComposableArrows (Codiscrete (ULift.{0} Bool)) 0 from v).obj 0).as.down

/-- Any assignment of truth values to the vertices of the bordisms times a walking cell, natural
or not, is the value on vertices of a cell of `Hom(Bord_n, C)` for `C` the contractible groupoid
on two objects. -/
theorem exists_cell_of_assignment (n : ℕ) (k : Fin n → SimplexCategory)
    (g : ∀ d : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ,
      (Functor.uncurry.obj (PBordGamma n n) ⊗
        (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
          (NUpleSimplicialSpace.cell n).obj k)).obj d _⦋0⦌ → Bool) :
    ∃ η : ((homBord n (pairTarget n)).obj (op k)) _⦋0⦌,
      ∀ (K : (Fin n → SimplexCategory)ᵒᵖ)
        (x : (Functor.uncurry.obj (PBordGamma n n) ⊗
          (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
            (NUpleSimplicialSpace.cell n).obj k)).obj (((1 : ℕ), K) : SegalGamma × _) _⦋0⦌),
        pairBit (K := K) ((coherentNat.evalAt (((1 : ℕ), K) : SegalGamma × _) x).app (op ⦋0⦌) η) =
          g _ x := by
  obtain ⟨φ, hφ⟩ := exists_evalAt_eq_codiscrete
    (Functor.uncurry.obj (PBordGamma n n) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell n).obj k)) (fun d x => ULift.up.{0} (g d x))
  refine ⟨(coherentNat.postcomp (Functor.uncurry.obj (PBordGamma n n) ⊗
      (CategoryTheory.Prod.snd SegalGamma (Fin n → SimplexCategory)ᵒᵖ ⋙
        (NUpleSimplicialSpace.cell n).obj k)) (pairTargetHom n)).app (op ⦋0⦌) φ, fun K x => ?_⟩
  have h := congrArg (fun t => t.app (op ⦋0⦌) φ)
    (coherentNat.postcomp_evalAt (pairTargetHom n) (((1 : ℕ), K) : SegalGamma × _) x)
  exact (congrArg (pairBit (K := K)) h).trans (congrArg (fun t => t.as.down) (hφ _ x))

/-- A field theory need not be a strict map of `Γ`-objects.  With values in the contractible
groupoid on two objects, a symmetric monoidal complete target, some field theory of dimension
zero has different values at the point and at the empty manifold, while a strict map of
`Γ`-objects, which preserves the collapse onto the empty manifold, gives one value to both. -/
theorem exists_ne_ofNatTrans :
    IsSymmetricMonoidalComplete (pairTarget 0) ∧
      ∃ (Z : (homBord 0 (pairTarget 0)).Obj)
        (p : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ))),
        pairBit (value Z (op (zeroIndex 0)) p) = true ∧
          pairBit (value Z (op (zeroIndex 0)) (PBordGamma.empty 0 0 1)) = false ∧
            ∀ F : PBordGamma 0 0 ⟶ pairTarget 0,
              ∃ q : NUpleSimplicialSpace.Obj ((PBordGamma 0 0).obj (1 : ℕ)),
                pairBit (value Z (op (zeroIndex 0)) q) ≠
                  pairBit (((F.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) q) := by
  obtain ⟨p, hp⟩ := (PBordGammaSanity.exists_point_iff 0 (op (zeroIndex 0))).2 rfl
  classical
  -- the assignment: true exactly at the bordisms that are not the empty one
  let g : ∀ d : SegalGamma × (Fin 0 → SimplexCategory)ᵒᵖ,
      ((Functor.uncurry.obj (PBordGamma 0 0)).obj d) _⦋0⦌ → Bool := fun d x =>
    decide (∃ β, (PBordGamma.total x β).Nonempty)
  obtain ⟨Z, hZ⟩ := exists_cell_of_assignment 0 (zeroIndex 0) (fun d x => g d x.1)
  have hv : ∀ q, pairBit (value (C := pairTarget 0) Z (op (zeroIndex 0)) q) =
      g (((1 : ℕ), op (zeroIndex 0)) : SegalGamma × _) q := fun q =>
    hZ (op (zeroIndex 0)) ⟨q, ULift.up (Quot.mk _ (toZero (zeroIndex 0)))⟩
  have hne : (PBordGamma.total p 0).Nonempty :=
    hp ▸ ⟨((0 : ℕ → ℝ), (fun i => i.elim0), ExtSimplex.vertex 0), rfl⟩
  have h1 := (hv p).trans (decide_eq_true ⟨0, hne⟩)
  have h0 := (hv (PBordGamma.empty 0 0 1)).trans
    (decide_eq_false (by rintro ⟨β, hβ⟩; exact Set.not_nonempty_empty hβ))
  refine ⟨isSymmetricMonoidalComplete_const_nerve_codiscrete 0, Z, p, h1, h0, fun F => ?_⟩
  -- a strict map takes one value at a bordism and at its collapse onto the empty one
  let ζ : @Quiver.Hom SegalGamma _ (1 : ℕ) (0 : ℕ) :=
    InducedCategory.homMk { toFun := fun _ => 0, map_point := rfl }
  have key : ∀ q, pairBit (((F.app (1 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌) q) =
      pairBit (K := op (zeroIndex 0)) (((F.app (0 : ℕ)).app (op (zeroIndex 0))).app (op ⦋0⦌)
        (NUpleSimplicialSpace.objMap ((PBordGamma 0 0).map ζ) q)) := fun q =>
    congrArg pairBit (congrArg
      (fun t => (t.app (op (zeroIndex 0))).app (op ⦋0⦌) q) (F.naturality ζ)).symm
  have e : NUpleSimplicialSpace.objMap ((PBordGamma 0 0).map ζ) p =
      NUpleSimplicialSpace.objMap ((PBordGamma 0 0).map ζ) (PBordGamma.empty 0 0 1) :=
    (EmptyBordismSanity.eq_empty_of_total_eq_empty _ fun β => β.elim0).trans
      (EmptyBordismSanity.eq_empty_of_total_eq_empty _ fun β => β.elim0).symm
  by_contra h
  push Not at h
  have hp' := h p
  rw [key, e, ← key, ← h (PBordGamma.empty 0 0 1), h1, h0] at hp'
  exact Bool.noConfusion hp'

/-- Two field theories of dimension one with different values at the empty manifold are joined
by a natural transformation when the values are isomorphic: with values in the contractible
groupoid on two objects there is a cell of multi-index `(1)` whose source has the value `false`
and whose target has the value `true` at every object, an isomorphism that is not an identity. -/
theorem exists_transformation_ne :
    IsSymmetricMonoidalComplete (pairTarget 1) ∧
      ∃ η : ((homBord 1 (pairTarget 1)).obj (op fun _ => ⦋1⦌)) _⦋0⦌,
        ∀ p : NUpleSimplicialSpace.Obj ((PBordGamma 1 1).obj (1 : ℕ)),
          pairBit (value (source η) (op (zeroIndex 1)) p) = false ∧
            pairBit (value (target η) (op (zeroIndex 1)) p) = true := by
  -- the assignment: the end of the walking arrow over which a cell starts
  let end₀ : ∀ {l : Fin 1 → SimplexCategory},
      Quot (NUpleSimplicialSpace.CellRel (l := l) (k := fun _ : Fin 1 => ⦋1⦌)) → Bool := fun {l} =>
    Quot.lift (fun f => decide ((f 0).toOrderHom 0 = (1 : Fin 2))) fun f f' ⟨i, hi, _⟩ => by
      rw [hi 0 (Fin.zero_le i)]
  obtain ⟨η, hη⟩ := exists_cell_of_assignment 1 (fun _ => ⦋1⦌) (fun d x => end₀ x.2.down)
  refine ⟨isSymmetricMonoidalComplete_const_nerve_codiscrete 1, η, fun p => ?_⟩
  have hv : ∀ i : Fin 2, pairBit (value (C := pairTarget 1)
      (((homBord 1 (pairTarget 1)).map
          (Quiver.Hom.op fun _ => SimplexCategory.const ⦋0⦌ ⦋1⦌ i)).app (op ⦋0⦌) η)
        (op (zeroIndex 1)) p) = decide (i = 1) := by
    intro i
    have h := congrArg (fun t => t.app (op ⦋0⦌) η)
      (coherentNat.precomp_evalAt (G := Functor.uncurry.obj (pairTarget 1))
        (Functor.uncurry.obj (PBordGamma 1 1) ◁ Functor.whiskerLeft
          (CategoryTheory.Prod.snd SegalGamma (Fin 1 → SimplexCategory)ᵒᵖ)
          ((NUpleSimplicialSpace.cell.{0} 1).map
            (fun _ : Fin 1 => SimplexCategory.const ⦋0⦌ ⦋1⦌ i :
              zeroIndex 1 ⟶ fun _ : Fin 1 => ⦋1⦌)))
        (((1 : ℕ), op (zeroIndex 1)) : SegalGamma × _)
        ⟨p, ULift.up (Quot.mk _ (toZero (zeroIndex 1)))⟩)
    exact (congrArg pairBit h).trans (hη _ _)
  exact ⟨hv 0, hv 1⟩

end HomBordSanity

end HigherBord
