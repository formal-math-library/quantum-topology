import Canon.AlgebraicTopology.Quasicategory.Monad.Module
import Canon.AlgebraicTopology.Quasicategory.Operad.Commutativity
import Canon.AlgebraicTopology.Quasicategory.Shape
import Canon.AlgebraicTopology.Quasicategory.Opposite
import Canon.AlgebraicTopology.Quasicategory.TwoCategory.Squares
import Canon.CategoryTheory.InfinityTwo.Basic
import Canon.CategoryTheory.Linear.DifferentialGraded.Simpson
import Canon.RepresentationTheory.GeometricLanglands.WeakAction
import Mathlib.Algebra.DualNumber
import Mathlib.CategoryTheory.Linear.Basic

universe w v u v' u'

open CategoryTheory Simplicial

namespace SSet

/-- The forgetful functor `LMod_T(C) ⟶ C` of an ∞-monad: evaluation of a left module at the
module colour `m`, into `M_m`, followed by the identification `M_m ≃ C`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 3.7.5.
See more: Lurie, Higher Algebra, Definition 4.7.3.4.
Catalogue: rt-def-monadic-functor. -/
noncomputable def LeftTensoredMonad.forget {C : SSet.{u}} (T : LeftTensoredMonad C) :
    T.modules ⟶ C :=
  Limits.pullback.fst _ _ ≫ (leftModuleObjects T.q).ι ≫
    relativeFunctorSpace.eval (𝟙 lmNerve.{u}) T.q (lmVertex (LM.ofColor .m)) ≫ T.toModule

/-- A functor `G : D ⟶ C` of ∞-categories is *monadic*: there are an ∞-monad `T` on `C` and a
categorical equivalence `e : D ⟶ LMod_T(C)` such that `e` followed by the forgetful functor is
naturally equivalent to `G` (an invertible edge of `Fun(D, C)`).
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, Definition 3.7.5.
See more: Lurie, Higher Algebra, Definition 4.7.3.4.
Catalogue: rt-def-monadic-functor. -/
def IsMonadic {C D : SSet.{u}} (G : D ⟶ C) : Prop :=
  ∃ (T : LeftTensoredMonad C) (e : D ⟶ T.modules), IsCategoricalEquivalence e ∧
    ∃ H : Homotopy (e ≫ T.forget) G, H.ComponentwiseInvertible

/-- `η : X ⟶ Y` *exhibits `Y` as `P≤k X`*, the `k`-truncation of the space `X`: `Y` is a
`k`-truncated Kan complex and for every `k`-truncated Kan complex `Z`, precomposition with `η`,
`Map(Y, Z) ⟶ Map(X, Z)`, is an equivalence; `P≤k` is the left adjoint of `Spc≤k ↪ Spc`.
See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.8.2, unnumbered.
Catalogue: rt-def-n-truncation. -/
def IsTruncation (k : ℤ) {X Y : SSet.{u}} (η : X ⟶ Y) : Prop :=
  KanComplex Y ∧ IsTruncatedKan k Y ∧
    ∀ Z : SSet.{u}, KanComplex Z → IsTruncatedKan k Z →
      IsCategoricalEquivalence (eHomWhiskerRight SSet η Z)

end SSet

namespace CategoryTheory.SimplicialObject

open ComplementaryLemmas.TwoCategory

/-- The *universal adjointable* (∞,2)-category `S^R_C` of an (∞,2)-category `S` and a 1-full
subcategory `C` with all its objects, given by `P = (S, C)`. The squares in `S^{2-op}` whose
vertical 1-morphisms lie in `C` form a bisimplicial space, and `S^R_C` is universal among the
(∞,2)-categories `T` with a map from it, with its vertical arrows reversed, to the squares of `T`:
`S^R_C = L^{Sq}((SqPair(S^{2-op}, C))^{vert-op})`. The reversed arrows supply left adjoints of the
1-morphisms in `C`.

Existence and uniqueness of maps are up to homotopy, so that every Joyal–Reedy fibrant model of
`S^R_C` has this structure. Since `T` may be replaced by its cotensor with any space, the universal
property on homotopy classes is that on spaces of maps.

See more: Gaitsgory–Rozenblyum, A study in derived algebraic geometry I, §1.2.1, unnumbered.
Catalogue: rt-def-universal-adjointable-category-s-r-c.
Convention: `S` is given by a Joyal–Reedy fibrant simplicial object, as every (∞,2)-category is up to equivalence; then the maps of simplicial objects into it are all functors. -/
structure UniversalAdjointable (P : TwoCatPair.{u}) (hP : P.S.obj.IsJoyalReedyFibrant) where
  /-- The (∞,2)-category `S^R_C`. -/
  obj : InfinityTwoCat.{u}
  isJoyalReedyFibrant : obj.obj.IsJoyalReedyFibrant
  /-- The unit `(SqPair(S^{2-op}, C))^{vert-op} ⟶ Sq(S^R_C)`. -/
  unit : (vertOpFunctor SSet.{u}).obj (pairSquares (twoOpFunctor.obj P.S.obj) P.adm) ⟶
    squares.obj obj.obj
  /-- Every map to the squares of `T` comes from a functor `S^R_C ⟶ T`. -/
  exists_map (T : InfinityTwoCat.{u}) (hT : T.obj.IsJoyalReedyFibrant)
    (v : (vertOpFunctor SSet.{u}).obj (pairSquares (twoOpFunctor.obj P.S.obj) P.adm) ⟶
      squares.obj T.obj) : ∃ φ : obj.obj ⟶ T.obj, Homotopic (unit ≫ squares.map φ) v
  /-- That functor is unique up to homotopy. -/
  homotopic (T : InfinityTwoCat.{u}) (hT : T.obj.IsJoyalReedyFibrant) (φ ψ : obj.obj ⟶ T.obj) :
    Homotopic (unit ≫ squares.map φ) (unit ≫ squares.map ψ) →
      Homotopic (J := SimplexCategoryᵒᵖ) φ ψ

end CategoryTheory.SimplicialObject

namespace AlgebraicGeometry.AffineGroupScheme

open scoped TensorProduct

variable (k : Type u) [CommRing k] (A : Type u) [CommRing A] [HopfAlgebra k A]

/-- Reduction mod `ε`, `k[ε] → k`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev reduceEps : CommAlgCat.of k (DualNumber k) ⟶ pt k :=
  CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)

/-- A tangent vector of `H = Spec A` at `1`: `ξ : O(pt × H) → k[ε]` reducing mod `ε` to the
unit section.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
structure TangentVector where
  /-- The map `O(pt × H) → k[ε]`. -/
  toHom : prodH k A (pt k) ⟶ CommAlgCat.of k (DualNumber k)
  reduce : toHom ≫ reduceEps k = unitSection k A (pt k)

/-- A first-order point of `S × H` at the unit section over `S = Spec R`: a map
`ζ : O(S × H) → B` and a retraction `B → R` with square-zero kernel, through which `ζ` reduces to
the unit section (a tangent vector is the case `S = pt`, `B = k[ε]`).
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
structure FirstOrderPoint (R : CommAlgCat.{u} k) where
  /-- The thickening `Spec B` of `S`. -/
  B : CommAlgCat.{u} k
  /-- The map `O(S × H) → B`. -/
  toHom : prodH k A R ⟶ B
  /-- The reduction `B → R`. -/
  red : B ⟶ R
  reduce : toHom ≫ red = unitSection k A R
  sq_zero (x y : B) : red.hom x = 0 → red.hom y = 0 → x * y = 0

variable {k A}

/-- A map of first-order points over `f : S' → S`: `g : B → B'` compatible with the maps
from `O(S × H)`, `O(S' × H)` and with the reductions.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
structure FirstOrderPoint.Hom {R R' : CommAlgCat.{u} k} (f : R ⟶ R') (ζ : FirstOrderPoint k A R)
    (ζ' : FirstOrderPoint k A R') where
  /-- The map `B → B'`. -/
  g : ζ.B ⟶ ζ'.B
  comm : ζ.toHom ≫ g = prodMapH k A f ≫ ζ'.toHom
  red_comm : g ≫ ζ'.red = ζ.red ≫ f

/-- The first-order point `(k[ε], ξ)` of a tangent vector.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev TangentVector.toFirstOrderPoint (ξ : TangentVector k A) : FirstOrderPoint k A (pt k) where
  B := CommAlgCat.of k (DualNumber k)
  toHom := ξ.toHom
  red := reduceEps k
  reduce := ξ.reduce
  sq_zero x y hx hy := by
    change TrivSqZeroExt.fst x = 0 at hx
    change TrivSqZeroExt.fst y = 0 at hy
    ext <;> simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_zero,
      TrivSqZeroExt.snd_zero, hx, hy, mul_zero, zero_smul, MulOpposite.op_zero, zero_add]

/-- `S → S × H → S` is the identity, `projH ≫ unitSection = 𝟙` (`ε(1) = 1`).
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem projH_comp_unitSection (R : CommAlgCat.{u} k) :
    projH k A R ≫ unitSection k A R = 𝟙 R := by
  ext r
  change Coalgebra.counit (R := k) (1 : A) • r = r
  rw [Bialgebra.counit_one, one_smul]

/-- `S × H × H → S × H → S` is the projection, `projH ≫ multH = projH ≫ projH`
(`Δ 1 = 1 ⊗ 1`).
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem projH_comp_multH (R : CommAlgCat.{u} k) :
    projH k A R ≫ multH k A R = projH k A R ≫ projH k A (prodH k A R) := by
  ext r
  change (Algebra.TensorProduct.assoc k k k R A A).symm (r ⊗ₜ Coalgebra.comul (R := k) (1 : A)) =
    (r ⊗ₜ 1) ⊗ₜ 1
  rw [Bialgebra.comul_one, Algebra.TensorProduct.one_def]
  rfl

/-- The projection `S' × H → S'` is natural, `projH ≫ (f × id) = f ≫ projH`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem projH_comp_prodMapH {R R' : CommAlgCat.{u} k} (f : R ⟶ R') :
    projH k A R ≫ prodMapH k A f = f ≫ projH k A R' :=
  CommAlgCat.hom_ext (AlgHom.ext fun _ => rfl)

/-- For `c : O(S × H) → B`, the graph `Spec B → Spec B × H` of the `H`-coordinate of `c`,
`b ⊗ a ↦ b · c(1 ⊗ a)`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
noncomputable def graphH {R B : CommAlgCat.{u} k} (c : prodH k A R ⟶ B) : prodH k A B ⟶ B :=
  CommAlgCat.ofHom (Algebra.TensorProduct.lift (AlgHom.id k B)
    (c.hom.comp (Algebra.TensorProduct.includeRight : A →ₐ[k] R ⊗[k] A))
    fun _ _ => Commute.all _ _)

/-- `graphH c (b ⊗ x) = b · c(1 ⊗ x)`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem graphH_tmul {R B : CommAlgCat.{u} k} (c : prodH k A R ⟶ B) (b : B) (x : A) :
    (graphH c).hom (b ⊗ₜ[k] x) = b * c.hom ((1 : R) ⊗ₜ[k] x) :=
  Algebra.TensorProduct.lift_tmul _ _ (fun _ _ => Commute.all _ _) _ _

/-- The graph is a section of the projection, `projH ≫ graphH c = 𝟙`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem projH_comp_graphH {R B : CommAlgCat.{u} k} (c : prodH k A R ⟶ B) :
    projH k A B ≫ graphH c = 𝟙 B := by
  ext b
  change (graphH c).hom (b ⊗ₜ[k] (1 : A)) = b
  rw [graphH_tmul, ← Algebra.TensorProduct.one_def, map_one, mul_one]

/-- The graph is natural in the target, `graphH c ≫ ρ = (ρ × id) ≫ graphH (c ≫ ρ)`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem graphH_comp {R B B' : CommAlgCat.{u} k} (c : prodH k A R ⟶ B) (ρ : B ⟶ B') :
    graphH c ≫ ρ = prodMapH k A ρ ≫ graphH (c ≫ ρ) := by
  apply CommAlgCat.hom_ext
  apply Algebra.TensorProduct.ext'
  intro b x
  change ρ.hom ((graphH c).hom (b ⊗ₜ[k] x)) = (graphH (c ≫ ρ)).hom (ρ.hom b ⊗ₜ[k] x)
  rw [graphH_tmul, graphH_tmul, map_mul]
  rfl

/-- `c` factors through its graph, `((projH ≫ c) × id) ≫ graphH c = c`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
theorem prodMapH_comp_graphH {R B : CommAlgCat.{u} k} (c : prodH k A R ⟶ B) :
    prodMapH k A (projH k A R ≫ c) ≫ graphH c = c := by
  apply CommAlgCat.hom_ext
  apply Algebra.TensorProduct.ext'
  intro r x
  change (graphH c).hom (c.hom (r ⊗ₜ[k] (1 : A)) ⊗ₜ[k] x) = c.hom (r ⊗ₜ x)
  rw [graphH_tmul, ← map_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- A first-order point of `S × H` along a section `g : S' → S × H` over `S' = Spec R'`:
a map `ζ : O(S × H) → B` and a retraction `B → R'` with square-zero kernel, through which `ζ`
reduces to `g`, and a splitting `σ : R' → B` of the retraction along which `ζ` has the
`S`-coordinate of `g` (`ζ` moves in the `H` direction only). A first-order point at the unit
section is the case `g = unitSection`, `σ = projH ≫ ζ`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
structure FirstOrderPointAlong {R R' : CommAlgCat.{u} k} (g : prodH k A R ⟶ R') where
  /-- The thickening `Spec B` of `S'`. -/
  B : CommAlgCat.{u} k
  /-- The map `O(S × H) → B`. -/
  toHom : prodH k A R ⟶ B
  /-- The reduction `B → R'`. -/
  red : B ⟶ R'
  /-- The splitting `σ : R' → B`. -/
  sec : R' ⟶ B
  reduce : toHom ≫ red = g
  sec_red : sec ≫ red = 𝟙 R'
  proj : projH k A R ≫ toHom = projH k A R ≫ g ≫ sec
  sq_zero (x y : B) : red.hom x = 0 → red.hom y = 0 → x * y = 0

/-- A first-order point along the unit section is a first-order point at the unit
section.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev FirstOrderPointAlong.toFirstOrderPoint {R : CommAlgCat.{u} k}
    (ζ : FirstOrderPointAlong (unitSection k A R)) : FirstOrderPoint k A R where
  B := ζ.B
  toHom := ζ.toHom
  red := ζ.red
  reduce := ζ.reduce
  sq_zero := ζ.sq_zero

/-- The right translate `g · δ = multH ≫ (g × id) ≫ δ` of a section `g : S' → S × H` by a
first-order point `δ` of `S' × H` at the unit section (`(s, h) ↦ (s, h δ)`), a first-order point
along `g` split by `projH ≫ δ`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev FirstOrderPoint.rightTranslate {R R' : CommAlgCat.{u} k} (g : prodH k A R ⟶ R')
    (δ : FirstOrderPoint k A R') : FirstOrderPointAlong g where
  B := δ.B
  toHom := multH k A R ≫ prodMapH k A g ≫ δ.toHom
  red := δ.red
  sec := projH k A R' ≫ δ.toHom
  reduce := by
    rw [Category.assoc (multH k A R), Category.assoc (prodMapH k A g), δ.reduce,
      prodMapH_comp_unitSection, ← Category.assoc (multH k A R), multH_comp_unitSection,
      Category.id_comp]
  sec_red := by rw [Category.assoc, δ.reduce, projH_comp_unitSection]
  proj := by
    rw [← Category.assoc (projH k A R) (multH k A R), projH_comp_multH,
      Category.assoc (projH k A R) (projH k A (prodH k A R)),
      ← Category.assoc (projH k A (prodH k A R)) (prodMapH k A g), projH_comp_prodMapH]
    simp only [Category.assoc]
  sq_zero := δ.sq_zero

/-- The left translate `δ · g` of a section `g : S' → S × H` by a first-order point `δ` of
`S' × H` at the unit section (`(s, h) ↦ (s, δ h)`): `multH`, then `δ` on the inner factor (over
the `S`-coordinate `projH ≫ g` of `g`) and the `H`-coordinate of `g` on the outer one; a
first-order point along `g` split by `projH ≫ δ`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
noncomputable abbrev FirstOrderPoint.leftTranslate {R R' : CommAlgCat.{u} k}
    (δ : FirstOrderPoint k A R') (g : prodH k A R ⟶ R') : FirstOrderPointAlong g where
  B := δ.B
  toHom := multH k A R ≫ prodMapH k A (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom) ≫
    graphH (g ≫ projH k A R' ≫ δ.toHom)
  red := δ.red
  sec := projH k A R' ≫ δ.toHom
  reduce := by
    have hc : (g ≫ projH k A R' ≫ δ.toHom) ≫ δ.red = g := by
      rw [Category.assoc g, Category.assoc (projH k A R'), δ.reduce, projH_comp_unitSection,
        Category.comp_id]
    have hφ : (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom) ≫ δ.red =
        unitSection k A R ≫ projH k A R ≫ g := by
      rw [Category.assoc (prodMapH k A (projH k A R ≫ g)), δ.reduce, prodMapH_comp_unitSection]
    have hg : prodMapH k A (projH k A R ≫ g) ≫ graphH g = g := prodMapH_comp_graphH g
    rw [Category.assoc (multH k A R),
      Category.assoc (prodMapH k A (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom)), graphH_comp,
      hc, ← Category.assoc (prodMapH k A (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom)),
      ← prodMapH_comp, hφ, prodMapH_comp (unitSection k A R) (projH k A R ≫ g),
      Category.assoc (prodMapH k A (unitSection k A R)), hg, ← Category.assoc (multH k A R),
      multH_comp_prodMapH_unitSection, Category.id_comp]
  sec_red := by rw [Category.assoc, δ.reduce, projH_comp_unitSection]
  proj := by
    rw [← Category.assoc (projH k A R) (multH k A R), projH_comp_multH,
      Category.assoc (projH k A R) (projH k A (prodH k A R)),
      ← Category.assoc (projH k A (prodH k A R)) (prodMapH k A _), projH_comp_prodMapH,
      Category.assoc (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom), projH_comp_graphH,
      Category.comp_id, ← Category.assoc (projH k A R) (prodMapH k A _), projH_comp_prodMapH]
    simp only [Category.assoc]
  sq_zero := δ.sq_zero

variable {F : CommAlgCat.{u} k ⥤ Cat.{v, w}} (a : WeakAction k A F)

namespace WeakAction

/-- A *strong structure* on a weak action (first-order Harish-Chandra datum): for every base `S`
and first-order point `ζ` of `S × H` at the unit section, a trivialisation `ζ^* act* ≅ ζ^* p*`,
reducing to the unit constraint of the weak action and natural in maps of first-order points
along the base change of the action (hence additive and homogeneous in tangent vectors); and,
compatibly with the associativity constraint, along every first-order point `ζ` along a section
`g` a trivialisation `ζ^* act* ≅ (g ≫ σ)^* act*` that is the unit one along the unit section and
is given by `assocIso`, `baseChange` and the unit trivialisation on right translates `g · δ` and
on left translates `δ · g` (hence Ad-equivariant, and a Lie-algebra character on a trivial
action).
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
structure StrongStructure where
  /-- The trivialisation along `ζ`. -/
  triv {R : CommAlgCat.{u} k} (ζ : FirstOrderPoint k A R) : a.act R ⋙ (F.map ζ.toHom).toFunctor ≅
    tautological k A F R ⋙ (F.map ζ.toHom).toFunctor
  triv_reduce {R : CommAlgCat.{u} k} (ζ : FirstOrderPoint k A R) (X : F.obj R) :
    (F.map ζ.red).toFunctor.map ((triv ζ).hom.app X) =
      eqToHom (by
        simp only [Functor.comp_obj]
        rw [← Cat.Hom.comp_obj, ← F.map_comp, ζ.reduce]) ≫
        (a.unitIso R).hom.app X ≫
          eqToHom (by
            have h : projH k A R ≫ ζ.toHom ≫ ζ.red = 𝟙 R := by
              rw [ζ.reduce]
              ext r
              change Coalgebra.counit (R := k) (1 : A) • r = r
              rw [Bialgebra.counit_one, one_smul]
            simp only [Functor.comp_obj, Functor.id_obj, ← Cat.Hom.comp_obj, ← F.map_comp,
              Category.assoc, h, F.map_id]
            rfl)
  triv_natural {R R' : CommAlgCat.{u} k} (f : R ⟶ R') {ζ : FirstOrderPoint k A R}
      {ζ' : FirstOrderPoint k A R'} (φ : FirstOrderPoint.Hom f ζ ζ') (X : F.obj R) :
    (triv ζ').hom.app ((F.map f).toFunctor.obj X) =
      (F.map ζ'.toHom).toFunctor.map ((a.baseChange f).hom.app X) ≫
        eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp, φ.comm]) ≫
          (F.map φ.g).toFunctor.map ((triv ζ).hom.app X) ≫
            eqToHom (by
              simp only [Functor.comp_obj]
              rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj,
                ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp, ← F.map_comp, ← F.map_comp,
                φ.comm, ← Category.assoc, projH_comp_prodMapH, Category.assoc])
  /-- The trivialisation along a first-order point `ζ` along an arbitrary section `g`, split by
  `σ`: `ζ^* act* ≅ (g ≫ σ)^* act*`. -/
  trivAlong {R R' : CommAlgCat.{u} k} {g : prodH k A R ⟶ R'} (ζ : FirstOrderPointAlong g) :
    a.act R ⋙ (F.map ζ.toHom).toFunctor ≅ a.act R ⋙ (F.map (g ≫ ζ.sec)).toFunctor
  /-- Along the unit section, `trivAlong` followed by the unit constraint is the trivialisation. -/
  trivAlong_unit {R : CommAlgCat.{u} k} (ζ : FirstOrderPointAlong (unitSection k A R))
      (X : F.obj R) :
    (trivAlong ζ).hom.app X ≫
        eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← F.map_comp]) ≫
        (F.map ζ.sec).toFunctor.map ((a.unitIso R).hom.app X) =
      (triv ζ.toFirstOrderPoint).hom.app X ≫
        eqToHom (by
          simp only [Functor.comp_obj, Functor.id_obj]
          rw [← Cat.Hom.comp_obj, ← F.map_comp, ζ.proj, ← Category.assoc,
            projH_comp_unitSection, Category.id_comp])
  /-- Right translates: along `g · δ`, `trivAlong` is the associativity constraint
  `act*_{S×H} act*_S ≅ mult^* act*_S`, base change along `g`, and the trivialisation along `δ`
  of the outer factor. -/
  trivAlong_right {R R' : CommAlgCat.{u} k} (g : prodH k A R ⟶ R') (δ : FirstOrderPoint k A R')
      (X : F.obj R) :
    (trivAlong (δ.rightTranslate g)).hom.app X =
      eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp]) ≫
        (F.map δ.toHom).toFunctor.map ((F.map (prodMapH k A g)).toFunctor.map
          ((a.assocIso R).inv.app X)) ≫
        (F.map δ.toHom).toFunctor.map ((a.baseChange g).inv.app ((a.act R).obj X)) ≫
        (triv δ).hom.app ((F.map g).toFunctor.obj ((a.act R).obj X)) ≫
        eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp])
  /-- Left translates: along `δ · g`, `trivAlong` is the associativity constraint, base change,
  the trivialisation along `δ` of the inner factor (over the `S`-coordinate of `g`), and the
  outer factor `g` applied to it. -/
  trivAlong_left {R R' : CommAlgCat.{u} k} (δ : FirstOrderPoint k A R') (g : prodH k A R ⟶ R')
      (X : F.obj R) :
    (trivAlong (δ.leftTranslate g)).hom.app X =
      eqToHom (by
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp]) ≫
        (F.map (graphH (g ≫ projH k A R' ≫ δ.toHom))).toFunctor.map
          ((F.map (prodMapH k A (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom))).toFunctor.map
            ((a.assocIso R).inv.app X)) ≫
        (F.map (graphH (g ≫ projH k A R' ≫ δ.toHom))).toFunctor.map
          ((a.baseChange (prodMapH k A (projH k A R ≫ g) ≫ δ.toHom)).inv.app
            ((a.act R).obj X)) ≫
        eqToHom (by simp only [Functor.comp_obj, F.map_comp, Cat.Hom.comp_obj]) ≫
        (F.map (graphH (g ≫ projH k A R' ≫ δ.toHom))).toFunctor.map ((a.act δ.B).map
          ((F.map δ.toHom).toFunctor.map ((a.baseChange (projH k A R ≫ g)).inv.app X) ≫
            (triv δ).hom.app ((F.map (projH k A R ≫ g)).toFunctor.obj X) ≫
              eqToHom (by simp only [Functor.comp_obj, F.map_comp, Cat.Hom.comp_obj]))) ≫
        (F.map (graphH (g ≫ projH k A R' ≫ δ.toHom))).toFunctor.map
          ((a.baseChange (projH k A R' ≫ δ.toHom)).hom.app
            ((F.map (projH k A R ≫ g)).toFunctor.obj X)) ≫
        (F.map (graphH (g ≫ projH k A R' ≫ δ.toHom))).toFunctor.map
          ((F.map (prodMapH k A (projH k A R' ≫ δ.toHom))).toFunctor.map
            ((a.baseChange (projH k A R ≫ g)).hom.app X)) ≫
        eqToHom (by
          have h : prodMapH k A (projH k A R ≫ g) ≫ prodMapH k A (projH k A R' ≫ δ.toHom) ≫
              graphH (g ≫ projH k A R' ≫ δ.toHom) = g ≫ projH k A R' ≫ δ.toHom := by
            rw [← Category.assoc, ← prodMapH_comp, Category.assoc, prodMapH_comp_graphH]
          simp only [Functor.comp_obj]
          rw [← Cat.Hom.comp_obj, ← Cat.Hom.comp_obj, ← F.map_comp, ← F.map_comp, h])

/-- A weakly equivariant object is `τ`-*twisted equivariant* for a family `τ` of
automorphisms of `ξ^* p*`: along every `ξ`, its structure restricts to the trivialisation followed
by `τ_ξ`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
def IsTwistedEquivariantBy (s : a.StrongStructure)
    (τ : ∀ ξ : TangentVector k A, tautological k A F (pt k) ⋙ (F.map ξ.toHom).toFunctor ≅
      tautological k A F (pt k) ⋙ (F.map ξ.toHom).toFunctor)
    (X : a.WeaklyEquivariant) : Prop :=
  ∀ ξ : TangentVector k A, (F.map ξ.toHom).toFunctor.map X.iso.hom =
    (s.triv ξ.toFirstOrderPoint).hom.app X.obj ≫ (τ ξ).hom.app X.obj

/-- A weakly equivariant object is *strongly equivariant* (an object of `C^H`): along every tangent
vector `ξ`, its equivariant structure restricts to the trivialisation of the strong structure.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
def IsStronglyEquivariant (s : a.StrongStructure) (X : a.WeaklyEquivariant) : Prop :=
  ∀ ξ : TangentVector k A,
    (F.map ξ.toHom).toFunctor.map X.iso.hom = (s.triv ξ.toFirstOrderPoint).hom.app X.obj

/-- The *strong invariants* `C^H`: the full subcategory of `C^{H,w}` on strongly equivariant
objects.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev StrongInvariants (s : a.StrongStructure) : Type _ :=
  ObjectProperty.FullSubcategory (a.IsStronglyEquivariant s)

end WeakAction

section Twist

variable (ψ : A)

variable (F) in
/-- A `k[ε]`-linear structure on `F(k[ε])` pinned to the family: every `F(R)` is `R`-linear and
every `F.map f` is additive and semilinear along `f` (`f^*(r • φ) = f(r) • f^* φ`), so `ε ∈ k[ε]`
acts on `F(k[ε])` as the family dictates (a twist of the action by `ε ↦ 2ε` on `F(k[ε])` alone
breaks semilinearity along maps out of `k[ε]`). The Hom modules between the pullbacks `i^* X`
(`i : k → k[ε]`) of objects of `C = F(k)` are flat over `k[ε]` (`ε • f = 0` only for
`f ∈ ε • Hom`), as for `QCoh(Spec k[ε]) ⊗ C`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
class EpsLinear where
  /-- The preadditive structure of `F(R)`. -/
  [preadditive (R : CommAlgCat.{u} k) : Preadditive (F.obj R)]
  /-- The `R`-linear structure of `F(R)`. -/
  [linear (R : CommAlgCat.{u} k) : Linear R (F.obj R)]
  map_add {R R' : CommAlgCat.{u} k} (f : R ⟶ R') {X Y : F.obj R} (φ φ' : X ⟶ Y) :
    letI := preadditive R; letI := preadditive R'
    (F.map f).toFunctor.map (φ + φ') = (F.map f).toFunctor.map φ + (F.map f).toFunctor.map φ'
  map_smul {R R' : CommAlgCat.{u} k} (f : R ⟶ R') {X Y : F.obj R} (r : R) (φ : X ⟶ Y) :
    letI := preadditive R; letI := preadditive R'; letI := linear R; letI := linear R'
    (F.map f).toFunctor.map (r • φ) = f.hom r • (F.map f).toFunctor.map φ
  flat (X Y : F.obj (pt k))
    (f : (F.map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k)))).toFunctor.obj X ⟶
      (F.map (CommAlgCat.ofHom (Algebra.ofId k (DualNumber k)))).toFunctor.obj Y) :
    letI := preadditive (CommAlgCat.of k (DualNumber k))
    letI := linear (CommAlgCat.of k (DualNumber k))
    (DualNumber.eps : DualNumber k) • f = 0 → ∃ g, f = (DualNumber.eps : DualNumber k) • g

attribute [local instance] EpsLinear.preadditive EpsLinear.linear

/-- The `k[ε]`-linear structure of `F(k[ε])` of an `EpsLinear` family (the instance
`EpsLinear.linear` at `R = k[ε]`, keyed by `DualNumber k`).
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
instance EpsLinear.linearDualNumber [EpsLinear F] :
    Linear (DualNumber k) (F.obj (CommAlgCat.of k (DualNumber k))) :=
  EpsLinear.linear (F := F) (CommAlgCat.of k (DualNumber k))

variable {ψ}
variable (hψ : Coalgebra.comul (R := k) ψ = ψ ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] ψ) [EpsLinear F]

/-- The twist `τ_ξ` of a character `ψ` (a primitive element of `O(H)`): the automorphism of
`ξ^* p*` given by multiplication by `1 + ξ(1 ⊗ ψ) = 1 + ε dψ(ξ)`, by which `ψ^* exp` acts.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
noncomputable def twistOf (ξ : TangentVector k A) :
    tautological k A F (pt k) ⋙ (F.map ξ.toHom).toFunctor ≅
      tautological k A F (pt k) ⋙ (F.map ξ.toHom).toFunctor :=
  have hε : Coalgebra.counit (R := k) ψ = 0 := by
    have h := Coalgebra.rTensor_counit_comul (R := k) ψ
    rw [hψ, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, Bialgebra.counit_one,
      add_eq_right] at h
    have h' := congrArg (fun t => Coalgebra.counit (R := k) (TensorProduct.lid k A t)) h
    simp only [TensorProduct.lid_tmul, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one,
      map_zero] at h'
    exact h'
  have hfst : TrivSqZeroExt.fst (ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) = 0 := by
    have h := congrArg (fun f => f.hom ((1 : k) ⊗ₜ[k] ψ)) ξ.reduce
    change TrivSqZeroExt.fst (ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) =
      Coalgebra.counit (R := k) ψ • (1 : k) at h
    rw [h, hε, zero_smul]
  have hsq : ξ.toHom.hom ((1 : k) ⊗ₜ ψ) * ξ.toHom.hom ((1 : k) ⊗ₜ ψ) = 0 :=
    ξ.toFirstOrderPoint.sq_zero _ _ hfst hfst
  NatIso.ofComponents
    (fun X => {
      hom := (1 + ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) • 𝟙 _
      inv := (1 - ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) • 𝟙 _
      hom_inv_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
          show (1 + ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) * (1 - ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) = 1 by
            linear_combination -hsq, one_smul]
      inv_hom_id := by
        rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul,
          show (1 - ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) * (1 + ξ.toHom.hom ((1 : k) ⊗ₜ ψ)) = 1 by
            linear_combination -hsq, one_smul] })
    (fun f => by
      rw [Linear.comp_smul, Linear.smul_comp, Category.comp_id, Category.id_comp])

namespace WeakAction

/-- A weakly equivariant object is `ψ`-*twisted equivariant* (an object of `C^{H,ψ}`): along every
`ξ`, its structure restricts to the trivialisation followed by the twist `τ_ξ` of `ψ`,
multiplication by `1 + ξ(1 ⊗ ψ)`.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
def IsTwistedEquivariant (s : a.StrongStructure) (X : a.WeaklyEquivariant) : Prop :=
  a.IsTwistedEquivariantBy s (twistOf hψ) X

/-- The *twisted invariants* `C^{H,ψ}`: the full subcategory of `C^{H,w}` on `ψ`-twisted
equivariant objects.
See more: Raskin, W-algebras and Whittaker categories, §1.28, unnumbered.
Catalogue: rt-not-strong-weak-twisted-invariants-group-action-category. -/
abbrev TwistedInvariants (s : a.StrongStructure) : Type _ :=
  ObjectProperty.FullSubcategory (a.IsTwistedEquivariant hψ s)

end WeakAction

end Twist

end AlgebraicGeometry.AffineGroupScheme

namespace CategoryTheory.DGCategory

open DGCategory

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [DGCategory k C]

section E0

/-- Composition of degree-`0` cycles, `k`-bilinear.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable def cyclesComp (X Y Z : C) :
    cycles 0 X Y →ₗ[k] cycles 0 Y Z →ₗ[k] cycles 0 X Z :=
  have hmem (f : cycles 0 X Y) (g : cycles 0 Y Z) : f.1 ≫ g.1 ∈ cycles 0 X Z :=
    Submodule.mem_inf.2 ⟨comp_mem (Submodule.mem_inf.1 f.2).1 (Submodule.mem_inf.1 g.2).1,
      LinearMap.mem_ker.2 (by
        rw [d_comp f.1 (Submodule.mem_inf.1 g.2).1, LinearMap.mem_ker.1 (Submodule.mem_inf.1 g.2).2,
          LinearMap.mem_ker.1 (Submodule.mem_inf.1 f.2).2, Limits.comp_zero, Limits.zero_comp,
          smul_zero, add_zero])⟩
  LinearMap.mk₂ k (fun f g => ⟨f.1 ≫ g.1, hmem f g⟩)
    (fun f f' g => Subtype.ext (Preadditive.add_comp X Y Z f.1 f'.1 g.1))
    (fun c f g => Subtype.ext (Linear.smul_comp X Y Z c f.1 g.1))
    (fun f g g' => Subtype.ext (Preadditive.comp_add X Y Z f.1 g.1 g'.1))
    (fun c f g => Subtype.ext (Linear.comp_smul X Y Z f.1 c g.1))

/-- Composition `Ext⁰(X, Y) × Ext⁰(Y, Z) → Ext⁰(X, Z)`, induced by that of cycles
(boundaries are a two-sided ideal: `d h ≫ g = d (h ≫ g)`, `f ≫ d h = d (f ≫ h)`).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable def extComp (X Y Z : C) : Ext 0 X Y →ₗ[k] Ext 0 Y Z →ₗ[k] Ext 0 X Z :=
  have d_cycle_comp {X Y Z : C} {g : X ⟶ Y} (hg : g ∈ cycles 0 X Y) (h : Y ⟶ Z) :
      d X Z (g ≫ h) = g ≫ d Y Z h := by
    have hd : d X Y g = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).2
    have hh : h ∈ ⨆ i, homDeg Y Z i := by
      rw [(isInternal Y Z).submodule_iSup_eq_top]; exact Submodule.mem_top
    induction hh using Submodule.iSup_induction' with
    | mem i h hi => rw [d_comp g hi, hd, Limits.zero_comp, smul_zero, add_zero]
    | zero => rw [Limits.comp_zero, map_zero, map_zero, Limits.comp_zero]
    | add h h' _ _ ih ih' => rw [Preadditive.comp_add, map_add, ih, ih', map_add,
        Preadditive.comp_add]
  have d_comp_cycle {X Y Z : C} (h : X ⟶ Y) {g : Y ⟶ Z} (hg : g ∈ cycles 0 Y Z) :
      d X Z (h ≫ g) = d X Y h ≫ g := by
    rw [d_comp h (Submodule.mem_inf.1 hg).1, LinearMap.mem_ker.1 (Submodule.mem_inf.1 hg).2,
      Limits.comp_zero, zero_add, pow_zero, one_smul]
  Submodule.liftQ _ (LinearMap.flip (Submodule.liftQ _
    (((cyclesComp X Y Z).compr₂ (Submodule.mkQ _)).flip) (by
      rintro ⟨b, hb⟩ hbb
      obtain ⟨-, h, rfl⟩ := Submodule.mem_inf.1 hbb
      refine LinearMap.mem_ker.2 (LinearMap.ext fun f => ?_)
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_inf.2
        ⟨comp_mem (Submodule.mem_inf.1 f.2).1 (Submodule.mem_inf.1 hb).1, f.1 ≫ h, ?_⟩)
      exact d_cycle_comp f.2 h))) (by
    rintro ⟨b, hb⟩ hbb
    obtain ⟨-, h, rfl⟩ := Submodule.mem_inf.1 hbb
    refine LinearMap.mem_ker.2 (LinearMap.ext fun g => ?_)
    induction g using Submodule.Quotient.induction_on with
    | H g =>
      refine (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_inf.2
        ⟨comp_mem (Submodule.mem_inf.1 hb).1 (Submodule.mem_inf.1 g.2).1, h ≫ g.1, ?_⟩)
      exact d_comp_cycle h g.2)

variable (C) in
/-- The *degree-zero cohomology category* `E⁰ C` of a d.g.c. `C`: the same objects as `C`, with
`Hom_{E⁰ C}(U, V) = Ext⁰(U, V)` and composition induced by that of `C`; it is preadditive.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
structure E0 where
  /-- The underlying object of `C`. -/
  as : C

/-- The identity class `[𝟙 X] ∈ Ext⁰(X, X)`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
def idCycle (X : C) : cycles 0 X X :=
  ⟨𝟙 X, Submodule.mem_inf.2 ⟨id_mem X, LinearMap.mem_ker.2 (d_id X)⟩⟩

/-- The category structure of `E⁰ C`: `Hom(⟨U⟩, ⟨V⟩) = Ext⁰(U, V)`, the identity the class of
`𝟙 U`, composition induced by that of `C` (`extComp`).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable instance : Category (E0 C) where
  Hom X Y := Ext 0 X.as Y.as
  id X := Submodule.Quotient.mk (idCycle X.as)
  comp f g := extComp _ _ _ f g
  id_comp f := by
    induction f using Submodule.Quotient.induction_on with
    | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (Category.id_comp f.1))
  comp_id f := by
    induction f using Submodule.Quotient.induction_on with
    | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (Category.comp_id f.1))
  assoc f g h := by
    induction f using Submodule.Quotient.induction_on with
    | H f =>
      induction g using Submodule.Quotient.induction_on with
      | H g =>
        induction h using Submodule.Quotient.induction_on with
        | H h => exact congrArg Submodule.Quotient.mk (Subtype.ext (Category.assoc f.1 g.1 h.1))

/-- The abelian group structure of `Hom_{E⁰ C}(X, Y) = Ext⁰(X, Y)`, that of the quotient module.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable instance (X Y : E0 C) : AddCommGroup (X ⟶ Y) :=
  inferInstanceAs (AddCommGroup (Ext 0 X.as Y.as))

/-- `E⁰ C` is preadditive: composition of `Ext⁰` classes is biadditive (`extComp` is bilinear).
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable instance : Preadditive (E0 C) where
  add_comp X Y Z f f' g := by
    change extComp X.as Y.as Z.as (f + f') g = extComp X.as Y.as Z.as f g + extComp _ _ _ f' g
    rw [map_add, LinearMap.add_apply]
  comp_add X Y Z f g g' := by
    change extComp X.as Y.as Z.as f (g + g') = extComp X.as Y.as Z.as f g + extComp _ _ _ f g'
    rw [map_add]

variable {D : Type u'} [Category.{v'} D] [Preadditive D] [Linear k D] [DGCategory k D]

/-- A functor of d.g.c.'s on degree-`0` cycles.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
def _root_.CategoryTheory.DGFunctor.mapCycles (F : DGFunctor k C D) (X Y : C) :
    cycles 0 X Y →ₗ[k] cycles 0 (F.obj X) (F.obj Y) where
  toFun f := ⟨F.map f.1, Submodule.mem_inf.2 ⟨F.map_mem (Submodule.mem_inf.1 f.2).1,
    LinearMap.mem_ker.2 (by rw [← F.map_d, LinearMap.mem_ker.1 (Submodule.mem_inf.1 f.2).2,
      ← zero_smul k (0 : X ⟶ Y), F.map_smul, zero_smul])⟩⟩
  map_add' f g := Subtype.ext (F.map_add f.1 g.1)
  map_smul' c f := Subtype.ext (F.map_smul c f.1)

/-- A functor of d.g.c.'s on `Ext⁰`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable def _root_.CategoryTheory.DGFunctor.mapExt (F : DGFunctor k C D) (X Y : C) :
    Ext 0 X Y →ₗ[k] Ext 0 (F.obj X) (F.obj Y) :=
  Submodule.mapQ _ _ (F.mapCycles X Y) (by
    rintro ⟨b, hb⟩ hbb
    obtain ⟨-, h, rfl⟩ := Submodule.mem_inf.1 hbb
    exact Submodule.mem_inf.2 ⟨F.map_mem (Submodule.mem_inf.1 hb).1, F.map h, (F.map_d h).symm⟩)

/-- The functor `E⁰ F : E⁰ C ⥤ E⁰ D` induced by a functor `F` of d.g.c.'s: `U ↦ F U` on objects,
`Ext⁰(U, V) → Ext⁰(F U, F V)` on morphisms.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable def _root_.CategoryTheory.DGFunctor.e0 (F : DGFunctor k C D) : E0 C ⥤ E0 D where
  obj X := ⟨F.obj X.as⟩
  map {X Y} f := F.mapExt X.as Y.as f
  map_id X := by
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    exact congrArg _ (Subtype.ext (F.map_id X.as))
  map_comp {X Y Z} f g := by
    induction f using Submodule.Quotient.induction_on with
    | H f =>
      induction g using Submodule.Quotient.induction_on with
      | H g =>
        change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
        exact congrArg _ (Subtype.ext (F.map_comp f.1 g.1))

/-- A natural isomorphism `γ : F ≅ G` of functors of d.g.c.'s (components closed of degree `0`)
descends to a natural isomorphism `E⁰ F ≅ E⁰ G` with components the classes `[γ_U]`.
See more: Simpson, Higgs bundles and local systems, §3, prose.
Catalogue: rt-con-degree-zero-cohomology-category-e-0-differential-graded-cate. -/
noncomputable def _root_.CategoryTheory.DGFunctor.NatIso.e0 {F G : DGFunctor k C D}
    (γ : DGFunctor.NatIso F G) : F.e0 ≅ G.e0 :=
  have inv_mem {P Q : D} (e : P ≅ Q) (he : e.hom ∈ cycles 0 P Q) : e.inv ∈ cycles 0 Q P := by
    have h0 := (Submodule.mem_inf.1 he).1
    have hsup : e.inv ∈ homDeg Q P 0 ⊔ ⨆ j : ℕ, homDeg Q P (j + 1) := by
      have htop : (⊤ : Submodule k (Q ⟶ P)) ≤ homDeg Q P 0 ⊔ ⨆ j : ℕ, homDeg Q P (j + 1) := by
        rw [← (isInternal Q P).submodule_iSup_eq_top]
        refine iSup_le fun i => ?_
        cases i with
        | zero => exact le_sup_left
        | succ j => exact (le_iSup (fun j : ℕ => homDeg Q P (j + 1)) j).trans le_sup_right
      exact htop Submodule.mem_top
    have hcomp (b : Q ⟶ P) (hb : b ∈ ⨆ j : ℕ, homDeg Q P (j + 1)) :
        e.hom ≫ b ∈ ⨆ j : ℕ, homDeg P P (j + 1) := by
      induction hb using Submodule.iSup_induction' with
      | mem j b hb =>
        exact Submodule.mem_iSup_of_mem j (by simpa only [zero_add] using comp_mem h0 hb)
      | zero => rw [Limits.comp_zero]; exact zero_mem _
      | add b b' _ _ ih ih' => rw [Preadditive.comp_add]; exact add_mem ih ih'
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hsup
    have hdisj : Disjoint (homDeg P P 0) (⨆ j : ℕ, homDeg P P (j + 1)) :=
      ((isInternal P P).submodule_iSupIndep 0).mono_right
        (iSup_le fun j => le_iSup₂ (f := fun i (_ : i ≠ 0) => homDeg P P i) (j + 1) j.succ_ne_zero)
    have hb0 : e.hom ≫ b = 0 := by
      refine Submodule.disjoint_def.1 hdisj _ ?_ (hcomp b hb)
      have h1 : e.hom ≫ b = 𝟙 P - e.hom ≫ a := by
        rw [← e.hom_inv_id, ← hab, Preadditive.comp_add]; abel
      rw [h1]
      exact sub_mem (id_mem P) (by simpa only [zero_add] using comp_mem h0 ha)
    have hinv0 : e.inv ∈ homDeg Q P 0 := by
      have hb00 : b = 0 := by
        rw [← Category.id_comp b, ← e.inv_hom_id, Category.assoc, hb0, Limits.comp_zero]
      rw [← hab, hb00, add_zero]; exact ha
    refine Submodule.mem_inf.2 ⟨hinv0, LinearMap.mem_ker.2 ?_⟩
    have h2 : e.hom ≫ d Q P e.inv = 0 := by
      have h := d_comp e.hom hinv0
      rw [e.hom_inv_id, d_id, LinearMap.mem_ker.1 (Submodule.mem_inf.1 he).2, Limits.zero_comp,
        smul_zero, add_zero] at h
      exact h.symm
    rw [← Category.id_comp (d Q P e.inv), ← e.inv_hom_id, Category.assoc, h2, Limits.comp_zero]
  have hom_mem (X : C) : (γ.app X).hom ∈ cycles 0 (F.obj X) (G.obj X) :=
    Submodule.mem_inf.2 ⟨γ.app_mem X, LinearMap.mem_ker.2 (γ.d_app X)⟩
  NatIso.ofComponents
    (fun X => {
      hom := Submodule.Quotient.mk ⟨(γ.app X.as).hom, hom_mem X.as⟩
      inv := Submodule.Quotient.mk ⟨(γ.app X.as).inv, inv_mem _ (hom_mem X.as)⟩
      hom_inv_id := congrArg Submodule.Quotient.mk (Subtype.ext (γ.app X.as).hom_inv_id)
      inv_hom_id := congrArg Submodule.Quotient.mk (Subtype.ext (γ.app X.as).inv_hom_id) })
    (fun {X Y} f => by
      induction f using Submodule.Quotient.induction_on with
      | H f => exact congrArg Submodule.Quotient.mk (Subtype.ext (γ.naturality f.1)))

end E0

end CategoryTheory.DGCategory
