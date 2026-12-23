/-
Tests of the value of a symmetric monoidal homomorphism at a Calabi–Yau object.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauValue
import Canon.CategoryTheory.Bicategory.Monoidal.CalabiYauImage.Sanity
import Canon.Lemmas.Morita.ConstantHomomorphism

/-!
# Tests of the value at a Calabi–Yau object

The value `(Z X, λ_Z)` is an image of `(X, λ)` in the sense of the relation `IsCalabiYauImage`,
so it is joined to every other image by the identity of `Z X`, and under the identity
homomorphism the identity of `X` joins `(X, λ)` to its value.  The values are computed in three
models: in the double delooping of `ℤ/4`, where they see the scalar, the trivialisation and the
braiding constraint of the homomorphism; in the thin bicategories of ordered groups; and in the
Morita bicategory, on the non-invertible object `ℚ × ℚ`.

The cusp 2-cells and the trivialisation of the value carry the constraints of the homomorphism,
not only the images of those of `X` (`val_calabiYauValue_cusps_constraints`,
`val_calabiYauValue_triv_constraints`).  Under the constant homomorphism between Morita
bicategories the Frobenius forms `1` and `-1` of `ℚ × ℚ` have one value, on the ground ring
(`calabiYauValue_constHom`).

Changing `λ` by an automorphism `a` of `1_X` changes `λ_Z` by the image of `a`
(`calabiYauValue_triv_trans`).  Between symmetric monoidal categories, the forgetful functor from
representations among them, the value is the transported object and values compose
(`exists_isCompatible_value_forget`, `isCompatible_value_comp_braided`).  The Frobenius form of
a commutative separable algebra is carried, unit by unit (`calabiYauValue_frobenius`).
-/

namespace CategoryTheory.Bicategory.CalabiYauValueSanity

universe w₁ v₁ u₁ w₂ v₂ u₂ w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The value lies on `Z X`, with dual `Z X^∨`, and its evaluation is the image of the evaluation
composed with `χ` and the inverse of `ι`. -/
theorem calabiYauValue_dualPair (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject) :
    (Z.calabiYauValue X).dual.pair.left = Z.obj X.dual.pair.left ∧
      (Z.calabiYauValue X).dual.pair.right = Z.obj X.dual.pair.right ∧
      HEq (Z.calabiYauValue X).dual.pair.ev
        (Z.χApp X.dual.pair.left X.dual.pair.right ≫ Z.map X.dual.pair.ev ≫ Z.ι.inv) :=
  ⟨rfl, rfl, HEq.rfl⟩

/-- The value is an image: the relation and the value agree. -/
theorem isCalabiYauImage_value (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject) : Z.IsCalabiYauImage X (Z.calabiYauValue X) :=
  ⟨_, _, (Z.calabiYauValue X).dual.pair.cuspLeft, (Z.calabiYauValue X).dual.pair.cuspRight, _,
    (Z.calabiYauValue X).dual.adj, (Z.calabiYauValue X).fullyDualizable, Z.mapEvSquare _, _,
    Z.mateEquiv_mapEvSquare X.dual.adj, rfl⟩

/-- Every image is joined to the value by the identity of `Z X`, compatible with the
trivialisations: the value is the image, up to this identity. -/
theorem exists_isCompatible_value (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject) (X' : M'.CalabiYauObject) (h : Z.IsCalabiYauImage X X') :
    ∃ e : X'.dual.pair.left = (Z.calabiYauValue X).dual.pair.left,
      X'.IsCompatible (Z.calabiYauValue X) (eqToHom e) :=
  h.exists_isCompatible (isCalabiYauImage_value Z X)

/-- In every symmetric monoidal bicategory the identity of `X` joins `(X, λ)` to its value under
the identity homomorphism. -/
theorem exists_isCompatible_idHom (M : SymMonBicat.{w, v, u}) (X : M.CalabiYauObject) :
    ∃ e : X.dual.pair.left = ((SymMonBicat.idHom M).calabiYauValue X).dual.pair.left,
      X.IsCompatible ((SymMonBicat.idHom M).calabiYauValue X) (eqToHom e) :=
  exists_isCompatible_value _ X X ((SymMonBicat.isCalabiYauImage_idHom_iff_eq M X X rfl).2 rfl)

/-- Replacing the cusp 2-cells of the value by any others changes nothing up to a
compatible identity: they do not enter the trivialisation. -/
theorem exists_isCompatible_value_cusps (Z : SymmetricMonoidalHomomorphism M M')
    (X : M.CalabiYauObject)
    (l : M'.monoidal.leftCuspPath (Z.calabiYauValue X).dual.pair.ev
        (Z.calabiYauValue X).dual.pair.coev ≅ 𝟙 (Z.calabiYauValue X).dual.pair.left)
    (r : M'.monoidal.rightCuspPath (Z.calabiYauValue X).dual.pair.ev
        (Z.calabiYauValue X).dual.pair.coev ≅ 𝟙 (Z.calabiYauValue X).dual.pair.right) :
    ∃ e, SymMonBicat.CalabiYauObject.IsCompatible
      (⟨⟨⟨(Z.calabiYauValue X).dual.pair.left, (Z.calabiYauValue X).dual.pair.right,
          (Z.calabiYauValue X).dual.pair.ev, (Z.calabiYauValue X).dual.pair.coev, l, r⟩,
          (Z.calabiYauValue X).dual.evR, (Z.calabiYauValue X).dual.adj⟩,
        (Z.calabiYauValue X).fullyDualizable, (Z.calabiYauValue X).triv⟩ : M'.CalabiYauObject)
      (Z.calabiYauValue X) (eqToHom e) :=
  exists_isCompatible_value Z X _ ⟨_, _, l, r, _, (Z.calabiYauValue X).dual.adj,
    (Z.calabiYauValue X).fullyDualizable, Z.mapEvSquare _, _, Z.mateEquiv_mapEvSquare X.dual.adj,
    rfl⟩

/-- The value is equivariant: changing the trivialisation by an automorphism of the identity of
`X` changes that of the value by the image of the automorphism. -/
theorem calabiYauValue_triv_trans (Z : SymmetricMonoidalHomomorphism M M') (X : M.CalabiYauObject)
    (a : 𝟙 X.dual.pair.left ≅ 𝟙 X.dual.pair.left) :
    HEq (Z.calabiYauValue ⟨X.dual, X.fullyDualizable, X.triv ≪≫ a⟩).triv
      ((Z.calabiYauValue X).triv ≪≫ (Z.mapId X.dual.pair.left).symm ≪≫ Z.map₂Iso a ≪≫
        Z.mapId X.dual.pair.left) :=
  heq_of_eq (Iso.ext (by
    change (TensorComparison.mapSerreAutomorphism Z X.dual).inv ≫
        Z.map₂ (X.triv.hom ≫ a.hom) ≫ (Z.mapId X.dual.pair.left).hom =
      ((TensorComparison.mapSerreAutomorphism Z X.dual).inv ≫ Z.map₂ X.triv.hom ≫
          (Z.mapId X.dual.pair.left).hom) ≫
        (Z.mapId X.dual.pair.left).inv ≫ Z.map₂ a.hom ≫ (Z.mapId X.dual.pair.left).hom
    simp))

/-- Between symmetric monoidal categories values compose: the value under `G` of the value under
`F` is joined to the value under `F ⋙ G` by the identity of `G (F X)`. -/
theorem isCompatible_value_comp_braided {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [SymmetricCategory C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
    [SymmetricCategory D] {E : Type u} [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E]
    (F : C ⥤ D) [F.Braided] (G : D ⥤ E) [G.Braided]
    (X : (LocallyDiscrete.symMonBicat C).CalabiYauObject) :
    SymMonBicat.CalabiYauObject.IsCompatible
      ((LocallyDiscrete.symmetricMonoidalHomomorphism G).calabiYauValue
        ((LocallyDiscrete.symmetricMonoidalHomomorphism F).calabiYauValue X))
      ((LocallyDiscrete.symmetricMonoidalHomomorphism (F ⋙ G)).calabiYauValue X)
      (𝟙 _) :=
  ⟨Bicategory.IsEquivalence.id _, LocallyDiscrete.hom₂_ext _ _⟩

/-- Under the functor that forgets the action of a monoid on modules the value of a Calabi–Yau
object is the module with the transported duality, up to a compatible identity. -/
theorem exists_isCompatible_value_forget (k : Type u) [CommRing k] (G : Type u) [Monoid G]
    (X : (LocallyDiscrete.symMonBicat (Action (ModuleCat.{u} k) G)).CalabiYauObject) :
    ∃ e, (LocallyDiscrete.mapCalabiYauObject (Action.forget (ModuleCat.{u} k) G) X).IsCompatible
      ((LocallyDiscrete.symmetricMonoidalHomomorphism
        (Action.forget (ModuleCat.{u} k) G)).calabiYauValue X) (eqToHom e) :=
  exists_isCompatible_value _ X _ (LocallyDiscrete.isCalabiYauImage_mapCalabiYauObject _ X)

section DeloopFour

open DeloopFour CalabiYauImageSanity

/-- In the double delooping of `ℤ/4` the trivialisation of the value is
`k (λ + η) + u - η′`, for the units `η`, `η′` of the adjunctions of the evaluations. -/
theorem val_calabiYauValue_symHom (p m y p' m' y' k g : ZMod 4) (X : (sym p m y).CalabiYauObject) :
    val ((symHom p m y p' m' y' k g).calabiYauValue X).triv.hom +
        val ((symHom p m y p' m' y' k g).calabiYauValue X).dual.adj.unit =
      k * (val X.triv.hom + val X.dual.adj.unit) + (k * y - y' + (k * p - p')) :=
  (isCalabiYauImage_symHom_iff ..).1 (isCalabiYauImage_value _ X)

/-- Values compose: the value of a value is joined by compatible 1-cells to the value under the
composite homomorphism, which multiplies by `k' k` and whose braiding constraint is the image of
the first one plus the second. -/
theorem isCompatible_calabiYauValue_comp (p m y p' m' y' p'' m'' y'' k k' g g' g'' : ZMod 4)
    (X : (sym p m y).CalabiYauObject) (f) :
    ((symHom p' m' y' p'' m'' y'' k' g').calabiYauValue
        ((symHom p m y p' m' y' k g).calabiYauValue X)).IsCompatible
      ((symHom p m y p'' m'' y'' (k' * k) g'').calabiYauValue X) f := by
  refine (isCompatible_iff _ _ f).2 ?_
  rw [val_calabiYauValue_symHom, val_calabiYauValue_symHom, val_calabiYauValue_symHom]
  ring

/-- The trivialisation of the value sees the comparison of Serre automorphisms: for the
homomorphisms from `sym 0 0 1` to `sym 0 0 0` with scalars `0` and `1`, whose braiding
constraints are `0` and `1`, the values at one object with zero cells differ. -/
theorem val_calabiYauValue_braiding :
    val ((symHom 0 0 1 0 0 0 1 0).calabiYauValue (calabiYau 0 0 1 0 0 0 0)).triv.hom +
        val ((symHom 0 0 1 0 0 0 1 0).calabiYauValue (calabiYau 0 0 1 0 0 0 0)).dual.adj.unit ≠
      val ((symHom 0 0 1 0 0 0 0 0).calabiYauValue (calabiYau 0 0 1 0 0 0 0)).triv.hom +
        val ((symHom 0 0 1 0 0 0 0 0).calabiYauValue (calabiYau 0 0 1 0 0 0 0)).dual.adj.unit := by
  rw [val_calabiYauValue_symHom, val_calabiYauValue_symHom]
  change ((1 : ZMod 4) * (0 + 0) + (1 * 1 - 0 + (1 * 0 - 0))) ≠
    0 * (0 + 0) + (0 * 1 - 0 + (0 * 0 - 0))
  decide

/-- The components of the symmetric monoidal transformations between two of the homomorphisms
respect the trivialisations of their values, whatever the tensor cell. -/
theorem isCompatible_calabiYauValue_symTrans (p m y p' m' y' k g g' q : ZMod 4)
    (X : (sym p m y).CalabiYauObject) :
    ((symHom p m y p' m' y' k g).calabiYauValue X).IsCompatible
      ((symHom p m y p' m' y' k g').calabiYauValue X)
      ((symTrans p m y p' m' y' k g g' q).app X.dual.pair.left) :=
  (isCompatible_iff _ _ _).2
    ((val_calabiYauValue_symHom ..).trans (val_calabiYauValue_symHom ..).symm)

/-- The value sees the trivialisation: under the identity homomorphism the objects with
trivialisations `0` and `1`, on the same duality data, have different values. -/
theorem calabiYauValue_ne :
    (symHom 0 0 0 0 0 0 1 0).calabiYauValue (calabiYau 0 0 0 0 0 0 0) ≠
      (symHom 0 0 0 0 0 0 1 0).calabiYauValue (calabiYau 0 0 0 0 0 0 1) := fun h => by
  have h₁ := val_calabiYauValue_symHom 0 0 0 0 0 0 1 0 (calabiYau 0 0 0 0 0 0 1)
  rw [← h, val_calabiYauValue_symHom] at h₁
  change (1 * (0 + 0) + (1 * 0 - 0 + (1 * 0 - 0)) : ZMod 4) =
    1 * (1 + 0) + (1 * 0 - 0 + (1 * 0 - 0)) at h₁
  exact absurd h₁ (by decide)

/-- The 1-cells from the value to the object with unit
`3` and trivialisation `2` are compatible, for the homomorphism with `u = 2` and the object with
unit `1` and trivialisation `2`, and those to the object with trivialisation `1` are not. -/
theorem isCompatible_calabiYauValue_example :
    (∀ f, ((symHom 1 0 1 0 0 0 1 3).calabiYauValue (calabiYau 1 0 1 2 3 1 2)).IsCompatible
        (calabiYau 0 0 0 1 1 3 2) f) ∧
      ∀ f, ¬ ((symHom 1 0 1 0 0 0 1 3).calabiYauValue (calabiYau 1 0 1 2 3 1 2)).IsCompatible
        (calabiYau 0 0 0 1 1 3 1) f := by
  have h := isCalabiYauImage_value (symHom 1 0 1 0 0 0 1 3) (calabiYau 1 0 1 2 3 1 2)
  refine ⟨fun f => isCompatible_of_isCalabiYauImage _ _ _ _ _ _ _ _ h
      isCalabiYauImage_example f, fun f hf => ?_⟩
  exact absurd ((isCalabiYauImage_calabiYau_iff ..).1
    (isCalabiYauImage_of_isCompatible _ _ _ _ _ _ _ _ h hf)) (by decide)

/-- The cusp 2-cells of the value are the images of those of `X`: under multiplication by `k` the
cusps `a`, `b` become `k a`, `k b`. -/
theorem val_calabiYauValue_cusps : ∀ k a b : ZMod 4,
    val ((symHom 0 0 0 0 0 0 k 0).calabiYauValue (calabiYau 0 0 0 a b 0 0)).dual.pair.cuspLeft.hom =
        k * a ∧
      val ((symHom 0 0 0 0 0 0 k 0).calabiYauValue
          (calabiYau 0 0 0 a b 0 0)).dual.pair.cuspRight.hom = k * b := by
  decide +kernel

/-- The cusp 2-cells of the value carry the associativity and unit constraints of the
homomorphism: for `symHom 1 1 0 0 0 0 k 0`, with `ω = k` and `δ = 0`, the cusps `a`, `b` become
`k a + k` and `k b - k`. -/
theorem val_calabiYauValue_cusps_constraints : ∀ k a b : ZMod 4,
    val ((symHom 1 1 0 0 0 0 k 0).calabiYauValue (calabiYau 1 1 0 a b 0 0)).dual.pair.cuspLeft.hom =
        k * a + k ∧
      val ((symHom 1 1 0 0 0 0 k 0).calabiYauValue
          (calabiYau 1 1 0 a b 0 0)).dual.pair.cuspRight.hom = k * b - k := by
  decide +kernel

/-- The trivialisation of the value carries the braiding constraint: for the homomorphisms from
`sym 0 0 1` with scalar `k`, whose braiding constraint is `k`, the trivialisation `t` becomes
`k t + k`. -/
theorem val_calabiYauValue_triv_constraints : ∀ k t : ZMod 4,
    val ((symHom 0 0 1 0 0 0 k 0).calabiYauValue (calabiYau 0 0 1 0 0 0 t)).triv.hom =
      k * t + k := by
  intro k t
  have h := val_calabiYauValue_symHom 0 0 1 0 0 0 k 0 (calabiYau 0 0 1 0 0 0 t)
  have hu : ∀ k : ZMod 4, val ((symHom 0 0 1 0 0 0 k 0).mapEvAdjunction
      (calabiYau 0 0 1 0 0 0 0).dual.adj).unit = 0 := by decide +kernel
  change val ((symHom 0 0 1 0 0 0 k 0).calabiYauValue (calabiYau 0 0 1 0 0 0 t)).triv.hom +
      val ((symHom 0 0 1 0 0 0 k 0).mapEvAdjunction (calabiYau 0 0 1 0 0 0 0).dual.adj).unit =
    k * (t + 0) + (k * 1 - 0 + (k * 0 - 0)) at h
  rw [hu] at h
  simpa using h

end DeloopFour

section Thin

open ThinModel CalabiYauImageSanity

variable {P Q : Type u} [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommGroup Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- In thin bicategories of ordered groups the value at the object on `a` lies on `f a`. -/
theorem calabiYauValue_thin (f : P →+o Q) (a : P) :
    ((symHom f).calabiYauValue (calabiYau P a)).dual.pair.left.as = f a :=
  (isCalabiYauImage_thin_iff f _ _).1 (isCalabiYauImage_value _ _)

/-- Under doubling of the integers the value at the object on `3` lies on `6`. -/
theorem calabiYauValue_doubleInt :
    ((symHom doubleInt).calabiYauValue (calabiYau ℤ 3)).dual.pair.left.as = 6 :=
  calabiYauValue_thin doubleInt 3

end Thin

section Frobenius

open Morita Morita.Alg2 CalabiYauImageSanity

/-- On the non-invertible object `ℚ × ℚ` of the Morita bicategory the values of the two objects
with trivialisations `1` and `-1` are different. -/
theorem calabiYauValue_rat_prod_ne :
    (SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ)).calabiYauValue ((piForm ℚ 2).calabiYau 1) ≠
      (SymMonBicat.idHom (Morita.Alg2.symMonBicat ℚ)).calabiYauValue
        ((piForm ℚ 2).calabiYau (-1)) := fun h => by
  obtain ⟨e, h₁⟩ := exists_isCompatible_idHom _ ((piForm ℚ 2).calabiYau 1)
  obtain ⟨e', h₂⟩ := exists_isCompatible_idHom _ ((piForm ℚ 2).calabiYau (-1))
  revert h₂ e'
  rw [← h]
  intro e' h₂
  have hu := ((piForm ℚ 2).calabiYau 1).existsUnique_triv_isCompatible
    ((piForm ℚ 2).calabiYau (-1)).dual ((piForm ℚ 2).calabiYau (-1)).fullyDualizable
    (Bicategory.IsEquivalence.id _)
  have hc := (h₁.comp (h₂.of_inverse (λ_ _).symm (λ_ _))).of_iso (Bicategory.IsEquivalence.id _)
    (λ_ _)
  have h₀ : ((piForm ℚ 2).calabiYau (-1)).triv = ((piForm ℚ 2).calabiYau 1).triv :=
    hu.unique hc (SymMonBicat.CalabiYauObject.IsCompatible.id _)
  have hne := not_isCalabiYauImage_rat_prod.2
  exact hne ((SymMonBicat.isCalabiYauImage_idHom_iff_eq _ ((piForm ℚ 2).calabiYau 1)
    ((piForm ℚ 2).calabiYau (-1)) rfl).2 (congrArg (SymMonBicat.CalabiYauObject.mk
      ((piForm ℚ 2).calabiYau 1).dual ((piForm ℚ 2).calabiYau 1).fullyDualizable) h₀))

/-- The Frobenius form is carried: for a commutative separable Frobenius algebra the value of the
object of the unit `u` under the identity homomorphism is joined by the identity to the object of
the unit `v` only for `v = u`, and is so joined for `v = u`. -/
theorem calabiYauValue_frobenius {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]
    (F : FrobeniusForm k A) (u v : Aˣ) :
    (∃ e : (F.calabiYau v).dual.pair.left =
        ((SymMonBicat.idHom (Morita.Alg2.symMonBicat k)).calabiYauValue
          (F.calabiYau u)).dual.pair.left,
      (F.calabiYau v).IsCompatible
        ((SymMonBicat.idHom (Morita.Alg2.symMonBicat k)).calabiYauValue (F.calabiYau u))
        (eqToHom e)) ↔ v = u := by
  refine ⟨fun ⟨e, h⟩ => ?_, fun h => h ▸ exists_isCompatible_idHom _ _⟩
  obtain ⟨e', h'⟩ := exists_isCompatible_idHom _ (F.calabiYau u)
  have hu := (F.calabiYau u).existsUnique_triv_isCompatible (F.calabiYau v).dual
    (F.calabiYau v).fullyDualizable (Bicategory.IsEquivalence.id _)
  have hc := (h'.comp (h.of_inverse (λ_ _).symm (λ_ _))).of_iso (Bicategory.IsEquivalence.id _)
    (λ_ _)
  have h₀ : (F.calabiYau v).triv = (F.calabiYau u).triv :=
    hu.unique hc (SymMonBicat.CalabiYauObject.IsCompatible.id _)
  exact F.calabiYau_injective (congrArg (SymMonBicat.CalabiYauObject.mk
    (F.calabiYau u).dual (F.calabiYau u).fullyDualizable) h₀)

/-- Under the constant homomorphism of the Morita bicategory the value at the non-invertible
object `ℚ × ℚ` lies on the ground ring, and the trivialisations `1` and `-1` have the same
value. -/
theorem calabiYauValue_constHom :
    ((constHom ℚ (Morita.Alg2.symMonBicat ℚ)).calabiYauValue
        ((piForm ℚ 2).calabiYau 1)).dual.pair.left = ground ℚ ∧
      (constHom ℚ (Morita.Alg2.symMonBicat ℚ)).calabiYauValue ((piForm ℚ 2).calabiYau 1) =
        (constHom ℚ (Morita.Alg2.symMonBicat ℚ)).calabiYauValue ((piForm ℚ 2).calabiYau (-1)) :=
  ⟨rfl, rfl⟩

end Frobenius

end CategoryTheory.Bicategory.CalabiYauValueSanity
