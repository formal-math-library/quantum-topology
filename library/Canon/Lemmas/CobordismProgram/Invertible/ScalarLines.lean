import Canon.HigherCat.GammaComplete
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.PicardSubgroupoid
import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.GammaMonoid
import Canon.Lemmas.HigherCat.GammaNerve
import Canon.Lemmas.HigherCat.IdentityCompletion
import Canon.Lemmas.HigherCat.InvertibleComponent
import Canon.Lemmas.HigherCat.OneFoldSegal
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Graded lines with scalar maps

A symmetric monoidal category that is neither discrete nor a groupoid and in which invertibility
up to isomorphism differs from strict invertibility.  Its objects are lines with a degree
`(a, b) : ℕ × ℕ`, of kind `(a mod 2, b)`, the tensor product adds degrees, and between two lines of
one kind the morphisms are the scalars of a field `K`, composed and tensored by multiplication;
lines of different kinds have no morphism between them.  So the invertible lines are those with
`b = 0`, none but `(0, 0)` has a strict inverse, and the invertible maps are the non-zero scalars.

## Main definitions

* `CobordismProgram.ScalarLines K m`: the category of `m`-tuples of graded lines.
* `CobordismProgram.scalarLinesGamma K`: the same as a functor from Segal's category.
* `CobordismProgram.scalarLinesNerve K`: the symmetric monoidal complete Segal space it gives.
-/

open CategoryTheory Simplicial Opposite HigherCat TensorCat
open HigherCat.NUpleSimplicialSpace

namespace CobordismProgram

variable (K : Type) [Field K]

/-- An `m`-tuple of graded lines over `K`: the degree of each. -/
@[ext]
structure ScalarLines (K : Type) (m : ℕ) where
  /-- The degrees of the lines. -/
  deg : Fin m → ℕ × ℕ

/-- The kind of a degree `(a, b)` is `(a mod 2, b)`. -/
def lineKind : ℕ × ℕ →+ ZMod 2 × ℕ :=
  (Nat.castAddMonoidHom (ZMod 2)).prodMap (AddMonoidHom.id ℕ)

namespace ScalarLines

variable {K} {m k : ℕ}

/-- A map of tuples of graded lines: a scalar for each entry, the kinds of the two lines being
equal.  The scalars are written additively, so that their product is their sum. -/
@[ext]
structure Hom (x y : ScalarLines K m) where
  /-- The scalars. -/
  coeff : Fin m → Additive K
  /-- The kinds agree. -/
  kind_eq : lineKind ∘ x.deg = lineKind ∘ y.deg

instance (K : Type) [Field K] (m : ℕ) : Category (ScalarLines K m) where
  Hom := Hom
  id _ := ⟨0, rfl⟩
  comp f g := ⟨f.coeff + g.coeff, f.kind_eq.trans g.kind_eq⟩
  id_comp f := Hom.ext (zero_add f.coeff)
  comp_id f := Hom.ext (add_zero f.coeff)
  assoc f g h := Hom.ext (add_assoc f.coeff g.coeff h.coeff)

/-- The scalars of a map given by an equality are all `1`. -/
theorem coeff_eqToHom {x y : ScalarLines K m} (h : x = y) : (eqToHom h).coeff = 0 := by
  cases h
  rfl

/-- The scalars of a composite are the products of the scalars. -/
theorem coeff_comp {x y z : ScalarLines K m} (f : x ⟶ y) (g : y ⟶ z) :
    (f ≫ g).coeff = f.coeff + g.coeff :=
  rfl

/-- Pushing tuples of lines forward along a map of pointed sets: the tensor products over the
fibres. -/
def push (f : Fin (m + 1) → Fin (k + 1)) : ScalarLines K m ⥤ ScalarLines K k where
  obj x := ⟨gammaPush f x.deg⟩
  map {x y} a := ⟨gammaPush f a.coeff, by
    rw [gammaPush_map, gammaPush_map, a.kind_eq]⟩
  map_id x := Hom.ext (funext fun j => by
    change gammaPush f (0 : Fin m → Additive K) j = 0
    exact Finset.sum_eq_zero fun i _ => by simp)
  map_comp a b := Hom.ext (funext fun j => by
    change gammaPush f (a.coeff + b.coeff) j = gammaPush f a.coeff j + gammaPush f b.coeff j
    simp only [gammaPush, Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp)

/-- Two functors to tuples of lines with the same degrees and scalars are equal. -/
theorem functor_ext {C : Type} [Category C] {F G : C ⥤ ScalarLines K m}
    (ho : ∀ X, (F.obj X).deg = (G.obj X).deg)
    (hm : ∀ (X Y : C) (f : X ⟶ Y), (F.map f).coeff = (G.map f).coeff) : F = G := by
  refine CategoryTheory.Functor.ext (fun X => ScalarLines.ext (ho X)) fun X Y f => Hom.ext ?_
  rw [coeff_comp, coeff_comp, coeff_eqToHom, coeff_eqToHom, zero_add, add_zero]
  exact hm X Y f

/-- Isomorphic tuples are those of the same kinds. -/
theorem nonempty_iso_iff (x y : ScalarLines K m) :
    Nonempty (x ≅ y) ↔ lineKind ∘ x.deg = lineKind ∘ y.deg :=
  ⟨fun ⟨i⟩ => i.hom.kind_eq, fun h =>
    ⟨{ hom := ⟨0, h⟩, inv := ⟨0, h.symm⟩,
       hom_inv_id := Hom.ext (add_zero 0), inv_hom_id := Hom.ext (add_zero 0) }⟩⟩

/-- The automorphisms of one line are the units of the field. -/
def autEquiv (x : ScalarLines K 1) : (x ≅ x) ≃ Kˣ where
  toFun i :=
    { val := Additive.toMul (i.hom.coeff 0)
      inv := Additive.toMul (i.inv.coeff 0)
      val_inv := congrArg (fun h => Additive.toMul (Hom.coeff h 0)) i.hom_inv_id
      inv_val := congrArg (fun h => Additive.toMul (Hom.coeff h 0)) i.inv_hom_id }
  invFun u :=
    { hom := ⟨fun _ => Additive.ofMul (u : K), rfl⟩
      inv := ⟨fun _ => Additive.ofMul ((u⁻¹ : Kˣ) : K), rfl⟩
      hom_inv_id := Hom.ext (funext fun _ => congrArg Additive.ofMul u.mul_inv)
      inv_hom_id := Hom.ext (funext fun _ => congrArg Additive.ofMul u.inv_mul) }
  left_inv i := Iso.ext (Hom.ext (funext fun j => by
    rw [Subsingleton.elim j 0]
    rfl))
  right_inv u := Units.ext rfl

/-- Composition of automorphisms of a line is the product of their scalars. -/
theorem autEquiv_trans (x : ScalarLines K 1) (i j : x ≅ x) :
    autEquiv x (i ≪≫ j) = autEquiv x i * autEquiv x j :=
  Units.ext rfl

end ScalarLines

/-- Tuples of graded lines, as a functor from Segal's category to categories. -/
def scalarLinesGamma : SegalGamma ⥤ Cat.{0, 0} where
  obj m := Cat.of (ScalarLines K (m : ℕ))
  map φ := (ScalarLines.push φ.hom.toFun).toCatHom
  map_id _ := Cat.Hom.ext (ScalarLines.functor_ext (fun _ => gammaPush_id _)
    fun _ _ _ => gammaPush_id _)
  map_comp f g := Cat.Hom.ext (ScalarLines.functor_ext
    (fun _ => (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point _).symm)
    fun _ _ _ => (gammaPush_comp f.hom.toFun g.hom.toFun g.hom.map_point _).symm)

/-- The Segal morphism picks one entry of a tuple. -/
theorem gammaPush_segal {M : Type} [AddCommMonoid M] (m : ℕ) (β : Fin m) (a : Fin m → M) :
    gammaPush (SegalGamma.segalMorphism m β).hom.toFun a 0 = a β :=
  congrFun (gammaConst_map_segalMorphism (n := 0) m β a (op (zeroIndex 0)) (op ⦋0⦌)) 0

/-- The tuples of graded lines satisfy Segal's condition. -/
theorem isEquivalence_scalarLinesGamma (m : ℕ) :
    (Functor.pi' fun β : Fin m =>
      ((scalarLinesGamma K).map (SegalGamma.segalMorphism m β)).toFunctor).IsEquivalence where
  faithful := ⟨fun {x y} f g h => ScalarLines.Hom.ext (funext fun β =>
    (gammaPush_segal m β f.coeff).symm.trans
      ((congrArg (fun t => ScalarLines.Hom.coeff t 0) (congrFun h β)).trans
        (gammaPush_segal m β g.coeff)))⟩
  full := ⟨fun {x y} h =>
    ⟨⟨fun β => (h β).coeff 0, funext fun β => by
        have e := congrFun (h β).kind_eq 0
        exact (congrArg lineKind (gammaPush_segal m β x.deg)).symm.trans
          (e.trans (congrArg lineKind (gammaPush_segal m β y.deg)))⟩,
      funext fun β => ScalarLines.Hom.ext (funext fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact gammaPush_segal m β fun γ => (h γ).coeff 0)⟩⟩
  essSurj := ⟨fun z => ⟨⟨fun β => (z β).deg 0⟩, ⟨Pi.isoMk fun β => eqToIso (ScalarLines.ext
    (funext fun j => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact gammaPush_segal m β fun γ => (z γ).deg 0))⟩⟩⟩

/-- The symmetric monoidal complete Segal space of graded lines with scalar maps. -/
def scalarLinesNerve : SegalGamma ⥤ NUpleSimplicialSpace.{0} 1 :=
  gammaNerve (scalarLinesGamma K)

/-- Graded lines with scalar maps form a symmetric monoidal complete Segal space. -/
theorem isSymmetricMonoidalComplete_scalarLinesNerve :
    IsSymmetricMonoidalComplete (scalarLinesNerve K) := by
  have hc : ∀ m : SegalGamma, IsCompleteNFoldSegal ((scalarLinesNerve K).obj m) := fun m =>
    (isCompleteNFoldSegal_ofSimplicial_iff _).2
      (HalfDualizableTarget.isCompleteSegalSpace_classification _)
  refine ⟨⟨fun m => (hc m).1, fun m k => ?_⟩, hc⟩
  exact isWeakEquivalence_pi_lift_nerveMap _
    (isEquivalence_pi_core_whiskeringRight _ _ (isEquivalence_scalarLinesGamma K m))

/-- The object of a line of a given degree. -/
def scalarLinesNerve.object (d : ℕ × ℕ) : ((scalarLinesNerve K).obj (1 : ℕ)).Obj :=
  isoNervePoint (C := ScalarLines K 1) ⟨fun _ => d⟩

/-- The degree of an object. -/
def scalarLinesNerve.degree (x : ((scalarLinesNerve K).obj (1 : ℕ)).Obj) : ℕ × ℕ :=
  (isoNerveObj (C := ScalarLines K 1) x).deg 0

/-- Every object is the line of its degree. -/
theorem scalarLinesNerve.object_degree (x : ((scalarLinesNerve K).obj (1 : ℕ)).Obj) :
    scalarLinesNerve.object K (scalarLinesNerve.degree K x) = x := by
  refine (congrArg isoNervePoint ?_).trans (isoNervePoint_isoNerveObj (C := ScalarLines K 1) x)
  exact ScalarLines.ext (funext fun j => by rw [Subsingleton.elim j 0]; rfl)

/-- The map of a morphism of `Γ` sends the point of a tuple to the point of its push-forward. -/
theorem scalarLinesNerve.objMap_isoNervePoint {a b : ℕ} (φ : @Quiver.Hom SegalGamma _ a b)
    (x : ScalarLines K a) :
    objMap ((scalarLinesNerve K).map φ) (isoNervePoint x) =
      isoNervePoint ((ScalarLines.push φ.hom.toFun).obj x) :=
  isoNerveMap_app_isoNervePoint _ x

/-- The map of a morphism of `Γ` sends the tuple of unit lines to the tuple of unit lines. -/
theorem scalarLinesNerve.objMap_zero {a b : ℕ} (φ : @Quiver.Hom SegalGamma _ a b) :
    objMap ((scalarLinesNerve K).map φ) (isoNervePoint (⟨0⟩ : ScalarLines K a)) =
      isoNervePoint (⟨0⟩ : ScalarLines K b) :=
  (scalarLinesNerve.objMap_isoNervePoint K φ _).trans (congrArg isoNervePoint
    (ScalarLines.ext (funext fun j => by
      change gammaPush φ.hom.toFun (0 : Fin a → ℕ × ℕ) j = 0
      exact Finset.sum_eq_zero fun _ _ => ite_self (0 : ℕ × ℕ))))

/-- The unit line is a point of the maximal Picard subgroupoid. -/
theorem scalarLinesNerve.object_zero_mem_level :
    scalarLinesNerve.object K (0, 0) ∈
      (picardSubgroupoid.level (scalarLinesNerve K) (1 : ℕ) (op (zeroIndex 1))).obj (op ⦋0⦌) := by
  have hinv : IsInvertibleObj (scalarLinesNerve K)
      (isoNervePoint (⟨0⟩ : ScalarLines K 1)) := by
    refine ⟨isoNervePoint (⟨0⟩ : ScalarLines K 1), isoNervePoint (⟨0⟩ : ScalarLines K 2),
      isoNervePoint (⟨0⟩ : ScalarLines K 0), ?_, ?_, ?_⟩
    · erw [scalarLinesNerve.objMap_zero]
      exact isEquivalentObj_self _ _
    · erw [scalarLinesNerve.objMap_zero]
      exact isEquivalentObj_self _ _
    · erw [scalarLinesNerve.objMap_zero, scalarLinesNerve.objMap_zero]
      exact isEquivalentObj_self _ _
  intro φ v
  obtain rfl : v = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  refine ⟨fun g => ?_, fun j _ _ g => ?_⟩
  · obtain rfl : g = 𝟙 _ := funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    refine (congrArg (IsInvertibleObj _) ?_).mpr hinv
    refine Eq.trans ?_ (scalarLinesNerve.objMap_zero K φ)
    unfold picardSubgroupoid.part
    rw [op_id, op_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
    rfl
  · have hg : g = (cellIndexFunctor j 1).map
        ((SimplexCategory.σ (0 : Fin 1), 𝟙 ⦋0⦌) : ((⦋1⦌, ⦋0⦌) : SimplexCategory × SimplexCategory) ⟶
          (⦋0⦌, ⦋0⦌)) ≫ toZero _ :=
      funext fun i => SimplexCategory.isTerminalZero.hom_ext _ _
    unfold picardSubgroupoid.part
    rw [hg, op_comp, Functor.map_comp]
    exact isInvertible_degenerate (((scalarLinesNerve K).obj (1 : ℕ)).cellLine j) _

end CobordismProgram
