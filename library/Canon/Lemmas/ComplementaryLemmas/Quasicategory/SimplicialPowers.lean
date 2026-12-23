import Canon.Lemmas.ComplementaryLemmas.Quasicategory.DiscreteGroup
import Canon.Lemmas.ComplementaryLemmas.Quasicategory.SpacesProduct
import Canon.Lemmas.DerivedGeometry.AnimatedDG.KanAddCommGrp

/-!
# Simplicial abelian groups are commutative groups in spaces

The powers of a simplicial abelian group are Kan complexes. They form a commutative group object of
the ∞-category of spaces, naturally in the simplicial abelian group.

## Main definitions and results

* `ComplementaryLemmas.kanPowers`: the powers of a simplicial abelian group.
* `ComplementaryLemmas.isSegalCommGroup_kanPowers`: they are a commutative group object.
-/

universe w

open CategoryTheory SSet Simplicial Opposite Limits

noncomputable section

namespace ComplementaryLemmas

/-- The map of powers of an abelian group along a map of based sets is additive. -/
def powersHom (A : Type w) [AddCommGroup A] {m n : FinBasedSet.Skel} (f : m ⟶ n) :
    (Fin m → A) →+ (Fin n → A) where
  toFun := (powers A).map f
  map_zero' := funext fun j => by
    change (∑ i with basedMap f (some i) = some j, (0 : A)) = 0
    exact Finset.sum_const_zero
  map_add' a b := funext fun j => by
    change (∑ i with basedMap f (some i) = some j, (a i + b i)) =
      (∑ i with basedMap f (some i) = some j, a i) + ∑ i with basedMap f (some i) = some j, b i
    exact Finset.sum_add_distrib

/-- The maps of powers are natural in the group. -/
theorem powersHom_comp {A B : Type w} [AddCommGroup A] [AddCommGroup B] (φ : A →+ B)
    {m n : FinBasedSet.Skel} (f : m ⟶ n) (a : Fin m → A) (j : Fin n) :
    powersHom B f (fun i => φ (a i)) j = φ (powersHom A f a j) := by
  change (∑ i with basedMap f (some i) = some j, φ (a i)) =
    φ (∑ i with basedMap f (some i) = some j, a i)
  exact (map_sum φ _ _).symm

/-- The powers of an abelian group, as abelian groups: a map of based sets takes sums over its
fibres. -/
def abelianPowers : FinBasedSet.Skel ⥤ AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w} where
  obj n :=
    { obj A := AddCommGrpCat.of (Fin n → A)
      map φ := AddCommGrpCat.ofHom (φ.hom.compLeft (Fin n)) }
  map {m n} f :=
    { app A := AddCommGrpCat.ofHom (powersHom A f)
      naturality A B φ := AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
        funext fun j => powersHom_comp φ.hom f a j) }
  map_id n := NatTrans.ext (funext fun A => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
    ConcreteCategory.congr_hom ((powers A).map_id n) a))
  map_comp f g := NatTrans.ext (funext fun A => AddCommGrpCat.hom_ext (AddMonoidHom.ext fun a =>
    ConcreteCategory.congr_hom ((powers A).map_comp f g) a))

/-- The powers of a simplicial abelian group, as Kan complexes. -/
def kanPowers : SimplicialObject AddCommGrpCat.{w} ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w}
    where
  obj A := ObjectProperty.lift _ (abelianPowers ⋙ (Functor.whiskeringLeft _ _ _).obj A ⋙
    (Functor.whiskeringRight _ _ _).obj (forget AddCommGrpCat)) fun n =>
      DerivedGeometry.kanComplex_simplicialAddCommGrp (A ⋙ abelianPowers.obj n)
  map φ :=
    { app n := ObjectProperty.homMk
        (Functor.whiskerRight (Functor.whiskerRight φ (abelianPowers.obj n)) (forget AddCommGrpCat))
      naturality m n f := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun d =>
        ConcreteCategory.hom_ext _ _ fun a => ConcreteCategory.congr_hom
          ((abelianPowers.map f).naturality (φ.app d)).symm a)) }

variable (A : SimplicialObject AddCommGrpCat.{w})

/-- The powers of a simplicial abelian group are products. -/
theorem nonempty_isLimit_kanPowers (n : ℕ) : Nonempty (IsLimit
    ((kanPowers.obj A).mapCone (Fan.mk (show FinBasedSet.Skel from n) (FinBasedSet.rho n)))) :=
  ⟨isLimitOfReflects (ObjectProperty.ι _) (evaluationJointlyReflectsLimits _ fun d =>
    (nonempty_isLimit_powers (A := A.obj d) n).some)⟩

/-- A pair of simplices of a simplicial abelian group is given by its first member and its sum. -/
theorem nonempty_isLimit_kanPowers_fold : Nonempty (IsLimit (BinaryFan.mk
    ((kanPowers.obj A).map (FinBasedSet.rho 2 0)) ((kanPowers.obj A).map (FinBasedSet.fold 2)))) :=
  ⟨isLimitOfReflects (ObjectProperty.ι _) ((isLimitMapConeBinaryFanEquiv _ _ _).symm
    (evaluationJointlyReflectsLimits _ fun d => (isLimitMapConeBinaryFanEquiv
      ((CategoryTheory.evaluation _ _).obj d) _ _).symm
        (nonempty_isLimit_powers_fold (A := A.obj d)).some))⟩

/-- **A simplicial abelian group is a commutative group in spaces.** -/
theorem isSegalCommGroup_kanPowers :
    IsSegalCommGroup (segalNerve.{w, w + 1} (kanPowers.obj A) ≫ CoherentNerve.ofNerve _) :=
  isSegalCommGroup_segalNerve_comp.{w, w + 1} (kanPowers.obj A) preservesProductCones_ofNerve
    (nonempty_isLimit_kanPowers A) (nonempty_isLimit_kanPowers_fold A)

/-- The first power of a simplicial abelian group is the simplicial abelian group. -/
def firstPower : ((kanPowers.obj A).obj (show FinBasedSet.Skel from (1 : ℕ))).obj ≅
    (A ⋙ forget AddCommGrpCat : SSet.{w}) :=
  NatIso.ofComponents fun d => (Equiv.funUnique (Fin 1) (A.obj d)).toIso

end ComplementaryLemmas

end
