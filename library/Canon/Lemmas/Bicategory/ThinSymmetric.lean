/-
The locally discrete bicategory of an ordered commutative monoid, with its symmetric monoidal
structure: a model with many objects and 1-cells that are not equivalences, in which every
2-cell is an identity.
-/
import Canon.CategoryTheory.Bicategory.Biequivalence
import Canon.CategoryTheory.Bicategory.Monoidal.Homomorphism
import Canon.CategoryTheory.Bicategory.Monoidal.MonoidalTransformation
import Canon.Lemmas.Bicategory.ThinModelBase
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.Preorder

/-!
# The thin symmetric monoidal bicategory of an ordered commutative monoid

For an ordered additive commutative monoid `P`, the locally discrete bicategory
`LocallyDiscrete P` has the elements of `P` as objects, one 1-cell `a ⟶ b` exactly when
`a ≤ b`, and only identity 2-cells. Addition makes it a symmetric monoidal bicategory; every
structure cell is the unique 2-cell between two parallel 1-cells. Monotone additive maps give
symmetric monoidal homomorphism data and pointwise inequalities give transformation data.

The homomorphism of a monotone additive map `f` is a local equivalence exactly when `f`
reflects the order (`forall_mapFunctor_isEquivalence_iff`) and a biequivalence exactly when,
moreover, `f` is surjective (`mapPseudofunctor_isBiequivalence_iff`); it is always fully
faithful on 2-cells. A transformation from the homomorphism of `f` to that of `g` exists only
if `f ≤ g` pointwise (`le_of_strongTrans`) and is a pseudonatural equivalence exactly when
`f = g` (`isPseudonaturalEquivalence_iff`).
-/

universe u

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace CategoryTheory.Bicategory.ThinModel

variable (P : Type u) [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]

/-- The braiding of `LocallyDiscrete P`: commutativity of addition. -/
def braiding : Braiding (tensorAssociator P) :=
  thinEquiv _ _ fun x => add_comm x.1.as x.2.as

/-- The hexagonators of `LocallyDiscrete P`. -/
def hexagonators : Hexagonators (braiding P) :=
  ⟨fun _ _ _ => thinIso _ _, fun _ _ _ => Subsingleton.elim _ _, fun _ _ _ => thinIso _ _,
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- The symmetric monoidal structure of `LocallyDiscrete P` over `monoidal P`. -/
def symmetric : SymmetricMonoidalBicategory (tensorAssociator P) (pentagonator P)
    (associahedron P) (tensorUnit P) (twoUnitors P) where
  braiding := braiding P
  hexagonators := hexagonators P
  shuffleOneThree _ _ _ _ := Subsingleton.elim _ _
  shuffleThreeOne _ _ _ _ := Subsingleton.elim _ _
  shuffleTwoTwo _ _ _ _ := Subsingleton.elim _ _
  breenPolytope _ _ _ := Subsingleton.elim _ _
  syllepsis := ⟨fun _ _ => thinIso _ _, fun _ _ => Subsingleton.elim _ _⟩
  compatR _ _ _ := Subsingleton.elim _ _
  compatS _ _ _ := Subsingleton.elim _ _
  symmetric _ _ := Subsingleton.elim _ _

variable {P} {Q : Type u} [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

/-- The homomorphism `LocallyDiscrete P ⥤ᵖ LocallyDiscrete Q` of a monotone map. -/
def mapPseudofunctor (f : P →+o Q) : LocallyDiscrete P ⥤ᵖ LocallyDiscrete Q :=
  f.monotone'.functor.toPseudofunctor

/-- Monoidal homomorphism data on a monotone additive map `f`: `χ` is `f a + f b = f (a + b)`,
`ι` is `0 = f 0`. -/
def homData (f : P →+o Q) : MonoidalHomomorphismData (tensorUnit P) (tensorUnit Q) where
  toPseudofunctor := mapPseudofunctor f
  χ := thinEquiv _ _ fun x => (map_add f x.1.as x.2.as).symm
  ι := objEquiv (map_zero f).symm
  ω _ _ _ := thinIso _ _
  ω_naturality _ _ _ := Subsingleton.elim _ _
  γ _ := thinIso _ _
  γ_naturality _ := Subsingleton.elim _ _
  δ _ := thinIso _ _
  δ_naturality _ := Subsingleton.elim _ _

/-- Sylleptic monoidal homomorphism data on a monotone additive map. -/
def syllepticData (f : P →+o Q) :
    SyllepticMonoidalHomomorphismData (symmetric P).toSyllepticMonoidalBicategory
      (symmetric Q).toSyllepticMonoidalBicategory where
  toMonoidalHomomorphismData := homData f
  u _ _ := thinIso _ _
  u_naturality _ _ := Subsingleton.elim _ _
  sha1 _ _ := (LocallyDiscrete.subsingleton2Hom _ _).elim _ _

/-- The axiom (HTA1) holds for `homData f`. -/
theorem hta1 (f : P →+o Q) : (homData f).HTA1 (monoidal P) (monoidal Q) :=
  fun _ _ _ _ => Subsingleton.elim _ _

/-- The axiom (HTA2) holds for `homData f`. -/
theorem hta2 (f : P →+o Q) : (homData f).HTA2 (monoidal P) (monoidal Q) :=
  fun _ _ => Subsingleton.elim _ _

/-- The axiom (BHA1) holds for the data on `f`. -/
theorem bha1 (f : P →+o Q) : (syllepticData f).toBraidedMonoidalHomomorphismData.BHA1 :=
  fun _ _ _ => Subsingleton.elim _ _

/-- The axiom (BHA2) holds for the data on `f`. -/
theorem bha2 (f : P →+o Q) : (syllepticData f).toBraidedMonoidalHomomorphismData.BHA2 :=
  fun _ _ _ => Subsingleton.elim _ _

/-- Braided monoidal transformation data between the data on `f` and on `g`, for `f ≤ g`
pointwise. -/
def transData (f g : P →+o Q) (h : ∀ a, f a ≤ g a) :
    BraidedMonoidalTransformationData (syllepticData f).toBraidedMonoidalHomomorphismData
      (syllepticData g).toBraidedMonoidalHomomorphismData where
  toStrongTrans := thinTrans _ _ fun a => h a.as
  tensorMod _ _ := thinIso _ _
  tensorMod_naturality _ _ := Subsingleton.elim _ _
  unitMod := thinIso _ _
  bta1 _ _ := Subsingleton.elim _ _

/-- The axioms (MBTA1)–(MBTA3) hold for `transData f g h`. -/
theorem isMonoidalTransformation (f g : P →+o Q) (h : ∀ a, f a ≤ g a) :
    (transData f g h).toMonoidalTransformationData.IsMonoidalTransformation :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- The homomorphism of a monotone map is faithful on 2-cells. -/
instance mapFunctor_faithful (f : P →+o Q) (a b : LocallyDiscrete P) :
    ((mapPseudofunctor f).mapFunctor a b).Faithful :=
  ⟨fun _ => Subsingleton.elim _ _⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- The homomorphism of a monotone map is full on 2-cells. -/
instance mapFunctor_full (f : P →+o Q) (a b : LocallyDiscrete P) :
    ((mapPseudofunctor f).mapFunctor a b).Full :=
  ⟨fun {x y} _ => ⟨eqToHom (Subsingleton.elim x y), Subsingleton.elim _ _⟩⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- The homomorphism of a monotone additive map `f` is a local equivalence exactly when `f`
reflects the order: a 1-cell `f a ⟶ f b` comes from a 1-cell `a ⟶ b`. -/
theorem forall_mapFunctor_isEquivalence_iff (f : P →+o Q) :
    (∀ a b : LocallyDiscrete P, ((mapPseudofunctor f).mapFunctor a b).IsEquivalence) ↔
      ∀ a b, f a ≤ f b → a ≤ b := by
  constructor
  · intro h a b hab
    have := h ⟨a⟩ ⟨b⟩
    exact le_of_hom (((mapPseudofunctor f).mapFunctor ⟨a⟩ ⟨b⟩).objPreimage (ofLE hab))
  · intro hr a b
    have : ((mapPseudofunctor f).mapFunctor a b).EssSurj :=
      ⟨fun k => ⟨ofLE (hr _ _ (le_of_hom k)), ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
    exact { }

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- The homomorphism of a monotone additive map `f` is essentially surjective on objects
exactly when `f` is surjective: the equivalences of a partial order are its identities. -/
theorem forall_exists_equivalence_iff (f : P →+o Q) :
    (∀ c : LocallyDiscrete Q, ∃ a : LocallyDiscrete P,
        Nonempty (Bicategory.Equivalence ((mapPseudofunctor f).obj a) c)) ↔
      Function.Surjective f := by
  constructor
  · intro h c
    obtain ⟨a, ⟨e⟩⟩ := h ⟨c⟩
    exact ⟨a.as, eq_of_equivalence e⟩
  · intro hs c
    obtain ⟨a, ha⟩ := hs c.as
    exact ⟨⟨a⟩, ⟨objEquiv ha⟩⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- The homomorphism of a monotone additive map `f` is a biequivalence exactly when `f` is
surjective and reflects the order, that is, when `f` is an isomorphism of ordered monoids. -/
theorem mapPseudofunctor_isBiequivalence_iff (f : P →+o Q) :
    (mapPseudofunctor f).IsBiequivalence ↔
      Function.Surjective f ∧ ∀ a b, f a ≤ f b → a ≤ b :=
  and_congr (forall_exists_equivalence_iff f) (forall_mapFunctor_isEquivalence_iff f)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- A transformation from the homomorphism of `f` to that of `g` has components `f a ≤ g a`. -/
theorem le_of_strongTrans {f g : P →+o Q}
    (θ : Pseudofunctor.StrongTrans (mapPseudofunctor f) (mapPseudofunctor g)) (a : P) :
    f a ≤ g a :=
  le_of_hom (θ.app ⟨a⟩)

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- A transformation from the homomorphism of `f` to that of `g` is a pseudonatural
equivalence exactly when `f = g` pointwise. -/
theorem isPseudonaturalEquivalence_iff {f g : P →+o Q}
    (θ : Pseudofunctor.StrongTrans (mapPseudofunctor f) (mapPseudofunctor g)) :
    θ.IsPseudonaturalEquivalence ↔ ∀ a, f a = g a := by
  constructor
  · intro h a
    obtain ⟨e, -⟩ := h ⟨a⟩
    exact eq_of_equivalence e
  · intro h a
    exact ⟨objEquiv (h a.as), Subsingleton.elim _ _⟩

/-- Braided monoidal transformation data between any two braided monoidal homomorphism data of
thin bicategories whose values on objects are comparable: every cell is the unique one. -/
def transDataOfLE
    (K₁ K₂ : BraidedMonoidalHomomorphismData
      (symmetric P).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory
      (symmetric Q).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory)
    (h : ∀ a, (K₁.obj a).as ≤ (K₂.obj a).as) : BraidedMonoidalTransformationData K₁ K₂ where
  toStrongTrans := thinTrans _ _ h
  tensorMod _ _ := thinIso _ _
  tensorMod_naturality _ _ := Subsingleton.elim _ _
  unitMod := thinIso _ _
  bta1 _ _ := Subsingleton.elim _ _

/-- The axioms (MBTA1)–(MBTA3) hold for `transDataOfLE K₁ K₂ h`. -/
theorem isBraidedMonoidalTransformation_transDataOfLE
    (K₁ K₂ : BraidedMonoidalHomomorphismData
      (symmetric P).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory
      (symmetric Q).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory)
    (h : ∀ a, (K₁.obj a).as ≤ (K₂.obj a).as) :
    (transDataOfLE K₁ K₂ h).IsBraidedMonoidalTransformation :=
  ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    fun _ => Subsingleton.elim _ _⟩

/-- Any two braided monoidal homomorphism data of thin bicategories that agree on objects are
joined by transformation data subject to (MBTA1)–(MBTA3) whose components are equivalences. -/
theorem exists_transData_isPseudonaturalEquivalence
    (K₁ K₂ : BraidedMonoidalHomomorphismData
      (symmetric P).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory
      (symmetric Q).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory)
    (h : ∀ a, (K₁.obj a).as = (K₂.obj a).as) :
    ∃ θ : BraidedMonoidalTransformationData K₁ K₂,
      θ.IsBraidedMonoidalTransformation ∧ θ.toStrongTrans.IsPseudonaturalEquivalence :=
  ⟨transDataOfLE K₁ K₂ fun a => (h a).le, isBraidedMonoidalTransformation_transDataOfLE _ _ _,
    fun a => ⟨objEquiv (h a), Subsingleton.elim _ _⟩⟩

/-- The same with the three axioms named: any two braided monoidal homomorphism data of thin
bicategories that agree on objects are joined by transformation data whose components are
equivalences and which satisfy (MBTA1), (MBTA2) and (MBTA3). -/
theorem exists_transData_isPseudonaturalEquivalence_mbta
    (K₁ K₂ : BraidedMonoidalHomomorphismData
      (symmetric P).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory
      (symmetric Q).toSyllepticMonoidalBicategory.toBraidedMonoidalBicategory)
    (h : ∀ a, (K₁.obj a).as = (K₂.obj a).as) :
    ∃ θ : BraidedMonoidalTransformationData K₁ K₂,
      θ.toStrongTrans.IsPseudonaturalEquivalence ∧ θ.toMonoidalTransformationData.MBTA1 ∧
        θ.toMonoidalTransformationData.MBTA2 ∧ θ.toMonoidalTransformationData.MBTA3 :=
  (exists_transData_isPseudonaturalEquivalence K₁ K₂ h).imp fun _ hθ =>
    ⟨hθ.2, hθ.1.mbta1, hθ.1.mbta2, hθ.1.mbta3⟩

omit [IsOrderedAddMonoid P] [IsOrderedAddMonoid Q] in
/-- A monotone additive map that is surjective and reflects the order has a monotone additive
inverse. -/
theorem exists_inverse_of_surjective_of_reflects (f : P →+o Q) (hs : Function.Surjective f)
    (hr : ∀ a b, f a ≤ f b → a ≤ b) :
    ∃ g : Q →+o P, (∀ a, g (f a) = a) ∧ ∀ c, f (g c) = c := by
  have hi : Function.Injective f := fun a b hab => le_antisymm (hr a b hab.le) (hr b a hab.ge)
  have hfg : ∀ c, f (Function.surjInv hs c) = c := Function.surjInv_eq hs
  refine ⟨{ toFun := Function.surjInv hs
            map_zero' := hi (by rw [hfg, map_zero])
            map_add' := fun c d => hi (by rw [hfg, map_add, hfg, hfg])
            monotone' := fun c d hcd => hr _ _ (by rw [hfg, hfg]; exact hcd) },
    fun a => hi (hfg (f a)), hfg⟩

end CategoryTheory.Bicategory.ThinModel
